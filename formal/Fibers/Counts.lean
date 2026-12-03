import Fibers.Fourier
open Finset
namespace ModularFibers
variable {q : ℕ} [NeZero q]
noncomputable def dens (C : Finset (G q)) : ℝ := (C.card : ℝ) / q
noncomputable def corr (A B : Finset (G q)) (z : G q) : ℝ := (count A B z : ℝ) / (q : ℝ)^2
theorem qpos (q : ℕ) [NeZero q] : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
omit [NeZero q] in
theorem dens_nonneg (C : Finset (G q)) : 0 ≤ dens C := by unfold dens; positivity
theorem dens_le_one (C : Finset (G q)) : dens C ≤ 1 := by
  rw [dens, div_le_one (qpos q)]
  exact_mod_cast (C.card_le_univ.trans_eq (ZMod.card q))
@[simp] theorem dens_univ : dens (univ : Finset (G q)) = 1 := by simp [dens, ZMod.card, NeZero.ne]
omit [NeZero q] in
theorem dens_mono {C D : Finset (G q)} (h : C ⊆ D) : dens C ≤ dens D := by
  unfold dens; gcongr

/-- There is a fiber at least as large as the average. -/
theorem heavy {α ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (C : Finset α) (f : α → ι) :
    ∃ i, C.card ≤ Fintype.card ι * (C.filter fun x => f x = i).card := by
  classical
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => (C.filter fun x => f x=i).card) univ_nonempty
  refine ⟨i, ?_⟩
  calc C.card = ∑ j : ι, (C.filter fun x => f x=j).card :=
        card_eq_sum_card_fiberwise (by simp)
       _ ≤ ∑ _j : ι, (C.filter fun x => f x=i).card := sum_le_sum hi
       _ = _ := by simp

noncomputable def overlap (C B : Finset (G q)) (g : G q) :=
  C.filter fun x => x-g ∈ B

theorem overlap_avg (C B : Finset (G q)) :
    ∑ g, (overlap C B g).card = C.card * B.card := by
  classical
  simp only [overlap, card_filter]
  rw [sum_comm]
  have key (x : G q) : (∑ g : G q, if x-g ∈ B then 1 else 0 : ℕ) = B.card := by
    calc _ = ∑ g : G q, if g ∈ B then 1 else 0 :=
           Fintype.sum_equiv (Equiv.subLeft x) _ _ (by simp)
         _ = _ := by simp
  simp [key]

theorem overlap_large (C B : Finset (G q)) :
    ∃ g, dens C * dens B ≤ dens (overlap C B g) := by
  obtain ⟨g, _, hg⟩ := exists_max_image univ (fun g => (overlap C B g).card) univ_nonempty
  refine ⟨g, ?_⟩
  have h : C.card * B.card ≤ q * (overlap C B g).card := by
    calc _ = ∑ t, (overlap C B t).card := (overlap_avg _ _).symm
         _ ≤ ∑ _t : G q, (overlap C B g).card := sum_le_sum hg
         _ = _ := by simp [ZMod.card]
  have hr : (C.card : ℝ)*B.card ≤ q*(overlap C B g).card := by exact_mod_cast h
  dsimp [dens]
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (qpos q) (qpos q)) (qpos q)]
  nlinarith [mul_le_mul_of_nonneg_right hr (qpos q).le]

omit [NeZero q] in
theorem count_mono {C D : Finset (G q)} (h : C ⊆ D) (A : Finset (G q)) (z : G q) :
    count A C z ≤ count A D z := by
  unfold count
  calc _ ≤ ∑ u ∈ C, ∑ v ∈ D, indicator A (z+u-v) :=
            sum_le_sum fun _ _ => sum_le_sum_of_subset h
       _ ≤ _ := sum_le_sum_of_subset h

omit [NeZero q] in
theorem count_le_translate (A C B : Finset (G q)) (g : G q)
    (h : ∀ x ∈ C, x-g ∈ B) : count A C 0 ≤ count A B 0 := by
  classical
  let e : G q ↪ G q := (Equiv.subRight g).toEmbedding
  have sub : C.map e ⊆ B := by
    intro y hy; obtain ⟨x,hx,rfl⟩ := mem_map.mp hy; exact h x hx
  have eqn : count A (C.map e) 0 = count A C 0 := by
    simp [count, e, sub_sub_sub_cancel_right]
  rw [← eqn]
  exact count_mono sub _ _

/-- At most one partner for each prescribed difference. -/
theorem count_le_card_mul (A B : Finset (G q)) (z : G q) : count A B z ≤ B.card*A.card := by
  classical
  have aux (u : G q) : ∑ v ∈ B, indicator A (z+u-v) ≤ A.card := by
    calc _ ≤ ∑ v : G q, indicator A (z+u-v) := sum_le_sum_of_subset (subset_univ _)
         _ = ∑ v : G q, indicator A v := Fintype.sum_equiv (Equiv.subLeft (z+u)) _ _ (by simp)
         _ = _ := by simp [indicator]
  exact (sum_le_sum fun u (_ : u ∈ B) => aux u).trans_eq (by simp)

theorem corr_le_dens (A B : Finset (G q)) (z : G q) : corr A B z ≤ dens A := by
  have h := (count_le_card_mul A B z).trans (Nat.mul_le_mul_right A.card
    (B.card_le_univ.trans_eq (ZMod.card q)))
  have hr : (count A B z : ℝ) ≤ (q:ℝ)*A.card := by exact_mod_cast h
  unfold corr dens
  rw [div_le_div_iff₀ (sq_pos_of_pos (qpos q)) (qpos q)]
  nlinarith [mul_le_mul_of_nonneg_right hr (qpos q).le]

theorem dens_image_ge (K : G q →+ G q) (Δ : ℕ)
    (hk : ∀ y, (univ.filter fun x => K x=y).card ≤ Δ) (C : Finset (G q)) :
    dens C ≤ Δ * dens (C.image K) := by
  have h : C.card ≤ (C.image K).card * Δ := by
    calc _ = ∑ y ∈ C.image K, (C.filter fun x => K x=y).card :=
          card_eq_sum_card_fiberwise (fun _ => mem_image_of_mem K)
         _ ≤ ∑ _y ∈ C.image K, Δ := sum_le_sum fun y _ => (card_le_card
             (filter_subset_filter _ (subset_univ _))).trans (hk y)
         _ = _ := by simp
  unfold dens
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right (qpos q), mul_comm]
  exact_mod_cast h

end ModularFibers
