import Fibers.Counts
open Finset
namespace ModularFibers
variable {q : ℕ} [NeZero q]

theorem intersection_family {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (B : ι → Finset (G q)) (C : Finset (G q)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hb : ∀ i ∈ I, δ ≤ dens (B i)) :
    ∃ D ⊆ C, dens C * δ^I.card ≤ dens D ∧
      ∀ i ∈ I, ∃ g, ∀ x ∈ D, x-g ∈ B i := by
  classical
  induction I using Finset.induction_on generalizing C with
  | empty => exact ⟨C, Subset.rfl, by simp, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨g,hg⟩ := overlap_large C (B i)
    obtain ⟨D,hd,hsize, hrest⟩ := ih (overlap C (B i) g)
      (fun j hj => hb j (mem_insert_of_mem hj))
    refine ⟨D, hd.trans (filter_subset _ _), ?_, ?_⟩
    · rw [card_insert_of_notMem hi, pow_succ]
      calc dens C * (δ ^ I.card * δ) = (dens C*δ)*δ^I.card := by ring
           _ ≤ dens (overlap C (B i) g)*δ^I.card := by
             gcongr
             exact (mul_le_mul_of_nonneg_left (hb i (mem_insert_self ..)) (dens_nonneg C)).trans hg
           _ ≤ _ := hsize
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨g, fun x hx => (mem_filter.mp (hd hx)).2⟩
      · exact hrest j hj

theorem diag_count (A B : Finset (G q)) (z : G q)
    (h : ∀ u ∈ B, ∀ v ∈ B, z+u-v ∈ A → u=v) :
    count A B z ≤ q := by
  have row (u : G q) (hu : u ∈ B) : ∑ v ∈ B, indicator A (z+u-v) ≤ 1 := by
    calc _ ≤ ∑ v ∈ B, if u=v then 1 else 0 := by
            apply sum_le_sum
            intro v hv
            by_cases hm : z+u-v ∈ A
            · rw [if_pos (h u hu v hv hm)]
              simp [indicator, hm]
            · simp [indicator, hm]
         _ = 1 := by simp [hu]
  unfold count
  calc _ ≤ ∑ _u ∈ B, 1 := sum_le_sum row
       _ ≤ _ := by simpa using B.card_le_univ.trans_eq (ZMod.card q)

theorem covering {ι : Type*} (I : Finset ι) (A : ι → Finset (G q)) (D E : Finset (G q))
    (h : ∀ u ∈ D, ∀ v ∈ D, u-v ∈ E ∨ ∃ i∈I, u-v ∈ A i) :
    dens D ^ 2 ≤ dens E + ∑ i ∈ I, corr (A i) D 0 := by
  classical
  have hit (x : G q) (hx : x ∈ E ∨ ∃ i∈I, x ∈ A i) :
      1 ≤ indicator E x + ∑ i ∈ I, indicator (A i) x := by
    rcases hx with he | ⟨i,hi,ha⟩
    · simp [indicator,he]
    · have hh := single_le_sum (f := fun j => indicator (A j) x) (fun j _ => Nat.zero_le _) hi
      rw [show indicator (A i) x = 1 by simp [indicator,ha]] at hh
      omega
  have total : D.card^2 ≤ count E D 0 + ∑ i ∈ I, count (A i) D 0 := by
    have hh : (∑ u ∈ D, ∑ v ∈ D, (1:ℕ)) ≤ ∑ u ∈ D, ∑ v ∈ D,
        (indicator E (u-v) + ∑ i ∈ I, indicator (A i) (u-v)) := sum_le_sum (s := D) (fun u hu => sum_le_sum (s := D)
      (fun v hv => hit _ (h u hu v hv)))
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hh
    simpa [count, zero_add, pow_two, sum_comm (s := I) (t := D)] using hh
  have hr : (D.card : ℝ)^2 ≤ (count E D 0 : ℝ) + ∑ i ∈ I, (count (A i) D 0 : ℝ) := by exact_mod_cast total
  calc dens D ^ 2 ≤ corr E D 0 + ∑ i ∈ I, corr (A i) D 0 := by
          unfold dens corr
          rw [div_pow, ← sum_div, ← add_div]
          gcongr
       _ ≤ _ := by gcongr; exact corr_le_dens _ _ _

/-- Exact sum over independent translates indexed by an arbitrary finite type. -/
theorem joint_overlap_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Finset (G q)) (B : ι → Finset (G q)) :
    ∑ g : ι → G q, (C.filter fun x => ∀ i, x-g i ∈ B i).card =
      C.card * ∏ i, (B i).card := by
  classical
  have row (x : G q) (i : ι) : (univ.filter fun y => x-y ∈ B i).card = (B i).card := by
    rw [card_filter]
    calc _ = ∑ y : G q, if y ∈ B i then 1 else 0 := Fintype.sum_equiv (Equiv.subLeft x) _ _ (by simp)
         _ = _ := by simp
  have point (x : G q) : (∑ g : ι → G q, if ∀ i, x-g i ∈ B i then 1 else 0 : ℕ) =
      ∏ i, (B i).card := by
    rw [← card_filter]
    have eqn : (univ.filter fun g : ι → G q => ∀ i, x-g i ∈ B i) =
        Fintype.piFinset (fun i => univ.filter fun y => x-y ∈ B i) := by
      ext g
      simp
    rw [eqn,Fintype.card_piFinset]
    apply prod_congr rfl
    intro i _
    exact row x i
  simp only [card_filter]
  rw [sum_comm]
  simp [point]

end ModularFibers
