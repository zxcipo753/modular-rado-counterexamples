import Fibers.Counts
open Finset
namespace ModularFibers
variable {q : ℕ} [NeZero q]

noncomputable def large (A : Finset (G q)) (η : ℝ) : Finset (G q) :=
  univ.filter fun k => η*(q : ℝ)/2 < ‖freq A k‖

theorem large_card (A : Finset (G q)) {η : ℝ} (hη : 0 < η) :
    ((large A η).card : ℝ) ≤ 4/η^2 := by
  have h : ∑ k ∈ large A η, (η*(q:ℝ)/2)^2 ≤ ∑ k, ‖freq A k‖^2 := by
    calc _ ≤ ∑ k ∈ large A η, ‖freq A k‖^2 := by
              apply sum_le_sum
              intro k hk
              have hk' := (mem_filter.mp hk).2
              change η*(q:ℝ)/2 < ‖freq A k‖ at hk'
              gcongr
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  rw [sum_const, nsmul_eq_mul, parseval] at h
  have hA : (A.card : ℝ) ≤ q := by exact_mod_cast A.card_le_univ.trans_eq (ZMod.card q)
  rw [le_div_iff₀ (sq_pos_of_pos hη)]
  apply le_of_mul_le_mul_right (a := (q:ℝ)^2) _ (sq_pos_of_pos (qpos q))
  nlinarith [mul_le_mul_of_nonneg_left hA (qpos q).le]

theorem shift_abs (A B : Finset (G q)) (z : G q) {η : ℝ} (hη : 0 ≤ η)
    (hz : ∀ k ∈ large A η, ‖ch k z - 1‖ ≤ η) :
    |corr A B z - corr A B 0| ≤ η := by
  have hA : (A.card : ℝ) ≤ q := by exact_mod_cast A.card_le_univ.trans_eq (ZMod.card q)
  have hB : (B.card : ℝ) ≤ q := by exact_mod_cast B.card_le_univ.trans_eq (ZMod.card q)
  have bound (k : G q) : ‖freq A k‖ * ‖ch k z-1‖ ≤ η*q := by
    by_cases hk : k ∈ large A η
    · exact (mul_le_mul ((freq_norm_le A k).trans hA) (hz k hk) (norm_nonneg _) (qpos q).le).trans_eq (mul_comm _ _)
    · have small : ‖freq A k‖ ≤ η*(q:ℝ)/2 := by simpa [large] using hk
      have two : ‖ch k z-1‖ ≤ 2 := (norm_sub_le _ _).trans_eq (by simp; norm_num)
      nlinarith [mul_le_mul small two (norm_nonneg (ch k z-1)) (by positivity)]
  have eqn : (q : ℂ)*((count A B z:ℂ)-count A B 0) =
      ∑ k, (freq A k*(ch k z-1))*(‖freq B k‖^2 : ℝ) := by
    rw [mul_sub, fourier_count, fourier_count, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _; simp; ring
  have h := norm_sum_le (univ : Finset (G q)) (fun k => (freq A k*(ch k z-1))*(‖freq B k‖^2 : ℝ))
  rw [← eqn] at h
  have hh : (q:ℝ)*|(count A B z:ℝ)-count A B 0| ≤ (η*q)*(q*B.card) := by
    calc _ = ‖(q : ℂ)*((count A B z : ℂ)-count A B 0)‖ := by
            rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast (count A B z),
              ← Complex.ofReal_natCast (count A B 0), ← Complex.ofReal_sub]
            rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (qpos q).le]
         _ ≤ _ := h
         _ ≤ ∑ k, (η*q)*‖freq B k‖^2 := by
              apply sum_le_sum
              intro k _; simpa [norm_mul] using mul_le_mul_of_nonneg_right (bound k) (sq_nonneg ‖freq B k‖)
         _ = _ := by rw [← mul_sum, parseval]
  have hh' : |(count A B z:ℝ)-count A B 0| ≤ η*(q:ℝ)*B.card := by
    apply le_of_mul_le_mul_left (a := (q:ℝ)) _ (qpos q)
    nlinarith only [hh]
  unfold corr
  rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos (qpos q)), div_le_iff₀ (sq_pos_of_pos (qpos q))]
  nlinarith [mul_le_mul_of_nonneg_left hB (show 0 ≤ η*q by positivity)]

theorem shift_bound (A B : Finset (G q)) (z : G q) {η : ℝ} (hη : 0 ≤ η)
    (hz : ∀ k ∈ large A η, ‖ch k z - 1‖ ≤ η) :
    corr A B 0 ≤ corr A B z + η := by
  have h := (abs_le.mp (shift_abs A B z hη hz)).1
  linarith

/-- A finite cover of the unit circle by equal-radius open arcs. -/
theorem circle_bins {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, 0 < n ∧ ∃ f : Circle → Fin n,
      ∀ x y, f x = f y → ‖(x:ℂ)-(y:ℂ)‖ ≤ η := by
  classical
  obtain ⟨T, -, hfin, hcover⟩ := finite_cover_balls_of_compact
      (isCompact_univ : IsCompact (Set.univ : Set Circle)) (half_pos hη)
  have pick (x : Circle) : ∃ t : T, dist x t < η/2 := by
    have hx := hcover (Set.mem_univ x)
    simpa [Set.mem_iUnion] using hx
  let := hfin.fintype
  let f (x : Circle) := (pick x).choose
  have spec (x : Circle) : dist x (f x : Circle) < η/2 := (pick x).choose_spec
  have : Nonempty T := ⟨f 1⟩
  refine ⟨Fintype.card T, Fintype.card_pos, (Fintype.equivFin T) ∘ f, ?_⟩
  intro x y he
  have hxy : f x = f y := (Fintype.equivFin T).injective he
  have hy := spec y
  rw [← hxy] at hy
  have h := dist_triangle_right x y (f x : Circle)
  rw [← dist_eq_norm]
  change dist x y ≤ η
  linarith [spec x]

/-- Refine once for every large frequency, uniformly in the modulus and the test set. -/
theorem refinement (r : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, 0 < M ∧ ∀ {q : ℕ} [NeZero q] (A : Fin r → Finset (G q))
      (J : G q →+ G q) (C : Finset (G q)), ∃ D ⊆ C,
      dens C ≤ M * dens D ∧ ∀ x ∈ D, ∀ y ∈ D, ∀ i (B : Finset (G q)),
        corr (A i) B 0 ≤ corr (A i) B (J (x-y)) + η := by
  classical
  obtain ⟨n,hn,f,hf⟩ := circle_bins hη
  let N := ⌈4 / η^2⌉₊
  refine ⟨n^(r*N), pow_pos hn _, ?_⟩
  intro q _ A J C
  let Γ := univ.biUnion fun i => large (A i) η
  have hΓ : Γ.card ≤ r*N := by
    have hi (i : Fin r) : (large (A i) η).card ≤ N := by
      exact_mod_cast (large_card (A i) hη).trans (Nat.le_ceil _)
    simpa [Γ] using card_biUnion_le_card_mul (univ : Finset (Fin r))
      (fun i => large (A i) η) N (fun i _ => hi i)
  let word (x : G q) (k : Γ) := f (ZMod.toCircle (J x * k.val))
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨a,ha⟩ := heavy C word
  let D := C.filter fun x => word x = a
  have hc : C.card ≤ n^(r*N)*D.card := by
    calc C.card ≤ n^Γ.card*D.card := by simpa [D] using ha
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn hΓ)
  refine ⟨D,filter_subset _ _,?_,?_⟩
  · unfold dens
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (qpos q)]
    exact_mod_cast hc
  · intro x hx y hy i B
    apply shift_bound _ _ _ hη.le
    intro k hk
    have hmem : k ∈ Γ := mem_biUnion.mpr ⟨i,mem_univ _,hk⟩
    have he : word x = word y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hs := hf _ _ (congrFun he ⟨k,hmem⟩)
    change ‖ch k (J x) - ch k (J y)‖ ≤ η at hs
    calc ‖ch k (J (x-y))-1‖ = ‖(ch k (J (x-y))-1)*ch k (J y)‖ := by simp
         _ = ‖ch k (J x)-ch k (J y)‖ := by rw [sub_mul, one_mul, ← ch_add, map_sub, sub_add_cancel]
         _ ≤ η := hs

end ModularFibers
