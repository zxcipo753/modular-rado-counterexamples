import Fibers.Arcs
import Fibers.Packing

open Finset
namespace ModularFibers

variable {q r : ℕ} [NeZero q]

def Hit (A : Fin r → Finset (G q)) (B : G q → Finset (G q)) (K J : G q →+ G q) : Prop :=
  ∃ i, ∃ s ∈ A i, ∃ t ∈ A i, ∃ u ∈ B t, ∃ v ∈ B t, u ≠ v ∧ K s = J t + u - v

def Covers (C E : Finset (G q)) (I : Finset (Fin r)) (A : Fin r → Finset (G q)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x-y ∈ E ∨ ∃ i ∈ I, x-y ∈ A i

private theorem saturated (K J : G q →+ G q) (Δ : ℕ) (hΔ : 0 < Δ)
    (hk : ∀ y, (univ.filter fun x => K x=y).card ≤ Δ)
    (A : Fin r → Finset (G q)) (B : G q → Finset (G q)) (I : Finset (Fin r))
    (C E : Finset (G q)) (β δ η : ℝ) (hβ : 0 < β) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 ≤ η)
    (hC : β ≤ dens C) (hcover : Covers C E I A)
    (hb : ∀ i, ∀ t ∈ A i, δ ≤ dens (B t)) (hno : ¬Hit A B K J)
    (hs : ∀ i ∈ I, ∃ t ∈ A i, corr ((A i).image K) (B t) 0 ≤
      corr ((A i).image K) (B t) (J t) + η) :
    ((β/Δ)*δ^r)^2 ≤ dens E + r*((1:ℝ)/q + η) := by
  classical
  let t (i : Fin r) := if hi : i ∈ I then (hs i hi).choose else 0
  have ht (i) (hi : i ∈ I) : t i ∈ A i ∧ corr ((A i).image K) (B (t i)) 0 ≤
      corr ((A i).image K) (B (t i)) (J (t i)) + η := by
    simpa [t, hi] using (hs i hi).choose_spec
  obtain ⟨D,hD,hsize,hsh⟩ := intersection_family I (fun i => B (t i)) (C.image K) δ hδ.le
    (fun i hi => hb i _ (ht i hi).1)
  have hI : I.card ≤ r := by simpa using I.card_le_univ
  have hΔr : (0:ℝ) < Δ := by exact_mod_cast hΔ
  have hd : (β/Δ)*δ^r ≤ dens D := by
    have him : β/Δ ≤ dens (C.image K) := (div_le_iff₀ hΔr).mpr
      ((hC.trans (dens_image_ge K Δ hk C)).trans_eq (mul_comm _ _))
    exact (mul_le_mul him (pow_le_pow_of_le_one hδ.le hδ1 hI) (by positivity) (dens_nonneg _)).trans hsize
  have hcov : ∀ u ∈ D, ∀ v ∈ D, u-v ∈ E.image K ∨ ∃ i ∈ I, u-v ∈ (A i).image K := by
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hD hu)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (hD hv)
    rw [← map_sub]
    rcases hcover x hx y hy with he|⟨i,hi,ha⟩
    · exact Or.inl (mem_image_of_mem K he)
    · exact Or.inr ⟨i,hi,mem_image_of_mem K ha⟩
  have hc (i) (hi : i ∈ I) : corr ((A i).image K) D 0 ≤ (1:ℝ)/q+η := by
    obtain ⟨g,hg⟩ := hsh i hi
    have h1 : corr ((A i).image K) D 0 ≤ corr ((A i).image K) (B (t i)) 0 := by
      unfold corr
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast count_le_translate _ _ _ g hg
    have h2 := diag_count ((A i).image K) (B (t i)) (J (t i)) (by
      intro u hu v hv hm
      by_contra huv
      obtain ⟨s,hs',he⟩ := mem_image.mp hm
      exact hno ⟨i,s,hs',t i,(ht i hi).1,u,hu,v,hv,huv,he⟩)
    have h2r : (count ((A i).image K) (B (t i)) (J (t i)) : ℝ) ≤ q := by exact_mod_cast h2
    have h3 : corr ((A i).image K) (B (t i)) (J (t i)) ≤ (1:ℝ)/q := by
      unfold corr
      calc _ ≤ (q:ℝ)/(q:ℝ)^2 := div_le_div_of_nonneg_right h2r (sq_nonneg _)
           _ = _ := by field_simp
    exact (h1.trans (ht i hi).2).trans (add_le_add h3 le_rfl)
  have hE : dens (E.image K) ≤ dens E := by
    unfold dens
    apply div_le_div_of_nonneg_right _ (qpos q).le
    exact_mod_cast card_image_le (s := E) (f := ⇑K)
  have hcoef : 0 ≤ (1:ℝ)/q+η := by positivity
  calc ((β/Δ)*δ^r)^2 ≤ dens D^2 := by gcongr
       _ ≤ _ := covering I (fun i => (A i).image K) D (E.image K) hcov
       _ ≤ dens E + ∑ _i ∈ I, ((1:ℝ)/q+η) := add_le_add hE (sum_le_sum hc)
       _ ≤ _ := by
         rw [sum_const, nsmul_eq_mul]
         gcongr

/-- Density descent on the number of remaining colours. -/
private theorem descent (r Δ : ℕ) (hΔ : 0 < Δ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (n : ℕ) (β : ℝ) (hβ : 0 < β) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {q : ℕ} [NeZero q] (K J : G q →+ G q)
      (A : Fin r → Finset (G q)) (B : G q → Finset (G q)) (C E : Finset (G q))
      (I : Finset (Fin r)),
      (∀ y, (univ.filter fun x => K x=y).card ≤ Δ) →
      (∀ i, ∀ t ∈ A i, δ ≤ dens (B t)) → I.card = n → β ≤ dens C → Covers C E I A →
      dens E + (r:ℝ)/q < ε → Hit A B K J := by
  classical
  induction n generalizing β with
  | zero =>
    refine ⟨β^2, sq_pos_of_pos hβ, ?_⟩
    intro q _ K J A B C E I _ _ hI hC hcv he
    obtain rfl : I = ∅ := card_eq_zero.mp hI
    have h := covering (∅ : Finset (Fin r)) A C E hcv
    simp only [sum_empty, add_zero] at h
    have hb : β^2 ≤ dens C^2 := by gcongr
    linarith [show 0 ≤ (r:ℝ)/q by positivity]
  | succ n ih =>
    let κ : ℝ := (β/Δ)*δ^r
    have hκ : 0 < κ := by dsimp [κ]; positivity
    let η : ℝ := κ^2/(4*((r:ℝ)+1))
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨M,hM,hpart⟩ := refinement r hη
    have hMr : (0:ℝ) < M := by exact_mod_cast hM
    obtain ⟨ε,hε,hprev⟩ := ih (β/M) (div_pos hβ hMr)
    refine ⟨min ε (κ^2/2), lt_min hε (by positivity), ?_⟩
    intro q _ K J A B C E I hk hb hI hC hcv he
    obtain ⟨D,hD,hsize,hshift⟩ := hpart (fun i => (A i).image K) J C
    by_cases absent : ∃ i ∈ I, ∀ x ∈ D, ∀ y ∈ D, x-y ∉ A i
    · obtain ⟨i,hi,ha⟩ := absent
      apply hprev K J A B D E (I.erase i) hk hb
      · rw [card_erase_of_mem hi, hI]; omega
      · exact (div_le_iff₀ hMr).mpr ((hC.trans hsize).trans_eq (mul_comm _ _))
      · intro x hx y hy
        rcases hcv x (hD hx) y (hD hy) with h|⟨j,hj,hm⟩
        · exact Or.inl h
        · exact Or.inr ⟨j,mem_erase.mpr ⟨fun e => ha x hx y hy (e ▸ hm),hj⟩,hm⟩
      · exact he.trans_le (min_le_left _ _)
    · by_contra hno
      have hs (i) (hi : i ∈ I) : ∃ t ∈ A i, corr ((A i).image K) (B t) 0 ≤
          corr ((A i).image K) (B t) (J t) + η := by
        have he' : ¬ ∀ x ∈ D, ∀ y ∈ D, x-y ∉ A i := fun h => absent ⟨i,hi,h⟩
        push Not at he'
        obtain ⟨x,hx,y,hy,hxy⟩ := he'
        exact ⟨x-y,hxy,hshift x hx y hy i _⟩
      have hsat := saturated K J Δ hΔ hk A B I C E β δ η hβ hδ hδ1 hη.le hC hcv hb hno hs
      change κ^2 ≤ _ at hsat
      have heta : η*(4*((r:ℝ)+1)) = κ^2 := div_mul_cancel₀ _ (by positivity)
      have he' := he.trans_le (min_le_right _ _)
      rw [mul_add, div_eq_mul_inv, one_mul, ← div_eq_mul_inv] at hsat
      nlinarith only [hsat, heta, he', hη, sq_nonneg κ]

def GridHit (r : ℕ) (E : Finset (G q)) (K J : G q →+ G q)
    (c : G q → G q → Fin r) : Prop :=
  ∃ (i : Fin r) (s t u v : G q), s ∉ E ∧ t ∉ E ∧ u ≠ v ∧
    K s = J t+u-v ∧ c t u = i ∧ c t v = i ∧
    q ≤ r*(univ.filter fun b => c s b=i).card

/-- A uniform positive exceptional density and a threshold independent of the colouring. -/
theorem grid (r Δ : ℕ) (hr : 0 < r) (hΔ : 0 < Δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ Q : ℕ, ∀ {q : ℕ} [NeZero q], Q ≤ q →
      ∀ (K J : G q →+ G q) (E : Finset (G q)) (c : G q → G q → Fin r),
        (∀ y, (univ.filter fun x => K x=y).card ≤ Δ) → dens E ≤ ε → GridHit r E K J c := by
  classical
  have hrr : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hrp : (0:ℝ) < r := by exact_mod_cast hr
  obtain ⟨ε,hε,hd⟩ := descent r Δ hΔ (1/(r:ℝ)) (by positivity)
    ((div_le_one hrp).mpr hrr) r 1 zero_lt_one
  obtain ⟨Q,hQ⟩ := exists_nat_gt ((r:ℝ)/(ε/2))
  refine ⟨ε/2,half_pos hε,Q,?_⟩
  intro q _ hq K J E c hk he
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let row (t : G q) := (heavy univ (c t)).choose
  let B (t : G q) := univ.filter fun b => c t b = row t
  let A (i : Fin r) := univ.filter fun t => t ∉ E ∧ row t=i
  have hB (t : G q) : q ≤ r*(B t).card := by simpa [B,row,ZMod.card] using (heavy univ (c t)).choose_spec
  have hmu (i) (t : G q) (_ : t ∈ A i) : 1/(r:ℝ) ≤ dens (B t) := by
    unfold dens
    rw [div_le_div_iff₀ hrp (qpos q)]
    simpa [mul_comm] using (show (q:ℝ) ≤ r*(B t).card by exact_mod_cast hB t)
  have cov : Covers univ E univ A := by
    intro x _ y _
    by_cases h : x-y ∈ E
    · exact Or.inl h
    · exact Or.inr ⟨row (x-y),mem_univ _,by simp [A,h]⟩
  have hquot : (r:ℝ)/q < ε/2 := by
    rw [div_lt_iff₀ (qpos q)]
    have hq' : (Q:ℝ) ≤ q := by exact_mod_cast hq
    simpa [mul_comm] using (div_lt_iff₀ (half_pos hε)).mp (hQ.trans_le hq')
  obtain ⟨i,s,hs,t,ht,u,hu,v,hv,huv,heq⟩ := hd K J A B univ E univ hk hmu
    (by simp) (by simp) cov (by linarith)
  have hsa := (mem_filter.mp hs).2
  have hta := (mem_filter.mp ht).2
  refine ⟨i,s,t,u,v,hsa.1,hta.1,huv,heq,?_,?_,?_⟩
  · exact (mem_filter.mp hu).2.trans hta.2
  · exact (mem_filter.mp hv).2.trans hta.2
  · simpa only [B,hsa.2] using hB s

/-- Original domain and kernel formulation of the coloured-fibre lemma. -/
theorem colored_fibres (r Δ : ℕ) (hr : 0 < r) (hΔ : 0 < Δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ Q : ℕ, ∀ {q : ℕ} [NeZero q], Q ≤ q →
      ∀ (K J : G q →+ G q) (E : Finset (G q)) (c : {t : G q // t ∉ E} → G q → Fin r),
      (univ.filter fun x => K x=0).card ≤ Δ → dens E ≤ ε →
      ∃ (i : Fin r) (s t : {t : G q // t ∉ E}) (u v : G q), u≠v ∧
        K s.val=J t.val+u-v ∧ c t u=i ∧ c t v=i ∧
        q ≤ r*(univ.filter fun b => c s b=i).card := by
  classical
  obtain ⟨ε,hε,Q,hQ⟩ := grid r Δ hr hΔ
  refine ⟨ε,hε,Q,?_⟩
  intro q _ hq K J E c hker he
  have hk (y : G q) : (univ.filter fun x => K x=y).card ≤ Δ := by
    let F := univ.filter fun x => K x=y
    by_cases hy : F.Nonempty
    · obtain ⟨x,hx⟩ := hy
      let e := (Equiv.subRight x).toEmbedding
      have hs : F.map e ⊆ (univ.filter fun t => K t=0) := by
        intro t ht
        obtain ⟨z,hz,rfl⟩ := mem_map.mp ht
        apply mem_filter.mpr
        exact ⟨mem_univ _,by change K (z-x)=0; rw [map_sub,(mem_filter.mp hz).2,(mem_filter.mp hx).2,sub_self]⟩
      simpa [F] using (card_le_card hs).trans hker
    · have hzero := Finset.not_nonempty_iff_eq_empty.mp hy
      change F.card ≤ Δ; simp [hzero]
  let cc (t b : G q) := if h : t∉E then c ⟨t,h⟩ b else ⟨0,hr⟩
  obtain ⟨i,s,t,u,v,hs,ht,huv,eqn,cu,cv,hcnt⟩ := hQ hq K J E cc hk he
  exact ⟨i,⟨s,hs⟩,⟨t,ht⟩,u,v,huv,eqn,by simpa [cc,ht] using cu,
    by simpa [cc,ht] using cv,by simpa [cc,hs] using hcnt⟩

end ModularFibers
