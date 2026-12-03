import Fibers.Fourier
open Finset
namespace ModularFibers

def threeForms : Fin 3 → ℤ × ℤ := ![(0,1),(1,0),(-1,-2)]
def fourForms : Fin 4 → ℤ × ℤ := ![(1,4),(-1,-3),(1,0),(-1,-2)]

def specialize (q : ℕ) : ℤ × ℤ →+ ℤ where
  toFun p := p.1 + q*p.2
  map_zero' := by simp
  map_add' x y := by simp; ring

def threeRow (q : ℕ) (i : Fin 3) : ℤ := specialize q (threeForms i)
def fourRow (q : ℕ) (i : Fin 4) : ℤ := specialize q (fourForms i)

theorem three_row_eq (q : ℕ) : threeRow q = ![(q:ℤ),1,-1-2*q] := by
  funext i
  fin_cases i <;> simp [threeRow,threeForms,specialize]
  ring

theorem four_row_eq (q : ℕ) : fourRow q = ![1+4*(q:ℤ),-1-3*q,1,-1-2*q] := by
  funext i
  fin_cases i <;> simp [fourRow,fourForms,specialize] <;> ring

private def profile (H : ℕ) (p : ℤ × ℤ) : Prop :=
  (p.1=0 ∧ p.2≠0 ∧ |p.2| < H) ∨ (p.1≠0 ∧ |p.1| ≤ 2)
private instance (H) (p) : Decidable (profile H p) := by unfold profile; infer_instance

private def profiles {k : ℕ} (f : Fin k → ℤ×ℤ) : Prop :=
  ∀ I : Finset (Fin k), I.Nonempty → profile 4 (∑ i ∈ I, f i)
private instance {k} (f : Fin k → ℤ×ℤ) : Decidable (profiles f) := by unfold profiles; infer_instance

private theorem three_profiles : profiles threeForms := by decide
private theorem four_profiles : profiles fourForms := by decide
private theorem four_differences : ∀ i j : Fin 4, i≠j → profile 8 (fourForms j - fourForms i) := by decide

private theorem excludes {H q h : ℕ} (hq : 3 ≤ q) (hh : H ≤ h) {v : ℤ×ℤ}
    (hv : profile H v) : ¬ ((q:ℤ)*h) ∣ specialize q v := by
  obtain ⟨a,c⟩ := v
  change ¬ ((q:ℤ)*h) ∣ a+q*c
  rcases hv with ⟨ha,hc,hs⟩|⟨ha,hs⟩
  · change a=0 at ha
    subst a
    rw [zero_add]
    intro hd
    obtain ⟨z,hz⟩ := hd
    rw [mul_assoc] at hz
    have hq' : (q:ℤ) ≠ 0 := by omega
    have hdiv : (h:ℤ) ∣ c := ⟨z,mul_left_cancel₀ hq' hz⟩
    change c ≠ 0 at hc
    have : (h:ℤ) ≤ |c| := Int.le_abs_of_dvd hc hdiv
    change |c| < H at hs
    omega
  · change a ≠ 0 at ha
    change |a| ≤ 2 at hs
    intro hd
    have hqdiv : (q:ℤ) ∣ a+q*c := (dvd_mul_right _ _).trans hd
    have hadiv : (q:ℤ) ∣ a := (dvd_add_left (dvd_mul_right (q:ℤ) c)).mp hqdiv
    have := Int.le_abs_of_dvd ha hadiv
    omega

def NoZeroSubsum {k : ℕ} (n : ℕ) (a : Fin k → ℤ) : Prop :=
  ∀ I : Finset (Fin k), I.Nonempty → ¬ (n:ℤ) ∣ ∑ i ∈ I, a i

private theorem subsums {k q : ℕ} (hq : 4 ≤ q) {f : Fin k → ℤ×ℤ} (hf : profiles f) :
    NoZeroSubsum (q^2) (fun i => specialize q (f i)) := by
  intro I hI
  rw [← map_sum, Nat.cast_pow, sq]
  exact excludes (by omega) hq (hf I hI)

theorem three_subsums {q : ℕ} (hq : 4 ≤ q) : NoZeroSubsum (q^2) (threeRow q) :=
  subsums hq three_profiles

theorem four_subsums {q : ℕ} (hq : 4 ≤ q) : NoZeroSubsum (q^2) (fourRow q) :=
  subsums hq four_profiles

theorem four_coeff_injective {q : ℕ} (hq : 8 ≤ q) :
    Function.Injective (fun i => (fourRow q i : ZMod (q^2))) := by
  intro i j hij
  by_contra hn
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hij
  change ((q^2:ℕ):ℤ) ∣ specialize q (fourForms j) - specialize q (fourForms i) at hd
  rw [← map_sub, Nat.cast_pow, sq] at hd
  exact excludes (by omega) hq (four_differences i j hn) hd

theorem four_coeff_units (q : ℕ) (i : Fin 4) : IsUnit (fourRow q i : ZMod (q^2)) := by
  let b : ZMod (q^2) := ((fourForms i).1 : ℤ)
  let c : ZMod (q^2) := ((fourForms i).2 : ℤ)
  have cert : ∀ j : Fin 4, (fourForms j).1 = 1 ∨ (fourForms j).1 = -1 := by decide
  have hb : b^2=1 := by rcases cert i with h|h <;> simp [b,h]
  have hq : (q:ZMod (q^2))^2=0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have ha : (fourRow q i : ZMod (q^2)) = b+q*c := by simp [fourRow,specialize,b,c]
  have hinv : (b+q*c)*(b-q*c)=1 := by linear_combination hb - c^2*hq
  rw [ha]
  exact ⟨⟨_,_,hinv,(mul_comm ..).trans hinv⟩,rfl⟩

/-- For exponents at most r, this condition on integer representatives depends only on their
residue classes modulo 2^r. -/
def MaxDepth {k : ℕ} (r d : ℕ) (a : Fin k → ℤ) : Prop :=
  d ≤ r ∧ (∃ I : Finset (Fin k), I.Nonempty ∧ (2:ℤ)^d ∣ ∑ i ∈ I, a i) ∧
    ∀ j ≤ r, (∃ I : Finset (Fin k), I.Nonempty ∧ (2:ℤ)^j ∣ ∑ i ∈ I, a i) → j ≤ d

private def depthWitness {k : ℕ} (f : Fin k → ℤ×ℤ) : Prop :=
  ∃ I : Finset (Fin k), I.Nonempty ∧ (∑ i ∈ I, f i)=(0,-2)
private instance {k} (f : Fin k → ℤ×ℤ) : Decidable (depthWitness f) := by unfold depthWitness; infer_instance
private theorem three_witness : depthWitness threeForms := by decide
private theorem four_witness : depthWitness fourForms := by decide

private theorem depth {k m : ℕ} (hm : 2 ≤ m) {f : Fin k → ℤ×ℤ} (hf : profiles f)
    (hw : depthWitness f) : MaxDepth (2*m) (m+1) (fun i => specialize (2^m) (f i)) := by
  have hq : 3 ≤ 2^m := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hm)
  obtain ⟨I,hI,hwI⟩ := hw
  refine ⟨by omega,⟨I,hI,?_⟩,?_⟩
  · rw [← map_sum,hwI]
    refine ⟨-1,?_⟩
    simp [specialize,pow_succ]
  · intro j _ hj
    obtain ⟨S,hS,hdiv⟩ := hj
    by_contra! h
    have hle : m+2 ≤ j := by omega
    have hd := (pow_dvd_pow (2:ℤ) hle).trans hdiv
    rw [← map_sum,pow_add] at hd
    have ex := excludes (H:=4) (h:=4) hq (by decide) (hf S hS)
    apply ex
    simpa using hd

theorem three_depth {m : ℕ} (hm : 2 ≤ m) : MaxDepth (2*m) (m+1) (threeRow (2^m)) :=
  depth hm three_profiles three_witness

theorem four_depth {m : ℕ} (hm : 2 ≤ m) : MaxDepth (2*m) (m+1) (fourRow (2^m)) :=
  depth hm four_profiles four_witness

theorem ramsey_subsums {p : ℕ} (hp : 4 ≤ p) :
    NoZeroSubsum (p^2) (![1,1,-1-(p:ℤ)]) := by
  let f : Fin 3 → ℤ × ℤ := ![(1,0),(1,0),(-1,-1)]
  have hf : profiles f := by decide +revert
  have hrow : (fun i => specialize p (f i)) = ![1,1,-1-(p:ℤ)] := by
    funext i
    fin_cases i <;> simp [f,specialize]
    ring
  exact hrow ▸ subsums hp hf

end ModularFibers
