import Fibers.RamseyComparison

/-! Three-variable prime-square and dyadic counterexamples with pairwise distinct
unit coefficients, modifying the high digit of the four-face Ramsey construction. -/

open Finset ModularFibers
namespace RamseyThreeUnits

def row (q : ℕ) : Fin 3 → ℤ := ![1, 1 + (q : ℤ), -1 - 2*(q : ℤ)]

private def forms : Fin 3 → ℤ × ℤ := ![(1,0),(1,1),(-1,-2)]

private theorem row_eq (q : ℕ) : row q = fun i => specialize q (forms i) := by
  funext i
  fin_cases i <;> simp [row, forms, specialize]
  ring

private abbrev small (v : ℤ × ℤ) : Prop :=
  |v.1| ≤ 2 ∧ |v.2| < 4 ∧ (v.1 ≠ 0 ∨ v.2 ≠ 0)

private theorem subset_small :
    ∀ I : Finset (Fin 3), I.Nonempty → small (∑ i ∈ I, forms i) := by decide

private theorem diff_small : ∀ i j : Fin 3, i ≠ j → small (forms j - forms i) := by decide

private theorem exclude {q t : ℕ} (hq : 3 ≤ q) (ht : 4 ≤ t)
    {v : ℤ × ℤ} (hv : small v) : ¬ (q : ℤ)*t ∣ specialize q v := by
  rcases v with ⟨a,b⟩
  change |a| ≤ 2 ∧ |b| < 4 ∧ (a ≠ 0 ∨ b ≠ 0) at hv
  change ¬ (q : ℤ)*t ∣ a + q*b
  intro hab
  have hqa : (q : ℤ) ∣ a := (dvd_add_left (dvd_mul_right (q : ℤ) b)).mp
    ((dvd_mul_right (q : ℤ) t).trans hab)
  by_cases ha : a = 0
  · subst a
    rcases hab with ⟨z,hz⟩
    rw [zero_add, mul_assoc] at hz
    have hne : (q : ℤ) ≠ 0 := by omega
    have hd : (t : ℤ) ∣ b := ⟨z, mul_left_cancel₀ hne hz⟩
    have hb : b ≠ 0 := by omega
    have := Int.le_abs_of_dvd hb hd
    omega
  · have := Int.le_abs_of_dvd ha hqa
    omega

theorem row_conditions {q : ℕ} (hq : 4 ≤ q) :
    NoZeroSubsum (q^2) (row q) ∧ Function.Injective (fun i => (row q i : Sq q)) ∧
      ∀ i, IsUnit (row q i : Sq q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I hI
    rw [row_eq, ← map_sum, Nat.cast_pow, sq]
    exact exclude (by omega) hq (subset_small I hI)
  · intro i j h
    by_contra hn
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
    change ((q^2 : ℕ) : ℤ) ∣ row q j - row q i at hd
    rw [row_eq, ← map_sub, Nat.cast_pow, sq] at hd
    exact exclude (by omega) hq (diff_small i j hn) hd
  · intro i
    let a : Sq q := ((forms i).1 : ℤ)
    let b : Sq q := ((forms i).2 : ℤ)
    have signs : ∀ j, (forms j).1 = 1 ∨ (forms j).1 = -1 := by decide
    have ha : a^2 = 1 := by rcases signs i with h | h <;> simp [a,h]
    have hr : (row q i : Sq q) = a+q*b := by simp [row_eq, specialize, a, b]
    have hinv : (a+q*b)*(a-q*b) = 1 := by linear_combination ha - b^2*square_zero q
    rw [hr]
    exact ⟨⟨_,_,hinv,(mul_comm ..).trans hinv⟩,rfl⟩

private def face (q a b c e : ℕ) : Sq q :=
  (2^c - 2^b) + (q : Sq q) * (2^b + 2^e - 2*2^a)

private theorem face_equation (q a b m c e : ℕ) :
    face q a b m c + (1+(q : Sq q))*face q b m c e -
      (1+2*(q : Sq q))*face q a b c e = 0 := by
  unfold face
  linear_combination (4*2^a - 4*2^b + 2^m - 2^e : Sq q)*square_zero q

private theorem face_low {q a b c e : ℕ} [NeZero q] (hbc : b ≤ c) (hc : 2^c < q) :
    (low q (face q a b c e)).val = 2^c - 2^b := by
  have hpow : (2 : ℕ)^b ≤ 2^c := Nat.pow_le_pow_right (by decide) hbc
  have h : low q (face q a b c e) = ((2^c - 2^b : ℕ) : G q) := by
    simp [face, Nat.cast_sub hpow, map_ofNat]
  rw [h, ZMod.val_natCast_of_lt ((Nat.sub_le (2^c) (2^b)).trans_lt hc)]

theorem small_low_digits (R : ℕ) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ colour : Sq q → Fin R,
      ∃ v : Fin 3 → Sq q, Function.Injective v ∧
        (∀ i, 0 < (low q (v i)).val ∧ 2*(low q (v i)).val < q) ∧
        (∀ i j, colour (v i) = colour (v j)) ∧ ∑ i, (row q i : Sq q)*v i = 0 := by
  classical
  obtain ⟨N,hN⟩ := finite_ramsey_faces R
  refine ⟨2*2^N, ?_⟩
  intro q hq colour
  have hp : 0 < (2 : ℕ)^N := pow_pos (by decide) _
  have : NeZero q := ⟨by omega⟩
  obtain ⟨a,b,m,c,e,_,bm,mc,ce,en,hx,hy⟩ := hN fun a b c e => colour (face q a b c e)
  let x := face q a b m c
  let y := face q b m c e
  let z := face q a b c e
  have hcN : (2 : ℕ)^c < 2^N := Nat.pow_lt_pow_right (by decide) (by omega : c < N)
  have hc : (2 : ℕ)^c < q := by omega
  have hm : (2 : ℕ)^m < 2^c := Nat.pow_lt_pow_right (by decide) mc
  have xb : (low q x).val = 2^m-2^b := face_low bm.le (hm.trans hc)
  have yb : (low q y).val = 2^c-2^m := face_low mc.le hc
  have zb : (low q z).val = 2^c-2^b := face_low (bm.trans mc).le hc
  have hbm : (2 : ℕ)^b < 2^m := Nat.pow_lt_pow_right (by decide) bm
  have hdouble : (2 : ℕ)^m*2 ≤ 2^c := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) mc
  have bpos : 0 < (2 : ℕ)^b := pow_pos (by decide) _
  have hxy : (low q x).val < (low q y).val := by omega
  have hyz : (low q y).val < (low q z).val := by omega
  let digitValue (t : Sq q) := (low q t).val
  have xy : x ≠ y := fun h => (ne_of_lt hxy) (congrArg digitValue h)
  have xz : x ≠ z := fun h => (ne_of_lt (lt_trans hxy hyz)) (congrArg digitValue h)
  have yz : y ≠ z := fun h => (ne_of_lt hyz) (congrArg digitValue h)
  let v : Fin 3 → Sq q := ![x,y,z]
  refine ⟨v,?_,?_,?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [v,Ne,eq_comm]
  · intro i
    fin_cases i <;> dsimp [v] <;> omega
  · have same (i : Fin 3) : colour (v i) = colour z := by
      fin_cases i <;> first | exact hx | exact hy | rfl
    exact fun i j => (same i).trans (same j).symm
  · have he := face_equation q a b m c e
    change x + (1+(q : Sq q))*y - (1+2*(q : Sq q))*z = 0 at he
    simp [Fin.sum_univ_succ, v, row]
    linear_combination he

theorem prime_square (R : ℕ) (hr : 0 < R) :
    ∃ Q : ℕ, ∀ p ≥ Q, p.Prime →
      NoZeroSubsum (p^2) (row p) ∧ Function.Injective (fun i => (row p i : Sq p)) ∧
        (∀ i, IsUnit (row p i : Sq p)) ∧ ForcesUnits (p^2) R (row p) := by
  obtain ⟨Q,hQ⟩ := small_low_digits R
  refine ⟨max Q 4,?_⟩
  intro p hp hprime
  obtain ⟨hs, hi, hu⟩ := row_conditions ((le_max_right ..).trans hp)
  refine ⟨hs,hi,hu,on_units hprime hr _ ?_⟩
  intro colour
  obtain ⟨v,hinj,hl,hc,he⟩ := hQ p ((le_max_left ..).trans hp) colour
  refine ⟨v,hinj,?_,hc,he⟩
  intro i hi
  have hz : low p (v i) = 0 := mem_singleton.mp hi
  simpa [hz] using (hl i).1

theorem dyadic_depth {m : ℕ} (hm : 2 ≤ m) : MaxDepth (2*m) (m+1) (row (2^m)) := by
  have hq : 3 ≤ 2^m := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hm)
  have witness : ∃ I : Finset (Fin 3), I.Nonempty ∧ ∑ i ∈ I, forms i = (0,-2) := by decide
  obtain ⟨I,hI,hv⟩ := witness
  refine ⟨by omega, ⟨I,hI,?_⟩,?_⟩
  · rw [row_eq, ← map_sum,hv]
    exact ⟨-1, by simp [specialize, pow_succ]⟩
  · intro j _ hj
    obtain ⟨S,hS,hd⟩ := hj
    by_contra! h
    have hd' := (pow_dvd_pow (2 : ℤ) (by omega : m+2 ≤ j)).trans hd
    rw [row_eq, ← map_sum, pow_add] at hd'
    exact exclude (t:=4) hq (by decide) (subset_small S hS) (by simpa using hd')

theorem dyadic_square (R : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, MaxDepth (2*m) (m+1) (row (2^m)) ∧
      NoZeroSubsum ((2^m)^2) (row (2^m)) ∧
      Function.Injective (fun i => (row (2^m) i : Sq (2^m))) ∧
      (∀ i, IsUnit (row (2^m) i : Sq (2^m))) ∧
      ForcesAway (2^(2*m)) (2^(m-1)) R (row (2^m)) := by
  obtain ⟨Q,hQ⟩ := small_low_digits R
  refine ⟨max Q 2,?_⟩
  intro m hm
  have hm2 : 2 ≤ m := (le_max_right ..).trans hm
  have hpow : 2*2^(m-1) = (2^m : ℕ) := by rw [← pow_succ', show m-1+1=m by omega]
  have h4 : 4 ≤ 2^m := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hm2)
  obtain ⟨hs,hi,hu⟩ := row_conditions h4
  refine ⟨dyadic_depth hm2,hs,hi,hu,?_⟩
  rw [show (2^(2*m) : ℕ) = (2^m)^2 by rw [← pow_mul, Nat.mul_comm]]
  intro colour
  obtain ⟨v,hinj,hl,hc,he⟩ := hQ (2^m) ((le_max_left ..).trans
    (hm.trans (Nat.lt_pow_self (by decide : 1 < 2)).le)) colour
  refine ⟨v,hinj,?_,hc,he⟩
  intro i hd
  have hdiv : (2 : ℕ)^(m-1) ∣ 2^m := ⟨2, by omega⟩
  have hlow : (low (2^m) (v i)).val = (v i).val % 2^m := by
    rw [show low (2^m) (v i) = ((v i).val : G (2^m)) from ZMod.cast_eq_val _,
      ZMod.val_natCast]
  have hd' := (Nat.dvd_mod_iff hdiv).mpr hd
  rw [← hlow] at hd'
  have := Nat.le_of_dvd (hl i).1 hd'
  have := (hl i).2
  omega

end RamseyThreeUnits
