import Fibers.Lifting
open Finset
namespace ModularFibers

def MonoOn {k q : ℕ} (R : ℕ) (E : Finset (G q)) (a : Fin k → ℤ) : Prop :=
  ∀ c : Sq q → Fin R, ∃ v : Fin k → Sq q, Function.Injective v ∧
    (∀ i, low q (v i) ∉ E) ∧ (∀ i j, c (v i)=c (v j)) ∧ ∑ i, (a i : Sq q)*v i=0

/-- A unit-group colouring forces an injective solution. -/
def ForcesUnits {k : ℕ} (n R : ℕ) (a : Fin k → ℤ) : Prop :=
  ∀ c : (ZMod n)ˣ → Fin R, ∃ v : Fin k → (ZMod n)ˣ, Function.Injective v ∧
    (∀ i j, c (v i)=c (v j)) ∧ ∑ i, (a i : ZMod n)*(v i : ZMod n)=0

/-- Every coordinate avoids the specified divisor of the modulus. -/
def ForcesAway {k : ℕ} (n d R : ℕ) (a : Fin k → ℤ) : Prop :=
  ∀ c : ZMod n → Fin R, ∃ v : Fin k → ZMod n, Function.Injective v ∧
    (∀ i, ¬ d ∣ (v i).val) ∧ (∀ i j, c (v i)=c (v j)) ∧ ∑ i, (a i : ZMod n)*v i=0

def UniformRows {k : ℕ} (R : ℕ) (a : ℕ → Fin k → ℤ) : Prop :=
  ∃ Q : ℕ, ∀ {q : ℕ} [NeZero q], Q ≤ q → ∀ E : Finset (G q), E.card ≤ 2 → MonoOn R E (a q)

private theorem uniform_three {R : ℕ} (hr : 0<R) : UniformRows R threeRow := by
  obtain ⟨Q,hQ⟩ := square_triples R hr
  refine ⟨Q,?_⟩
  intro q _ hq E hE c
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz,cy,cz,heq⟩ := hQ hq E c hE
  let v : Fin 3 → Sq q := ![x,y,z]
  refine ⟨v,?_,?_,?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [v,Ne,eq_comm]
  · intro i; fin_cases i <;> assumption
  · have each (i : Fin 3) : c x = c (v i) := by fin_cases i <;> first | rfl | assumption
    exact fun i j => (each i).symm.trans (each j)
  · simp [Fin.sum_univ_succ,v,threeRow,threeForms,specialize]
    linear_combination heq

private theorem uniform_four {R : ℕ} (hr : 0<R) : UniformRows R fourRow := by
  obtain ⟨Q,hQ⟩ := square_quads R hr
  exact ⟨Q,fun hq E hE c => hQ hq E c hE⟩

private theorem low_val {q : ℕ} [NeZero q] (x : Sq q) : low q x = (x.val : G q) := by
  exact ZMod.cast_eq_val x

private theorem on_units {p k R : ℕ} (hp : p.Prime) (hr : 0<R) (a : Fin k → ℤ)
    (h : MonoOn R ({0} : Finset (G p)) a) : ForcesUnits (p^2) R a := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  intro c
  let cc (x : Sq p) := if hx : IsUnit x then c hx.unit else ⟨0,hr⟩
  obtain ⟨v,hinj,hE,hcol,heq⟩ := h cc
  have hu (i) : IsUnit (v i) := by
    have he : low p (v i) ≠ 0 := by simpa using hE i
    rw [← ZMod.natCast_zmod_val (v i), ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)]
    intro hd
    apply he
    rw [low_val]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  refine ⟨fun i => (hu i).unit,?_,?_,?_⟩
  · intro i j eqn
    exact hinj (by simpa only [IsUnit.unit_spec] using congrArg Units.val eqn)
  · intro i j
    simpa only [cc,dif_pos (hu i), dif_pos (hu j)] using hcol i j
  · simpa only [IsUnit.unit_spec] using heq

private theorem on_dyadic {q d k R : ℕ} [NeZero q] (hqd : 2*d=q) (a : Fin k → ℤ)
    (h : MonoOn R ({0,(d:G q)} : Finset (G q)) a) : ForcesAway (q^2) d R a := by
  intro c
  obtain ⟨v,hinj,hE,hcol,heq⟩ := h c
  refine ⟨v,hinj,?_,hcol,heq⟩
  have hz : (2:G q)*d=0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (show ((2*d:ℕ):G q)=0 by rw [hqd,ZMod.natCast_self])
  intro i hi
  obtain ⟨n,hn⟩ := hi
  have he := hE i
  rw [low_val, hn, Nat.cast_mul] at he
  apply he
  rcases Nat.even_or_odd n with ⟨t,ht⟩|⟨t,ht⟩
  · apply mem_insert.mpr; left
    rw [ht,Nat.cast_add]
    linear_combination (t:G q)*hz
  · apply mem_insert.mpr; right
    rw [mem_singleton,ht]
    push_cast
    linear_combination (t:G q)*hz

private theorem prime_threshold {k R : ℕ} {a : ℕ → Fin k → ℤ} (hr : 0<R)
    (h : UniformRows R a) : ∃ Q : ℕ, ∀ p ≥ Q, p.Prime → ForcesUnits (p^2) R (a p) := by
  obtain ⟨Q,hQ⟩ := h
  refine ⟨Q,?_⟩
  intro p hqp hp
  have : NeZero p := ⟨hp.ne_zero⟩
  exact on_units hp hr _ (hQ hqp {0} (by simp))

private theorem dyadic_threshold {k R : ℕ} {a : ℕ → Fin k → ℤ} (h : UniformRows R a) :
    ∃ M : ℕ, ∀ m ≥ M, ForcesAway (2^(2*m)) (2^(m-1)) R (a (2^m)) := by
  obtain ⟨Q,hQ⟩ := h
  refine ⟨max Q 2,?_⟩
  intro m hm
  have hm' : 2 ≤ m := (le_max_right ..).trans hm
  have hpow : 2*2^(m-1)=(2^m:ℕ) := by
    rw [← pow_succ', show m-1+1=m by omega]
  have hsq : (2^(2*m) : ℕ)=(2^m)^2 := by rw [← pow_mul, Nat.mul_comm]
  rw [hsq]
  apply on_dyadic hpow
  apply hQ ((le_max_left ..).trans (hm.trans (Nat.lt_pow_self (by decide : 1<2)).le))
  exact (card_insert_le _ _).trans (by simp)

theorem prime_three_eventually (R : ℕ) (hr : 0<R) :
    ∃ Q : ℕ, ∀ p ≥ Q, p.Prime → NoZeroSubsum (p^2) (threeRow p) ∧ ForcesUnits (p^2) R (threeRow p) := by
  obtain ⟨Q,hQ⟩ := prime_threshold hr (uniform_three hr)
  exact ⟨max Q 4,fun p hp hprime => ⟨three_subsums ((le_max_right ..).trans hp),
    hQ p ((le_max_left ..).trans hp) hprime⟩⟩

theorem dyadic_three_eventually (R : ℕ) (hr : 0<R) :
    ∃ M : ℕ, ∀ m ≥ M, 2 ≤ m ∧ MaxDepth (2*m) (m+1) (threeRow (2^m)) ∧
      ForcesAway (2^(2*m)) (2^(m-1)) R (threeRow (2^m)) := by
  obtain ⟨M,hM⟩ := dyadic_threshold (uniform_three hr)
  exact ⟨max M 2,fun m hm => ⟨(le_max_right ..).trans hm,three_depth ((le_max_right ..).trans hm),
      hM m ((le_max_left ..).trans hm)⟩⟩

theorem prime_four_eventually (R : ℕ) (hr : 0<R) : ∃ Q : ℕ, ∀ p ≥ Q, p.Prime →
    NoZeroSubsum (p^2) (fourRow p) ∧ Function.Injective (fun i => (fourRow p i : Sq p)) ∧
    (∀ i, IsUnit (fourRow p i : Sq p)) ∧ ForcesUnits (p^2) R (fourRow p) := by
  obtain ⟨Q,hQ⟩ := prime_threshold hr (uniform_four hr)
  refine ⟨max Q 8,?_⟩
  intro p hqp hp
  have h8 : 8 ≤ p := (le_max_right ..).trans hqp
  exact ⟨four_subsums (by omega),four_coeff_injective h8,four_coeff_units p,hQ p ((le_max_left ..).trans hqp) hp⟩

theorem dyadic_four_eventually (R : ℕ) (hr : 0<R) : ∃ M : ℕ, ∀ m ≥ M,
    2 ≤ m ∧ MaxDepth (2*m) (m+1) (fourRow (2^m)) ∧
    NoZeroSubsum ((2^m)^2) (fourRow (2^m)) ∧
    Function.Injective (fun i => (fourRow (2^m) i : Sq (2^m))) ∧
    (∀ i, IsUnit (fourRow (2^m) i : Sq (2^m))) ∧
    ForcesAway (2^(2*m)) (2^(m-1)) R (fourRow (2^m)) := by
  obtain ⟨M,hM⟩ := dyadic_threshold (uniform_four hr)
  refine ⟨max M 3,?_⟩
  intro m hm
  have h3 : 3 ≤ m := (le_max_right ..).trans hm
  have h8 : 8 ≤ 2^m := (by decide : 8 ≤ 2^3).trans (Nat.pow_le_pow_right (by decide) h3)
  exact ⟨by omega,four_depth (by omega),four_subsums (by omega),four_coeff_injective h8,
    four_coeff_units _,hM m ((le_max_left ..).trans hm)⟩

/-- Quantifiers of the prime-power counterexample at three variables. -/
theorem fox_kleitman_counterexample (R : ℕ) (hr : 0<R) :
    ∃ p : ℕ, p.Prime ∧ NoZeroSubsum (p^2) (threeRow p) ∧ ForcesUnits (p^2) R (threeRow p) := by
  obtain ⟨Q,hQ⟩ := prime_three_eventually R hr
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes Q
  exact ⟨p,hprime,hQ p hp hprime⟩

/-- Quantifiers of the dyadic counterexample, including the maximal depth. -/
theorem milicevic_counterexample (R : ℕ) (hr : 0<R) :
    ∃ m : ℕ, 2 ≤ m ∧ MaxDepth (2*m) (m+1) (threeRow (2^m)) ∧
      ForcesAway (2^(2*m)) (2^(m-1)) R (threeRow (2^m)) := by
  obtain ⟨M,hM⟩ := dyadic_three_eventually R hr
  exact ⟨M,hM M le_rfl⟩

end ModularFibers
