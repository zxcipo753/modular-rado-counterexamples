import Fibers.Applications
open Finset
namespace ModularFibers

/-- The depth in the dyadic question, expressed entirely in the finite ring. -/
def ResidueMaxDepth {k : ℕ} (r d : ℕ) (a : Fin k → ZMod (2^r)) : Prop :=
  d ≤ r ∧ (∃ I : Finset (Fin k), I.Nonempty ∧ 2^d ∣ (∑ i ∈ I, a i).val) ∧
    ∀ j ≤ r, (∃ I : Finset (Fin k), I.Nonempty ∧ 2^j ∣ (∑ i ∈ I, a i).val) → j ≤ d

theorem depth_to_residues {k r d : ℕ} {a : Fin k → ℤ} (h : MaxDepth r d a) :
    ResidueMaxDepth r d (fun i => (a i : ZMod (2^r))) := by
  have lift (j : ℕ) (hj : j ≤ r) (s : ℤ) :
      (2^j : ℕ) ∣ (s : ZMod (2^r)).val ↔ (2:ℤ)^j ∣ s := by
    let π := ZMod.castHom (pow_dvd_pow (2:ℕ) hj) (ZMod (2^j))
    have hv : ((s : ZMod (2^r)).val : ZMod (2^j))= (s : ZMod (2^j)) := by
      calc _ = π (s : ZMod (2^r)) := (ZMod.cast_eq_val _).symm
           _ = _ := map_intCast π s
    rw [← ZMod.natCast_eq_zero_iff, hv, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  have sub (j) (hj : j ≤ r) (I : Finset (Fin k)) :
      (2^j:ℕ) ∣ (∑ i ∈ I, (a i : ZMod (2^r))).val ↔ (2:ℤ)^j ∣ ∑ i ∈ I, a i := by
    rw [← Int.cast_sum]
    exact lift j hj _
  obtain ⟨hdr,⟨I,hi,hd⟩,hmax⟩ := h
  refine ⟨hdr,⟨I,hi,(sub _ hdr I).mpr hd⟩,?_⟩
  intro j hj hw
  obtain ⟨S,hS,hs⟩ := hw
  exact hmax j hj ⟨S,hS,(sub j hj S).mp hs⟩

/-- Fox and Kleitman, author manuscript §6.3, at a fixed arity. -/
def FoxKleitmanStatement (k : ℕ) : Prop :=
  ∃ R : ℕ, 0<R ∧ ∀ p j : ℕ, p.Prime → 0<j → ∀ a : Fin k → ℤ,
    NoZeroSubsum (p^j) a → ∃ c : (ZMod (p^j))ˣ → Fin R,
      ∀ v : Fin k → (ZMod (p^j))ˣ, (∀ i l, c (v i)=c (v l)) →
        ∑ i, (a i : ZMod (p^j))*(v i : ZMod (p^j)) ≠ 0

/-- Milićević, Conjecture 11.1, at a fixed arity. -/
def MilicevicStatement (k : ℕ) : Prop :=
  ∃ R : ℕ, 0<R ∧ ∀ r : ℕ, 0<r → ∀ (a : Fin k → ZMod (2^r)) (d : ℕ),
    ResidueMaxDepth r d a → ∃ c : ZMod (2^r) → Fin R,
      ∀ v : Fin k → ZMod (2^r), (∀ i l, c (v i)=c (v l)) →
        ∑ i, a i*v i = 0 → ∀ i, 2^(r-d) ∣ (v i).val

theorem not_fox_kleitman_three : ¬ FoxKleitmanStatement 3 := by
  rintro ⟨R,hr,h⟩
  obtain ⟨p,hp,hsub,hforce⟩ := fox_kleitman_counterexample R hr
  obtain ⟨c,hc⟩ := h p 2 hp (by decide) _ hsub
  obtain ⟨v,_,hm,he⟩ := hforce c
  exact hc v hm he

theorem not_fox_kleitman_four : ¬ FoxKleitmanStatement 4 := by
  rintro ⟨R,hr,h⟩
  obtain ⟨Q,hQ⟩ := prime_four_eventually R hr
  obtain ⟨p,hqp,hp⟩ := Nat.exists_infinite_primes Q
  obtain ⟨hsub,_,_,hforce⟩ := hQ p hqp hp
  obtain ⟨c,hc⟩ := h p 2 hp (by decide) _ hsub
  obtain ⟨v,_,hm,he⟩ := hforce c
  exact hc v hm he

private theorem refute_dyadic {k R m : ℕ} (i : Fin k) (hm : 2 ≤ m) {a : Fin k → ℤ}
    (hd : MaxDepth (2*m) (m+1) a) (hf : ForcesAway (2^(2*m)) (2^(m-1)) R a)
    (hc : ∀ r : ℕ, 0<r → ∀ (b : Fin k → ZMod (2^r)) (d : ℕ), ResidueMaxDepth r d b →
      ∃ c : ZMod (2^r) → Fin R, ∀ v : Fin k → ZMod (2^r),
        (∀ i l, c (v i)=c (v l)) → ∑ i, b i*v i=0 → ∀ i, 2^(r-d) ∣ (v i).val) : False := by
  obtain ⟨c,hc'⟩ := hc (2*m) (by omega) _ _ (depth_to_residues hd)
  obtain ⟨v,_,ha,hcol,heq⟩ := hf c
  have hv := hc' v hcol heq i
  rw [show 2*m-(m+1)=m-1 by omega] at hv
  exact ha i hv

theorem not_milicevic_three : ¬ MilicevicStatement 3 := by
  rintro ⟨R,hr,h⟩
  obtain ⟨m,hm,hd,hf⟩ := milicevic_counterexample R hr
  exact refute_dyadic 0 hm hd hf h

theorem not_milicevic_four : ¬ MilicevicStatement 4 := by
  rintro ⟨R,hr,h⟩
  obtain ⟨M,hM⟩ := dyadic_four_eventually R hr
  obtain ⟨hm,hd,_,_,_,hf⟩ := hM M le_rfl
  exact refute_dyadic 0 hm hd hf h

end ModularFibers
