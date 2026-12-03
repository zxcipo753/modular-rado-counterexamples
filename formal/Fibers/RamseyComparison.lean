import Fibers.Applications
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! The ordered four-point construction in bufoproover's public dyadic proof
(PR 185601, commit e3a4bf6b) also gives distinct monochromatic units modulo
prime squares. We prove just the finite Ramsey configuration that it needs. -/

open Filter Finset

namespace ModularFibers

private abbrev QuadColour (R : ℕ) := ℕ → ℕ → ℕ → ℕ → Fin R

private def Match {R : ℕ} (f : QuadColour R) (a b m c e : ℕ) : Prop :=
  f a b m c = f a b c e ∧ f b m c e = f a b c e

private theorem frequent {R : ℕ} (f : ℕ → Fin R) :
    ∃ i, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n = i :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun n => ⟨f n, rfl⟩)

private theorem later (a : ℕ) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), a < n :=
  Nat.hyperfilter_le_atTop (eventually_gt_atTop a)

private theorem infinite_match {R : ℕ} (f : QuadColour R) :
    ∃ a b m c e, a < b ∧ b < m ∧ m < c ∧ c < e ∧ Match f a b m c e := by
  choose h₃ p₃ using fun a b c => frequent (f a b c)
  choose h₂ p₂ using fun a b => frequent (h₃ a b)
  choose h₁ p₁ using fun a => frequent (h₂ a)
  obtain ⟨col, p₀⟩ := frequent h₁
  obtain ⟨a, ha⟩ := p₀.exists
  obtain ⟨b, ab, hb, hab⟩ := ((later a).and (p₀.and (p₁ a))).exists
  obtain ⟨m, bm, hbm, habm⟩ := ((later b).and ((p₁ b).and (p₂ a b))).exists
  obtain ⟨c, mc, habmc, hbmc, habc⟩ :=
    ((later m).and ((p₃ a b m).and ((p₂ b m).and (p₂ a b)))).exists
  obtain ⟨e, ce, hbmce, habce⟩ := ((later c).and ((p₃ b m c).and (p₃ a b c))).exists
  exact ⟨a,b,m,c,e,ab,bm,mc,ce,by unfold Match; constructor <;> grind⟩

/-- A finite bound independent of the colouring for the three required faces. -/
theorem finite_ramsey_faces (R : ℕ) :
    ∃ N : ℕ, ∀ f : QuadColour R, ∃ a b m c e,
      a < b ∧ b < m ∧ m < c ∧ c < e ∧ e < N ∧
        f a b m c = f a b c e ∧ f b m c e = f a b c e := by
  classical
  by_contra h
  push Not at h
  choose f hf using h
  choose g hg using fun a b c e => frequent (fun n => f n a b c e)
  obtain ⟨a,b,m,c,e,ab,bm,mc,ce,hx,hy⟩ := infinite_match g
  obtain ⟨n,en,ex,ey,ez⟩ := ((later e).and
    ((hg a b m c).and ((hg b m c e).and (hg a b c e)))).exists
  have h₁ : f n a b m c = f n a b c e := ex.trans (hx.trans ez.symm)
  have h₂ : f n b m c e = f n a b c e := ey.trans (hy.trans ez.symm)
  exact hf n a b m c e ab bm mc ce en h₁ h₂

-- Reversing all signs in the original four-point map makes the low digits positive.
private def face (p a b c e : ℕ) : Sq p :=
  (2^c - 2^b) + (p : Sq p) * (2^e - 2^a)

private theorem face_equation (p a b m c e : ℕ) :
    face p a b m c + face p b m c e - (1 + (p : Sq p)) * face p a b c e = 0 := by
  unfold face
  linear_combination (2^a - 2^e : Sq p) * square_zero p

private theorem face_low {p a b c e : ℕ} [NeZero p] (hbc : b ≤ c) (hc : 2^c < p) :
    (low p (face p a b c e)).val = 2^c - 2^b := by
  have hpow : (2:ℕ)^b ≤ 2^c := Nat.pow_le_pow_right (by decide) hbc
  have hl : low p (face p a b c e) = ((2^c - 2^b : ℕ) : G p) := by
    simp [face, Nat.cast_sub hpow, map_ofNat]
  rw [hl, ZMod.val_natCast_of_lt ((Nat.sub_le (2^c) (2^b)).trans_lt hc)]

/-- The prime-square unit consequence of the earlier dyadic construction. -/
theorem ramsey_prime_units (R : ℕ) (hr : 0 < R) :
    ∃ P : ℕ, ∀ p ≥ P, p.Prime →
      NoZeroSubsum (p^2) (![1,1,-1-(p:ℤ)]) ∧
      ForcesUnits (p^2) R (![1,1,-1-(p:ℤ)]) := by
  classical
  obtain ⟨N,hN⟩ := finite_ramsey_faces R
  refine ⟨max 4 (2^N),?_⟩
  intro p hp hprime
  have : NeZero p := ⟨hprime.ne_zero⟩
  refine ⟨ramsey_subsums (le_trans (le_max_left ..) hp), on_units hprime hr _ ?_⟩
  intro colour
  obtain ⟨a,b,m,c,e,_,bm,mc,ce,en,hx,hy⟩ :=
    hN fun a b c e => colour (face p a b c e)
  let x := face p a b m c
  let y := face p b m c e
  let z := face p a b c e
  have cmall : 2^c < p := (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show c < N by omega)).trans_le ((le_max_right ..).trans hp)
  have mmall : 2^m < p := (Nat.pow_lt_pow_right (by decide : 1 < 2) mc).trans cmall
  have xb : (low p x).val = 2^m - 2^b := face_low bm.le mmall
  have yb : (low p y).val = 2^c - 2^m := face_low mc.le cmall
  have zb : (low p z).val = 2^c - 2^b := face_low (bm.trans mc).le cmall
  have hbm : (2:ℕ)^b < 2^m := Nat.pow_lt_pow_right (by decide) bm
  have hdouble : (2:ℕ)^m * 2 ≤ 2^c := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) mc
  have bpos : 0 < (2:ℕ)^b := pow_pos (by decide) _
  have order : 0 < (low p x).val ∧ (low p x).val < (low p y).val ∧
      (low p y).val < (low p z).val := by omega
  have nz (w : Sq p) (hw : 0 < (low p w).val) : low p w ∉ ({0} : Finset (G p)) := by
    intro he
    have : low p w = 0 := mem_singleton.mp he
    simp [this] at hw
  have xy : x ≠ y := fun h => by simpa [h] using order.2.1
  have xz : x ≠ z := fun h => by simpa [h] using lt_trans order.2.1 order.2.2
  have yz : y ≠ z := fun h => by simpa [h] using order.2.2
  let v : Fin 3 → Sq p := ![x,y,z]
  refine ⟨v,?_,?_,?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [v,Ne,eq_comm]
  · intro i
    fin_cases i <;> apply nz <;> dsimp [v] <;> omega
  · have same (i : Fin 3) : colour (v i) = colour z := by
      fin_cases i <;> first | exact hx | exact hy | rfl
    exact fun i j => (same i).trans (same j).symm
  · have eqn := face_equation p a b m c e
    change x + y - (1+(p:Sq p))*z = 0 at eqn
    simp [Fin.sum_univ_succ,v]
    linear_combination eqn

end ModularFibers

