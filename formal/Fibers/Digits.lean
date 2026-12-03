import Fibers.Grid

open Finset
namespace ModularFibers

abbrev Sq (q : ℕ) := ZMod (q^2)

noncomputable def digit {q : ℕ} (t u : G q) : Sq q := ((t.val+q*u.val : ℕ) : Sq q)

noncomputable def low (q : ℕ) : Sq q →+* G q :=
  ZMod.castHom (show q ∣ q^2 by simp [sq]) _

@[simp] theorem low_digit {q : ℕ} [NeZero q] (t u : G q) : low q (digit t u) = t := by
  simp [digit]

theorem digit_val {q : ℕ} [NeZero q] (t u : G q) : (digit t u).val = t.val+q*u.val := by
  apply ZMod.val_natCast_of_lt
  have h := Nat.mul_le_mul_left q (Nat.succ_le_of_lt u.val_lt)
  nlinarith [t.val_lt]

theorem digit_high {q : ℕ} [NeZero q] (t u : G q) : (digit t u).val / q = u.val := by
  rw [digit_val, Nat.add_mul_div_left _ _ (NeZero.pos q), Nat.div_eq_of_lt t.val_lt, zero_add]

theorem digit_ne {q : ℕ} [NeZero q] {s t u v : G q} (h : u ≠ v) : digit s u ≠ digit t v := by
  intro he
  apply h
  apply ZMod.val_injective q
  simpa only [digit_high] using congrArg (fun x : Sq q => x.val / q) he

theorem square_zero (q : ℕ) : (q : Sq q)^2 = 0 := by
  rw [← Nat.cast_pow]
  exact ZMod.natCast_self _

theorem digit_equation {q : ℕ} [NeZero q] (s t u v b : G q) (hs : s=2*t+u-v) :
    (q : Sq q)*digit s b + digit t v - (1+2*(q:Sq q))*digit t u = 0 := by
  let l : ℤ := (s.val : ℤ)+v.val-u.val-2*t.val
  have h : (l : G q) = 0 := by
    simp [l, hs]
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd l q).mp h
  have hcast := congrArg (fun z : ℤ => (z : Sq q)) ha
  dsimp [l] at hcast
  push_cast at hcast
  calc _ = (q:Sq q)*((s.val:Sq q)+v.val-u.val-2*t.val)+(q:Sq q)^2*(b.val-2*u.val) := by
            simp only [digit, Nat.cast_add, Nat.cast_mul]
            ring
       _ = 0 := by rw [hcast]; linear_combination ((a:Sq q)+b.val-2*u.val) * square_zero q

def Triple {q r : ℕ} (E : Finset (G q)) (c : Sq q → Fin r) : Prop :=
  ∃ x y z : Sq q, low q x ∉ E ∧ low q y ∉ E ∧ low q z ∉ E ∧
    x≠y ∧ x≠z ∧ y≠z ∧ c x = c y ∧ c x = c z ∧
    (q : Sq q)*x+y-(1+2*(q:Sq q))*z=0

/-- Any two exceptional rows may be omitted uniformly in their location. -/
theorem square_triples (r : ℕ) (hr : 0 < r) :
    ∃ Q : ℕ, ∀ {q : ℕ} [NeZero q], Q ≤ q →
      ∀ (E : Finset (G q)) (c : Sq q → Fin r), E.card ≤ 2 → Triple E c := by
  classical
  obtain ⟨ε,hε,Q,hg⟩ := grid r 1 hr (by decide)
  obtain ⟨T,hT⟩ := exists_nat_gt (2/ε)
  refine ⟨max Q (max T (2*r+1)), ?_⟩
  intro q _ hq E c hE
  have hTq : T ≤ q := (le_max_left ..).trans ((le_max_right ..).trans hq)
  have hqr : 2*r < q := by omega
  have hmu : dens E ≤ ε := by
    rw [dens, div_le_iff₀ (qpos q)]
    have htq : (T:ℝ) ≤ q := by exact_mod_cast hTq
    have hle : (E.card:ℝ) ≤ 2 := by exact_mod_cast hE
    exact hle.trans (((div_lt_iff₀ hε).mp (hT.trans_le htq)).le.trans_eq (mul_comm _ _))
  let K := AddMonoidHom.id (G q)
  let J : G q →+ G q := AddMonoidHom.id (G q) + AddMonoidHom.id (G q)
  obtain ⟨i,s,t,u,v,hs,ht,huv,heq,hcu,hcv,hcnt⟩ := hg ((le_max_left ..).trans hq)
    K J E (fun s b => c (digit s b)) (by
      intro y
      have hf : (univ.filter fun x : G q => x=y) = {y} := by ext; simp
      simp only [K, AddMonoidHom.id_apply, hf,card_singleton,le_refl]) hmu
  have heq' : s=2*t+u-v := by simpa [K,J,two_mul] using heq
  let B := univ.filter fun b => c (digit s b)=i
  have hB : 2 < B.card := by
    by_contra! bad
    have hh := Nat.mul_le_mul_left r bad
    change q ≤ r*B.card at hcnt
    omega
  obtain ⟨b,hb,hout⟩ : ∃ b ∈ B, b ∉ ({u,v} : Finset (G q)) := by
    by_contra! h
    have hh := card_le_card (show B ⊆ {u,v} from h)
    have := card_insert_le u ({v} : Finset (G q))
    simp only [card_singleton] at this
    omega
  have hbu : b ≠ u := fun h => hout (by simp [h])
  have hbv : b ≠ v := fun h => hout (by simp [h])
  have hbcol := (mem_filter.mp hb).2
  exact ⟨digit s b,digit t v,digit t u,by simpa using hs,by simpa using ht,by simpa using ht,
    digit_ne hbv,digit_ne hbu,digit_ne huv.symm,hbcol.trans hcv.symm,
    hbcol.trans hcu.symm,digit_equation s t u v b heq'⟩

end ModularFibers
