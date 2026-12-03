import Fibers.Digits
import Fibers.Rows

open Finset
namespace ModularFibers

def Quad {q r : ℕ} (E : Finset (G q)) (c : Sq q → Fin r) : Prop :=
  ∃ v : Fin 4 → Sq q, Function.Injective v ∧ (∀ i, low q (v i) ∉ E) ∧
    (∀ i j, c (v i) = c (v j)) ∧ ∑ i, (fourRow q i : Sq q)*v i = 0

private theorem injective_four {α : Type*} {a b c d : α}
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    Function.Injective (![a,b,c,d] : Fin 4 → α) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Ne,eq_comm]

theorem square_quads (r : ℕ) (hr : 0 < r) :
    ∃ Q : ℕ, ∀ {q : ℕ} [NeZero q], Q ≤ q →
      ∀ (E : Finset (G q)) (c : Sq q → Fin r), E.card ≤ 2 → Quad E c := by
  classical
  let L := 5*r
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let W := Fin L → Fin r
  let eW := Fintype.equivFin W
  obtain ⟨Q,hQ⟩ := square_triples (Fintype.card W) Fintype.card_pos
  refine ⟨max Q L,?_⟩
  intro q _ hq E c hE
  have hLq : L ≤ q := (le_max_right ..).trans hq
  let sh (j : Fin L) := digit (0:G q) (j.val:G q)
  have hform (j : Fin L) : sh j = (q:Sq q)*j.val := by
    simp [sh,digit,Nat.mod_eq_of_lt (j.isLt.trans_le hLq)]
  have hinj : Function.Injective sh := by
    intro i j h
    apply Fin.ext
    have hh := congrArg (fun z : Sq q => z.val/q) h
    simpa only [sh, digit_high, ZMod.val_natCast_of_lt (i.isLt.trans_le hLq),
      ZMod.val_natCast_of_lt (j.isLt.trans_le hLq)] using hh
  let w (x : Sq q) : W := fun j => c (x+sh j)
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,_,hxyw,hxzw,heq⟩ :=
    hQ ((le_max_left ..).trans hq) E (fun x => eW (w x)) hE
  have wxy := eW.injective hxyw
  have wxz := eW.injective hxzw
  obtain ⟨a,ha⟩ := heavy univ (w x)
  let T := univ.filter fun j => w x j=a
  have hT : 5 ≤ T.card := by
    have hL : L ≤ r*T.card := by simpa [T] using ha
    by_contra! bad
    have := Nat.mul_le_mul_left r (show T.card ≤ 4 by omega)
    dsimp [L] at hL
    omega
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < T.card by omega)
  let S := [x+sh e-x, x+sh e-y, z+sh e-x, z+sh e-y].toFinset
  have hS : S.card ≤ 4 := List.toFinset_card_le _
  obtain ⟨f,hf,hout⟩ : ∃ f ∈ T, sh f ∉ S := by
    by_contra! h
    have hsub : T.image sh ⊆ S := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact h j hj
    have hh := (card_le_card hsub).trans hS
    rw [card_image_of_injective _ hinj] at hh
    omega
  have cross (u v : Sq q) (h : u-v ∈ S) : u ≠ v+sh f := by
    intro eqn
    apply hout
    simpa [eqn] using h
  let v : Fin 4 → Sq q := ![x+sh e,x+sh f,y+sh f,z+sh e]
  refine ⟨v,?_,?_,?_,?_⟩
  · apply injective_four
    · apply cross; simp [S]
    · apply cross; simp [S]
    · simpa using hxz
    · simpa using hxy
    · apply Ne.symm; apply cross; simp [S]
    · apply Ne.symm; apply cross; simp [S]
  · intro i
    fin_cases i <;> simp_all [v,sh]
  · have ce : c (x+sh e)=a := (mem_filter.mp he).2
    have cf : c (x+sh f)=a := (mem_filter.mp hf).2
    have cy : c (y+sh f)=a := (congrFun wxy f).symm.trans cf
    have cz : c (z+sh e)=a := (congrFun wxz e).symm.trans ce
    have each (i : Fin 4) : c (v i)=a := by fin_cases i <;> assumption
    intro i j
    exact (each i).trans (each j).symm
  · simp [Fin.sum_univ_succ, v, fourRow, fourForms, specialize, hform]
    linear_combination heq + (2*(e.val:Sq q)-3*(f.val:Sq q))*square_zero q

end ModularFibers
