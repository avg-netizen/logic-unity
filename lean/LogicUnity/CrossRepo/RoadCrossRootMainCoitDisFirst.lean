import LogicUnity.CrossRepo.RoadCrossRootMainCoitDisForm
import LogicUnity.CrossRepo.RoadCrossRootMainCoitElemRefl

/-!
# The first level at which two families differ

L_d[W] and L_d'[W'] have elementary maps J, J' into levels L_δ[V], L_δ'[V] of the same V, for example into L_δ[C], L_δ'[C] by iterates of the same length θ, C the filter of the closed unbounded subsets of θ. Up to b < d, d' they have the same levels and the same large sets; Q = L_b[W] = L_b[W'].
Let y be a set of the next level, y = {z ∈ Q : (Q, ∈, W) ⊨ φ(p, z)}.

* `first_same`: **if J and J' send Q to the same set, and each parameter p_i to the same set, then J(y) = J'(y).** So y ∈ W ↔ y ∈ W'.
* `first_differ`: **if W and W' disagree on y, then J(Q) ≠ J'(Q), or J(p_i) ≠ J'(p_i) for one of the parameters.**
* `first_differ_ord`: if the parameters are κ' and ordinals below κ', and J, J' fix the ordinals below κ' and send κ' to the same κ, then J(Q) ≠ J'(Q).
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert Stg

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Dis

/-- The last variable is the set of the z in the variable j with ψ. -/
theorem bd_cut {m : ℕ} (ψ : Fm (m+1)) (j : Fin m) : Bd.{v} (m+1) fun S x => (∀ z, S.E z (x (Fin.last m)) → S.E z (x j↟) ∧ ψ.Sat S (Fin.snoc (fun i => x i↟) z : Fin (m+1) → S.M)) ∧
    ∀ z, S.E z (x j↟) → ψ.Sat S (Fin.snoc (fun i => x i↟) z : Fin (m+1) → S.M) → S.E z (x (Fin.last m)) := by
  have h : Bd.{v} (m+2) fun S x => ψ.Sat S (Fin.snoc (fun i => x i↟↟) (x (Fin.last (m+1))) : Fin (m+1) → S.M) := by
    have h0 : Bd.{v} (m+1) fun S x => ψ.Sat S x := ⟨ψ, fun _ _ => Iff.rfl⟩
    refine (h0.rename (Fin.snoc (fun i => i↟↟) (Fin.last (m+1)) : Fin (m+1) → Fin (m+2))).congr fun S x => iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  refine Bd.and (Bd.all (Q := fun S x z => S.E z (x j↟) ∧ ψ.Sat S (Fin.snoc (fun i => x i↟) z : Fin (m+1) → S.M)) ⟨Fin.last m, fun _ _ => rfl⟩ (Bd.and (Bd.mem ⟨Fin.last (m+1), fun _ _ => rfl⟩ ⟨j↟↟, fun _ _ => rfl⟩) h))
    (Bd.all (Q := fun S x z => ψ.Sat S (Fin.snoc (fun i => x i↟) z : Fin (m+1) → S.M) → S.E z (x (Fin.last m))) ⟨j↟, fun _ _ => rfl⟩ (Bd.imp h (Bd.mem ⟨Fin.last (m+1), fun _ _ => rfl⟩ ⟨(Fin.last m)↟, fun _ _ => rfl⟩)))

section Two
variable {W W' V : Set ZFSet.{u}} {d d' δ δ' : Ordinal.{u}} {J : Lev W d → Lev V δ} {J' : Lev W' d' → Lev V δ'} (h : EMap W d V δ J) (h' : EMap W' d' V δ' J')
  (hd : Order.IsSuccLimit d) (hd' : Order.IsSuccLimit d') (hδ : Order.IsSuccLimit δ) (hδ' : Order.IsSuccLimit δ')
include h h' hd hd' hδ hδ'

theorem cut_same {m : ℕ} (ψ : Fm (m+1)) (j : Fin m) {x : Fin m → Lev W d} {x' : Fin m → Lev W' d'} (e : ∀ i, (J (x i)).1 = (J' (x' i)).1) {y : Lev W d} {y' : Lev W' d'}
    (hy : ∀ z, z ∈ y.1 ↔ z ∈ (x j).1 ∧ ψ.Sat (ZV W) (Fin.snoc (fun i => (x i).1) z : Fin (m+1) → ZFSet.{u}))
    (hy' : ∀ z, z ∈ y'.1 ↔ z ∈ (x' j).1 ∧ ψ.Sat (ZV W') (Fin.snoc (fun i => (x' i).1) z : Fin (m+1) → ZFSet.{u})) : (J y).1 = (J' y').1 := by
  have key {W : Set ZFSet.{u}} {d δ : Ordinal.{u}} {J : Lev W d → Lev V δ} (h : EMap W d V δ J) (hd : Order.IsSuccLimit d) (hδ : Order.IsSuccLimit δ) {x : Fin m → Lev W d} {y : Lev W d}
      (hy : ∀ z, z ∈ y.1 ↔ z ∈ (x j).1 ∧ ψ.Sat (ZV W) (Fin.snoc (fun i => (x i).1) z : Fin (m+1) → ZFSet.{u})) :
      ∀ z, z ∈ (J y).1 ↔ z ∈ (J (x j)).1 ∧ ψ.Sat (ZV V) (Fin.snoc (fun i => (J (x i)).1) z : Fin (m+1) → ZFSet.{u}) := by
    have k := (h.uf hd hδ (UF.bd (bd_cut ψ j)) (Fin.snoc x y : Fin (m+1) → Lev W d)).mp (by
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact ⟨fun z hz => (hy z).mp hz, fun z hz k => (hy z).mpr ⟨hz, k⟩⟩)
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at k
    exact fun z => ⟨k.1 z, fun k' => k.2 z k'.1 k'.2⟩
  refine ZFSet.ext fun z => ?_
  rw [key h hd hδ hy z, key h' hd' hδ' hy' z, e j, funext e]

/-- **Same image of Q and of the parameters: same image of y.** -/
theorem first_same {Q : ZFSet.{u}} (hQ : Q ∈ Lev W d) (hQ' : Q ∈ Lev W' d') (eQ : ∀ x ∈ Q, x ∈ W ↔ x ∈ W') {n : ℕ} (φ : F (n+1)) (p : Fin n → {z | z ∈ Q}) {y : ZFSet.{u}} (m : y ∈ Lev W d) (m' : y ∈ Lev W' d')
    (hy : ∀ z, z ∈ y ↔ ∃ k : z ∈ Q, In' W {z | z ∈ Q} φ (Fin.snoc p ⟨z, k⟩ : Fin (n+1) → {z | z ∈ Q})) (e : (J ⟨Q, hQ⟩).1 = (J' ⟨Q, hQ'⟩).1)
    (ep : ∀ i, (J ⟨(p i).1, lev_transitive d _ hQ _ (p i).2⟩).1 = (J' ⟨(p i).1, lev_transitive d' _ hQ' _ (p i).2⟩).1) : (J ⟨y, m⟩).1 = (J' ⟨y, m'⟩).1 := by
  obtain ⟨ψ, hψ⟩ := exists_rel.{u} (n+1) φ (n+2) (Fin.snoc (fun i => i↟↟) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2)) (Fin.last n)↟
  have sat (V : Set ZFSet.{u}) (z : ZFSet.{u}) (k : z ∈ Q) : ψ.Sat (ZV V) (Fin.snoc (Fin.snoc (fun i => (p i).1) Q : Fin (n+1) → ZFSet.{u}) z : Fin (n+2) → ZFSet.{u}) ↔ In' V {z | z ∈ Q} φ (Fin.snoc p ⟨z, k⟩ : Fin (n+1) → {z | z ∈ Q}) :=
    hψ V {z | z ∈ Q} _ _ (fun w => by simp) fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  have eP : (fun x : {z | z ∈ Q} => x.1 ∈ W) = fun x => x.1 ∈ W' := funext fun x => propext (eQ x.1 x.2)
  have hy' : ∀ z, z ∈ y ↔ ∃ k : z ∈ Q, In' W' {z | z ∈ Q} φ (Fin.snoc p ⟨z, k⟩ : Fin (n+1) → {z | z ∈ Q}) := fun z => (hy z).trans (exists_congr fun k => by unfold In'; rw [eP])
  have cv {V : Set ZFSet.{u}} (hy : ∀ z, z ∈ y ↔ ∃ k : z ∈ Q, In' V {z | z ∈ Q} φ (Fin.snoc p ⟨z, k⟩ : Fin (n+1) → {z | z ∈ Q})) :
      ∀ z, z ∈ y ↔ z ∈ Q ∧ ψ.Sat (ZV V) (Fin.snoc (Fin.snoc (fun i => (p i).1) Q : Fin (n+1) → ZFSet.{u}) z : Fin (n+2) → ZFSet.{u}) := fun z =>
    (hy z).trans ⟨fun ⟨k, l⟩ => ⟨k, (sat V z k).mpr l⟩, fun ⟨k, l⟩ => ⟨k, (sat V z k).mp l⟩⟩
  have val {W : Set ZFSet.{u}} {d : Ordinal.{u}} (hQ : Q ∈ Lev W d) : (fun i => ((Fin.snoc (fun i => (⟨(p i).1, lev_transitive d _ hQ _ (p i).2⟩ : Lev W d)) (⟨Q, hQ⟩ : Lev W d) : Fin (n+1) → Lev W d) i).1) = (Fin.snoc (fun i => (p i).1) Q : Fin (n+1) → ZFSet.{u}) := by
    funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  refine cut_same h h' hd hd' hδ hδ' ψ (Fin.last n) (x := Fin.snoc (fun i => ⟨(p i).1, lev_transitive d _ hQ _ (p i).2⟩) ⟨Q, hQ⟩) (x' := Fin.snoc (fun i => ⟨(p i).1, lev_transitive d' _ hQ' _ (p i).2⟩) ⟨Q, hQ'⟩) (fun i => ?_) (fun z => ?_) fun z => ?_
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using e
    · simpa using ep i
  · rw [val hQ, Fin.snoc_last]; exact cv hy z
  · rw [val hQ', Fin.snoc_last]; exact cv hy' z

/-- **What decides at the first difference.** -/
theorem first_differ {Q : ZFSet.{u}} (hQ : Q ∈ Lev W d) (hQ' : Q ∈ Lev W' d') (eQ : ∀ x ∈ Q, x ∈ W ↔ x ∈ W') {n : ℕ} (φ : F (n+1)) (p : Fin n → {z | z ∈ Q}) {y : ZFSet.{u}} (m : y ∈ Lev W d) (m' : y ∈ Lev W' d')
    (hy : ∀ z, z ∈ y ↔ ∃ k : z ∈ Q, In' W {z | z ∈ Q} φ (Fin.snoc p ⟨z, k⟩ : Fin (n+1) → {z | z ∈ Q})) (k : ¬ (y ∈ W ↔ y ∈ W')) :
    (J ⟨Q, hQ⟩).1 ≠ (J' ⟨Q, hQ'⟩).1 ∨ ∃ i, (J ⟨(p i).1, lev_transitive d _ hQ _ (p i).2⟩).1 ≠ (J' ⟨(p i).1, lev_transitive d' _ hQ' _ (p i).2⟩).1 := by
  by_contra no
  push Not at no
  exact k ((h.big ⟨y, m⟩).trans (by rw [first_same h h' hd hd' hδ hδ' hQ hQ' eQ φ p m m' hy no.1 no.2]; exact (h'.big ⟨y, m'⟩).symm))

/-- **With parameters ≤ κ' only the image of Q is left.** -/
theorem first_differ_ord {κ' : Ordinal.{u}} (kd : κ' < d) (kd' : κ' < d') (hk : (J ⟨κ'.toZFSet, (ord_mem _ _).mpr kd⟩).1 = (J' ⟨κ'.toZFSet, (ord_mem _ _).mpr kd'⟩).1)
    (fx : ∀ a, ∀ l : a < κ', (J ⟨a.toZFSet, (ord_mem _ _).mpr (l.trans kd)⟩).1 = a.toZFSet) (fx' : ∀ a, ∀ l : a < κ', (J' ⟨a.toZFSet, (ord_mem _ _).mpr (l.trans kd')⟩).1 = a.toZFSet)
    {Q : ZFSet.{u}} (hQ : Q ∈ Lev W d) (hQ' : Q ∈ Lev W' d') (eQ : ∀ x ∈ Q, x ∈ W ↔ x ∈ W') {n : ℕ} (φ : F (n+1)) (p : Fin n → {z | z ∈ Q}) (op : ∀ i, ∃ a ≤ κ', (p i).1 = a.toZFSet) {y : ZFSet.{u}} (m : y ∈ Lev W d) (m' : y ∈ Lev W' d')
    (hy : ∀ z, z ∈ y ↔ ∃ k : z ∈ Q, In' W {z | z ∈ Q} φ (Fin.snoc p ⟨z, k⟩ : Fin (n+1) → {z | z ∈ Q})) (k : ¬ (y ∈ W ↔ y ∈ W')) : (J ⟨Q, hQ⟩).1 ≠ (J' ⟨Q, hQ'⟩).1 := by
  refine (first_differ h h' hd hd' hδ hδ' hQ hQ' eQ φ p m m' hy k).resolve_right ?_
  rintro ⟨i, no⟩
  obtain ⟨a, l, e⟩ := op i
  refine no ?_
  simp only [e]
  rcases l.lt_or_eq with l | rfl
  · exact (fx a l).trans (fx' a l).symm
  · exact hk

end Two

end Dis
end LogicUnity.CrossRepo.MainCoitPart
