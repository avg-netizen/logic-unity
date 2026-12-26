-- Origin: logic-lineages, module Proofs.N61.AdditiveAnchors; 85 of 158 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Veblen
import Proofs.N61.CoreExtraction

/-! # AdditiveAnchors

9 of the 15 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`AddCopy`, `AddCopy.restrict`, `addClosed_union`, `addClosed_insert_sum`, `anchor_zero`,
`anchor_mem_signed_core`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

structure AddCopy (R : Rows) (n : ℕ) (S : Finset Ord) (h : Ord → Ord) : Prop where
  mono : StrictMonoOn h (S : Set Ord)
  zero : ∀ x ∈ S, x=0 ↔ h x=0
  add : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+y=z → h x+h y=h z
  row : ∀ k≤n, ∀ x ∈ S, ∀ y ∈ S, R k x y → R k (h x) (h y)

theorem AddCopy.restrict {R : Rows} {n : ℕ} {S T : Finset Ord} {g : Ord → Ord}
    (h : AddCopy R n T g) (inc : S⊆T) : AddCopy R n S g :=
  ⟨fun _ hx _ hy hp => h.mono (inc hx) (inc hy) hp,
   fun x hx => h.zero x (inc hx),
   fun x hx y hy z hz => h.add x (inc hx) y (inc hy) z (inc hz),
   fun k hk x hx y hy => h.row k hk x (inc hx) y (inc hy)⟩

def Forces (R : Rows) (n : ℕ) (S : Finset Ord) : Prop :=
  AddClosed (S : Set Ord) ∧ ∀ g : Ord → Ord, AddCopy R n S g → ∀ x∈S, x≤g x

def Anchor (R : Rows) (n : ℕ) (a : Ord) : Prop :=
  ∃ S : Finset Ord, a∈S ∧ Forces R n S

theorem addClosed_mono_on {S T : Set Ord} (inc : S⊆T) (h : AddClosed S) :
    ∀ x∈S, (∃ a b, a<x ∧ b<x ∧ a+b=x) →
      ∃ a∈T, ∃ b∈T, a<x ∧ b<x ∧ a+b=x := by
  intro x hx hd
  obtain ⟨a,ha,b,hb,h⟩ := h x hx hd
  exact ⟨a,inc ha,b,inc hb,h⟩

theorem addClosed_union {S T : Finset Ord} (hS : AddClosed (S : Set Ord)) (hT : AddClosed (T : Set Ord)) :
    AddClosed ((S∪T : Finset Ord) : Set Ord) := by
  intro x hx hd
  rcases Finset.mem_union.mp hx with h|h
  · exact addClosed_mono_on (fun _ ha => Finset.mem_union_left T ha) hS x h hd
  · exact addClosed_mono_on (fun _ ha => Finset.mem_union_right S ha) hT x h hd

theorem addClosed_insert_sum {S : Finset Ord} (hS : AddClosed (S : Set Ord))
    {a b : Ord} (ha : a∈S) (hb : b∈S) : AddClosed ((insert (a+b) S : Finset Ord) : Set Ord) := by
  intro x hx hd
  by_cases hX : x∈S
  · exact addClosed_mono_on (fun _ hy => Finset.mem_insert_of_mem hy) hS x hX hd
  · have hE := (Finset.mem_insert.mp hx).resolve_right hX
    have hL : a<x := lt_of_le_of_ne (hE.symm ▸ le_self_add) (fun h => hX (h ▸ ha))
    have hR : b<x := lt_of_le_of_ne (hE.symm ▸ le_add_self) (fun h => hX (h ▸ hb))
    exact ⟨a,Finset.mem_insert_of_mem ha,b,Finset.mem_insert_of_mem hb,hL,hR,hE.symm⟩

theorem anchor_zero (R : Rows) (n : ℕ) : Anchor R n 0 := by
  refine ⟨{0},by simp,?_ ,?_⟩
  · intro x hx h
    have hx' : x=0 := Finset.mem_singleton.mp hx
    obtain ⟨a,b,ha,_,_⟩ := h
    exact False.elim (not_lt_of_ge (zero_le : (0 : Ord) ≤ a) (hx' ▸ ha))
  · intro g hg x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ zero_le

theorem anchor_mem_signed_core {R : Rows} {n : ℕ} {a : Ord} (h : Anchor R n a) :
    a ∈ sourceCore n true R := by
  obtain ⟨S,hA,hS⟩ := h
  let e := S.orderIsoOfFin rfl
  let f : Fin S.card → Ord := S.orderEmbOfFin rfl
  have hf : StrictMono f := (S.orderEmbOfFin rfl).strictMono
  have hfS : Set.range f=(S : Set Ord) := S.range_orderEmbOfFin rfl
  have hMin : SignedMinimal R n true (signedDiagram R n true f) f := by
    refine ⟨⟨hf,fun _ => hfS.symm ▸ hS.1,rfl⟩,fun q hQ hLe => le_antisymm hLe ?_⟩
    let g : Ord → Ord := fun x => if hx : x∈S then q (e.symm ⟨x,hx⟩) else 0
    have g_spec (x : Ord) (hx : x∈S) : g x=q (e.symm ⟨x,hx⟩) := dif_pos hx
    have f_spec (x : Ord) (hx : x∈S) : f (e.symm ⟨x,hx⟩)=x := by
      change (e (e.symm ⟨x,hx⟩)).val=x
      rw [e.apply_symm_apply]
    obtain ⟨hRows,hAux⟩ := (signedDiagram_exact (R := R) (n := n) (f := q) (g := f)).mp hQ.2.2
    obtain ⟨hZero,hAdd⟩ := hAux rfl
    have hG : AddCopy R n S g := by
      refine ⟨?_,?_,?_,?_⟩
      · intro x hx y hy hxy
        rw [g_spec _ hx,g_spec _ hy]
        exact hQ.1 (e.symm.strictMono hxy)
      · intro x hx
        rw [g_spec _ hx]
        simpa only [f_spec x hx] using (hZero (e.symm ⟨x,hx⟩)).symm
      · intro x hx y hy z hz he
        rw [g_spec _ hx,g_spec _ hy,g_spec _ hz]
        apply (hAdd _ _ _).mpr
        rwa [f_spec x hx,f_spec y hy,f_spec z hz]
      · intro k hk x hx y hy hr
        rw [g_spec _ hx,g_spec _ hy]
        apply (hRows ⟨k,Nat.lt_succ_of_le hk⟩ _ _).mpr
        rwa [f_spec x hx,f_spec y hy]
    intro i
    let x := f i
    have hx : x∈S := S.orderEmbOfFin_mem rfl i
    have he : e.symm ⟨x,hx⟩=i := by
      have E : (⟨x,hx⟩ : S) = e i := Subtype.ext rfl
      rw [E,e.symm_apply_apply]
    have H := hS.2 g hG x hx
    rwa [g_spec x hx,he] at H
  exact ⟨_,_,f,hMin,hfS.symm ▸ hA⟩

end Proofs.N61
