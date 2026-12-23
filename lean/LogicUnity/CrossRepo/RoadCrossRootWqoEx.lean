import LogicUnity.CrossRepo.RoadCrossRootWqoMono
import LogicUnity.CrossRepo.RoadCrossRootWqoKruskal
import LogicUnity.CrossRepo.RoadCrossRootWqoOrder
import LogicUnity.CrossRepo.RoadCrossRootTreeEx
/-!
# CROSS-ROOT: both parts together, tapes, and why words must not go into parts and letters

`good_pair`: in every sequence of described trees an earlier one embeds in a later one, and then the ranks are ordered.
`plain_part`, `plain_letter`: for the plain homeomorphic embedding (`PEmb`, no gap condition) the ranks can go down.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open RnRespectingForestWQO

/-- **Structural well-quasi-order, monotone for the ranks.** -/
theorem good_pair (f : ℕ → Tr) : ∃ i j, i < j ∧ (f i).le (f j) = true ∧
    ∀ D E : Desc, (f i).desc = some D → (f j).desc = some E → D.rank ≤ E.rank := by
  obtain ⟨i,j,l,h⟩ := Tr.le_wqo f
  exact ⟨i,j,l,h,fun _ _ => Tr.le_rank _ h⟩

/-! ## Tapes -/

/-- The covering of tapes: some described trees of the two tapes embed. -/
def TapeLe (U V : Pat) : Prop := ∃ s t : Tr, s.rows = U ∧ t.rows = V ∧ s.desc.isSome = true ∧
  t.desc.isSome = true ∧ s.le t = true

theorem TapeLe.rank {U V : Pat} {α β : O} (h : TapeLe U V) (a : Block U α) (b : Block V β) : α ≤ β := by
  obtain ⟨s,t,rfl,rfl,hs,ht,l⟩ := h
  obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨E,hE⟩ := Option.isSome_iff_exists.mp ht
  rw [hasRankRaw_unique a.rank (Tr.reads s hD).block.rank,hasRankRaw_unique b.rank (Tr.reads t hE).block.rank]
  exact Tr.le_rank t l hD hE

/-- In every sequence of tapes of the class an earlier one is covered by a later one. -/
theorem tape_wqo (f : ℕ → Pat) (h : ∀ n, ∃ t : Tr, t.rows = f n ∧ t.desc.isSome = true) :
    ∃ i j, i < j ∧ TapeLe (f i) (f j) := by
  choose t e d using h
  obtain ⟨i,j,l,q⟩ := Tr.le_wqo t
  exact ⟨i,j,l,t i,t j,e i,e j,d i,d j,q⟩

/-! ## The plain embedding -/

/-- Homeomorphic embedding of ordered trees without the gap condition: any node may go into any child. -/
inductive PEmb {k : ℕ} {Q : Type} (R : Q → Q → Prop) : GTree k Q → GTree k Q → Prop
  | leaf {p q : Q} : R p q → PEmb R (.leaf p) (.leaf q)
  | dive {x c : GTree k Q} {l : Fin k} {cs : List (GTree k Q)} : c ∈ cs → PEmb R x c → PEmb R x (.node l cs)
  | matchNode {l : Fin k} {cs ds : List (GTree k Q)} : List.SublistForall₂ (PEmb R) cs ds →
      PEmb R (.node l cs) (.node l ds)

theorem PEmb.refl {k : ℕ} {Q : Type} {R : Q → Q → Prop} (h : ∀ q, R q q) : ∀ (n : ℕ) (t : GTree k Q),
    t.size ≤ n → PEmb R t t
  | 0, t, l => absurd t.size_pos (by omega)
  | n+1, .leaf q, _ => .leaf (h q)
  | n+1, .node l cs, s => by
    refine .matchNode ?_
    have m : ∀ c ∈ cs, PEmb R c c := fun c hc =>
      PEmb.refl h n c (by have := GTree.size_lt_node_of_mem (l:=l) hc; omega)
    clear s
    induction cs with
    | nil => exact .nil
    | cons a as ih => exact .cons (m a (by simp)) (ih fun c hc => m c (by simp [hc]))

theorem PEmb.same (t : GT) : PEmb LfR t t := PEmb.refl LfR.refl _ t le_rfl

/-- A row over the seed with one step of stage 1, the same row over it, and again. -/
def rowOne : Tr := .row .cls sd ins1 (.one ins1)
def rowTwo : Tr := .row .cls rowOne ins1 (.one ins1)
def rowThree : Tr := .row .cls rowTwo ins1 (.one ins1)
/-- Over `rowTwo` a step of stage 0 with position `rowOne`. -/
def rowPos : Tr := .row .cls rowTwo (.ins 0 rowOne sd) (.one (.ins 0 rowOne sd))
/-- Over `rowTwo` the ε-step with the letter `rowOne`. -/
def rowLet : Tr := .row .cls rowTwo .eps (.put .eps rowOne)

theorem wd_in_rowA : PEmb LfR (encW (.one ins1)) (encT rowOne) :=
  .dive (List.mem_cons_of_mem _ List.mem_cons_self) (.same _)

theorem rank_lt {s t : Tr} (h : (s.desc.bind fun D => t.desc.map fun E => cmpG D E) = some .gt) :
    ∃ D E : Desc, s.desc = some D ∧ t.desc = some E ∧ E.rank < D.rank := by
  obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨E,hE,h⟩ := Option.map_eq_some_iff.mp h
  have c := cmpG_spec (Tr.reads s hD).ok (Tr.reads t hE).ok
  rw [h] at c
  exact ⟨D,E,hD,hE,c⟩

/-- **A word that goes into the position of a step**: the plain embedding holds and the rank is smaller. -/
theorem plain_part : PEmb LfR (encT rowThree) (encT rowPos) ∧
    ∃ D E : Desc, rowThree.desc = some D ∧ rowPos.desc = some E ∧ E.rank < D.rank := by
  refine ⟨?_,rank_lt (by decide +kernel)⟩
  rw [rowThree,rowPos,encT,encT]
  refine .matchNode (.cons (.same _) (.cons ?_ .nil))
  rw [encW.eq_def (.one (.ins 0 rowOne sd))]
  refine .dive List.mem_cons_self ?_
  rw [encS]
  exact .dive (List.mem_cons_of_mem _ List.mem_cons_self) wd_in_rowA

/-- **A word that goes into a letter**: the same. -/
theorem plain_letter : PEmb LfR (encT rowThree) (encT rowLet) ∧
    ∃ D E : Desc, rowThree.desc = some D ∧ rowLet.desc = some E ∧ E.rank < D.rank := by
  refine ⟨?_,rank_lt (by decide +kernel)⟩
  rw [rowThree,rowLet,encT,encT]
  refine .matchNode (.cons (.same _) (.cons ?_ .nil))
  rw [encW.eq_def (.put .eps rowOne)]
  exact .dive (List.mem_cons_of_mem _ List.mem_cons_self) wd_in_rowA

/-- The embedding refuses both. -/
theorem plain_refused : rowThree.le rowPos = false ∧ rowThree.le rowLet = false := by
  constructor <;> decide +kernel

/-- Embeddings between the examples of `TreeEx`. -/
theorem le_examples : mixT.le letT = true ∧ mixT.le nestT = true ∧ mixT.le bigT = true := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
/-- The order is not the order of the ranks: `letT` has a smaller rank than `nestT` and does not embed. -/
theorem not_ranks : letT.le nestT = false ∧
    (letT.desc.bind fun D => nestT.desc.map fun E => cmpG D E) = some .lt := ⟨by decide +kernel,order.2⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
