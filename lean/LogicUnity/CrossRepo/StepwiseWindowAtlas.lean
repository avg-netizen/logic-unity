import LogicUnity.CrossRepo.StepwiseReachSound
import LogicUnity.CrossRepo.WindowCoreSupplier

/-! The uniform collapsing supplier plugs into the
existing signed-window search. The data at every
window are computable from syntax; the semantic
claims use the stated source coverage and cap laws.
A Window cut is not a literal Qi pattern. -/
namespace LogicUnity.CrossRepo.StepwiseWindowAtlas

open Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open LogicUnity.CrossRepo.StepwiseCollapsingSyntax
open LogicUnity.CrossRepo.Window LogicUnity.CrossRepo.Window.Enumerated

variable (M : Presentation)

def PresentedCore (_ : Presentation) := Core

instance : LinearOrder (PresentedCore M) := Core.order M

def scan (n : ℕ) : PresentedCore M := Core.scan n

noncomputable def evaluation : PresentedCore M ↪o Ordinal.{0} :=
  Core.valueEmbedding M

def atlas (seed : Finset (PresentedCore M)) : Atlas (PresentedCore M) :=
  ofEnumeration seed (scan M)

def atoms (total : TotalCaps) : Atoms (PresentedCore M) where
  row k x y :=
    let u : Core := x
    let v : Core := y
    if k.val=0 then u.val.cmp v.val != .gt else u.signedOne total v
  isZero x := decide ((show Core from x).val=.zero)
  addEq x y z := decide ((show Core from x).val.plus (show Core from y).val=(show Core from z).val)

/-- Formal input retained from the source theorems.
No name such as "Howard" is treated as an ordinal equality. -/
structure SourceLaws (R : Rows) (total : TotalCaps) : Prop where
  rows : presents (·≤1) true R
  inside : ∀ x : Core,x.value M < epsilonIntersectionMin
  covers : ∀ β < epsilonIntersectionMin, ∃ x : Core,x.value M=β
  cap : ∀ x y : Core, R 1 (x.value M) (y.value M) ↔
    x.value M ≤ y.value M ∧ y.value M ≤ (x.cap total).value M

theorem faithful {R : Rows} {total : TotalCaps} (h : SourceLaws M R total) :
    Faithful (atoms M total) (evaluation M) R where
  row k x y := by
    fin_cases k
    · exact (bne_iff_ne.trans (Core.compare_le M x y)).trans (h.rows.1 _ _).symm
    · exact (Core.signedOne_sound M total x y).trans (h.cap x y).symm
  isZero x := by
    let u : Core := x
    change decide (u.val=.zero)=true ↔ u.value M=0
    rw [decide_eq_true_eq]
    exact Core.zero_iff M u
  addEq x y z := by
    let u : Core := x
    let v : Core := y
    let w : Core := z
    change decide (u.val.plus v.val=w.val)=true ↔ u.value M+v.value M=w.value M
    rw [decide_eq_true_eq]
    exact Core.add_iff M u v w

theorem covers {R : Rows} {total : TotalCaps} (h : SourceLaws M R total) (seed : Finset (PresentedCore M)) :
    (atlas M seed).CoversCore (evaluation M) := by
  intro β hb
  obtain ⟨x,eq⟩ := h.covers β hb
  let A := atlas M seed
  have e : ∃ n,x∈A.points n :=
    (mem_ever seed (scan M) (show PresentedCore M from x)).mpr (.inr ⟨x.val.encode,Core.scan_encode x⟩)
  obtain ⟨w,hw⟩ := e
  exact ⟨w,A.slot w hw,by
    rw [Function.comp_apply,A.read_slot]
    exact eq⟩

theorem signed_window_exact {R : Rows} {total : TotalCaps} (h : SourceLaws M R total)
    (seed : Finset (PresentedCore M)) (n : ℕ) :
    (atlas M seed).table (atoms M total) n=
      signedDiagram R 1 true (evaluation M ∘ (atlas M seed).read n) :=
  (atlas M seed).table_exact (faithful M h) n

/-- The whole core, not a fixed list of positive examples, has
exact ranks in its compiled window machine. -/
theorem exact_window_rank {R : Rows} {total : TotalCaps} (h : SourceLaws M R total)
    (seed : Finset (PresentedCore M)) (n : ℕ) (i : Fin ((atlas M seed).size n)) :
    (atlas M seed).machine.Rank (.cut n i) (evaluation M ((atlas M seed).read n i)) :=
  (atlas M seed).rank_inside_core (covers M h seed) n i (h.inside _)

theorem eventually_find_exact {R : Rows} {total : TotalCaps} (h : SourceLaws M R total)
    (seed : Finset (PresentedCore M)) (q : Query) :
    ∃ n, ∀ m ≥ n, ∃ i : Fin ((atlas M seed).size m),
      (atlas M seed).run (atoms M total) q m=some (.cut m i) ∧
      evaluation M ((atlas M seed).read m i)=q.target ∧
      (atlas M seed).machine.Rank (.cut m i) q.target :=
  (atlas M seed).eventual_query_rank (faithful M h) h.rows (covers M h seed) q

#print axioms signed_window_exact
#print axioms exact_window_rank
#print axioms eventually_find_exact
end LogicUnity.CrossRepo.StepwiseWindowAtlas
