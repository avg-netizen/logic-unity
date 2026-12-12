import LogicUnity.CrossRepo.WideHeaderTileView
import LogicUnity.CrossRepo.WideHeaderStackBudget

/-! Older header ancestry is available before any warm
body is created. A saved producer can retain the book
that its native companion actually uses. -/
namespace LogicUnity.CrossRepo.WideHeaderTicket

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideBareWarmTile WideHeaderTileView WideHeaderStackBudget

structure Tag where
  u : ℕ
  v : ℕ
  stop : ℕ

def baseTag {k : ℕ} {T : Tile k} (B : HeaderBase T) : Tag := ⟨B.s,B.t,B.readStop⟩

def copyTag {r : ℕ} (T : Tile (2*r)) (q t : ℕ) : Tag :=
  ⟨T.chart.u,T.chart.v,(T.atCopy (q+1) t).chart.parent⟩

inductive Book (r : ℕ) (root : Tag) : Tag→Type
  | root : Book r root root
  | link (T : Tile (2*r)) (B : HeaderBase T) (q t : ℕ) (rest : Book r root (baseTag B)) :
    Book r root (copyTag T q t)

/-- All pending tickets have exhausted their saved copies. -/
def Book.Dry {r : ℕ} {root tag : Tag} : Book r root tag→Prop
  | .root => True
  | .link _ _ _ t tail => t=0 ∧ tail.Dry

def Book.kept {r : ℕ} {root tag : Tag} (D : Book r root tag) (P : Pat) : Prop :=
  match D with
  | .root => True
  | .link T _ q t rest => T.chart.older<+:P ∧ T.frozen (q+1) t<+:P ∧ rest.kept P

theorem Book.extend {r : ℕ} {root tag : Tag} (D : Book r root tag) {P Q : Pat}
    (kept : D.kept P) (pq : P<+:Q) : D.kept Q := by
  induction D with
  | root => trivial
  | link T B q t rest ih =>
    obtain ⟨old,frozen,tail⟩ := kept
    exact ⟨old.trans pq,frozen.trans pq,ih tail⟩

def Book.jobs {r : ℕ} {root tag : Tag} (D : Book r root tag) : List Job :=
  match D with
  | .root => []
  | .link _ _ q t rest => .pending q t::rest.jobs

theorem Book.stop_le {r : ℕ} {root tag : Tag} (D : Book r root tag) : root.stop≤tag.stop := by
  induction D with
  | root => exact le_rfl
  | link T B q t rest ih =>
    refine ih.trans (le_of_lt ?_)
    have q₀ := B.head_gap
    have q₁ := T.chart.head_order
    have q₂ := T.chart.parent_gap
    change B.readStop<T.chart.parent+T.offset (q+1) t
    omega

structure Provenance {r : ℕ} {T : Tile (2*r)} (B : HeaderBase T) where
  tag : Tag
  book : Book r tag (baseTag B)
  kept : book.kept T.chart.older
  entryPrefix : Pat
  entryKept : entryPrefix<+:T.chart.older

def Provenance.initial {r : ℕ} {T : Tile (2*r)} (B : HeaderBase T) : Provenance B :=
  ⟨baseTag B,.root,trivial,T.chart.older,List.prefix_rfl⟩

theorem Provenance.stop_before {r : ℕ} {T : Tile (2*r)} {B : HeaderBase T} (h : Provenance B) :
    h.tag.stop<T.chart.u :=
  h.book.stop_le.trans_lt B.head_gap

end LogicUnity.CrossRepo.WideHeaderTicket
