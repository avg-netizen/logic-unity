import LogicUnity.Lanes.AstraA3.TwoMarkers
import LogicUnity.Lanes.AstraA2.ScopedRange

namespace LogicUnity.Lanes.AstraA3
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5 LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators

/-- On the old well-placed inputs this translation reproduces every row. -/
def from5 (x : U5) (z : Zone) : Term z :=
  match x with
  | .nil => .nil
  | .child i k => .node (from5 i z) (from5 k z.under)
  | .unit i l => match z with
    | .items => .unit (from5 i .items) (from5 l .forest)
    | _ => .nil
  | .tr l k => match z with
    | .forest => .mark (from5 l .forest) (from5 k .body)
    | _ => .nil
  | .trc l k => match z with
    | .forest => .mark (from5 l .forest) (.copy (from5 k .body))
    | _ => .nil

inductive Admits : Zone → U5 → Prop
  | nil : Admits z .nil
  | node : Admits z i → Admits z.under k → Admits z (.child i k)
  | unit : Admits .items i → Admits .forest l → Admits .items (.unit i l)
  | mark : Admits .forest l → Admits .body k → Admits .forest (.tr l k)
  | copy : Admits .forest l → Admits .body k → Admits .forest (.trc l k)

theorem admits5 (x : U5) : (Wf5 x → Admits .items x) ∧ (WfF5 x → Admits .forest x) ∧
    (Kids5 x → Admits .kids x ∧ Admits .body x) := by
  induction x with
  | nil => exact ⟨fun _ => .nil,fun _ => .nil,fun _ => ⟨.nil,.nil⟩⟩
  | child i k hi hk =>
    refine ⟨?_,?_,?_⟩
    · intro h; cases h with | child a b => exact .node (hi.1 a) (hk.1 b)
    · intro h; cases h with | root a b => exact .node (hi.2.1 a) (hk.1 b)
    · intro h; cases h with | child a b => exact ⟨.node (hi.2.2 a).1 (hk.1 b),.node (hi.2.2 a).2 (hk.1 b)⟩
  | unit i l hi hl =>
    refine ⟨?_,?_,?_⟩ <;> intro h <;> cases h
    rename_i a b
    exact .unit (hi.1 a) (hl.2.1 b)
  | tr l k hl hk =>
    refine ⟨?_,?_,?_⟩ <;> intro h <;> cases h
    rename_i a b
    exact .mark (hl.2.1 a) (hk.2.2 b).2
  | trc l k hl hk =>
    refine ⟨?_,?_,?_⟩ <;> intro h <;> cases h
    rename_i a b
    exact .copy (hl.2.1 a) (hk.2.2 b).2

theorem admits_top {x : U5} (h : Top5 x) : Admits .roots x := by
  induction h with
  | nil => exact .nil
  | child _ hk ih => exact .node ih ((admits5 _).2.2 hk).1

theorem Admits.size {x : U5} (h : Admits z x) : (from5 x z).word.size = size5 x := by
  induction h <;> simp_all [from5,Term.word,Word.empty,Word.join,Word.headed,size5] <;> omega

private def oldU (z : Zone) (e : Regs) := if z = .forest then e.r else e.q
private def oldV (z : Zone) (e : Regs) := if z = .forest then e.q else 0

theorem Admits.rows {x : U5} (h : Admits z x) (e : Regs) (j : ℕ) :
    (from5 x z).word.emit e j = enc5 x e.p (oldU z e) (oldV z e) j := by
  induction h generalizing e j with
  | nil => rfl
  | @node z i k hi hk ih ik =>
    simp only [from5,Term.word,Word.join,Word.headed,ih,ik,hi.size,Tag.row,Tag.down,enc5]
    cases z <;> rfl
  | unit hi hl ih il =>
    simp [from5,Term.word,Word.join,Word.headed,ih,il,hi.size,Tag.row,Tag.down,enc5,oldU,oldV]
  | mark hl hk il ik =>
    simp [from5,Term.word,Word.join,Word.headed,il,ik,hl.size,Tag.row,Tag.down,enc5,oldU,oldV]
  | copy hl hk il ik =>
    simp [from5,Term.word,Word.join,Word.headed,Word.empty,il,ik,hl.size,hk.size,
      Tag.row,Tag.down,enc5,oldU,oldV]

theorem iter_Delta (g : Op) (a : O) : it Delta a g = MH g a := rfl

theorem Admits.value {x : U5} (h : Admits z x) :
    (Term.Plain z → (from5 x z).eval.val = t5 x) ∧
    (z = .forest → (from5 x z).eval.op = op5 x) ∧
    (z = .body → (from5 x z).eval.val = t5 x ∧ (from5 x z).eval.stem = Delta) := by
  induction h with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl,fun _ => ⟨rfl,rfl⟩⟩
  | @node z i k hi hk ih ik =>
    have child := ik.1 (Term.plain_under z)
    refine ⟨fun hz => ?_,fun hz => ?_,fun hz => ?_⟩
    · change (from5 i z).eval.val+ω^(from5 k z.under).eval.val = t5 i+ω^t5 k
      rw [ih.1 hz,child]
    · change Hier (from5 i z).eval.op (ω^(from5 k z.under).eval.val) = Hier (op5 i) (ω^t5 k)
      rw [ih.2.1 hz,child]
    · obtain ⟨hv,hs⟩ := ih.2.2 hz
      exact ⟨by change _+ω^(from5 k z.under).eval.val = t5 i+ω^t5 k; rw [child,← hv],hs⟩
  | unit hi hl ih il =>
    refine ⟨fun hp => ?_,by simp,by simp⟩
    change (from5 _ .forest).eval.op (from5 _ .items).eval.val = (op5 _) (t5 _)
    rw [il.2.1 rfl,ih.1 hp]
  | mark hl hk il ik =>
    refine ⟨fun hz => (hz.1 rfl).elim,fun _ => ?_,by simp⟩
    change it _ (ω^(from5 _ .body).eval.val) (from5 _ .forest).eval.op = MH _ _
    rw [(ik.2.2 rfl).1,(ik.2.2 rfl).2,il.2.1 rfl,iter_Delta]; rfl
  | copy hl hk il ik =>
    refine ⟨fun hz => (hz.1 rfl).elim,fun _ => ?_,by simp⟩
    funext s
    change (Term.copy (from5 _ .body)).eval.act (from5 _ .forest).eval.op s = _
    rw [Term.copy_action,(ik.2.2 rfl).1,(ik.2.2 rfl).2,il.2.1 rfl,iter_Delta]; rfl

theorem from5_roots {x : U5} (hx : Top5 x) :
    (from5 x .roots).rows = pat5 x ∧ (from5 x .roots).eval.val = t5 x := by
  have h := admits_top hx
  exact ⟨congrArg (base ++ ·) (h.rows emptyRegs 3),h.value.1 (by simp [Term.Plain])⟩

/-- Exact raw rank with an arbitrary incoming old U5 operator, arbitrary old
owner items, and arbitrary earlier old roots. -/
theorem raw_two_U5 {r i l : U5} (hr : Top5 r) (hi : Wf5 i) (hl : WfF5 l) :
    HasRankRaw (atUnit (from5 r .roots) (from5 i .items) (markerSeq 2 2 (from5 l .forest))).rows
      (t5 r+ω^ω^(B 2 (B 2 (op5 l)) (t5 i))) := by
  have H := raw_two_markers (from5 r .roots) (from5 i .items) (from5 l .forest)
  rwa [(from5_roots hr).2,((admits5 i).1 hi).value.1 (by simp [Term.Plain]),
    ((admits5 l).2.1 hl).value.2.1 rfl] at H

end LogicUnity.Lanes.AstraA3

#print axioms LogicUnity.Lanes.AstraA3.from5_roots
#print axioms LogicUnity.Lanes.AstraA3.raw_two_U5
