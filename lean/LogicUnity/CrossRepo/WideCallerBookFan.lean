import LogicUnity.CrossRepo.WideFrozenFan
import LogicUnity.CrossRepo.WideHeaderTicket

/-! The older ticket book can be executed from any
certified caller, including one created by a bare reentry
rather than an ordinary active warm sweep. A frozen
frame uses copy-count induction; after its callbacks, the
remaining book is strictly shorter. -/
namespace LogicUnity.CrossRepo.WideCallerBookFan

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideBareWarmTile WideHeaderTileView WideHeaderRoom WideHeaderRequest
open LogicUnity.CrossRepo.WideHeaderTicket WideHeaderDryRead WideFrozenFan
open LogicUnity.CrossRepo.WideFirstHistory WideNormalizationTrace
open LogicUnity.CrossRepo.RawRankFan

structure CallFrame {r : ℕ} {root tag : Tag} (D : Book r root tag) (P : Pat) where
  before : Pat
  a : ℕ
  c : ℕ
  d : ℕ
  shape : P=before++[hook tag.u tag.v tag.stop a c]
  stable : Stable before
  addr : before.length=c
  order : a<c
  history : FirstHistory before a c d
  above : tag.v+2<a
  kept : D.kept before

def CallFrame.ofShell {r : ℕ} {T : Tile (2*r)} {B : HeaderBase T} {root : Tag}
    {D : Book r root (baseTag B)} {P : Pat} (S : Shell B P) (kept : D.kept S.before) :
    CallFrame D P :=
  ⟨S.before,S.a,S.c,S.d,S.shape,S.stable,S.addr,S.order,S.history,S.earlier,kept⟩

structure RootFan (r : ℕ) (root : Tag) (P : Pat) (pre : Pat) where
  fan : Fan P
  calls : ∀ i,∃ D : CallFrame (Book.root : Book r root root) (fan.code i),pre<+:D.before

theorem original_book_fan {r : ℕ} {root tag : Tag} (D : Book r root tag) :
    ∀ (P : Pat) (C : CallFrame D P), Nonempty (RootFan r root P C.before) := by
  induction D with
  | root =>
    intro P C
    exact ⟨⟨single (Replay.done P),fun _=>⟨C,List.prefix_rfl⟩⟩⟩
  | link T B q t rest ih =>
    intro P C
    let R : Room T :=
      ⟨C.before,C.a,C.c,C.d,C.stable,C.addr,C.order,C.history,C.kept.1,C.above⟩
    have p : P=R.call (q+1) t := C.shape
    have go := read_in_room B R (q+1) t C.kept.2.1
    let U := reheadIn B R
    let B' := reheadIn_base B R
    have first : Replay 1 P (U.frozen (q+1) t) :=
      Eq.mp (congrArg (fun X=>Replay 1 X (U.frozen (q+1) t)) p.symm) go
    let F := frozenFan U B' (q+1) t C.stable
    have each (i : F.fan.I) : Nonempty (RootFan r root (F.fan.code i) C.before) := by
      obtain ⟨S⟩ := F.calls i
      have pre : C.before<+:S.before := S.keep
      let K : CallFrame rest (F.fan.code i) := CallFrame.ofShell (B:=B') (D:=rest) S (rest.extend C.kept.2.2 pre)
      obtain ⟨W⟩ := ih (F.fan.code i) K
      exact ⟨⟨W.fan,fun j=>by
        obtain ⟨F,keep⟩ := W.calls j
        exact ⟨F,pre.trans keep⟩⟩⟩
    let G := fun i : F.fan.I=>Classical.choice (each i)
    let H := F.fan.join (fun i=>(G i).fan)
    exact ⟨⟨(single first).join (fun _=>H),fun x=>(G x.2.1).calls x.2.2⟩⟩

noncomputable def bookFan {r : ℕ} {root tag : Tag} {D : Book r root tag} {P : Pat}
    (F : CallFrame D P) : RootFan r root P F.before :=
  Classical.choice (original_book_fan D P F)

end LogicUnity.CrossRepo.WideCallerBookFan

#print axioms LogicUnity.CrossRepo.WideCallerBookFan.original_book_fan
