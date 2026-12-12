import LogicUnity.CrossRepo.WideCallerBookFan

/-! When all of the older tickets are exhausted, the root
call changes only its final hook. In particular it neither
enlarges the caller's body nor changes its retained fields. -/
namespace LogicUnity.CrossRepo.WideDryRootBook

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideBareWarmTile WideHeaderTileView WideHeaderRoom
open LogicUnity.CrossRepo.WideHeaderTicket WideCallerBookFan WideNormalizationTrace
open LogicUnity.CrossRepo.WideHeaderRequest (hook)

def Dry {r : ℕ} {root tag : Tag} : Book r root tag→Prop
  | .root => True
  | .link _ _ _ t tail => t=0 ∧ Dry tail

theorem dry_root {r : ℕ} {root tag : Tag} (D : Book r root tag) (dry : Dry D) :
    ∀ {P : Pat} (F : CallFrame D P),
      Replay D.jobs.length P (F.before++[hook root.u root.v root.stop F.a F.c]) := by
  induction D with
  | root =>
    intro P F
    let Q := F.before++[hook root.u root.v root.stop F.a F.c]
    exact Eq.mp (congrArg (fun X=>Replay 0 X Q) F.shape.symm) (Replay.done Q)
  | link T B q t rest ih =>
    intro P F
    obtain ⟨eq,tail⟩ := dry
    subst t
    let R : Room T :=
      ⟨F.before,F.a,F.c,F.d,F.stable,F.addr,F.order,F.history,F.kept.1,F.above⟩
    have old := read_in_room B R (q+1) 0 F.kept.2.1
    have dryRead : Replay 1 P (F.before++[hook B.s B.t B.readStop F.a F.c]) := by
      have form : P=R.call (q+1) 0 := F.shape
      have one := form.symm ▸ old
      simpa only [Tile.frozen,Layout.blocks,List.append_nil,reheadIn,baseRows,R] using one
    have b : B.t+2<F.a := by
      have p := B.old_cut
      have u := B.head_gap
      have v := T.chart.head_order
      have f := F.above
      change T.chart.v+2<F.a at f
      omega
    let S : CallFrame rest (F.before++[hook B.s B.t B.readStop F.a F.c]) :=
      ⟨F.before,F.a,F.c,F.d,rfl,F.stable,F.addr,F.order,F.history,b,F.kept.2.2⟩
    simpa only [Book.jobs,List.length_cons,Nat.add_comm] using dryRead.append (ih tail S)

end LogicUnity.CrossRepo.WideDryRootBook

#print axioms LogicUnity.CrossRepo.WideDryRootBook.dry_root
