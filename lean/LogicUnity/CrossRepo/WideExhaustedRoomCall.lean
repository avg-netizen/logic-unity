import LogicUnity.CrossRepo.WideDryRootBook
import LogicUnity.CrossRepo.WideNativeRootDecode

/-! Exhausted copied headers and a dry older book act only
on the final hook. The retained native source then returns
to a carrier over the exact same physical room. -/
namespace LogicUnity.CrossRepo.WideExhaustedRoomCall

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideBareWarmTile WideHeaderTileView WideHeaderRoom
open LogicUnity.CrossRepo.WideHeaderTicket WideCallerBookFan WideDryRootBook
open LogicUnity.CrossRepo.WideHeaderRequest (hook)
open LogicUnity.CrossRepo.WideNativeRootSource WideNativeRootDecode
open LogicUnity.CrossRepo.WideNativeArchiveCarrier WideNormalizationTrace

theorem tail_v_le {r : ℕ} {root tag : Tag} (D : Book r root tag) : root.v≤tag.v := by
  induction D with
  | root => exact le_rfl
  | link T B q t rest ih =>
    have hi := T.chart.head_order
    have h₁ := B.old_cut
    have h₂ := B.head_gap
    change root.v≤T.chart.v
    change root.v≤B.t at ih
    omega

def rebase_frame {r : ℕ} {root tag : Tag} {D : Book r root tag} {P : Pat}
    (F : CallFrame D P) :
    CallFrame (Book.root : Book r root root) (F.before++[hook root.u root.v root.stop F.a F.c]) :=
  ⟨F.before,F.a,F.c,F.d,rfl,F.stable,F.addr,F.order,F.history,
    (Nat.add_le_add_right (tail_v_le D) 2).trans_lt F.above,trivial⟩

structure Returned {r : ℕ} {tag : Tag} (S : Source r tag) (P before : Pat) (a c : ℕ) where
  carrier : Carrier (2*r+1)
  adjacent : carrier.port=carrier.v+1
  word : carrier.word=S.word
  sameBefore : carrier.before=before
  sameA : carrier.u=a
  sameC : carrier.v=c
  moves : ℕ
  replay : Replay moves P carrier.pattern

theorem exhausted_to_native {r : ℕ} {T : Tile (2*r)} {B : HeaderBase T} (H : Provenance B)
    (D : H.book.Dry) (N : Source r H.tag) (K : N.prefix<+:H.entryPrefix)
    (F : Room T) (q : ℕ) :
    Nonempty (Returned N ((reheadIn B F).frozen q 0) F.prefixRows F.a F.c) := by
  let old := F.prefixRows++[hook B.s B.t B.readStop F.a F.c]
  have mass : (reheadIn B F).frozen q 0=old := by
    simp only [Tile.frozen,Layout.blocks,List.append_nil,reheadIn,baseRows,old]
  have earlier : B.t+2<F.a := by
    have uv := T.chart.head_order
    have lo := B.old_cut
    have hi := B.head_gap
    have af := F.above
    omega
  let G : CallFrame H.book old :=
    ⟨F.prefixRows,F.a,F.c,F.d,rfl,F.stable,F.addr,F.order,F.history,earlier,H.book.extend H.kept F.keep⟩
  let J := rebase_frame G
  obtain ⟨A⟩ := decode_original N J (K.trans (H.entryKept.trans F.keep))
  have path := (dry_root H.book D G).append A.replay
  exact ⟨⟨A.carrier,A.adjacent,A.word,A.before,A.first,A.last,_,
    Eq.mp (congrArg (fun X=>Replay _ X A.carrier.pattern) mass.symm) path⟩⟩

end LogicUnity.CrossRepo.WideExhaustedRoomCall

#print axioms LogicUnity.CrossRepo.WideExhaustedRoomCall.exhausted_to_native
