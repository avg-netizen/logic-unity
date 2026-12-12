import LogicUnity.CrossRepo.WideStoreBarePath
import LogicUnity.CrossRepo.WideStoreControl
import LogicUnity.CrossRepo.WidePacketMacro
import LogicUnity.CrossRepo.WideReturnedStore

/-! Drop one live warm label or split a positive label.
A nonfinal warm return links its new seed to the old
store. A final warm return moves directly to reading
that old store, skipping the rank-neutral bare X fan. -/
namespace LogicUnity.CrossRepo.WideStoreWarmStep

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideStoreControl WideArchiveStore WideArchiveBudget WideReadChart
open LogicUnity.CrossRepo.WidePackedChildStep WidePackedWord WidePackedX WidePackedWarmStep
open LogicUnity.CrossRepo.WideBareExit WideBareX WideNormalizationTrace WideWarmExit WideWindowX WideXDrain
open LogicUnity.CrossRepo.WidePacketMacro WidePacketWord WideReturnedStore WideRenewedBottom
open LogicUnity.CrossRepo.WideStoreBarePath RawLiteralReach

def renameStore {P : Pat} {k u v p d u' v' p' : ℕ} (D : Store k P u v p d)
    (hu : u=u') (hv : v=v') (hp : p=p') : Store k P u' v' p' d :=
  Eq.mp (by rw [hu,hv,hp]) D

theorem rename_tokens {P : Pat} {k u v p d u' v' p' : ℕ} (D : Store k P u v p d)
    (hu : u=u') (hv : v=v') (hp : p=p') :
    (renameStore D hu hv hp).tokens=D.tokens := by
  cases hu; cases hv; cases hp; rfl

theorem rename_good {P : Pat} {k u v p d u' v' p' : ℕ} (D : Store k P u v p d)
    (hu : u=u') (hv : v=v') (hp : p=p') :
    (renameStore D hu hv hp).good ↔ D.good := by
  cases hu; cases hv; cases hp; rfl

noncomputable def positiveFan {Q : Pat} {k d : ℕ} {V : ColdWord Q k d} (S : Opened V)
    (D : Store k S.older V.u V.v S.owner d) (ok : D.linked) (nonempty : S.packed.word≠[])
    (w : List ℕ) (a : ℕ) (eq : S.packed.word=w++[a+1]) :
    Fan (WideStoreControl.State.opened S D ok nonempty) := by
  let z (m : ℕ) := w++List.replicate (2^(m+1)) a
  have ordered : (w++[a+1]).Pairwise (·≥·) := eq ▸ S.packed.ordered
  let child (m : ℕ) := repack S (z m) (repeat_order w a _ ordered)
  have real (m : ℕ) : (child m).packed.word≠[] := by
    intro e
    have sz := congrArg List.length e
    change (z m).length=0 at sz
    simp only [z,List.length_append,List.length_replicate] at sz
    have := Nat.two_pow_pos (m+1)
    omega
  have raw (m : ℕ) := S.child_E w a m eq
  have exp (m : ℕ) : E S.pattern (m+1)=some (child m).pattern := by
    simpa only [child,z,repack,Opened.pattern,List.append_assoc] using (raw m).2.1
  refine ⟨ℕ,fun m=>.opened (child m) D ok (real m),?_,fun _ h=>h,?_,?_⟩
  · intro m
    apply budget_lower
    exact lower_word D.tokens S.packed.word (z m) .opened .opened (raw m).2.2
  · intro α
    exact limit_rank_iff_replay (raw 0).1 exp (fun m=>Replay.done (child m).pattern)
  · intro m
    exact Reaches.openAt (raw 0).1 (exp m)

noncomputable def warmFan {Q : Pat} {k r d : ℕ} {V : ColdWord Q k d} (S : Opened V)
    (D : Store k S.older V.u V.v S.owner d) (ok : D.linked) (nonempty : S.packed.word≠[])
    (even : k=2*r) (w : List ℕ) (eq : S.packed.word=w++[0]) :
    Fan (WideStoreControl.State.opened S D ok nonempty) := by
  classical
  let moved := WidePackedWarmStep.Opened.warm_step S w r even eq
  let C := Classical.choose moved
  let T := Classical.choose (Classical.choose_spec moved)
  obtain ⟨hist,baseOld,_,ww,low,run,limit,hu,hv,hp,pre⟩ :=
    Classical.choose_spec (Classical.choose_spec moved)
  let D' := renameStore D hu.symm hv.symm hp.symm
  have tokens : D'.tokens=D.tokens := rename_tokens D hu.symm hv.symm hp.symm
  by_cases empty : w=[]
  · let H := from_warm S T D.band hu hv hp pre
    let N : WideStoreControl.State k := .read (ofHead H) D'
    refine one (.opened S D ok nonempty) N ?_ ?_ ?_ (fun α=>?_ )
    · apply budget_lower
      change tape D'.tokens<tape (D.tokens++[⟨S.packed.word,.opened⟩])
      rw [tokens,tape_append]
      apply lt_add_of_pos_right
      simp only [tape,add_zero]
      exact opow_pos _ omega0_pos
    · exact (rename_good D hu.symm hv.symm hp.symm).mpr
    · exact (replay_reaches run).trans (mixed_bare_reaches T.window hist T.older baseOld T.packing (ww.trans empty))
    · exact run.rank_iff.trans (mixed_bare_rank T.window hist T.older baseOld T.packing (ww.trans empty) α)
  · have lo : 3<C.u := hu.symm ▸ S.packed.history.addresses.1
    have strict : C.v+2<C.parent := by rw [hv,hp]; exact S.packed.before
    let N := Returned.install T D' pre lo strict
    have live : T.packing.word≠[] := fun e=>empty (ww.symm.trans e)
    have reader : C.v+1<T.newU := C.parent_large.trans T.aboveParent
    let F (m : ℕ) := frameOfWindow T.window hist T.older baseOld (2^(m+1)-1)
    refine ⟨ℕ,fun m=>.x (F m) T.packing N trivial live (Or.inr reader),?_,?_,?_,?_⟩
    · intro m
      apply budget_lower
      change tape (D'.tokens++[⟨T.packing.word,.liveX (2^(m+1)-1)⟩])<
        tape (D.tokens++[⟨S.packed.word,.opened⟩])
      rw [tokens]
      exact lower_word D.tokens S.packed.word T.packing.word .opened (.liveX _) low
    · intro _ h
      exact (rename_good D hu.symm hv.symm hp.symm).mpr h
    · intro α
      choose B e step using frame_open T.window hist T.older baseOld
      exact run.rank_iff.trans (limit_rank_iff_replay limit e step)
    · intro m
      obtain ⟨A,e,step⟩ := frame_open T.window hist T.older baseOld m
      exact ((replay_reaches run).trans (Reaches.openAt limit e)).trans (replay_reaches step)

noncomputable def openedFan {Q : Pat} {k r d : ℕ} {V : ColdWord Q k d} (S : Opened V)
    (D : Store k S.older V.u V.v S.owner d) (ok : D.linked) (nonempty : S.packed.word≠[])
    (even : k=2*r) : Fan (WideStoreControl.State.opened S D ok nonempty) := by
  classical
  let found := (snoc_or_empty S.packed.word).resolve_left nonempty
  let w := Classical.choose found
  let a := Classical.choose (Classical.choose_spec found)
  have e : S.packed.word=w++[a] := Classical.choose_spec (Classical.choose_spec found)
  cases ha : a with
  | zero => exact warmFan S D ok nonempty even w (e.trans (by rw [ha]))
  | succ a => exact positiveFan S D ok nonempty w a (e.trans (by rw [ha]))

end LogicUnity.CrossRepo.WideStoreWarmStep

#print axioms LogicUnity.CrossRepo.WideStoreWarmStep.openedFan
