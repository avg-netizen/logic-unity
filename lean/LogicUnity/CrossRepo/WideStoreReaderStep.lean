import LogicUnity.CrossRepo.WideStoreControl
import LogicUnity.CrossRepo.WideLastXArchive

/-! Reading a seed removes one link. Reading an archive
cell wakes its packed word and consumes one X if it has
a collar. Both use the exact mapped source. -/
namespace LogicUnity.CrossRepo.WideStoreReaderStep

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideReadChart WideStoreControl WideArchiveFrame WideArchiveStore WideArchiveBudget
open LogicUnity.CrossRepo.WideBareRibbon WideBandOrigin WideLastXArchive WideWarmReread WidePackedX WidePackedChildStep
open LogicUnity.CrossRepo.WideXDrain WideHeadHistory WideMixedLimit WideNormalizationTrace WidePackedWord
open LogicUnity.CrossRepo.WideCompletionWord RawLiteralReach

def seedFan {P : Pat} (C : Chart P) {k d g : ℕ} (B : Band C.source C.u C.v C.parent)
    (O : Origin B) (single : B.rows.length=1)
    (prior : Store k O.source O.oldU O.oldV O.oldParent g) :
    Fan (State.read C (Store.seed (d:=d) B O single prior)) := by
  let N := O.extend C.band (show C.source<+:C.source from ⟨[],by simp⟩)
  have same : C.band.rows=B.rows := by simpa using compare_bands (W:=[]) C.band B (by simp)
  have oneRow : C.band.rows.length=1 := by rw [same]; exact single
  let G := C.follow N oneRow
  refine one _ (.read G prior) ?_ (fun h=>h) (.refl _) (fun _=>Iff.rfl)
  apply pay_link
  exact Or.inr ⟨rfl,Nat.lt_succ_self _⟩

noncomputable def cellFan {P : Pat} (C : Chart P) {k d : ℕ} (B : Band C.source C.u C.v C.parent)
    (T : WideArchiveFrame.Cell C.source C.u C.v C.parent k d)
    (prior : Store k T.frame.older C.u C.v T.frame.owner d)
    (linked : prior.linked) (active : T.packed.word≠[]) :
    Fan (State.read C (.cell B T prior)) := by
  let I := C.mapCell B T (show C.source<+:C.source from ⟨[],by simp⟩) C.gap
  let A := I.cell
  have pre : T.frame.older<+:C.source := ⟨T.frame.band,T.split.symm⟩
  let mapped := C.mapStore prior linked pre (T.earlierOwner.trans C.gap)
  let D := Classical.choose mapped
  have old := Classical.choose_spec mapped
  have e₀ : C.cut prior.band=A.frame.older := (C.cut_irrel prior.band T.priorBand).trans I.atPrefix.symm
  have e₁ : C.offset T.frame.owner=A.frame.owner := I.atOwner.symm
  let N := Eq.mp (congrArg₂ (fun Q t=>Store k Q C.anchor C.site t C.depth) e₀ e₁) D
  have ok : N.linked := (Store.linked_cast D e₀ e₁).mpr old.1
  have tokens : N.tokens=prior.tokens := (Store.tokens_cast D e₀ e₁).trans old.2.1
  have shape : C.read=A.frame.older++A.frame.band :=
    (C.cut_irrel C.band B).trans A.split
  have tag : WideArchiveStore.Cell.tag A=WideArchiveStore.Cell.tag T := I.tag
  have word : A.packed.word=T.packed.word := congrArg WideArchiveBudget.Cell.word tag
  have live : A.packed.word≠[] := fun e=>active (word.symm.trans e)
  by_cases empty : T.n=0
  · let F := setCount A.frame 0
    let V := coldOfFrame F A.packed
    let S : Opened V := ⟨F.older,F.window,F.owner,F.owner_at,F.stableOlder,⟨[],by simp [V,coldOfFrame]⟩,A.packed⟩
    have e : C.read=S.pattern := by
      rw [shape]
      change A.frame.older++(A.frame.window++xRows A.s A.t A.frame.owner A.frame.start T.n)=_
      simp [empty,xRows,Opened.pattern,S,F,setCount]
    refine one _ (.opened S N ok live) ?_ ?_ ?_ (fun α=>?_ )
    · apply budget_lower
      change tape (N.tokens++[⟨A.packed.word,.opened⟩])<
        tape (prior.tokens++[WideArchiveStore.Cell.tag T])
      rw [tokens,word]
      simpa only [WideArchiveStore.Cell.tag,empty,if_true] using wake_warm prior.tokens T.packed.word
    · intro h
      exact (Store.good_cast D e₀ e₁).mpr (old.2.2.2 h.1)
    · change Reaches P S.pattern
      exact e ▸ C.reaches
    · exact (C.exactRank α).trans (show HasRankRaw C.read α ↔ HasRankRaw S.pattern α by rw [e])
  · let n := T.n-1
    have num : T.n=n+1 := by dsimp [n]; omega
    have reader : A.t+1<C.anchor := A.reader.resolve_left (show A.n≠0 from empty)
    let F := setCount A.frame n
    have ep : F.older<+:F.prefixRows := List.prefix_append ..
    have run := (F.history.extend ep).mixed_child F.owner F.start n
      (by have := F.owner_lo; omega) (F.base_in_older.trans ep) F.stablePrefix
    have e : C.read=F.prefixRows++xRows A.s A.t F.owner F.start (n+1) := by
      rw [shape]
      change A.frame.older++(A.frame.window++xRows A.s A.t A.frame.owner A.frame.start T.n)=_
      rw [num,←List.append_assoc]
      rfl
    refine one _ (.x F A.packed N ok live (Or.inr reader)) ?_ ?_ ?_ (fun α=>?_ )
    · apply budget_lower
      change tape (N.tokens++[⟨A.packed.word,.liveX n⟩])<
        tape (prior.tokens++[WideArchiveStore.Cell.tag T])
      rw [tokens,word]
      simpa only [WideArchiveStore.Cell.tag,num,Nat.succ_ne_zero,if_false] using
        wake_X prior.tokens T.packed.word n
    · intro h
      exact (Store.good_cast D e₀ e₁).mpr (old.2.2.2 h.1)
    · exact C.reaches.trans (replay_reaches (e.symm ▸ run))
    · exact (C.exactRank α).trans ((e.symm ▸ run).rank_iff)

end LogicUnity.CrossRepo.WideStoreReaderStep

#print axioms LogicUnity.CrossRepo.WideStoreReaderStep.seedFan
#print axioms LogicUnity.CrossRepo.WideStoreReaderStep.cellFan
