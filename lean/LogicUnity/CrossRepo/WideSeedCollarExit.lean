import LogicUnity.CrossRepo.WideArchivePeel
import LogicUnity.CrossRepo.WideSeedHeadExit

/-! Every actual wide-seed bare branch can be carried
through all of its singleton copies and the live collar,
leaving a literal cold singleton and its exact older cut. -/
namespace LogicUnity.CrossRepo.WideSeedCollarExit

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideSeedNumeric WideSeedHeadExit WideFourthBare
open LogicUnity.CrossRepo.WideBareExit WideBareRibbon WideWarmReread WideRibbonPrefix
open LogicUnity.CrossRepo.WideWarmArchiveRun WideArchivePeel WideRereadCollar WideLastXArchive WideBandOrigin
open LogicUnity.CrossRepo.WidePackedWord WidePackedX WideXDrain
open LogicUnity.CrossRepo.RawNumericLeaves RawMacroLeaves

structure ColdExit {P : Pat} {k : ℕ} (H : ArchiveHead P k) where
  code : Pat
  depth : ℕ
  cold : ColdWord code k depth
  band : Band cold.older cold.u cold.v cold.owner
  origin : Origin band
  single : cold.packed.word=[0]
  width : band.rows.length+(3*k+7)*(H.count+1)+(3*k+8)=H.head.band.rows.length
  rank : ∀ α : Ordinal.{0},HasRankRaw P α ↔ HasRankRaw code α

theorem toCold {P : Pat} {k r : ℕ} (H : ArchiveHead P k) (even : k=2*r) :
    Nonempty (ColdExit H) := by
  obtain ⟨Q,G,D,⟨O⟩,one,measure,equiv⟩ := peel_to_collar even (H.count+1) H.head H.origin H.run
  let W := wake (H:=G) D.collar
  let C := coldOfFrame W.frame W.packing
  have translated : W.frame.owner=translatedOwner G D.frame.owner := rfl
  have length : W.band.rows.length=D.band.rows.length := by
    have l : G.site+2+W.band.rows.length=W.frame.owner := W.band.endAt
    have r : G.v+2+D.band.rows.length=D.frame.owner := D.band.endAt
    have l' := l.trans translated
    unfold translatedOwner at l'
    omega
  have span : D.frame.band.length=3*k+8 := by
    rw [D.frame.bandLength,D.packing.length_eq,one]
    simp [WidePacketWord.span,WidePacketWord.width]
    omega
  have split := compare_bands G.band D.band D.split
  have cells : G.band.rows.length=D.band.rows.length+(3*k+8) := by
    rw [split,List.length_append,span]
  have pre : D.frame.older<+:G.earlier := ⟨D.frame.band,D.split.symm⟩
  let link := O.copyPrefix D.band pre D.packing.before (D.earlierOwner.trans G.beforeAnchor)
  have newO : Origin W.band := link.extend W.band (show W.frame.older<+:W.frame.older from ⟨[],by simp⟩)
  refine ⟨⟨W.frame.pattern,_,C,W.band,newO,W.first.trans one,?_,?_⟩⟩
  · change W.band.rows.length+(3*k+7)*(H.count+1)+(3*k+8)=H.head.band.rows.length
    rw [length]
    omega
  · exact fun α=>(equiv α).trans W.rank_iff

noncomputable def coldTarget (a : AllLeaves) : ColdExit (bareArchive a) :=
  Classical.choice (toCold (bareArchive a) (width_even a.1.1))

theorem seed_after_collar {α : Ordinal.{0}} :
    HasRankRaw LogicUnity.CrossRepo.WideCompletionWord.seed α ↔
      (∀ a : AllLeaves,Ranked (coldTarget a).code) ∧ α=⨆ a : AllLeaves,value (coldTarget a).code := by
  rw [seed_rank_iff_exact_bare]
  have iffRanked (a : AllLeaves) : Ranked a.2.1 ↔ Ranked (coldTarget a).code :=
    ⟨fun ⟨b,h⟩=>⟨b,((coldTarget a).rank b).mp h⟩,fun ⟨b,h⟩=>⟨b,((coldTarget a).rank b).mpr h⟩⟩
  have sameValue (a : AllLeaves) (h : Ranked a.2.1) : value a.2.1=value (coldTarget a).code :=
    (value_eq (((coldTarget a).rank _).mp (value_rank h))).symm
  constructor
  · rintro ⟨all,eq⟩
    exact ⟨fun a=>(iffRanked a).mp (all a),eq.trans
      (congrArg (fun f : AllLeaves→Ordinal.{0}=>⨆ a,f a) (funext fun a=>sameValue a (all a)))⟩
  · rintro ⟨all,eq⟩
    have h (a : AllLeaves) := (iffRanked a).mpr (all a)
    exact ⟨h,eq.trans (congrArg (fun f : AllLeaves→Ordinal.{0}=>⨆ a,f a)
      (funext fun a=>(sameValue a (h a)).symm))⟩

end LogicUnity.CrossRepo.WideSeedCollarExit

#print axioms LogicUnity.CrossRepo.WideSeedCollarExit.toCold
#print axioms LogicUnity.CrossRepo.WideSeedCollarExit.seed_after_collar
