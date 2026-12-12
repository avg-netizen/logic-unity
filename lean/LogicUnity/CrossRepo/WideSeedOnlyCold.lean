import LogicUnity.CrossRepo.WideArchivePeel
import LogicUnity.CrossRepo.WidePacketMacro

/-! A cold singleton above the seed alone is exactly a
fan of earlier linked reads. The finite warm archives
introduced at each opening do not obscure that exit. -/
namespace LogicUnity.CrossRepo.WideSeedOnlyCold

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideBareExit WideBareRibbon WideBandOrigin WideRibbonSeedLink
open LogicUnity.CrossRepo.WidePackedX WidePackedWord WidePackedChildStep WidePackedWarmStep
open LogicUnity.CrossRepo.WideWarmArchiveRun WideArchivePeel WideBareX
open LogicUnity.CrossRepo.WidePacketMacro WideNormalizationTrace

structure LinkedTarget where
  root : Pat
  head : HeadExit root
  link : SeedLink head

def LinkedTarget.code (T : LinkedTarget) : Pat := T.link.reread

theorem exact_branch {Q : Pat} {k r d : ℕ} (V : ColdWord Q k d) (even : k=2*r)
    (B : Band V.older V.u V.v V.owner) (O : Origin B) (seedOnly : B.rows.length=1)
    (word : V.packed.word=[0]) (m : ℕ) :
    ∃ (P : Pat) (R : LinkedTarget),E Q (m+1)=some P ∧
      (∀ α : Ordinal.{0},HasRankRaw P α ↔ HasRankRaw R.code α) := by
  obtain ⟨S,same,e,carry,shape,owner⟩ := ColdWord.outer_E_withBand V m
  obtain ⟨F⟩ := carry ⟨B⟩
  let link := O.extend F S.earlier
  obtain ⟨n,_,⟨rest⟩⟩ := outer_seed_run m B seedOnly word shape owner
  have one : S.packed.word=[]++[0] := same.trans word
  obtain ⟨C,T,h,b,_,empty,_,run,_,hu,hv,hp,kept⟩ :=
    WidePackedWarmStep.Opened.warm_step S [] r even one
  let H := from_warm S T F hu hv hp kept
  have old : ∃ B' : Band S.older C.u C.v C.parent,Nonempty (Origin B') := by
    rw [hu,hv,hp]
    exact ⟨F,⟨link⟩⟩
  obtain ⟨B',⟨O'⟩⟩ := old
  have orig : Origin H.band := O'.extend H.band (show S.older<+:S.older from ⟨[],by simp⟩)
  have archive : SeedRun H.u H.v k d H.earlier H.parent (n+1) := by
    change SeedRun C.u C.v k d S.older C.parent (n+1)
    rw [hu,hv,hp]
    exact rest
  obtain ⟨U,G,L,_,rank⟩ := peel_to_seed even (n+1) H orig archive
  refine ⟨S.pattern,⟨U,G,L⟩,e,fun α=>?_⟩
  exact run.rank_iff.trans ((mixed_bare_rank T.window h T.older b T.packing empty α).trans (rank α))

structure Fan (Q : Pat) where
  branch : ℕ→Pat
  target : ℕ→LinkedTarget
  expands : ∀ n,E Q (n+1)=some (branch n)
  exactRank : ∀ n (α : Ordinal.{0}),HasRankRaw (branch n) α ↔ HasRankRaw (target n).code α

theorem fan_exists {Q : Pat} {k r d : ℕ} (V : ColdWord Q k d) (even : k=2*r)
    (B : Band V.older V.u V.v V.owner) (O : Origin B) (seedOnly : B.rows.length=1)
    (word : V.packed.word=[0]) : Nonempty (Fan Q) := by
  classical
  choose P R e h using exact_branch V even B O seedOnly word
  exact ⟨⟨P,R,e,h⟩⟩

theorem Fan.rank_iff {Q : Pat} (F : Fan Q) (lim : case Q=.limit) {α : Ordinal.{0}} :
    HasRankRaw Q α ↔
      ∃ f : ℕ→Ordinal.{0},(∀ n,HasRankRaw (F.target n).code (f n)) ∧ α=⨆ n,f n := by
  rw [limit_rank_iff_replay lim F.expands (fun n=>Replay.done (F.branch n))]
  exact ⟨fun ⟨f,a,s⟩=>⟨f,fun n=>(F.exactRank n _).mp (a n),s⟩,
    fun ⟨f,a,s⟩=>⟨f,fun n=>(F.exactRank n _).mpr (a n),s⟩⟩

end LogicUnity.CrossRepo.WideSeedOnlyCold

#print axioms LogicUnity.CrossRepo.WideSeedOnlyCold.exact_branch
#print axioms LogicUnity.CrossRepo.WideSeedOnlyCold.Fan.rank_iff
