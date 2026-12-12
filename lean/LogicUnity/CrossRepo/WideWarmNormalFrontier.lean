import LogicUnity.CrossRepo.WideWarmSourceCopies
import LogicUnity.CrossRepo.WideWarmSourceSup

/-! Move every warm-source rank obligation to its
literal normal frontier, preserving the numerical
supremum in the unchanged index set. -/
namespace LogicUnity.CrossRepo.WideWarmNormalFrontier

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideWarmRun WideWarmSweep WideWarmSourceCopies WideWarmSourceSup
open LogicUnity.CrossRepo.WideNormalizationTrace RawMacroLeaves RawNumericLeaves RawLiteralReach
open LogicUnity.CrossRepo.WideCompletionWord (seed)
open LogicUnity.CrossRepo.WideStemForest

inductive Normal (P : Pat) : Prop
  | early (T : HeadSite 0) : P=T.cut→Normal P
  | late {r : ℕ} (T : HeadSite (2*r)) (e : Bool) (Q : Pat) (a c : ℕ) :
      AnchorBottom T e a→Q.length+1=c→a<c→P=bottom T e Q a c→Normal P

theorem source_copy {L : WarmBareLeaf} : CopiedSource L.code := by
  have src := L.source.body
  rw [←L.prefix_eq,←L.owner_eq] at src
  exact copy_source src L.copy

theorem normal_exists (L : WarmBareLeaf) :
    ∃ P n,Replay n L.code P ∧ Normal P := by
  rcases replay_copied_source (source_copy (L:=L)) with ⟨T,eq⟩|⟨r,T,e,Q,a,c,src,_,addr,ac,_,run⟩
  · exact ⟨L.code,0,.done _,.early T eq⟩
  · exact ⟨bottom T e Q a c,7*r+1,run,.late T e Q a c src addr ac rfl⟩

noncomputable def normalLeaf (L : WarmBareLeaf) : Pat := Classical.choose (normal_exists L)

theorem normal_leaf (L : WarmBareLeaf) : Normal (normalLeaf L) :=
  (Classical.choose_spec (Classical.choose_spec (normal_exists L))).2

theorem normal_replay (L : WarmBareLeaf) : ∃ n,Replay n L.code (normalLeaf L) :=
  ⟨_,(Classical.choose_spec (Classical.choose_spec (normal_exists L))).1⟩

theorem normal_path (L : WarmBareLeaf) : Reaches seed (normalLeaf L) := by
  obtain ⟨n,r⟩ := normal_replay L
  exact L.path_from_seed.trans (replay_reaches r)

theorem numeric_iff {α : Ordinal.{0}} (L : WarmBareLeaf) :
    HasRankRaw L.code α ↔ HasRankRaw (normalLeaf L) α := by
  obtain ⟨n,r⟩ := normal_replay L
  exact r.rank_iff

theorem ranked_iff (L : WarmBareLeaf) : Ranked L.code ↔ Ranked (normalLeaf L) :=
  ⟨fun ⟨a,r⟩=>⟨a,(numeric_iff L).mp r⟩,fun ⟨a,r⟩=>⟨a,(numeric_iff L).mpr r⟩⟩

theorem seed_rank_iff_normal_sup {α : Ordinal.{0}} :
    HasRankRaw seed α ↔
      (∀ L : WarmBareLeaf,Ranked (normalLeaf L)) ∧ α=⨆ L : WarmBareLeaf,value (normalLeaf L) := by
  have numeric (all : ∀ L : WarmBareLeaf,Ranked L.code) :
      bareSup=⨆ L : WarmBareLeaf,value (normalLeaf L) := by
    have each (L : WarmBareLeaf) : value L.code=value (normalLeaf L) :=
      (value_eq ((numeric_iff L).mp (value_rank (all L)))).symm
    exact congrArg (fun f : WarmBareLeaf→Ordinal.{0}=>⨆ L,f L) (funext each)
  rw [seed_rank_iff_warm_sup]
  constructor
  · rintro ⟨r,eq⟩
    exact ⟨fun L=>(ranked_iff L).mp (r L),eq.trans (numeric r)⟩
  · rintro ⟨r,eq⟩
    have all (L : WarmBareLeaf) := (ranked_iff L).mpr (r L)
    exact ⟨all,eq.trans (numeric all).symm⟩

end LogicUnity.CrossRepo.WideWarmNormalFrontier

#print axioms LogicUnity.CrossRepo.WideWarmNormalFrontier.seed_rank_iff_normal_sup
