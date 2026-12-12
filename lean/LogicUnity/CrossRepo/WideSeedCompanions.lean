import LogicUnity.CrossRepo.WideHeaderCompanions

/-! The active warm word and the passive archive are both
eliminated from the wide seed's numerical rank equation.
The exact remaining roots are older companions. -/
namespace LogicUnity.CrossRepo.WideSeedCompanions

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmTileReturn WideBareWarmRead
open LogicUnity.CrossRepo.WideBareWarmFan WideBareWarmHeaders WideHeaderTileView WideHeaderCompanions
open LogicUnity.CrossRepo.WideNativeWarmReduce WideWarmSweep WideNormalizationTrace
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

structure FirstLanding {r : ℕ} (T : Tile (2*r)) (m : ℕ) where
  tile : Tile (2*r)
  base : HeaderBase tile
  opened : Pat
  count : ℕ
  openAt : E T.chart.pattern (m+1)=some opened
  replay : Replay count opened (tile.pattern (Chart.extra m))

theorem first_landing_exists {r : ℕ} (T : Tile (2*r)) (m : ℕ) : Nonempty (FirstLanding T m) := by
  let q := Chart.extra m
  let C := T.chart.copy q
  obtain ⟨B,e,P,a,c,openAt,early,late,st,len,ac,keep,run⟩ := T.chart.open_sweep m
  have ea : C.owner+1≤a := by cases e; exact (early rfl).ge; exact (late rfl).le
  have before : T.chart.parent<a := by
    have h : T.chart.parent<C.owner := C.owner_gap
    omega
  have above : T.chart.v+2<a := by have := T.chart.parent_gap; omega
  have old := retained_older T.chart q keep
  let U := returned T P a c st len ac old above
  obtain ⟨finish,_⟩ := WideBareWarmRead.return_limit T.stamp q e P a c early late st len ac keep
  refine ⟨⟨U,returned_base T P a c st len ac old above before,B,7*r+1+(T.stamp.d+3),openAt,?_⟩⟩
  change Replay _ _ ((returned T P a c st len ac old above).pattern q)
  rw [returned_pattern]
  exact run.append finish

noncomputable def first {r : ℕ} (T : Tile (2*r)) (m : ℕ) : FirstLanding T m :=
  Classical.choice (first_landing_exists T m)

theorem first_numeric {r : ℕ} (T : Tile (2*r)) {α : Ordinal.{0}} :
    HasRankRaw T.chart.pattern α ↔
      ∃ f : ℕ→Ordinal.{0},(∀ m,HasRankRaw ((first T m).tile.pattern (Chart.extra m)) (f m)) ∧ α=⨆ m,f m :=
  limit_rank_iff_replay T.chart.is_limit (fun m=>(first T m).openAt) (fun m=>(first T m).replay)

def less (m : ℕ) := Chart.extra m-1

theorem witness (m : ℕ) : less m+1=Chart.extra m := by
  unfold less Chart.extra
  have h := Nat.two_pow_pos m
  rw [pow_succ]
  omega

abbrev OlderChoices := Σ m : ℕ,Choices (less m+1)

noncomputable def witness_leaf {r : ℕ} (T : Tile (2*r)) (i : OlderChoices) : Pat :=
  companion (less i.1) (first T i.1).tile (first T i.1).base i.2

theorem first_tile_ranked {r : ℕ} (T : Tile (2*r)) (m : ℕ) {α : Ordinal.{0}} :
    HasRankRaw ((first T m).tile.pattern (Chart.extra m)) α ↔
      (∀ x : Choices (less m+1),Ranked (witness_leaf T ⟨m,x⟩)) ∧
        α=⨆ x : Choices (less m+1),value (witness_leaf T ⟨m,x⟩) := by
  rw [←witness m]
  exact tile_companion_numeric (less m) (first T m).tile (first T m).base

theorem warm_companion_numeric {r : ℕ} (T : Tile (2*r)) {α : Ordinal.{0}} :
    HasRankRaw T.chart.pattern α ↔
      (∀ i : OlderChoices,Ranked (witness_leaf T i)) ∧ α=⨆ i : OlderChoices,value (witness_leaf T i) := by
  let v : OlderChoices→Ordinal.{0} := fun i=>value (witness_leaf T i)
  let f (m : ℕ) := ⨆ x : Choices (less m+1),v ⟨m,x⟩
  have eq : (⨆ m,f m)=(⨆ i : OlderChoices,v i) := by
    apply le_antisymm
    · exact Ordinal.iSup_le (fun m=>Ordinal.iSup_le (fun x=>Ordinal.le_iSup v ⟨m,x⟩))
    · apply Ordinal.iSup_le
      rintro ⟨m,x⟩
      exact (Ordinal.le_iSup (fun x : Choices (less m+1)=>v ⟨m,x⟩) x).trans (Ordinal.le_iSup f m)
  have build (all : ∀ i : OlderChoices,Ranked (witness_leaf T i)) :
      HasRankRaw T.chart.pattern (⨆ i : OlderChoices,v i) :=
    eq ▸ (first_numeric T).mpr ⟨f,fun m=>(first_tile_ranked T m).mpr ⟨fun x=>all ⟨m,x⟩,rfl⟩,rfl⟩
  constructor
  · intro h
    obtain ⟨f,hf,_⟩ := (first_numeric T).mp h
    have all (i : OlderChoices) := ((first_tile_ranked T i.1).mp (hf i.1)).1 i.2
    exact ⟨all,hasRankRaw_unique h (build all)⟩
  · rintro ⟨all,rfl⟩
    exact build all

abbrev AllCompanions := AllWarm × OlderChoices

noncomputable def companionLeaf (i : AllCompanions) : Pat :=
  witness_leaf (warmTile i.1) i.2

theorem warmLeaf_companion (i : AllWarm) {α : Ordinal.{0}} :
    HasRankRaw (warmLeaf i) α ↔
      (∀ j : OlderChoices,Ranked (companionLeaf (i,j))) ∧
        α=⨆ j : OlderChoices,value (companionLeaf (i,j)) := by
  have e : (warmTile i).chart.pattern=warmLeaf i := evenInitial_pattern _
  rw [←e]
  exact warm_companion_numeric (warmTile i)

theorem seed_companion_numeric {α : Ordinal.{0}} :
    HasRankRaw LogicUnity.CrossRepo.WideCompletionWord.seed α ↔
      (∀ i : AllCompanions,Ranked (companionLeaf i)) ∧ α=⨆ i : AllCompanions,value (companionLeaf i) := by
  let v : AllCompanions→Ordinal.{0} := fun i=>value (companionLeaf i)
  let f (i : AllWarm) := ⨆ j : OlderChoices,v (i,j)
  have eq : (⨆ i : AllWarm,f i)=(⨆ i : AllCompanions,v i) := by
    apply le_antisymm
    · exact Ordinal.iSup_le (fun i=>Ordinal.iSup_le (fun j=>Ordinal.le_iSup v (i,j)))
    · apply Ordinal.iSup_le
      rintro ⟨i,j⟩
      exact (Ordinal.le_iSup (fun j : OlderChoices=>v (i,j)) j).trans (Ordinal.le_iSup f i)
  have build (all : ∀ i : AllCompanions,Ranked (companionLeaf i)) :
      HasRankRaw LogicUnity.CrossRepo.WideCompletionWord.seed (⨆ i : AllCompanions,v i) := by
    have ranks (i : AllWarm) : HasRankRaw (warmLeaf i) (f i) :=
      (warmLeaf_companion i).mpr ⟨fun j=>all (i,j),rfl⟩
    have e : (⨆ i : AllWarm,value (warmLeaf i))=⨆ i : AllCompanions,v i := by
      exact (congrArg (fun g : AllWarm→Ordinal.{0}=>⨆ i,g i)
        (funext fun i=>value_eq (ranks i))).trans eq
    exact seed_warm_numeric.mpr ⟨fun i=>⟨_,ranks i⟩,e.symm⟩
  constructor
  · intro h
    have raw := (seed_warm_numeric.mp h).1
    have all (i : AllCompanions) := ((warmLeaf_companion i.1).mp (value_rank (raw i.1))).1 i.2
    exact ⟨all,hasRankRaw_unique h (build all)⟩
  · rintro ⟨all,rfl⟩
    exact build all

end LogicUnity.CrossRepo.WideSeedCompanions

#print axioms LogicUnity.CrossRepo.WideSeedCompanions.seed_companion_numeric
