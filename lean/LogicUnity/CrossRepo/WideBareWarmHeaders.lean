import LogicUnity.CrossRepo.WideBareWarmTileRank

/-! Starting from any actual returned warm-only pattern,
the entire finite word of warm blocks reduces to retained
headers. The rank equation exposes precisely those headers. -/
namespace LogicUnity.CrossRepo.WideBareWarmHeaders

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeWarmReduce WideArchiveStore WideNativeAlternating
open LogicUnity.CrossRepo.WideNativeBottomReturn WideBareWarmFan WideBareWarmSource WideBareWarmAtom
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmTileReturn WideBareWarmTileRank
open LogicUnity.CrossRepo.WideHeadCompletion WideWarmSweep WideNormalizationTrace WideXDrain
open LogicUnity.CrossRepo.WideCompletionWord RawMacroLeaves RawNumericLeaves
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

noncomputable def sourceFault {P : Pat} {C : WideReadChart.Chart P}
    {N : Native C.source C.u C.v C.parent} {a : Args} (R : Returned C N a) :
    Fault (actual_stamp R).atomPrefix (actual_stamp R).s (actual_stamp R).t
      (actual_stamp R).p (actual_stamp R).h := by
  apply Classical.choice
  obtain ⟨r,e⟩ := N.oddIndex
  let F := cold C N a.1 a.2.1 a.2.2
  have form := cold_eq C N a
  rw [e] at form
  obtain ⟨f⟩ := source_fault F (k:=2*r) form
  let Q := (actual_stamp R).atomPrefix
  have keep0 : preRows F N.index<+:Q := R.retained.trans (List.prefix_append ..)
  have keep : preRows F (2*r+1)<+:Q := (congrArg (preRows F) e) ▸ keep0
  have B := f.extend keep
  change Nonempty (Fault Q C.anchor C.site (F.owner+1) (WideNativeEchoSource.echoLo F.owner N.index))
  exact ⟨(congrArg (WideNativeEchoSource.echoLo F.owner) e).symm ▸ B⟩

noncomputable def initial {P : Pat} {C : WideReadChart.Chart P}
    {N : Native C.source C.u C.v C.parent} {a : Args} (R : Returned C N a) : Tile (N.index-1) where
  chart := actual R
  stamp := actual_stamp R
  stableBefore := stable_even_suffix R.stablePrefix (evens_unsuitable _ _ _ _ rfl)
  baseBefore := by
    obtain ⟨r,e⟩ := N.oddIndex
    let F := cold C N a.1 a.2.1 a.2.2
    have form := cold_eq C N a
    rw [e] at form
    have keep := older_retained F (k:=2*r) form
    rw [←e] at keep
    exact F.base_in_older.trans (keep.trans (R.retained.trans (List.prefix_append ..)))
  fault := sourceFault R

theorem initial_even {P : Pat} {C : WideReadChart.Chart P}
    (N : Native C.source C.u C.v C.parent) : N.index-1=2*(N.index/2) := by
  obtain ⟨r,e⟩ := N.oddIndex
  omega

noncomputable def evenInitial {P : Pat} {C : WideReadChart.Chart P}
    {N : Native C.source C.u C.v C.parent} {a : Args} (R : Returned C N a) : Tile (2*(N.index/2)) :=
  initial_even N ▸ initial R

theorem evenInitial_pattern {P : Pat} {C : WideReadChart.Chart P}
    {N : Native C.source C.u C.v C.parent} {a : Args} (R : Returned C N a) :
    (evenInitial R).chart.pattern=R.pattern := by
  have h {k l : ℕ} (e : k=l) (T : Tile k) : (e ▸ T : Tile l).chart.pattern=T.chart.pattern := by
    cases e
    rfl
  rw [evenInitial,h]
  exact actual_pattern R

theorem first_child {r : ℕ} (T : Tile (2*r)) (m : ℕ) :
    ∃ (U : Tile (2*r)) (B : Pat) (n : ℕ),
      E T.chart.pattern (m+1)=some B ∧ Replay n B (U.pattern (Chart.extra m)) := by
  let q := Chart.extra m
  let C := T.chart.copy q
  obtain ⟨B,e,P,a,c,openAt,early,late,st,len,ac,keep,run⟩ := T.chart.open_sweep m
  have pos : C.owner+1≤a := by
    cases e
    · exact (early rfl).ge
    · exact (late rfl).le
  have above : T.chart.v+2<a := by
    have lo : T.chart.parent<C.owner := C.owner_gap
    have hi := T.chart.parent_gap
    omega
  let U := returned T P a c st len ac (retained_older T.chart q keep) above
  obtain ⟨finish,_⟩ := WideBareWarmRead.return_limit T.stamp q e P a c early late st len ac keep
  refine ⟨U,B,7*r+1+(T.stamp.d+3),openAt,?_⟩
  change Replay _ _ ((returned T P a c st len ac (retained_older T.chart q keep) above).pattern q)
  rw [returned_pattern]
  exact run.append finish

noncomputable def firstTile {r : ℕ} (T : Tile (2*r)) (m : ℕ) : Tile (2*r) :=
  Classical.choose (first_child T m)

theorem warm_child_numeric {r : ℕ} (T : Tile (2*r)) {α : Ordinal.{0}} :
    HasRankRaw T.chart.pattern α ↔
      ∃ f : ℕ→Ordinal.{0},(∀ m,HasRankRaw ((firstTile T m).pattern (Chart.extra m)) (f m)) ∧ α=⨆ m,f m := by
  classical
  choose B n e run using (fun m=>Classical.choose_spec (first_child T m))
  exact limit_rank_iff_replay T.chart.is_limit e run

abbrev Headers := Σ m : ℕ,Choices (Chart.extra m)

noncomputable def header {r : ℕ} (T : Tile (2*r)) (i : Headers) : Pat :=
  terminal (Chart.extra i.1) (firstTile T i.1) i.2

theorem warm_header_numeric {r : ℕ} (T : Tile (2*r)) {α : Ordinal.{0}} :
    HasRankRaw T.chart.pattern α ↔
      (∀ i : Headers,Ranked (header T i)) ∧ α=⨆ i : Headers,value (header T i) := by
  let v : Headers→Ordinal.{0} := fun i=>value (header T i)
  let f (m : ℕ) : Ordinal.{0} := ⨆ x : Choices (Chart.extra m),v ⟨m,x⟩
  have eq : (⨆ m,f m)=(⨆ i : Headers,v i) := by
    apply le_antisymm
    · exact Ordinal.iSup_le (fun m=>Ordinal.iSup_le (fun x=>Ordinal.le_iSup v ⟨m,x⟩))
    · apply Ordinal.iSup_le
      rintro ⟨m,x⟩
      exact (Ordinal.le_iSup (fun x : Choices (Chart.extra m)=>v ⟨m,x⟩) x).trans (Ordinal.le_iSup f m)
  have build (all : ∀ i : Headers,Ranked (header T i)) :
      HasRankRaw T.chart.pattern (⨆ i : Headers,v i) :=
    eq ▸ (warm_child_numeric T).mpr ⟨f,fun m=>tile_sup _ _ _ (fun x=>value_rank (all ⟨m,x⟩)),rfl⟩
  constructor
  · intro h
    obtain ⟨f',hf',_⟩ := (warm_child_numeric T).mp h
    have all (i : Headers) : Ranked (header T i) :=
      (tile_rank_iff_terminal _ _).mp ⟨f' i.1,hf' i.1⟩ i.2
    exact ⟨all,hasRankRaw_unique h (build all)⟩
  · rintro ⟨all,rfl⟩
    exact build all

noncomputable def warmTile (i : AllWarm) : Tile (2*((leafTerminal i.1).native.index/2)) :=
  evenInitial (warm (leafTerminal i.1).chart (leafTerminal i.1).native i.2)

abbrev AllHeaders := AllWarm × Headers

noncomputable def headerLeaf (i : AllHeaders) : Pat :=
  header (warmTile i.1) i.2

theorem warmLeaf_numeric (i : AllWarm) {α : Ordinal.{0}} :
    HasRankRaw (warmLeaf i) α ↔
      (∀ j : Headers,Ranked (headerLeaf (i,j))) ∧ α=⨆ j : Headers,value (headerLeaf (i,j)) := by
  have eq : (warmTile i).chart.pattern=warmLeaf i := evenInitial_pattern _
  rw [←eq]
  exact warm_header_numeric (warmTile i)

theorem seed_header_numeric {α : Ordinal.{0}} :
    HasRankRaw LogicUnity.CrossRepo.WideCompletionWord.seed α ↔
      (∀ i : AllHeaders,Ranked (headerLeaf i)) ∧ α=⨆ i : AllHeaders,value (headerLeaf i) := by
  let v : AllHeaders→Ordinal.{0} := fun i=>value (headerLeaf i)
  let f (i : AllWarm) := ⨆ j : Headers,v (i,j)
  have eq : (⨆ i : AllWarm,f i)=(⨆ i : AllHeaders,v i) := by
    apply le_antisymm
    · exact Ordinal.iSup_le (fun i=>Ordinal.iSup_le (fun j=>Ordinal.le_iSup v (i,j)))
    · apply Ordinal.iSup_le
      rintro ⟨i,j⟩
      exact (Ordinal.le_iSup (fun j : Headers=>v (i,j)) j).trans (Ordinal.le_iSup f i)
  have build (all : ∀ i : AllHeaders,Ranked (headerLeaf i)) :
      HasRankRaw LogicUnity.CrossRepo.WideCompletionWord.seed (⨆ i : AllHeaders,v i) := by
    have ranks (i : AllWarm) : HasRankRaw (warmLeaf i) (f i) :=
      (warmLeaf_numeric i).mpr ⟨fun j=>all (i,j),rfl⟩
    have e : (⨆ i : AllWarm,value (warmLeaf i))=⨆ i : AllHeaders,v i := by
      exact (congrArg (fun g : AllWarm→Ordinal.{0}=>⨆ i,g i)
        (funext fun i=>value_eq (ranks i))).trans eq
    exact seed_warm_numeric.mpr ⟨fun i=>⟨_,ranks i⟩,e.symm⟩
  constructor
  · intro h
    have raw := (seed_warm_numeric.mp h).1
    have all (i : AllHeaders) := ((warmLeaf_numeric i.1).mp (value_rank (raw i.1))).1 i.2
    exact ⟨all,hasRankRaw_unique h (build all)⟩
  · rintro ⟨all,rfl⟩
    exact build all

end LogicUnity.CrossRepo.WideBareWarmHeaders

#print axioms LogicUnity.CrossRepo.WideBareWarmHeaders.seed_header_numeric
