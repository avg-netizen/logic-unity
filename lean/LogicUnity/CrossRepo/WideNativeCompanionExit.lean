import LogicUnity.CrossRepo.WideHeaderMachine
import LogicUnity.CrossRepo.WideSeedNumeric

/-! Warm tile branching and all header ancestor recalls
are now internal moves of a descending grammar. The only
leaves retain the original native companion tag. -/
namespace LogicUnity.CrossRepo.WideNativeCompanionExit

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmTileReturn WideBareWarmRead
open LogicUnity.CrossRepo.WideBareWarmFan WideBareWarmHeaders WideHeaderTileView
open LogicUnity.CrossRepo.WideNativeWarmReduce WideArchiveStore
open LogicUnity.CrossRepo.WideHeaderMachine WideHeaderTicket WideHeaderTicketMove
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmSweep WideWarmExit WideCompletionWord
open LogicUnity.CrossRepo.WideNormalizationTrace
open LogicUnity.CrossRepo.WideSeedNumeric (sigma_sup)
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves WideWarmSweepSource WideEarlyBodyOrigin

def baseCast {k l : ℕ} (e : k=l) {T : Tile k} (B : HeaderBase T) : HeaderBase (e ▸ T : Tile l) := by
  cases e
  exact B

theorem baseCast_tag {k l : ℕ} (e : k=l) {T : Tile k} (B : HeaderBase T) :
    baseTag (baseCast e B)=baseTag B := by
  cases e
  rfl

noncomputable def actualBase {P : Pat} {C : WideReadChart.Chart P}
    {N : Native C.source C.u C.v C.parent} {a : Args} (R : Returned C N a) :
    HeaderBase (evenInitial R) :=
  baseCast (initial_even N) (initial_base R)

theorem actualBase_tag {P : Pat} {C : WideReadChart.Chart P}
    {N : Native C.source C.u C.v C.parent} {a : Args} (R : Returned C N a) :
    baseTag (actualBase R)=⟨C.anchor,C.site,(cold C N a.1 a.2.1 a.2.2).owner+1⟩ := by
  exact baseCast_tag (initial_even N) (initial_base R)

theorem evenInitial_older {P : Pat} {C : WideReadChart.Chart P}
    {N : Native C.source C.u C.v C.parent} {a : Args} (R : Returned C N a) :
    (evenInitial R).chart.older=(actual R).older := by
  have h {k l : ℕ} (e : k=l) (T : Tile k) : (e ▸ T : Tile l).chart.older=T.chart.older := by
    cases e
    rfl
  rw [evenInitial,h]
  rfl

structure Launch {r : ℕ} {T : Tile (2*r)} (B : HeaderBase T) (m : ℕ) where
  state : State r (baseTag B)
  opened : Pat
  count : ℕ
  openAt : E T.chart.pattern (m+1)=some opened
  replay : Replay count opened state.code
  retained : T.chart.older<+:state.retained
  entry : state.entryPrefix=T.chart.older

theorem launch_exists {r : ℕ} (T : Tile (2*r)) (B : HeaderBase T) (m : ℕ) :
    Nonempty (Launch B m) := by
  let q := Chart.extra m
  let C := T.chart.copy q
  obtain ⟨A,e,P,a,c,openAt,early,late,st,len,ac,keep,run,src,zero,site⟩ := linked_open T.chart m
  have top : C.owner+1≤a := by cases e; exact (early rfl).ge; exact (late rfl).le
  have before : T.chart.parent<a := by have h : T.chart.parent<C.owner := C.owner_gap; omega
  have above : T.chart.v+2<a := by have := T.chart.parent_gap; omega
  have old := retained_older T.chart q keep
  let U := returned T P a c st len ac old above
  let Ubase := returned_base T P a c st len ac old above before
  have back : T.chart.older<+:Ubase.beforeCompanion := old.trans (List.prefix_append ..)
  have atomP : T.stamp.atomPrefix<+:T.chart.older := by
    rw [T.stamp.shape]
    exact List.prefix_append ..
  let X : Active r (baseTag B) := {
    tile := U
    base := Ubase
    book := .link T B 0 0 .root
    kept := ⟨back,by simpa [Tile.frozen,LogicUnity.Lanes.AstraA2.Layout.blocks] using atomP.trans back,trivial⟩
    ready := stable_even_suffix st (by simp [firstRow,X_head,suitable])
    origin := by
      change BodySource (P++[_]).dropLast a
      rw [List.dropLast_concat]
      exact src
    early := by
      intro eq
      change EarlySource (P++[_]).dropLast a
      rw [List.dropLast_concat]
      have info := zero eq
      subst r
      exact .initial T B q info.1 info.2
    words := q
    oldU := T.chart.u
    oldV := T.chart.v
    entryPrefix := T.chart.older
    entryKept := back
    tileOrigin := by
      change TileOrigin r (P++[_]).dropLast a q T.chart.u T.chart.v (baseTag B) T.chart.older
      rw [List.dropLast_concat]
      have positive : 0<q := by
        unfold q Chart.extra
        rw [pow_succ]
        have h := Nat.two_pow_pos m
        omega
      exact .initial T B q positive site
    cold := by
      intro _ z
      change q=0 at z
      dsimp only [q,Chart.extra] at z
      rw [pow_succ] at z
      have h := Nat.two_pow_pos m
      omega
    oldRow := by
      change P++[firstRow T.chart.u T.chart.v a c]=
        (P++[firstRow T.chart.u T.chart.v a c]).dropLast++[firstRow T.chart.u T.chart.v a c]
      rw [List.dropLast_concat]
  }
  obtain ⟨fin,_⟩ := WideBareWarmRead.return_limit T.stamp q e P a c early late st len ac keep
  refine ⟨⟨.active X,A,7*r+1+(T.stamp.d+3),openAt,?_,back,rfl⟩⟩
  change Replay _ _ ((returned T P a c st len ac old above).pattern q)
  rw [returned_pattern]
  exact run.append fin

noncomputable def launch {r : ℕ} {T : Tile (2*r)} (B : HeaderBase T) (m : ℕ) : Launch B m :=
  Classical.choice (launch_exists T B m)

abbrev WarmCalls {r : ℕ} {T : Tile (2*r)} (B : HeaderBase T) :=
  Σ m : ℕ, Leaves (grammar r (baseTag B)) (launch B m).state

theorem launch_rank_numeric {r : ℕ} {T : Tile (2*r)} (B : HeaderBase T) {α : Ordinal.{0}} :
    HasRankRaw T.chart.pattern α ↔
      (∀ i : WarmCalls B,Ranked i.2.1) ∧ α=⨆ i : WarmCalls B,value i.2.1 := by
  let v : WarmCalls B→Ordinal.{0} := fun i=>value i.2.1
  let f (m : ℕ) := ⨆ l : Leaves (grammar r (baseTag B)) (launch B m).state,v ⟨m,l⟩
  have iffFan {β : Ordinal.{0}} : HasRankRaw T.chart.pattern β ↔
      ∃ g : ℕ→Ordinal.{0},(∀ m,HasRankRaw (launch B m).state.code (g m)) ∧ β=⨆ m,g m :=
    limit_rank_iff_replay T.chart.is_limit (fun m=>(launch B m).openAt) (fun m=>(launch B m).replay)
  have flat : (⨆ m,f m)=(⨆ i : WarmCalls B,v i) := sigma_sup v
  constructor
  · intro h
    obtain ⟨g,hg,eq⟩ := iffFan.mp h
    have all (i : WarmCalls B) := ((state_numeric (launch B i.1).state).mp (hg i.1)).1 i.2
    have valueOf (m : ℕ) : g m=f m := ((state_numeric (launch B m).state).mp (hg m)).2
    exact ⟨all,eq.trans ((congrArg (fun h : ℕ→Ordinal.{0}=>⨆ m,h m) (funext valueOf)).trans flat)⟩
  · rintro ⟨all,rfl⟩
    have ranks (m : ℕ) : HasRankRaw (launch B m).state.code (f m) :=
      (state_numeric (launch B m).state).mpr ⟨fun l=>all ⟨m,l⟩,rfl⟩
    exact flat ▸ iffFan.mpr ⟨f,ranks,rfl⟩

noncomputable def leafBase (i : AllWarm) : HeaderBase (warmTile i) :=
  actualBase (warm (leafTerminal i.1).chart (leafTerminal i.1).native i.2)

abbrev AllNativeCompanions := Σ i : AllWarm,WarmCalls (leafBase i)

theorem warmLeaf_native_numeric (i : AllWarm) {α : Ordinal.{0}} :
    HasRankRaw (warmLeaf i) α ↔
      (∀ c : WarmCalls (leafBase i),Ranked c.2.1) ∧ α=⨆ c : WarmCalls (leafBase i),value c.2.1 := by
  have eq : (warmTile i).chart.pattern=warmLeaf i := evenInitial_pattern _
  rw [←eq]
  exact launch_rank_numeric (leafBase i)

theorem launch_leaf_entry {r : ℕ} {T : Tile (2*r)} (B : HeaderBase T) (m : ℕ)
    (l : Leaves (grammar r (baseTag B)) (launch B m).state) :
    ∃ D : CallData (Book.root : Book r (baseTag B) (baseTag B)),
      l.1=(packed D).pattern ∧ T.chart.older<+:D.prefixRows ∧ D.entryPrefix=T.chart.older := by
  obtain ⟨S,path,ex⟩ := l.2
  obtain ⟨D,shape⟩ := terminal_cert ex
  have h := path_keeps path
  rw [D.retained] at h
  have stepped := path_entry path
  have keepEntry := stepped.trans (launch B m).entry
  have fixed : D.caller.entryPrefix=T.chart.older := by
    -- Terminal plans identify a calling state, not an arbitrary equivalent code.
    have term := D.entry
    exact term.symm.trans keepEntry
  exact ⟨D.caller,shape,(launch B m).retained.trans h,fixed⟩

theorem launch_leaf_kept {r : ℕ} {T : Tile (2*r)} (B : HeaderBase T) (m : ℕ)
    (l : Leaves (grammar r (baseTag B)) (launch B m).state) :
    ∃ D : CallData (Book.root : Book r (baseTag B) (baseTag B)),
      l.1=(packed D).pattern ∧ T.chart.older<+:D.prefixRows := by
  obtain ⟨D,shape,keep,_⟩ := launch_leaf_entry B m l
  exact ⟨D,shape,keep⟩

theorem retained_native {P : Pat} {C : WideReadChart.Chart P}
    {N : Native C.source C.u C.v C.parent} {a : Args} (R : Returned C N a) (m : ℕ)
    (l : Leaves (grammar (N.index/2) (baseTag (actualBase R))) (launch (actualBase R) m).state) :
    ∃ D : CallData (Book.root : Book (N.index/2) (baseTag (actualBase R)) (baseTag (actualBase R))),
      l.1=(packed D).pattern ∧ R.prefixRows<+:D.prefixRows := by
  obtain ⟨D,eq,kept⟩ := launch_leaf_kept (actualBase R) m l
  have pr : R.prefixRows<+:(evenInitial R).chart.older := by
    rw [evenInitial_older]
    exact List.prefix_append ..
  exact ⟨D,eq,pr.trans kept⟩

theorem retained_native_entry {P : Pat} {C : WideReadChart.Chart P}
    {N : Native C.source C.u C.v C.parent} {a : Args} (R : Returned C N a) (m : ℕ)
    (l : Leaves (grammar (N.index/2) (baseTag (actualBase R))) (launch (actualBase R) m).state) :
    ∃ D : CallData (Book.root : Book (N.index/2) (baseTag (actualBase R)) (baseTag (actualBase R))),
      l.1=(packed D).pattern ∧ R.prefixRows<+:D.prefixRows ∧ D.entryPrefix=(evenInitial R).chart.older := by
  obtain ⟨D,eq,kept,entry⟩ := launch_leaf_entry (actualBase R) m l
  have pr : R.prefixRows<+:(evenInitial R).chart.older := by
    rw [evenInitial_older]
    exact List.prefix_append ..
  exact ⟨D,eq,pr.trans kept,entry⟩

theorem seed_native_companion_numeric {α : Ordinal.{0}} :
    HasRankRaw LogicUnity.CrossRepo.WideCompletionWord.seed α ↔
      (∀ i : AllNativeCompanions,Ranked i.2.2.1) ∧ α=⨆ i : AllNativeCompanions,value i.2.2.1 := by
  let v : AllNativeCompanions→Ordinal.{0} := fun i=>value i.2.2.1
  let f (i : AllWarm) := ⨆ j : WarmCalls (leafBase i),v ⟨i,j⟩
  have flat : (⨆ i : AllWarm,f i)=(⨆ i : AllNativeCompanions,v i) := sigma_sup v
  have build (all : ∀ i : AllNativeCompanions,Ranked i.2.2.1) :
      HasRankRaw LogicUnity.CrossRepo.WideCompletionWord.seed (⨆ i : AllNativeCompanions,v i) := by
    have ranks (i : AllWarm) : HasRankRaw (warmLeaf i) (f i) :=
      (warmLeaf_native_numeric i).mpr ⟨fun j=>all ⟨i,j⟩,rfl⟩
    have eq : (⨆ i : AllWarm,value (warmLeaf i))=⨆ i : AllNativeCompanions,v i := by
      exact (congrArg (fun g : AllWarm→Ordinal.{0}=>⨆ i,g i)
        (funext fun i=>value_eq (ranks i))).trans flat
    exact seed_warm_numeric.mpr ⟨fun i=>⟨_,ranks i⟩,eq.symm⟩
  constructor
  · intro h
    have all := (seed_warm_numeric.mp h).1
    have each (i : AllNativeCompanions) := ((warmLeaf_native_numeric i.1).mp (value_rank (all i.1))).1 i.2
    exact ⟨each,hasRankRaw_unique h (build each)⟩
  · rintro ⟨all,rfl⟩
    exact build all

end LogicUnity.CrossRepo.WideNativeCompanionExit

#print axioms LogicUnity.CrossRepo.WideNativeCompanionExit.seed_native_companion_numeric
