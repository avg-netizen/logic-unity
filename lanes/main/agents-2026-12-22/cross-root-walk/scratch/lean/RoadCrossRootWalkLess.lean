import LogicUnity.CrossRepo.RoadCrossRootWalkCut
import LogicUnity.CrossRepo.RoadCrossRootTest

/-!
# CROSS-ROOT: the comparison of two blocks without a scan over path codes

`lessTrial X Y` (A-R2407), the comparison used throughout the Mixed compiler, scans pairs of
path codes for a plain walk from one block to the initial node over the other. `lessC X Y`
runs the navigator in both directions instead.

* `nav_lt`: if the navigator from `stem ++ Y` returns on the child `stem ++ X`, the rank of
  `X` is below the rank of `Y`. `lt_nav`: conversely, for two blocks of a common cone.
* `lessC_yes`, `lessC_no`: on the inputs of `less_yes`, `less_no` the trial `lessC` halts with
  the same answer as `lessTrial`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {E X Y : Pat} {x y z : O}

/-- A returned walk from `stem ++ Y` to the child `stem ++ X` shows `x < y`. -/
theorem nav_lt (p : Block X x) (q : Block Y y) {f : ℕ} {ms : List Step}
    (h : nav f (stem++Y) (stem++X) = some ms) : x < y := by
  obtain ⟨Q,w,c,d⟩ := nav_sound f h
  obtain ⟨xs,v⟩ := cwalk_walk q.root w
  have n : Names (stem++Y) xs x := ⟨Q,v,c,d ▸ p.rank⟩
  exact n.lt q.rank

/-- For two blocks of a common cone, the navigator returns in the direction of the order. -/
theorem lt_nav (h : Block E z) (p : Here E X x) (q : Here E Y y) (l : x < y) :
    ∃ f ms, nav f (stem++Y) (stem++X) = some ms := by
  obtain ⟨n,e⟩ := lt_complete h p q l
  have w : walk rawStep (stem++Y) (pathOf n) = some (stem++Calc.initial X) := of_decide_eq_true e
  have hI := root_walk q.block.root w
  obtain ⟨c,rc⟩ := hI.ranked
  have pre : stem++X <+: stem++Calc.initial X :=
    (List.prefix_append_right_inj _).mpr (List.prefix_append ..)
  obtain ⟨ys,k⟩ := prefix_named rc hI p.block.rank pre (by rw [stem_len]; omega)
    (by rw [stem_len,stem_len,Calc.initial,List.length_append,List.length_singleton]; omega)
  obtain ⟨Q,wq,cq,dq⟩ := childAt_iff.mp k
  have t := nav_complete cq (raw_calls_accessible q.block.rank).transGen q.block.root
    ((walk_reach w).trans (walk_reach wq))
  rwa [dq] at t

/-- First fuel at which the navigator returns in one of the two directions; the answer says
which. -/
def lessRun (X Y : Pat) (n : ℕ) : Option Bool :=
  ((List.range n).find? fun k =>
    (nav k (stem++Y) (stem++X)).isSome || (nav k (stem++X) (stem++Y)).isSome).map
      fun k => (nav k (stem++Y) (stem++X)).isSome

theorem lessRun_mono {n m : ℕ} {v : Bool} (l : n ≤ m) (h : lessRun X Y n = some v) :
    lessRun X Y m = some v := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨k,f,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [lessRun,List.range_add,List.find?_append,f]
  rfl

/-- The comparison of two blocks by the navigator. -/
def lessC (X Y : Pat) : Trial Bool :=
  if X = Y then ret false else ⟨lessRun X Y,fun l h => lessRun_mono l h⟩

theorem lessRun_halts {f : ℕ} {ms : List Step}
    (h : nav f (stem++Y) (stem++X) = some ms ∨ nav f (stem++X) (stem++Y) = some ms) :
    ∃ n v, lessRun X Y n = some v := by
  have s : ((List.range (f+1)).find? fun k =>
      (nav k (stem++Y) (stem++X)).isSome || (nav k (stem++X) (stem++Y)).isSome).isSome = true := by
    rw [List.find?_isSome]
    refine ⟨f,List.mem_range.mpr (Nat.lt_succ_self f),?_⟩
    rcases h with h|h <;> simp [h]
  obtain ⟨k,e⟩ := Option.isSome_iff_exists.mp s
  exact ⟨f+1,_,by rw [lessRun,e]; rfl⟩

theorem lessRun_value (p : Block X x) (q : Block Y y) {n : ℕ} {v : Bool}
    (h : lessRun X Y n = some v) : (v = true → x < y) ∧ (v = false → y < x) := by
  obtain ⟨k,f,rfl⟩ := Option.map_eq_some_iff.mp h
  have t := List.find?_some f
  constructor
  · intro e
    obtain ⟨ms,hm⟩ := Option.isSome_iff_exists.mp e
    exact nav_lt p q hm
  · intro e
    have t' : (nav k (stem++X) (stem++Y)).isSome = true := by simpa [e] using t
    obtain ⟨ms,hm⟩ := Option.isSome_iff_exists.mp t'
    exact nav_lt q p hm

/-- On the inputs of `less_yes`, `lessC` halts with `true`. -/
theorem lessC_yes (h : Block E z) (p : Here E X x) (q : Here E Y y) (l : x < y) :
    Hits (lessC X Y) true := by
  have u : X ≠ Y := by
    rintro rfl
    exact l.ne (hasRankRaw_unique p.block.rank q.block.rank)
  obtain ⟨f,ms,hm⟩ := lt_nav h p q l
  obtain ⟨n,v,e⟩ := lessRun_halts (.inl hm)
  have val := lessRun_value p.block q.block e
  cases v with
  | true =>
    rw [lessC,if_neg u]
    exact ⟨n,e⟩
  | false => exact absurd (val.2 rfl) l.asymm

/-- On the inputs of `less_no`, `lessC` halts with `false`. -/
theorem lessC_no (h : Block E z) (p : Here E X x) (q : Here E Y y) (l : y ≤ x) :
    Hits (lessC X Y) false := by
  rcases l.eq_or_lt with rfl|w
  · rw [lessC,if_pos (p.same h q)]
    exact ret_hits _
  have u : X ≠ Y := by
    rintro rfl
    exact w.ne (hasRankRaw_unique q.block.rank p.block.rank)
  obtain ⟨f,ms,hm⟩ := lt_nav h q p w
  obtain ⟨n,v,e⟩ := lessRun_halts (.inr hm)
  have val := lessRun_value p.block q.block e
  cases v with
  | false =>
    rw [lessC,if_neg u]
    exact ⟨n,e⟩
  | true => exact absurd (val.1 rfl) w.asymm

/-- `lessC` and `lessTrial` have the same value on two blocks of a common cone. -/
theorem lessC_agrees (h : Block E z) (p : Here E X x) (q : Here E Y y) {v : Bool} :
    Hits (lessC X Y) v ↔ Hits (lessTrial X Y) v := by
  rcases lt_or_ge x y with l|l
  · exact ⟨fun a => (lessC_yes h p q l).unique a ▸ less_yes h p q l,
      fun a => (less_yes h p q l).unique a ▸ lessC_yes h p q l⟩
  · exact ⟨fun a => (lessC_no h p q l).unique a ▸ less_no h p q l,
      fun a => (less_no h p q l).unique a ▸ lessC_no h p q l⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nav_lt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.lt_nav
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.lessC_yes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.lessC_no
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.lessC_agrees
