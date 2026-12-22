import LogicUnity.CrossRepo.RoadCrossRootWalkTrans
import LogicUnity.CrossRepo.RoadCrossRootWalkLess

/-!
# CROSS-ROOT: the Mixed compiler without scans over path codes

Parallel copies of the programs of A-R2407–A-R2409 that call `lessTrial` or `pick`
(`debit`, `spend`, `pass`, `afterScan`, `runScan`, `runMove`, `earlier`, `chooseBase`,
`record`, `writeExpr`, `writeSum`), with `lessTrial` replaced by `lessC` (the navigator in
both directions) and `pick` replaced by `pickR`. The copies carry the suffix `R`. Their
specifications are the original statements; the proofs are the original proofs with
`less_yes`, `less_no`, `pick_sound`, `pick_total` replaced by `lessC_yes`, `lessC_no`,
`pickR_sound`, `pickR_total`. Nothing in the original modules is changed.

* `pickR f fuel`: the first small code (a syntactic code of a block, `smallAt`) with exponent
  note `f` whose block is named by the navigator from the seed tape. `pickR_sound`,
  `pickR_mono`, `pickR_total`, `pickR_unique`. No path code is formed.
* `write_specR`: the copy of `write_spec`.
* `transMixedR`: `describe`, then `writeExprR`, then the navigator from the root of the last
  stage. `transMixedR_sound`, `transMixedR_mono`, `transMixedR_described`,
  `transMixedR_total`, `transMixedR_domain`; `transMixedR_agrees`: it names the same tape as
  `transMixedC` and denotes the same ordinal as `transMixed`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-! ## The choice of a small block, without path codes -/

section Pick

variable {f : NONote} {fuel fuel' c : ℕ} {X Y : Pat}

/-- The block of the small code `c` has exponent note `f` and is named by the navigator from
the seed tape. -/
def smallTestR (f : NONote) (fuel c : ℕ) : Bool :=
  decide ((smallAt c).2 = f) && (nav fuel (stem++factorRows) (stem++(smallAt c).1)).isSome

/-- The first small code below `fuel` that passes the test. -/
def pickR (f : NONote) (fuel : ℕ) : Option Pat :=
  ((List.range fuel).find? (smallTestR f fuel)).map fun c => (smallAt c).1

/-- A block in place below a block, with its initial node, is the child of a successor call
that the navigator finds. -/
theorem initial_nav {U B : Pat} {a b : O} (hB : Block B b) (hU : Block U a)
    (d : InPlace B (Calc.initial U)) :
    ∃ Q, Reaches (stem++B) Q ∧ Raw.case Q = .successor ∧ Q.dropLast = stem++U ∧
      ∃ k ms, nav k (stem++B) (stem++U) = some ms := by
  have h0 := hB.root
  have rI := d.reaches hB
  have hI := h0.reached rI
  obtain ⟨z,rz⟩ := hI.ranked
  have pre : stem++U <+: stem++Calc.initial U :=
    (List.prefix_append_right_inj _).mpr (List.prefix_append ..)
  obtain ⟨ys,k⟩ := prefix_named rz hI hU.rank pre (by rw [stem_len]; omega)
    (by rw [stem_len,stem_len,Calc.initial,List.length_append,List.length_singleton]; omega)
  obtain ⟨Q,wq,cq,dq⟩ := childAt_iff.mp k
  have r := rI.trans (walk_reach wq)
  have t := nav_complete cq (raw_calls_accessible hB.rank).transGen h0 r
  rw [dq] at t
  exact ⟨Q,r,cq,dq,t⟩

theorem smallTestR_sound (h : smallTestR f fuel c = true) :
    Block (smallAt c).1 ((ω:O)^f.repr) ∧ InPlace factorRows (Calc.initial (smallAt c).1) := by
  obtain ⟨e,s⟩ := Bool.and_eq_true_iff.mp h
  have e := of_decide_eq_true e
  have v := small_desc c
  unfold Describes at v
  rw [e] at v
  obtain ⟨ms,hm⟩ := Option.isSome_iff_exists.mp s
  obtain ⟨Q,w,cq,dq⟩ := nav_sound _ hm
  have h0 := factor_block.root
  have rq := cwalk_reach h0 w
  obtain ⟨xs,wx⟩ := cwalk_walk h0 w
  have rX : HasRankRaw Q.dropLast ((ω:O)^f.repr) := by rw [dq]; exact v.rank
  have nm : Names (stem++factorRows) xs ((ω:O)^f.repr) := ⟨Q,wx,cq,rX⟩
  obtain ⟨U,bU,dU⟩ := carries factor_block (nm.lt factor_block.rank)
  obtain ⟨Q',rq',cq',dq',_⟩ := initial_nav factor_block bU dU
  have rU : HasRankRaw Q'.dropLast ((ω:O)^f.repr) := by rw [dq']; exact bU.rank
  have u := child_unique h0 rq rq' cq cq' rX rU
  have eq : (smallAt c).1 = U := List.append_cancel_left (dq.symm.trans (u.trans dq'))
  exact ⟨v,eq ▸ dU⟩

theorem pickR_sound (q : pickR f fuel = some X) :
    Block X ((ω:O)^f.repr) ∧ InPlace factorRows (Calc.initial X) := by
  obtain ⟨c,h,rfl⟩ := Option.map_eq_some_iff.mp q
  exact smallTestR_sound (List.find?_some h)

theorem pickR_unique (h : pickR f fuel = some X) (t : pickR f fuel' = some Y) : X = Y := by
  obtain ⟨p,d⟩ := pickR_sound h
  obtain ⟨q,e⟩ := pickR_sound t
  exact initial_unique factor_block p q d e

theorem smallTestR_mono (l : fuel ≤ fuel') (h : smallTestR f fuel c = true) :
    smallTestR f fuel' c = true := by
  obtain ⟨e,s⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ms,hm⟩ := Option.isSome_iff_exists.mp s
  exact Bool.and_eq_true_iff.mpr ⟨e,by rw [nav_mono l hm]; rfl⟩

theorem pickR_of_test (h : smallTestR f fuel c = true) (l : c < fuel) :
    ∃ X, pickR f fuel = some X := by
  have s : ((List.range fuel).find? (smallTestR f fuel)).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨c,List.mem_range.mpr l,h⟩
  obtain ⟨c',e⟩ := Option.isSome_iff_exists.mp s
  exact ⟨_,by rw [pickR,e]; rfl⟩

theorem pickR_mono (l : fuel ≤ fuel') (h : pickR f fuel = some X) : pickR f fuel' = some X := by
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
  have lt := List.mem_range.mp (List.mem_of_find?_eq_some hc)
  obtain ⟨Y,e⟩ := pickR_of_test (smallTestR_mono l (List.find?_some hc)) (lt.trans_le l)
  rw [e,pickR_unique e h]

theorem pickR_total (f : NONote) : ∃ fuel X, pickR f fuel = some X := by
  obtain ⟨c,e,d⟩ := small_available f
  have v := small_desc c
  unfold Describes at v
  obtain ⟨_,_,_,_,k,ms,hm⟩ := initial_nav factor_block v d
  have t : smallTestR f (max k (c+1)) c = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true e,by rw [nav_mono (le_max_left _ _) hm]; rfl⟩
  obtain ⟨X,q⟩ := pickR_of_test t (by omega)
  exact ⟨_,X,q⟩

end Pick

/-! ## The copies -/

