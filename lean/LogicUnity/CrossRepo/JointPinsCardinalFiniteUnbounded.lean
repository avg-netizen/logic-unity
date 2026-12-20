import LogicUnity.CrossRepo.JointPinsCardinalFinitePeriods

/-!
# Any infinite set of omissions gives the entire test

Cancelling the least prescribed omission fills the tail. To lower
the tail by one, read the original labels on the image of the first
word, then take one common slice. Countable completeness preserves
the entire new diagram.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

namespace Segment

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full
open Full.Limit
universe w
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
variable {a b : Ω} {F : Finset Ω} {n i j k r : ℕ}
variable {g : Ω → State Ω → Ω} {t : ℕ → Ω}
local notation "ax" => kappa D z
local notation "lev" => Blocks.floor (kappa D z)

variable {e : ℕ → IterUlt M} {S : Set ℕ}

theorem Kept.interval (q : Kept z e i) (p : Kept z e k) (l : i ≤ j) (u : j ≤ k) :
    Kept z e j := by
  induction k, u using Nat.le_induction with
  | base => exact p
  | succ k h ih => exact ih (q.cancel p (l.trans h))

theorem cofinal (u : S.Infinite) (j : ℕ) : ∃ k ∈ S, j ≤ k := by
  by_contra! h
  exact u ((Set.finite_Iio j).subset fun k m => h k m)

theorem tail (h : Tracks S D z e) (u : S.Infinite) (m : i ∈ S) :
    Tracks (Set.Ici i) D z e := by
  refine ⟨h.mono,h.axis,fun j l => ?_⟩
  obtain ⟨k,p,v⟩ := cofinal u j
  exact Kept.interval (z:=z) (e:=e) (h.keeps i m) (h.keeps k p) l v

theorem shift_down (h : Tracks (Set.Ici (n+1)) D z e) :
    ∃ f : ℕ → I, Tracks (Set.Ici n) D z f := by
  let t (i) := e (step z 0 i)
  have m : StrictMono t := h.mono.comp (increasing z 0)
  have a (i) : t (ax i) = up M (s i) := by
    unfold t
    rw [base,skipAt,if_neg (Nat.not_lt_zero _),h.axis]
    exact (shift_seed M _ succ_strict _).symm
  have j (b) (k : n ≤ b) : Kept z e (b+1) := h.keeps _ (Nat.succ_le_succ k)
  have d (b) (k : n ≤ b) (i : ℕ) : t (step z b i) = omitSlot M (b+1) (t i) := by
    unfold t
    rw [←diamond z (Nat.zero_le b),j b k]
  let f (w : Ω) (i : ℕ) := slice (t i) w
  have c (b i) : {w | n ≤ b → f w (step z b i) = omitSlot M b (f w i)} ∈ M.U := by
    refine Filter.mem_of_superset (Families.Blocks.slice_omit (t i) b) fun w y k => ?_
    unfold f
    rw [d b k i]
    exact y
  have v (i) : {w | f w i < f w (i+1)} ∈ M.U := slice_lt (m (Nat.lt_succ_self _))
  have q (i) : {w | f w (ax i) = s i} ∈ M.U := by
    unfold f
    rw [a]
    exact slice_up _
  obtain ⟨w,⟨p,r⟩,l⟩ := M.U.nonempty_of_mem (M.U.inter_mem
    (M.U.inter_mem (M.countable _ v) (M.countable _ q))
    (M.countable _ fun b => M.countable _ (c b)))
  exact ⟨f w,strictMono_nat_of_lt_succ (Set.mem_iInter.mp p),Set.mem_iInter.mp r,
    fun b k i => Set.mem_iInter.mp (Set.mem_iInter.mp l b) i k⟩

theorem all_tail (h : Tracks (Set.Ici n) D z e) :
    ∃ f : ℕ → I, Tracks Set.univ D z f := by
  induction n generalizing e with
  | zero => exact ⟨e,h.mono,h.axis,fun j _ => h.keeps _ (Nat.zero_le j)⟩
  | succ n ih =>
    obtain ⟨f,t⟩ := shift_down h
    exact ih t

theorem all_infinite (u : S.Infinite) :
    (∃ e : ℕ → I, Tracks S D z e) ↔ ∃ e : ℕ → I, Tracks Set.univ D z e := by
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨i,m⟩ := u.nonempty
    exact all_tail (tail h u m)
  rintro ⟨e,h⟩
  exact ⟨e,h.mono,h.axis,fun j _ => h.keeps _ (Set.mem_univ j)⟩

variable (M) in
theorem unbounded (u : S.Infinite) : Full.Addresses M S ↔ Full.Limit.Critical :=
  (exists_congr fun L => all_infinite (D:=initial L) (z:=root L) (M:=M) u).trans
    (Full.Limit.addresses M)

variable (M) in
theorem slot_unbounded (u : S.Infinite) : Full.Entries M S ↔ Full.Limit.Critical :=
  (exists_congr fun L => all_infinite (D:=RealizeClosedShifts.system L) (z:=gen L) (M:=M) u).trans
    ((Full.Limit.entries M).trans Full.Limit.critical_tables.symm)

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Kept.interval
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.shift_down
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.all_infinite
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.unbounded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.slot_unbounded
