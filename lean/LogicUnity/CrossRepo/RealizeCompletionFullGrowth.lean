import LogicUnity.CrossRepo.RealizeCompletionFullGap

/-!
# Completion bounds count unrequested addresses as well

When the input begins at zero, all source intervals between the
two designated addresses give at least a doubling in the image.
A row starting at the initial address instead gives at least a
tripling of the distance to its first target on each interval.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}

open RealizeAdmittedChart (read_last)
open RealizeTapePointwise (read_lt)

variable {us vs : List ℕ} {p q : ℕ}

open RealizeTapePointwise (Triple origin origin_gap factor)
variable {i n : ℕ} {s : Step P k}

namespace Step
variable {j t : ℕ} {f : (initial H).A}

open RealizeTapePointwise (triple_factor absolute_factor absolute_strict zero_gap)

theorem Matches.twice (d : s.Matches H xs f) (a : Admitted P xs) (z : read xs 0 = 0) :
    2 * (initial H).act f (read xs 0) ≤ (initial H).act f (read xs s.lo) := by
  rw [d.origin_image a,d.bounds.1]
  split
  · obtain ⟨v,t,u⟩ := s.pins
    have j := s.fit
    exact zero_gap a z (v.trans t) u (by rw [a.length];omega)
  rw [z];omega

theorem Matches.factors (d : s.Matches H xs f) (a : Admitted P xs) (z : read xs 0 = 0)
    (l : s.lo ≤ i) (h : i ≤ j) (v : j ≤ s.hi) :
    2^(j-i) * (initial H).act f (read xs i) ≤ (initial H).act f (read xs j) := by
  let A := initial H
  have b := map_admitted a f
  have t := s.fit
  have g := s.pins
  have w : j < xs.length := by rw [a.length];omega
  have e : 2*read (xs.map (A.act f)) 0 ≤ read (xs.map (A.act f)) i := by
    rw [read_map (by omega : 0 < xs.length),read_map (by omega : i < xs.length)]
    refine (d.twice a z).trans ((A.act_strictMono f).monotone ?_)
    rcases l.eq_or_lt with rfl|u
    · exact le_rfl
    exact (read_lt a.sorted u (by omega)).le
  have r := absolute_factor (n:=j-i) b (g.1.trans_le l) e (by rw [List.length_map];omega)
  rwa [Nat.add_sub_of_le h,read_map w,read_map (by omega : i < xs.length)] at r

theorem Matches.amount (d : s.Matches H xs f) (a : Admitted P xs) (z : read xs 0 = 0) :
    2^s.span * read xs (k+1) ≤ read xs (k+2) := by
  have y := d.factors a z le_rfl s.pins.2.1.le le_rfl
  rwa [d.bounds.1,d.bounds.2] at y

theorem Matches.more (d : s.Matches H xs f) (a : Admitted P xs)
    (z : read xs 0 = 0) (u : s.starts) :
    3^s.span * (read xs (k+1)-read xs s.hi) ≤ read xs (k+2)-read xs s.hi ∧
      2^s.span * read xs (k+1)+2 ≤ read xs (k+2) := by
  let A := initial H
  have b := map_admitted a f
  have t := s.fit
  obtain ⟨v,w,h⟩ := s.pins
  have q := a.length
  have e : read (xs.map (A.act f)) 0 = read xs s.hi := by
    rw [read_map (by omega : 0 < xs.length),d.origin_image a,if_pos u]
  have p : 0 < read (xs.map (A.act f)) 0 :=
    z.symm.trans_lt ((read_lt a.sorted (v.trans w) (by omega)).trans_eq e.symm)
  have l : 2*read (xs.map (A.act f)) 0 ≤ read (xs.map (A.act f)) s.lo := by
    rw [read_map (by omega : 0 < xs.length),read_map (by omega : s.lo < xs.length)]
    exact d.twice a z
  have y : s.lo + s.span = s.hi := Nat.add_sub_of_le w.le
  have o : s.lo + s.span < (xs.map (A.act f)).length := by rw [y,List.length_map];omega
  have c := triple_factor b p l o
  have r := absolute_strict b p l (by have := s.nz;have := s.span_ge;omega : 2 ≤ s.span) o
  rw [y,e,read_map (by omega : s.lo < xs.length),read_map (by omega : s.hi < xs.length),
    d.bounds.1,d.bounds.2] at c
  rw [y,read_map (by omega : s.lo < xs.length),read_map (by omega : s.hi < xs.length),
    d.bounds.1,d.bounds.2] at r
  exact ⟨c,r⟩

theorem admitted_matches (s : Step P k) (H : Leveled) (a : Admitted P xs) :
    ∃ f, s.Matches H xs f := by
  obtain ⟨w,r,_⟩ := s.chosen_ok H a
  exact ⟨w,r⟩

theorem close_restriction (s : Step P k) (H : Leveled) (a : Admitted P xs)
    (z : read xs 0 = 0) (h : Close P k xs 2) :
    ¬ s.starts ∧ s.span = (ask P k).length+1 := by
  obtain ⟨f,d⟩ := s.admitted_matches H a
  simp only [Close,z,Nat.sub_zero] at h
  have l := s.span_ge
  constructor
  · intro u
    have t := (d.more a z u).2
    have w := Nat.mul_le_mul_right (read xs (k+1)) (RealizeTapePointwise.pow_le l)
    omega
  symm
  apply l.eq_or_lt.resolve_right
  intro v
  have b := d.amount a z
  have w := Nat.mul_le_mul_right (read xs (k+1)) (RealizeTapePointwise.pow_le v)
  rw [pow_succ,mul_right_comm] at w
  have p := s.fit
  have r : 0 < read xs (k+1) :=
    z.symm.trans_lt (read_lt a.sorted (by omega) (by rw [a.length];omega))
  have t := Nat.mul_le_mul_right (read xs (k+1))
    (RealizeTapePointwise.pow_le (show 1 ≤ (ask P k).length+1 by omega))
  rw [pow_one] at t
  omega

end Step
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.Matches.factors
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.Matches.more
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.close_restriction
