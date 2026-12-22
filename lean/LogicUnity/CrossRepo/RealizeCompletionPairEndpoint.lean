import LogicUnity.CrossRepo.RealizeCompletionJointTest
import LogicUnity.CrossRepo.RealizeCompletionTowerDescent

/-!
# The least possible endpoint in the common-row family

At the active row itself, before adjoining the outer tower,
minimality over the prescribed prefix is equivalent to minimizing
the image of B among all maps with the pair of initial images.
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
open RealizeTapePointwise (read_lt read_prefix read_attach read_end last_attach take_admitted
  tower tower_lt Triple doubled doubled_valid doubled_length powers powers_last
  base_valid base_sharp attach attach_iff attach_valid attach_length)
open RawCompletionPrefix (inserted_prefix)

namespace DyadicTests
variable {Q : Pat} {i j m n b e p y : ℕ} {r : Row × ℕ}

variable {f : (initial H).A} {x t q : ℕ}

def LeastEnd (H : Leveled) (b e p : ℕ) : Prop :=
  (∃ v, RowActs (initial H) v [0,1,b,e,p] 2) ∧
    ∀ v, Pair H b e v → p ≤ (initial H).act v b

theorem exists_end (H : Leveled) (w : 1 < b) (v : b < e) : ∃ p, LeastEnd H b e p := by
  obtain ⟨f,d,l⟩ := exists_low H (by omega) v b
  exact ⟨_,⟨f,d.row rfl⟩,l⟩

theorem Pair.end_gt (d : Pair H b e f) (w : 1 < b) : e < (initial H).act f b :=
  d.at_one.symm.trans_lt ((initial H).act_strictMono _ w)

theorem terminal (m i k : ℕ) : index m k + 1 = (tape m i k).length := by
  simp [tape,put,prior_length,index]

theorem levels_length (a : MinimalChart (prior m i k) (levels m k)) :
    (levels m k).length = index m k+2 := by rw [a.1.length,prior_length];rfl

theorem anchor_lt (a : MinimalChart (prior m i k) (levels m k)) : anchor m < high k := by
  have d : mark m ≤ (prior m i k).length := by
    rw [prior_length];have := Nat.two_pow_pos k;omega
  have t := RealizeTapePointwise.earlier a.1 d
  rw [middle,owner] at t
  exact t

theorem anchor_one (m : ℕ) : 1 < anchor m := Nat.one_lt_two_pow (by omega : 2+m ≠ 0)

variable (a : MinimalChart (prior m i k) (levels m k)) (l : 1 < i) (h : i < mark m)

include a in
theorem just_last (b : Admitted (tape m i k) ys)
    (g : ∀ j ≤ (tape m i k).length, read ys j = read (levels m k ++ [p]) j) :
    ys = levels m k ++ [last ys] := by
  have q := levels_length a
  have v := b.length
  have r := terminal m i k
  refine ext_read (by simp;omega) (fun j u => ?_)
  rcases (show j ≤ (levels m k).length by omega).eq_or_lt with rfl|w
  · rw [read_end,show (levels m k).length = (tape m i k).length+1 by omega,read_last b]
  rw [g j (by omega),read_attach w,read_attach w]

include a l h in
theorem admit_pair (d : Pair H (anchor m) (high k) f) :
    Admitted (tape m i k) (levels m k ++ [(initial H).act f (anchor m)]) :=
  admit a l h (d.end_gt (anchor_one m)) (d.row rfl)

include a l h in
theorem least_chart (d : LeastEnd H (anchor m) (high k) p) :
    MinimalChart (tape m i k) (levels m k ++ [p]) := by
  obtain ⟨f,v⟩ := d.1
  obtain ⟨w,r⟩ := pair_iff.mp v
  have b := admit a l h ((w.end_gt (anchor_one m)).trans_eq r) v
  refine ⟨b,fun ys c g => ?_⟩
  have t : Force.Fixed (tape m i k) (levels m k ++ [p]) := fixed_snoc a _ _
  have eq := just_last a c (same_earlier t c g)
  rw [eq] at g c ⊢
  obtain ⟨r,e⟩ := pair_iff.mp (winner_row a l h H c).1
  rw [le_antisymm (Force.snoc_down g).2 ((d.2 _ r).trans_eq e)]

include a l h in
theorem test_iff_pair (s : Step (tape m i k) (index m k)) :
    s.Feasible H (levels m k ++ [p]) [x] ↔
      ∃ v, Pair H (anchor m) (high k) v ∧ (initial H).act v (anchor m) = p ∧
        (initial H).act v (read (values m) i) = x := by
  rw [feasible a l h]
  simp only [pair_iff,and_assoc]

include a l h in
theorem floor_pair (s : Step (tape m i k) (index m k)) :
    s.FloorAt H (levels m k ++ [p]) x ↔
      ∃ v, Pair H (anchor m) (high k) v ∧ (initial H).act v (anchor m) = p ∧
        (initial H).act v (read (values m) i) = x ∧
        Lowest H (anchor m) (high k) v (read (values m) i) := by
  constructor
  · intro d
    obtain ⟨v,t,g,c⟩ := (test_iff_pair a l h s).mp d.1
    refine ⟨v,t,g,c,fun w b => ?_⟩
    rw [c]
    refine d.2 _ (admit_pair a l h b) ?_ _ ((test_iff_pair a l h s).mpr ⟨w,b,rfl,rfl⟩)
    intro j u
    have y : j < (levels m k).length := by rw [levels_length a];omega
    rw [read_attach y,read_attach y]
  rintro ⟨v,t,g,c,d⟩
  refine ⟨(test_iff_pair a l h s).mpr ⟨v,t,g,c⟩,fun ys b r z y => ?_⟩
  rw [terminal] at r
  rw [just_last a b r] at y
  obtain ⟨w,u,_,e⟩ := (test_iff_pair a l h s).mp y
  exact c.symm.trans_le ((d _ u).trans_eq e)

end DyadicTests
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.least_chart
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.floor_pair
