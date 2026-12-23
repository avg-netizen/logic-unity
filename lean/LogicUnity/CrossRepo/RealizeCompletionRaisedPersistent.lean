import LogicUnity.CrossRepo.RealizeCompletionRaisedSplit

/-!
# Earlier solutions retaining every interior dyadic observation

Start with any valid numeral. Splitting at the image of the immediate
predecessor of the final source leaves every strictly earlier image
unchanged. In particular the same pattern of exact replies occurs
strictly before the entire translated interval at all high endpoints.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison hiding index
open RealizeQiUniversality RealizeAbstractTables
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

namespace Raised
variable {Q : Pat} {i j m n b e p y q d N : ℕ} {r : Row × ℕ}

open AppFiniteCriticalAction RealizeFiniteOrbits
open RealizeRowSolver (witness)
open RealizeTapePointwise (jump_tower triple_iff pow_lt pow_le full_growth jump_pow Least)
open DyadicTests (admitted_snoc values values_min values_size values_pow last_values
  beginTape begin_length mark_eq)

variable {F : ℕ → ℕ} {L : List ℕ}


open RealizeTapePointwise (Scale minimum_position zero_gap geometric_iff)
open DyadicRows (Band scaling addr entries entries_read entries_zero last_entries
  initialRows prefix_size Picks prev index row tape)
open ReverseExample (stretch)
variable {f g : (initial H).A}


open RealizeTapePointwise (Returns PosCross returns_pow exp_lt exp_le)
variable {a c x y₀ : ℕ}

open Proofs.III25 AppDyadicCritical AppFiniteSourceSupply
open RealizeLaverLimit (numeral_at lower_half_run)
variable {w : LTerm}
variable {z t : ℕ}

def Same (q d x y : ℕ) :=
  ∀ j < d, Base q d j x ↔ Base q d j y

theorem project_hit {v : LTerm} (b : z ≤ p) (h : actN (z+1) v i = x) (l : x ≤ z) :
    actN (p+1) v i = x := by
  rw [actN_project (N:=p+1) (Nat.succ_le_succ b)] at h
  exact (min_eq_iff.mp h).elim (fun o => (Nat.not_succ_le_self _ (o.1.trans_le l)).elim)
    (fun o => o.1)

theorem Range.before_any (h : Range q d n) (H : Leveled)
    (l : 2^(q+(d+d)) ≤ z) (s : Slice q d z x) :
    ∃ N, ∀ p > N, ∃ y, Slice q d p y ∧ y + 2^z < 2^p ∧ Same q d x y := by
  let w := shiftWord (x-1)
  let B := 2^(q+d)
  let r := actN (z+1) w (B-1)
  have room := h.room
  have start := h.inside.trans_le l
  have own : B < 2^(q+d+1) := pow_lt (Nat.lt_succ_self _)
  have lo : B < z := own.trans start
  have xz : evalL (z+1) w = x := numeral_at s.1 (s.2.1.le.trans (pow_le (Nat.le_succ _)))
  have u : AtBase w q d 1 := (base_at (start.trans (Nat.lt_succ_self z))).mp
    (by rw [xz];exact s.2.2.1)
  have roof : actN (z+1) w B = z := (cell lo.le).mpr (by rw [xz];exact s.2.2.2)
  have cut (i) (e : i < B) : actN (z+1) w i < z :=
    (actN_strict_active e ((actN_mono (z+1) w e.le).trans_lt
      (roof.trans_lt (Nat.lt_succ_self _)))).trans_eq roof
  have rlow : r < z := cut _ (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  have below (j) (v : j < d) : 2^(q+j) < B-1 := by
    have b := pow_le (show q+j+1 ≤ q+d by omega)
    rw [pow_succ] at b
    have a := pow_le (show 1 ≤ q+j by have := h.wide;omega)
    change 2 ≤ 2^(q+j) at a
    unfold B
    omega
  have i₁ := (h.image_iff H room (start.trans (Nat.lt_succ_self _)) u).mp
    (by rw [xz]; exact s.2.2.1)
  have above : 2^(q+d+1) < r := i₁.symm.trans_lt
    (actN_strict_active (below 1 room) (i₁.trans_lt (start.trans (Nat.lt_succ_self _))))
  obtain ⟨K,t⟩ := triple_above H rlow
  refine ⟨max K z,?_⟩
  intro p hi
  have zp := (le_max_right K z).trans_lt hi
  have v := zp.trans (Nat.lt_succ_self _)
  obtain ⟨g,c,m,e⟩ := (triple_iff (rlow.trans v) v (Nat.lt_succ_self _)).mp
    (t p ((le_max_left _ _).trans_lt hi))
  have wr : actN (p+1) w (B-1) = r := project_hit zp.le rfl rlow.le
  have wz := project_hit zp.le roof le_rfl
  have b : B-1 < r := (Nat.sub_le _ _).trans_lt (own.trans above)
  have y := (RealizeRowSolver.split_order wr wz c m e b lo rlow (Nat.lt_succ_self _)).1
  have a := above.trans_eq c.symm
  have o := own.trans a
  have roof' := actN_app (p+1) g w B
  rw [wz,e,actN_fix o] at roof'
  have u' := dot_base a u
  refine ⟨_,⟨(evalL_range _ _).1,Nat.lt_of_add_right_lt y,
    (base_at (start.trans v)).mpr u',(cell (lo.trans zp).le).mp roof'⟩,y,?_⟩
  intro j m
  have lt := (pow_lt (Nat.add_lt_add_left m q))
  have d₀ := cut _ lt
  have a₀ := ((h.toFrame.below m).trans_le l).trans (Nat.lt_succ_self _)
  have a₁ := ((h.toFrame.below m).trans_le l).trans v
  have j₀ : actN (p+1) w (2^(q+j)) = actN (z+1) w (2^(q+j)) := project_hit zp.le rfl d₀.le
  have j₁ := actN_app (p+1) g w (2^(q+j))
  have i₀ : actN (z+1) w (2^(q+j)) < r :=
    actN_strict_active (below j m) (d₀.trans (Nat.lt_succ_self _))
  rw [actN_fix (lt.trans o),j₀,actN_fix (i₀.trans_eq c.symm)] at j₁
  rw [←xz,h.image_iff H m a₀ u,h.image_iff H m a₁ u',j₁]

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.before_any
