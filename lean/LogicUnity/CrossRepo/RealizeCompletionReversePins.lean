import LogicUnity.CrossRepo.RealizeCompletionReverseWords

/-!
# Raising both terminal actions to an arbitrary common high roof

Only three dyadic pins of each finite witness are needed. Retain
their images while moving the image of 2^60. No critical sequence
beyond the finite agreements has to be evaluated.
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

namespace ReverseExample
variable {Q : Pat} {i j m n b e p y q d N : ℕ} {r : Row × ℕ}

open AppFiniteCriticalAction RealizeFiniteOrbits
open RealizeRowSolver (witness)
open RealizeTapePointwise (jump_tower triple_iff pow_lt pow_le full_growth jump_pow Least)
open DyadicTests (admitted_snoc values values_min values_size values_pow last_values
  beginTape begin_length mark_eq)

variable {F : ℕ → ℕ} {L : List ℕ}

open RealizeTapePointwise (Scale minimum_position zero_gap)
open DyadicRows (scaling)

variable {f : (initial H).A}

structure Sends (H : Leveled) (p : ℕ) (f : (initial H).A) : Prop where
  crit : (initial H).crit f = 2^p
  at_first : (initial H).act f (2^p) = 2^60
  at_second : (initial H).act f (2^(p+1)) = 2^61
  at_third : (initial H).act f (2^(p+2)) = 2^62

theorem sends (H : Leveled) (l : p ≤ 56) (d : ∃ w, Moves p 60 w) :
    ∃ f, Sends H p f := by
  obtain ⟨w,c,t⟩ := d
  have b (i) (h : i ≤ 64) : 2^i < cap := Nat.lt_succ_of_le (pow_le h)
  refine ⟨term (initial H) (root H) w,(finite_critical H (b p (by omega))).mp c,?_,?_,?_⟩
  · exact (finite_image H (b p (by omega)).le (b 60 (by decide))).mp (t 0 (by decide))
  · exact (finite_image H (b (p+1) (by omega)).le (b 61 (by decide))).mp (t 1 (by decide))
  · exact (finite_image H (b (p+2) (by omega)).le (b 62 (by decide))).mp (t 2 (by decide))

def Acts (H : Leveled) (p y : ℕ) (f : (initial H).A) :=
  RowActs (initial H) f [2^p,2^(p+1),2^60,2^61,y] 2

theorem Sends.row (d : Sends H p f) (h : (initial H).act f (2^60) = y) : Acts H p y f := by
  refine ⟨⟨by simp,d.crit⟩,fun i l => ?_⟩
  change i+2 < 5 at l
  have t : i ≤ 2 := by omega
  interval_cases i
  · exact d.at_first
  · exact d.at_second
  · exact h

theorem Sends.raise (d : Sends H p f) (l : p ≤ 56) (u : (initial H).act f (2^60) < y) :
    ∃ g, Acts H p y g ∧ (initial H).act g (2^(p+2)) = 2^62 := by
  let A := initial H
  have eq : 2^61 < A.act f (2^60) :=
    d.at_second.symm.trans_lt (A.act_strictMono f (pow_lt (by omega)))
  obtain ⟨v,c,t⟩ := jump H u
  let w := term A (root H) v
  have z : 2^60 < A.crit w := ((pow_lt (by decide : 60 < 61)).trans eq).trans_eq c.symm
  have a (i) (h : i < 60) : A.act (A.app w f) (2^i) = A.act f (2^i) :=
    (app_fixed ((pow_lt h).trans z) f).trans
      (A.crit_fix w _ ((A.act_strictMono f (pow_lt h)).trans_eq c.symm))
  have s : Sends H p (A.app w f) :=
    ⟨by rw [A.crit_app,d.crit];exact A.crit_fix _ _ ((pow_lt (by omega)).trans z),
      (a _ (by omega)).trans d.at_first,(a _ (by omega)).trans d.at_second,
      (a _ (by omega)).trans d.at_third⟩
  exact ⟨_,s.row ((app_fixed z f).trans t),s.at_third⟩

theorem common_roofs (H : Leveled) :
    ∃ n, ∀ y > n, 2^61 < y ∧ (∃ g, Acts H 48 y g) ∧
      ∃ f, Acts H 56 y f ∧ (initial H).act f (2^58) = 2^62 := by
  obtain ⟨v,a⟩ := sends H (by decide : 48 ≤ 56) lower
  obtain ⟨w,b⟩ := sends H (by decide : 56 ≤ 56) upper
  refine ⟨max (2^61) (max ((initial H).act v (2^60)) ((initial H).act w (2^60))),?_⟩
  intro y t
  obtain ⟨z,t'⟩ := max_lt_iff.mp t
  obtain ⟨v₀,w₀⟩ := max_lt_iff.mp t'
  obtain ⟨g,h,_⟩ := a.raise (by decide) v₀
  exact ⟨z,⟨g,h⟩,b.raise (by decide) w₀⟩

end ReverseExample
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.ReverseExample.common_roofs
