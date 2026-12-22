import LogicUnity.CrossRepo.RealizeCompletionDyadicWords
import LogicUnity.CrossRepo.RealizeCompletionForceReverse

/-!
# Two ways to send a pair of adjacent powers to the same pair

The larger source exponents are 56 and 57. The smaller ones are
48 and 49. Both actions will send their pair to exponents 60 and
61. We control one further image in the larger case. All these
finite agreements are witnessed below the same cap.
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

def cap := 2^64+1

def Moves (a b : ℕ) (f : LTerm) : Prop :=
  sigN cap f = 2^a ∧ ∀ i ≤ 2, actN cap f (2^(a+i)) = 2^(b+i)

variable {f g : LTerm}

theorem shifted_moves (d : 2^n ∣ p) (e : 2 ≤ m) (l : m+2 ≤ 2^n)
    (u : p+2^n ≤ 64) (r : m+m ≤ 64) (s : ∃ i : ℕ, m = 2^i) : ∃ f, Moves p (p+m) f := by
  have b (j) (v : j ≤ 64) : 2^j < cap := Nat.lt_succ_of_le (pow_le v)
  obtain ⟨f,a⟩ := (Scale.divides d) _ (b _ u)
  obtain ⟨g,c,h⟩ := scaling s (b _ r)
  have t : actN cap f 1 = 2^p := a 0 (Nat.zero_le _)
  refine ⟨.dot f g,by rw [sigN_app,c,t],?_⟩
  intro i v
  have r := Nat.two_pow_pos n
  rw [←a i (by omega),actN_app,h i (by omega),a (m+i) (by omega),Nat.add_assoc]

theorem Moves.compose (l : p < q) (u : q ≤ 64) (x : Moves p q f) (y : Moves q b g) :
    ∃ w, Moves p b w := by
  have c := x.1
  have d := y.1
  have r := pow_lt l
  have v : 2^q < cap := Nat.lt_succ_of_le (pow_le u)
  obtain ⟨w,h⟩ := AppFiniteSourceSupply.exact_composite cap g f
  refine ⟨w,?_,?_⟩
  · rcases lt_trichotomy (sigN cap w) (2^p) with e|e|e
    · have m := actN_moves (e.trans (r.trans v))
      rw [h _ (by omega),actN_fix (e.trans_eq c.symm),
        actN_fix ((e.trans r).trans_eq d.symm)] at m
      exact m.false.elim
    · exact e
    have t : actN cap w (2^p) = 2^p := actN_fix e
    have z : actN cap f (2^p) = 2^q := x.2 0 (by decide)
    rw [h _ (by omega),z] at t
    have k := actN_moves (a:=g) (N:=cap) (d.trans_lt v)
    rw [d] at k
    omega
  intro i t
  have a := (x.2 i t)
  have ib : 2^(p+i) ≤ cap := by
    by_contra! w'
    have l := actN_sat w'.le f
    rw [l] at a
    have pow := pow_le (show p+i ≤ q+i by omega)
    omega
  rw [h _ ib,a,y.2 i t]

theorem upper : ∃ f, Moves 56 60 f :=
  shifted_moves (n:=3) (p:=56) (m:=4) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨2,rfl⟩

theorem lower : ∃ f, Moves 48 60 f := by
  obtain ⟨f,h⟩ := shifted_moves (n:=4) (p:=48) (m:=8)
    (by decide) (by decide) (by decide) (by decide) (by decide) ⟨3,rfl⟩
  obtain ⟨g,w⟩ := upper
  exact Moves.compose (by decide : 48 < 56) (by decide) h w

end ReverseExample
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.ReverseExample.upper
#print axioms LogicUnity.CrossRepo.RealizeCompletion.ReverseExample.lower
