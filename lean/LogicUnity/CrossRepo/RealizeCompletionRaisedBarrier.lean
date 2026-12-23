import LogicUnity.CrossRepo.RealizeCompletionRaisedCriterion
import LogicUnity.CrossRepo.RealizeTapePointwisePositiveCut

/-!
# Exact images before a dyadic endpoint with slack

Transport the input return chain along the action. Crossing the expected
output endpoint before the last point gives a positive crossing. Ending
between half that endpoint and the endpoint at the penultimate power
instead gives the strict over-half obstruction. Both routes force the
image of the last point up to the output return bound.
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


open RealizeTapePointwise (Returns PosCross)
variable {a c x y₀ : ℕ}

theorem transported_cross (h : Returns x c)
    (l : 0 < (initial H).act f c) (u : (initial H).act f c < y)
    (w : y ≤ (initial H).act f (x-1)) : PosCross y ((initial H).act f x) := by
  induction h with
  | last => rw [Nat.add_sub_cancel] at w;exact (u.not_ge w).elim
  | @step c b x g t r ih =>
    rcases lt_or_ge ((initial H).act f b) y with e|e
    · exact ih (l.trans ((initial H).act_strictMono f g)) e w
    exact ⟨_,l,u,_,e,(initial H).act_strictMono f r.lt,carry_triple t f⟩

theorem before_end (h : Returns (2^(a+1)) c) (r : Returns (2^(p+n)) (2^p))
    (z : (initial H).act f 0 = 0)
    (l : 0 < (initial H).act f c) (u : (initial H).act f c < 2^(p+n))
    (b : (initial H).act f (2^(a+1)) < 2^(p+n+n)) :
    2 * (initial H).act f (2^a) ≤ 2^(p+n) := by
  have m := pow_lt (Nat.lt_succ_self a)
  have g : (initial H).act f (2^a) < 2^(p+n) := by
    by_contra! w
    have t := transported_cross h l u
      (w.trans ((initial H).act_strictMono f |>.monotone (Nat.le_sub_one_of_lt m)))
    exact b.not_ge (t.band r)
  have t := carry_triple (jump_pow a) f
  rw [z] at t
  exact le_of_not_gt fun w => b.asymm (t.over ((initial H).act_strictMono f m) r g w)

theorem agreement (r : Returns (2^(p+n)) (2^p))
    (h : Returns (2^(a+m)) (2^a)) (e : b+m = p+n)
    (z : (initial H).act f 0 = 0)
    (start : (initial H).act f (2^a) = 2^b)
    (roof : (initial H).act f (2^(a+m)) < 2^(p+n+n)) (v : i < m) :
    (initial H).act f (2^(a+i)) = 2^(b+i) := by
  cases m with
  | zero => omega
  | succ m =>
    have l := (Nat.two_pow_pos _).trans_eq start.symm
    have u := start.trans_lt (pow_lt (show b < p+n by omega))
    have t := before_end (a:=a+m) h r z l u roof
    rw [←e,←Nat.add_assoc,pow_succ,Nat.mul_comm (2^(b+m))] at t
    exact fill z start (le_antisymm (Nat.le_of_mul_le_mul_left t (by decide)) (growth z start m))
      (Nat.le_of_lt_succ v)

theorem Frame.aligned (h : Frame q d) : d+d ∣ q := by
  obtain ⟨a,u⟩ := h.base
  obtain ⟨b,w⟩ := h.gap
  have v := h.wide
  rw [u,w,←Nat.mul_two,←pow_succ] at v ⊢
  exact pow_dvd_pow 2 (RealizeTapePointwise.exp_le v)

theorem Holds.four (h : Holds H q d n f) (a : Frame q d) (u : n < d+d+(d+d)) :
    Tight H q d f := by
  have r : Returns (2^(q+(d+d))) (2^q) := by
    have t := a.aligned
    obtain ⟨k,e⟩ := a.gap
    rw [e,←Nat.mul_two,←pow_succ] at t ⊢
    exact (Scale.divides t).returns
  have v : Returns (2^(q+d)) (2^q) := by
    have t := a.divides
    obtain ⟨k,e⟩ := a.gap
    rw [e] at t ⊢
    exact (Scale.divides t).returns
  exact fun _ l => agreement r v (Nat.add_assoc q d d) h.zero h.first
    (h.endpt.trans_lt (pow_lt (by omega))) l

theorem Range.four (h : Range q d n) (H : Leveled) (u : n < d+d+(d+d)) :
    Every H q d n := by
  intro L p z
  exact (h.all_hits H p z).mpr fun i m =>
    (h.winner_ok H).four h.toFrame u i (p.2 i m).2

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.agreement
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.four
