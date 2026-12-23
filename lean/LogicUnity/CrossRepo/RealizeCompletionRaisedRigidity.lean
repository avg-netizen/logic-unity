import LogicUnity.CrossRepo.RealizeCompletionRaisedBound

/-!
# Agreement from a bound on the remaining length

Let d be the dyadic exponent interval and m a power of two at most d.
If the final image is less than 2^(2m) times the least one, then
every exponent through d-m has its least possible image. The
argument subdivides only on the right after each forced midpoint.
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

variable {a : ℕ}

theorem block (z : (initial H).act f 0 = 0) (e : (initial H).act f (2^a) = 2^b)
    (d₀ : 2^k ∣ a) (d₁ : 2^k ∣ b) (w : (initial H).act f (2^(a+2^k)) = 2^n)
    (u : n < b+2^k+2^(j+1)) (t : i+2^j ≤ 2^k) :
    (initial H).act f (2^(a+i)) = 2^(b+i) := by
  induction k generalizing a b i with
  | zero =>
    have := Nat.two_pow_pos j
    rw [pow_zero] at t
    rw [show i = 0 by omega];exact e
  | succ k ih =>
    by_cases c : k < j
    · have := pow_le c
      rw [show i = 0 by omega];exact e
    have v := pow_le (Nat.succ_le_succ (not_lt.mp c))
    have me := midpoint z e d₀ d₁ w (by rw [pow_succ _ (k+1)];omega)
    rcases le_or_gt i (2^k) with l|l
    · exact fill z e me l
    have p := pow_dvd_pow 2 (Nat.le_succ k)
    have y₀ := dvd_add (p.trans d₀) (dvd_refl (2^k))
    have y₁ := dvd_add (p.trans d₁) (dvd_refl (2^k))
    rw [pow_succ _ k] at w u t
    have g := ih (i:=i-2^k) me y₀ y₁ (by rw [show a+2^k+2^k = a+2^k*2 by omega];exact w)
      (by omega) (by omega)
    rwa [show a+2^k+(i-2^k) = a+i by omega,show b+2^k+(i-2^k) = b+i by omega] at g

theorem Holds.zero (h : Holds H q d n f) : (initial H).act f 0 = 0 := by
  have c : (initial H).crit f = 2^q := h.1.choose_spec
  exact (initial H).crit_fix f _ ((Nat.two_pow_pos _).trans_eq c.symm)

theorem Holds.first (h : Holds H q d n f) : (initial H).act f (2^q) = 2^(q+d) :=
  h.2 0 (by simp [pins])

theorem Holds.endpt (h : Holds H q d n f) : (initial H).act f (2^(q+d)) = 2^(q+n) :=
  h.2 2 (by simp [pins])

theorem Holds.lower (h : Holds H q d n f) (i : ℕ) :
    2^(q+d+i) ≤ (initial H).act f (2^(q+i)) := growth h.zero h.first i

theorem Frame.divides (h : Frame q d) : d ∣ q := by
  obtain ⟨a,e⟩ := h.base
  obtain ⟨b,t⟩ := h.gap
  have l : d ≤ q := by have := h.wide;omega
  rw [e,t] at l ⊢
  exact pow_dvd_pow 2 (RealizeTapePointwise.exp_le l)

theorem Holds.protected (h : Holds H q d n f) (r : Frame q d)
    (u : n < d+d+2^(j+1)) (t : i+2^j ≤ d) :
    (initial H).act f (2^(q+i)) = 2^(q+d+i) := by
  obtain ⟨k,rfl⟩ := r.gap
  exact block h.zero h.first r.divides (dvd_add r.divides (dvd_refl _)) h.endpt (by omega) t

theorem Holds.twice (h : Holds H q d n f) (r : Frame q d) (u : n ≤ d+d+1) :
    Tight H q d f := by
  intro i l
  exact h.protected (j:=0) r (by norm_num;omega) l

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.block
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Holds.protected
