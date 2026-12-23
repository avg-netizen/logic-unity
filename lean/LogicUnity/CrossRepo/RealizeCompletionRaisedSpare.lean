import LogicUnity.CrossRepo.RealizeCompletionRaisedEarly

/-!
# Scaling a spare point after the last requested power

Split before scaling the parameters. The threshold then depends
only on d and the old endpoint exponent m. It is uniform in the
later choice of q needed to force the raised least chart.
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

theorem old_word (H : Leveled) (s : ∃ k : ℕ, d = 2^k) (l : d+d ≤ m) :
    ∃ w, let f := term (initial H) (root H) w
      (initial H).crit f = 1 ∧ (∀ i < d, (initial H).act f (2^i) = 2^(d+i)) ∧
      (initial H).act f (2^d) = 2^m := by
  let A := initial H
  obtain ⟨w,c,t⟩ := actual_scaling H s
  rcases l.eq_or_lt with rfl|l
  · exact ⟨w,c,fun i r => t i r.le,t d le_rfl⟩
  obtain ⟨v,u,g⟩ := jump H (pow_lt l)
  let f := term A (root H) w
  let G := term A (root H) v
  obtain ⟨j,h⟩ := s
  have b : 0 < d := h.symm ▸ Nat.two_pow_pos j
  have r : 2^d < A.crit G := (pow_lt (by omega)).trans_eq u.symm
  have e : A.crit (A.app G f) = 1 := by
    rw [A.crit_app,c];exact A.crit_fix G _ (lt_of_le_of_lt (Nat.two_pow_pos d) r)
  have p (i : ℕ) (a : i < d) : A.act (A.app G f) (2^i) = 2^(d+i) := by
    rw [app_fixed ((pow_lt a).trans r) f,t i a.le]
    exact A.crit_fix G _ ((pow_lt (Nat.add_lt_add_left a d)).trans_eq u.symm)
  exact ⟨.dot v w,e,p,(app_fixed r f).trans (by rw [t d le_rfl];exact g)⟩

theorem high_tight (H : Leveled) (s : ∃ k : ℕ, d = 2^k) (a : 2 ≤ d) (l : d+d ≤ m) :
    ∃ N, ∀ n > N, m < n ∧ ∀ q, Range q d n →
      ∃ x, Fits q d n x ∧ x + 2^(2^(q+m)) < 2^(2^(q+n)) ∧ ∀ i < d, Base q d i x := by
  let A := initial H
  obtain ⟨w,c,t,e⟩ := old_word H s l
  let f := term A (root H) w
  let X := 2^d-1
  have b : X < 2^d := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have prior (i) (v : i < d) : 2^i < X := by
    have k := pow_le (show d-1+1 ≤ d by omega)
    have j := pow_le (show i ≤ d-1 by omega)
    have y : 2 ≤ 2^(d-1) := pow_le (show 1 ≤ d-1 by omega)
    rw [pow_succ] at k
    unfold X
    omega
  have z : A.act f X < 2^m := (A.act_strictMono f b).trans_eq e
  obtain ⟨K,u⟩ := triple_above H z
  refine ⟨max K m,?_⟩
  intro n g
  have mn := (le_max_right K m).trans_lt g
  refine ⟨mn,?_⟩
  intro q h
  obtain ⟨v,_,r⟩ := actual_scaling H h.base
  let G := term A (root H) v
  have nq := h.top
  have pv (i) (l : i ≤ d) : A.act G (2^i) = 2^(q+i) := r i (by omega)
  have pk : A.crit (A.app G f) = 2^q := by
    rw [A.crit_app,c];exact pv 0 (Nat.zero_le _)
  have pi (i) (o : i < d) : A.act G (A.act f (2^i)) = 2^(q+d+i) := by
    rw [t i o,r (d+i) (by omega),Nat.add_assoc]
  have pt : Tight H q d (A.app G f) := by
    intro i o
    rw [←pv i o.le,A.act_app];exact pi i o
  have pe : A.act (A.app G f) (2^(q+d)) = 2^(q+m) := by
    rw [←pv d le_rfl,A.act_app,e,r m (by omega)]
  have pm := A.act_app G f X
  have pl := (A.act_strictMono G b).trans_eq (pv _ le_rfl)
  have high (i) (o : i < d) : 2^(q+d+i) < A.act G (A.act f X) :=
    (pi i o).symm.trans_lt (A.act_strictMono G (A.act_strictMono f (prior i o)))
  have tri := carry_triple (u (2^n) (((le_max_left K m).trans_lt g).trans Nat.lt_two_pow_self)) G
  rw [r m (by omega),r n (by omega)] at tri
  exact h.early H (.dot v w) pk pt pe pm pl high (pow_lt (Nat.add_lt_add_left mn q)) tri

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.high_tight
