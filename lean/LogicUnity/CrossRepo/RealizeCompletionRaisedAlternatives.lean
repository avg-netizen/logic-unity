import LogicUnity.CrossRepo.RealizeCompletionRaisedLayout

/-!
# An arbitrarily long run of larger singleton replies on a least chart

The active row, old input, and final endpoint remain fixed for the
whole run. For each alternative there is a matching numeral earlier
than the whole interval translated from that alternative endpoint.
Only the ideal completion belongs to the target front.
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

theorem Range.ask_one (h : Range q d n) (a : 2 ≤ i) (b : i < d) :
    ask (whole q d n [i]) (index q d) = [addr q i] := by
  have u := singleton a b
  rw [ask,whole,(h.toFrame.active u (by simp)).requests_eq
    (List.prefix_append (tape q d [i]) [post q d n]),h.toFrame.request u]
  rfl

def Alternative (H : Leveled) (q d n i m : ℕ) :=
  ∃ x, Fits q d n x ∧ x + 2^(2^(q+m)) < 2^(2^(q+n)) ∧
    answers H q d n [i] x = [2^(q+m)] ∧
    Admitted (target (whole q d n [i]) (index q d)) (result H q d n [i] x) ∧
    ¬ Good H q d n [i] x

theorem Range.alternative (h : Range q d n) (H : Leveled)
    (a : 2 ≤ i) (b : i < d) (v : d+d ≤ m) (u : m < n)
    (e : Triple (2^(q+d+i)) (2^(q+m)) (2^(q+n))) : Alternative H q d n i m := by
  obtain ⟨x,l,j,o,y⟩ := h.split H (pow_le (Nat.add_le_add_left v q))
    (pow_lt (Nat.add_lt_add_left u q)) a b e
  have p := h.good H l (singleton a b) (by simp)
  refine ⟨x,l,j,?_,p.1,fun g => o.2 (p.2.mp g i (by simp))⟩
  rw [answers,answerAt,h.ask_one a b]
  simp only [List.map_cons,List.map_nil,addr,h.get (show q+i ≤ index q d by unfold index;omega)]
  exact congrArg (fun z => [z]) ((finite_image H
    ((pow_le (show q+i ≤ q+n by omega)).trans (Nat.le_succ _))
    (Nat.lt_succ_of_le (pow_le (Nat.add_le_add_left u.le q)))).mp y)

theorem Alternative.feasible (x : Alternative H q d n i m)
    (h : Range q d n) (s : Step (whole q d n [i]) (index q d)) :
    s.Feasible H (input q d n) [2^(q+m)] := by
  obtain ⟨_,l,_,r,_⟩ := x
  rw [←r]
  exact h.accepted H l s

theorem many (H : Leveled) (d M : ℕ) :
    ∃ N, ∀ n > N, M < n ∧ ∀ q, Range q d n → ∀ i, 2 ≤ i → i < d →
      ∀ m, d+d ≤ m → m ≤ M → Alternative H q d n i m := by
  let R (m n : ℕ) := d+d ≤ m → m < n ∧ ∀ q, Range q d n → ∀ i < d,
    Triple (2^(q+d+i)) (2^(q+m)) (2^(q+n))
  have one (m) (_ : m < M+1) : ∃ N, ∀ n > N, R m n := by
    by_cases e : d+d ≤ m
    · obtain ⟨N,t⟩ := high_cross H e
      exact ⟨N,fun n l _ => t n l⟩
    exact ⟨0,fun _ _ h => (e h).elim⟩
  obtain ⟨N,e⟩ := DyadicTests.eventually_all (M+1) one
  refine ⟨max N M,?_⟩
  intro n t
  refine ⟨(le_max_right _ _).trans_lt t,?_⟩
  intro q h i a b m l g
  obtain ⟨v,k⟩ := e n ((le_max_left _ _).trans_lt t) m (Nat.lt_succ_of_le g) l
  exact h.alternative H a b l v (k _ h i b)

theorem chain (H : Leveled) (K : ℕ) :
    ∃ q n, Range q 4 n ∧ Step (whole q 4 n [3]) (index q 4) ∧
      input q 4 n ∈ RoadmapFront.front H (whole q 4 n [3]) ∧
      ∀ j < K, Alternative H q 4 n 3 (8+j) := by
  obtain ⟨N,e⟩ := many H 4 (8+K)
  obtain ⟨l,g⟩ := e (N+1) (Nat.lt_succ_self _)
  let q := 2^(N+2)
  have u : N+2 < q := Nat.lt_two_pow_self
  have h : Range q 4 (N+1) :=
    ⟨⟨by decide,by omega,⟨N+2,rfl⟩,⟨2,rfl⟩⟩,by omega,u⟩
  exact ⟨q,_,h,h.step H (singleton (by decide) (by decide)) (by simp),h.front H _,
    fun j r => g q h 3 (by decide) (by decide) (8+j) (by omega) (by omega)⟩

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.many
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.chain
