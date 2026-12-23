import LogicUnity.CrossRepo.RealizeCompletionRaisedNecessary

/-!
# The residue forced by an optimal reply

An exact shift on a run of powers leaves the row numeral unchanged
at every intervening level. At the initial jump it is prescribed.
Thus even a single final optimal observation forces an entire string
of zero bits. The converse uses the known shift at the floor.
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

open RealizeTapePointwise (first_block)
variable {w : LTerm}

theorem block_step (z : actN N w 0 = 0) (c : sigN N w < 2^b)
    (s : actN N w (2^a) = 2^b) (e : actN N w (2^(a+1)) = 2^(b+1))
    (v : 2^(b+1) < N) : evalL (2^(b+1)) w = evalL (2^b) w := by
  have l : 2^(a+1) < N := lt_of_not_ge fun g => (e.trans_lt v).ne (actN_sat g _)
  obtain ⟨g,_,u,r⟩ := (triple_iff ((Nat.two_pow_pos _).trans l)
    ((pow_lt (Nat.lt_succ_self a)).trans l) l).mp (jump_pow a)
  have k := actN_app N w g 0
  have j := actN_app N w g (2^a)
  rw [z,u,s] at k
  rw [s,r,e] at j
  rw [pow_succ _ b,Nat.mul_comm] at v j ⊢
  exact first_block k j v c

theorem block_constant (z : actN N w 0 = 0) (c : sigN N w < 2^b)
    (s : ∀ j ≤ i, actN N w (2^(a+j)) = 2^(b+j)) (v : 2^(b+i) < N) :
    evalL (2^(b+i)) w = evalL (2^b) w := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := pow_le (Nat.le_add_right b i)
    have e := block_step z (c.trans_le h) (s i (Nat.le_succ _)) (s _ le_rfl) v
    exact e.trans (ih (fun j l => s j (Nat.le_succ_of_le l))
      ((pow_lt (Nat.lt_succ_self (b+i))).trans v))

def AtBase (w : LTerm) (q d i : ℕ) :=
  evalL (2^(q+d+i)+1) w + 2^(2^q) = 2^(2^(q+d))

theorem Holds.residue (h : Holds H q d n (term (initial H) (root H) w))
    (a : Frame q d)
    (r : (initial H).act (term (initial H) (root H) w) (2^(q+i)) = 2^(q+d+i)) :
    AtBase w q d i := by
  let M := 2^(q+d+i)+1
  have l := pow_lt (show q < q+d by have := a.room;omega)
  have b : 2^(q+d) < M := Nat.lt_succ_of_le (pow_le (Nat.le_add_right _ _))
  have v : 2^(q+d+i) < M := Nat.lt_succ_self _
  have c := (finite_critical H (l.trans b) (w:=w)).mpr h.1.choose_spec
  have s (j : ℕ) (u : j ≤ i) : actN M w (2^(q+j)) = 2^(q+d+j) := by
    have t : 2^(q+d+j) < M := (pow_le (Nat.add_le_add_left u _)).trans_lt v
    exact (finite_image H ((pow_le (show q+j ≤ q+d+j by omega)).trans t.le) t).mpr
      (fill h.zero h.first r u)
  have z := actN_fix ((Nat.two_pow_pos _).trans_eq c.symm)
  have e := block_constant z (c.trans_lt l) s v
  have g : actN M w (2^q) = 2^(q+d) := s 0 (Nat.zero_le _)
  rw [AtBase,RealizeTapePointwise.unchanged
    ((c.trans_lt l).trans_le (pow_le (Nat.le_add_right _ _))) (s _ le_rfl) v,e,
    ←RealizeTapePointwise.unchanged (c.trans_lt l) g b]
  exact RealizeRowSolver.residue_at_jump c g l b

theorem Range.floor (h : Range q d n) : Range q d (d+d) :=
  ⟨h.toFrame,le_rfl,by have := h.top;have := h.bottom;omega⟩

theorem Range.residue_iff (h : Range q d n) (H : Leveled) (v : i < d) :
    Hit H q d n i ↔ AtBase (selected q d n) q d i := by
  refine ⟨(h.winner_ok H).residue h.toFrame,fun u => ?_⟩
  have g := h.floor.winner_ok H
  have ri := g.twice h.toFrame (by omega) i v
  have t := g.residue h.toFrame ri
  have eq := Nat.add_right_cancel (u.trans t.symm)
  have e := (RoadWitnessRigid.same_residue eq).2 (2^(q+i))
  have b := pow_le (show q+i ≤ q+d+i by omega)
  have r := finite_image H (b.trans (Nat.le_succ _)) (Nat.lt_succ_self (2^(q+d+i)))
    (w:=selected q d (d+d))
  exact (finite_image H (b.trans (Nat.le_succ _)) (Nat.lt_succ_self (2^(q+d+i)))).mp
    (e.trans (r.mpr ri))

theorem Range.pass_iff_residue (h : Range q d n) (H : Leveled) (p : Picks d (i::L)) :
    Pass H q d n (i::L) ↔ AtBase (selected q d n) q d i :=
  (h.head H p).trans (h.residue_iff H (p.2 _ (by simp)).2)

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.pass_iff_residue
