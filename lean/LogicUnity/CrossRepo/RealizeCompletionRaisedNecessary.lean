import LogicUnity.CrossRepo.RealizeCompletionRaisedCrossing

/-!
# A necessary triple test for an oversized reply

At a crossing of a dyadic cut, the critical point can be rounded
down to any enclosing aligned block start. Below the next fourth-power
bound the middle of the crossing is then the cut itself.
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

theorem Cross.round (v : Cross (2^a) (2^(a+d)) y)
    (g : ∃ k : ℕ, d = 2^k) (s : d ∣ a) :
    ∃ x, 2^(a+d) ≤ x ∧ x < y ∧ Triple (2^a) x y := by
  obtain ⟨k,rfl⟩ := g
  obtain ⟨c,w,h,x,m,z,t⟩ := v
  have b := (Nat.two_pow_pos _).trans_le w
  have l : 2^c.log2 ≤ c := Nat.log2_self_le b.ne'
  have u : c < 2^(c.log2+1) := Nat.lt_log2_self
  have r := exp_lt (l.trans_lt h)
  have e : a ≤ c.log2 := Nat.le_of_lt_succ (exp_lt (w.trans_lt u))
  have p := (pow_le r).trans m
  rw [pow_succ,Nat.mul_two] at p u
  have j := t.back_interval (dvd_refl _) l u p z
  exact ⟨x,m,z,j.back_exp s e r m z⟩

theorem Cross.at_cut (v : Cross (2^a) (2^(a+d)) y) (g : ∃ k : ℕ, d = 2^k)
    (s : d ∣ a) (l : p ≤ a) (u : a < p+2^j)
    (t : p+2^j = a+d) (r : 2^(j+1) ∣ p) (o : 0 < j)
    (b : y < 2^(p+2^(j+2))) :
    Triple (2^a) (2^(a+d)) y := by
  obtain ⟨x,h,e,m⟩ := v.round g s
  rcases h.eq_or_lt with h|h
  · rwa [h]
  rw [←t] at h
  have w := m.back_exp ((pow_dvd_pow 2 (Nat.le_succ j)).trans r) l u h.le e
  exact (b.not_ge (w.sharp_price e r o h).1).elim

def Fork (q d n : ℕ) := Triple (2^(q+d)) (2^(q+(d+d))) (2^(q+n))

theorem Range.fork (h : Range q d n) (w : Holds H q d n f) (v : ¬Tight H q d f)
    (u : n < 8*d) : Fork q d n := by
  have a : 4*d ≤ n := le_of_not_gt fun l => v (w.four h.toFrame (by omega))
  have g := w.cross h.toFrame v
  have r := h.top
  have t : d ∣ q+d := dvd_add h.divides (dvd_refl _)
  obtain ⟨k,e⟩ := h.gap
  have z : 2^(k+1) = d+d := by rw [pow_succ,←e,Nat.mul_two]
  have b : 2^(k+1+1) ∣ q := by
    obtain ⟨j,l⟩ := h.base
    rw [l]
    exact pow_dvd_pow 2 (exp_le (by rw [pow_succ,z,←l];omega))
  rw [←Nat.add_assoc] at g
  unfold Fork
  rw [←Nat.add_assoc]
  apply g.at_cut (p:=q) h.gap t (Nat.le_add_right ..) (by rw [z];have := h.room;omega)
    (by rw [z];omega) b (Nat.zero_lt_succ k)
  exact pow_lt (by rw [pow_succ _ (k+1+1),pow_succ _ (k+1),z];omega)

theorem Range.no_fork (h : Range q d n) (H : Leveled)
    (u : n < 8*d) (t : ¬ Fork q d n) : Every H q d n := by
  have g : Tight H q d (winner H q d n) :=
    by_contra fun v => t (h.fork (h.winner_ok H) v u)
  intro L p z
  exact (h.all_hits H p z).mpr fun i m => g i (p.2 i m).2

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Cross.at_cut
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.no_fork
