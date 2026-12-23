import LogicUnity.CrossRepo.RealizeCompletionRaisedBarrier

/-!
# Keeping the start and middle of the forced crossing

When the last interior power is too high, there is a crossing with
critical point at least the first prescribed image. Even an image
strictly between the last ideal reply and the cut produces such a
crossing, in that case at a strictly lower endpoint.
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

def Cross (b y z : ℕ) :=
  ∃ c, b ≤ c ∧ c < y ∧ ∃ x, y ≤ x ∧ x < z ∧ Triple c x z

theorem Cross.raise (t : Cross b y n) (v : n ≤ m) : Cross b y m := by
  obtain ⟨c,l,u,x,r,s,w⟩ := t
  exact ⟨c,l,u,x,r,s.trans_le v,w.raise (u.trans_le r) s v⟩

theorem Cross.lower (t : Cross b y n) (v : a ≤ b) : Cross a y n := by
  obtain ⟨c,l,u,w⟩ := t
  exact ⟨c,v.trans l,u,w⟩

theorem cross_from (h : Returns x c)
    (u : (initial H).act f c < y) (w : y ≤ (initial H).act f (x-1)) :
    Cross ((initial H).act f c) y ((initial H).act f x) := by
  induction h with
  | last => rw [Nat.add_sub_cancel] at w;exact (u.not_ge w).elim
  | @step c b x g t r ih =>
    rcases lt_or_ge ((initial H).act f b) y with e|e
    · exact (ih e w).lower ((initial H).act_strictMono f g).le
    exact ⟨_,le_rfl,u,_,e,(initial H).act_strictMono f r.lt,carry_triple t f⟩

theorem over_cross (H : Leveled) (h : Triple 0 x y)
    (l : 2^a < x) (u : x < 2^(a+1)) :
    ∃ z < y, Cross x (2^(a+1)) z := by
  let A := initial H
  obtain ⟨f,t⟩ := (actual_triple H).mp h
  have e : A.act f 0 = x := t.2 0 (by simp)
  have r : A.act f x = y := t.2 1 (by simp)
  have inc (i : ℕ) : x+i ≤ A.act f i := by
    induction i with
    | zero => exact e.ge
    | succ i ih => exact ih.trans_lt (A.act_strictMono f (Nat.lt_succ_self i))
  refine ⟨_,(A.act_strictMono f l).trans_eq r,?_⟩
  rw [←e]
  apply cross_from (returns_pow a) (e.trans_lt u)
  exact le_trans (by rw [pow_succ];omega) (inc _)

theorem end_cross (h : Returns (2^(a+1)) c)
    (z : (initial H).act f 0 = 0)
    (u : (initial H).act f c ≤ 2^b)
    (w : 2^b < (initial H).act f (2^a)) :
    Cross ((initial H).act f c) (2^(b+1)) ((initial H).act f (2^(a+1))) := by
  rcases lt_or_ge ((initial H).act f (2^a)) (2^(b+1)) with v|v
  · have t := carry_triple (jump_pow a) f
    rw [z] at t
    obtain ⟨_,s,r⟩ := over_cross H t w v
    exact (r.raise s.le).lower (u.trans w.le)
  exact cross_from h (u.trans_lt (pow_lt (Nat.lt_succ_self b)))
    (v.trans (((initial H).act_strictMono f).monotone
      (Nat.le_sub_one_of_lt (pow_lt (Nat.lt_succ_self a)))))

theorem Frame.source (h : Frame q d) : Returns (2^(q+d)) (2^q) := by
  have t := h.divides
  obtain ⟨k,e⟩ := h.gap
  rw [e] at t ⊢
  exact (Scale.divides t).returns

theorem Holds.cross (h : Holds H q d n f) (r : Frame q d) (v : ¬ Tight H q d f) :
    Cross (2^(q+d)) (2^(q+(d+d))) (2^(q+n)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by have := r.room;omega)
  have u := growth h.zero h.first m
  have w := u.eq_or_lt.resolve_left (fun e =>
    v fun j l => fill h.zero h.first e.symm (Nat.le_of_lt_succ l))
  have g := end_cross (a:=q+m) r.source h.zero
    (h.first.trans_le (pow_le (Nat.le_add_right _ m))) w
  rw [h.first,show q+(m+1)+m+1 = q+(m+1+(m+1)) by omega] at g
  rwa [←h.endpt]

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Holds.cross
