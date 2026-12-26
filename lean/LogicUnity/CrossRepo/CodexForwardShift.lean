import LogicUnity.CrossRepo.CodexForwardBoundary
import LogicUnity.CrossRepo.RealizeCompletionMiddleChain

/-!
# Parity at an aligned translate

The doubling test for triples of powers still works on a translate
when the translation is aligned through the middle power. In
particular an earlier anchor leading to two consecutive powers must
be at least the half-power. Three consecutive powers need an even
first exponent. No reflection of triples down through the translate
is assumed.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Step

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (Triple Slide geometric_iff origin read_lt pow_lt pow_le minimum_position)

variable {P : Pat} {k a b i j n c p : ℕ} {xs : List ℕ} {H : Leveled}
variable {s : Step P k} {f g : (initial H).A}

theorem earlier_half (H : Leveled) (dv : 2^(n+1) ∣ p) (pos : p < c)
    (t : Triple c (p+2^(n+1)) (p+2^(n+2))) : p+2^n ≤ c := by
  by_contra! small
  obtain ⟨f,row⟩ := (actual_triple H).mp t
  have crit : (initial H).crit f = c := row.1.choose_spec
  have first : (initial H).act f c = p+2^(n+1) := row.2 0 (by simp)
  have second : (initial H).act f (p+2^(n+1)) = p+2^(n+2) := row.2 1 (by simp)
  have high := first.symm.trans_lt ((initial H).act_strictMono f small)
  have moved := carry_triple (Slide.divides dv).jump f
  rw [(initial H).crit_fix _ _ (pos.trans_eq crit.symm),second] at moved
  have := RealizeTapeGaps.triple (pos.trans (small.trans
    ((Nat.add_lt_add_left (pow_lt (Nat.lt_succ_self n)) p).trans high))) moved
  rw [pow_succ _ (n+1)] at this
  omega

theorem even_powers (dv : 2^(n+2) ∣ p) (ev : 2 ∣ n) :
    Triple (p+2^n) (p+2^(n+1)) (p+2^(n+2)) := by
  have t := (geometric_iff (c:=n) (d:=1) (by decide)).mpr ⟨0,rfl,ev⟩
  exact (Slide.divides dv).triple t (pow_lt (by omega)) (pow_lt (by omega)) le_rfl

theorem powers_even (H : Leveled) (dv : 2^(n+2) ∣ p)
    (t : Triple (p+2^n) (p+2^(n+1)) (p+2^(n+2))) : 2 ∣ n := by
  by_contra odd
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have ev : 2 ∣ n := by omega
  have dv' := (pow_dvd_pow 2 (Nat.le_succ (n+2))).trans dv
  obtain ⟨f,row⟩ := (actual_triple H).mp t
  have crit : (initial H).crit f = p+2^(n+1) := row.1.choose_spec
  have first : (initial H).act f (p+2^(n+1)) = p+2^(n+2) := row.2 0 (by simp)
  have second : (initial H).act f (p+2^(n+2)) = p+2^(n+3) := row.2 1 (by simp)
  have gap := Nat.add_lt_add_left (pow_lt (Nat.lt_succ_self n)) p
  have tr := carry_triple (even_powers dv' ev) f
  rw [(initial H).crit_fix _ _ (gap.trans_eq crit.symm),first,second] at tr
  exact gap.not_ge (earlier_half H dv' (Nat.lt_add_of_pos_right (Nat.two_pow_pos n)) tr)

/-- Only needed on the equality case of the cost bound. -/
structure Edge (s : Step P k) (xs : List ℕ) : Prop where
  ad : Admitted P xs
  dvd : 2^(k+s.span+1) ∣ read xs 0
  earlier : ∀ i ≤ k, read xs (i+1) = read xs 0 + 2^i
  roof : read xs (k+2) = read xs 0 + 2^(k+s.span+1)

theorem edge_of_failure (s : Step P k) (m : xs ∈ front H P)
    (cap : read xs (k+2) ≤ read xs 0+2^(k+s.span+1))
    (bad : forward H P k xs ∉ front H (target P k)) : s.Edge xs := by
  have ad := ((exact_front H).mp m).1
  have fit := s.fit
  obtain ⟨fixed,roof,dv⟩ := additive_boundary_failure m (s.original_anchor ad)
    (minimum_position (n:=k) ad (by rw [ad.length];omega)) cap bad
  refine ⟨ad,dv,?_,roof⟩
  intro i li
  have lower := minimum_position (n:=i) ad (by rw [ad.length];omega)
  refine le_antisymm ?_ lower
  have h := RealizeTapePointwise.factor (i:=i+1) (n:=k-i) ad (by omega)
    (by rw [ad.length];omega)
  rw [show i+1+(k-i) = k+1 by omega,fixed,Nat.add_sub_cancel_left] at h
  have diff : read xs (i+1) - read xs 0 ≤ 2^i := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (k-i))
    rwa [←pow_add,Nat.sub_add_cancel li]
  omega

def low (_s : Step P k) (xs : List ℕ) (i : ℕ) := read xs 0+2^(k+i)

theorem Edge.divides (r : s.Edge xs) (h : n ≤ k+s.span+1) : 2^n ∣ read xs 0 :=
  (pow_dvd_pow 2 h).trans r.dvd

theorem Edge.levels (r : s.Edge xs) (d : s.Matches H xs f) (v : i ≤ s.span) :
    s.level H xs f i = s.low xs i ∨ s.level H xs f i = s.low xs (i+1) := by
  rcases v.eq_or_lt with e|lt
  · exact Or.inr (e.symm ▸ d.level_end.trans r.roof)
  exact d.at_most_next r.ad (s.original_anchor r.ad) (additive_thresholds _ k)
    (r.earlier _ le_rfl).ge r.roof.le lt

theorem Edge.stays_high (r : s.Edge xs) (d : s.Matches H xs f)
    (hi : s.low xs i < s.level H xs f i) (lt : i < j) (v : j ≤ s.span) :
    s.level H xs f j = s.low xs (j+1) := by
  have ge := d.overshoot r.ad (s.original_anchor r.ad) (additive_thresholds _ k) hi lt v
  rcases r.levels d v with e|e
  · exact ((additive_thresholds (read xs 0) k).inc (Nat.lt_succ_self j)).not_ge
      (ge.trans_eq e) |>.elim
  exact e

theorem low_lt (s : Step P k) (xs : List ℕ) (i : ℕ) : s.low xs i < s.low xs (i+1) :=
  (additive_thresholds (read xs 0) k).inc (Nat.lt_succ_self i)

theorem Edge.high_last (r : s.Edge xs) (d : s.Matches H xs f)
    (hi : s.low xs i < s.level H xs f i) (v : i < s.span) :
    s.level H xs f (s.span-1) = s.low xs s.span := by
  rcases (show i ≤ s.span-1 by omega).eq_or_lt with e|lt
  · rcases r.levels d v.le with u|u
    · exact (hi.ne u.symm).elim
    rw [←e, u, show i+1=s.span by omega]
  have e := r.stays_high d hi lt (by omega)
  rwa [Nat.sub_add_cancel (show 1 ≤ s.span by omega)] at e

theorem Edge.fixed_origin (r : s.Edge xs) (d : s.Matches H xs f)
    (hi : s.low xs i < s.level H xs f i) (v : i < s.span) : ¬s.starts := by
  intro start
  have l := s.pins
  have u := r.high_last d hi v
  obtain ⟨tr,_⟩ := d.level_step r.ad (s.image_anchor xs) (show s.span-1 < s.span by omega)
  unfold starts at start
  rw [Nat.sub_add_cancel (show 1 ≤ s.span by omega),d.level_end,r.roof,u,low,
    baseImage,if_pos start] at tr
  have e : read xs s.hi = read xs 0 + 2^(s.hi-1) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ s.hi by omega)] using
      r.earlier (s.hi-1) (by omega)
  rw [e,
    show k+s.span=(k+s.span-1)+1 by omega] at tr
  have low' := earlier_half H (r.divides (by omega)) (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) tr
  exact (Nat.add_lt_add_left (pow_lt (show s.hi-1 < k+s.span-1 by omega)) _).not_ge low'

theorem forward_moving_double (s : Step P k) (m : xs ∈ front H P)
    (z : s.starts) (cap : read xs (k+2) ≤ read xs 0+2^(k+s.span+1)) :
    forward H P k xs ∈ front H (target P k) := by
  by_contra bad
  have r := s.edge_of_failure m cap bad
  obtain ⟨i,first,_⟩ := (boundary_failure_iff m (s.original_anchor r.ad)
    (additive_thresholds _ k) (r.earlier _ le_rfl).ge cap).mp bad
  obtain ⟨hi,h⟩ := first.1
  exact r.fixed_origin (s.selected_matches H r.ad) h (s.request_offset hi).2 z

end LogicUnity.CrossRepo.RealizeCompletion.Step
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.forward_moving_double
