import LogicUnity.CrossRepo.CodexForwardShift

/-!
# Only the penultimate source address can distinguish replies at the boundary

Consider the first old address at which one action uses the upper level
and a second action still uses the lower level. Their common predecessor
must have odd exponent on both sides. The first action cannot then take
three upper levels in a row. In particular only the last possible request
can differ, and there is a parity obstruction even there.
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

private theorem switch_parity (v : 2^(a+3) ∣ p) (u : 2^(b+4) ∣ p)
    (z : (initial H).act g p = p)
    (f₀ : (initial H).act f (p+2^(a+1)) = p+2^(b+1))
    (f₁ : (initial H).act f (p+2^(a+2)) = p+2^(b+3))
    (f₂ : (initial H).act f (p+2^(a+3)) = p+2^(b+4))
    (g₀ : (initial H).act g (p+2^(a+1)) = p+2^(b+1))
    (g₁ : (initial H).act g (p+2^(a+2)) = p+2^(b+2)) :
    2 ∣ a ∧ 2 ∣ b := by
  have even : 2 ∣ a := by
    by_contra odd
    have t := carry_triple (even_powers v (by omega : 2 ∣ a+1)) f
    rw [f₀,f₁,f₂] at t
    have l := earlier_half H ((pow_dvd_pow 2 (Nat.le_succ _)).trans u)
      (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) t
    exact (Nat.add_lt_add_left (pow_lt (Nat.lt_succ_self (b+1))) _).not_ge l
  have t := carry_triple (even_powers ((pow_dvd_pow 2 (Nat.le_succ _)).trans v) even) g
  rw [g₀,g₁] at t
  have pos := z.symm.trans_lt ((initial H).act_strictMono g
    (Nat.lt_add_of_pos_right (Nat.two_pow_pos a)))
  have l := earlier_half H ((pow_dvd_pow 2 (show b+1 ≤ b+4 by omega)).trans u) pos t
  have d := carry_triple (Slide.divides ((pow_dvd_pow 2 (show a+1 ≤ a+3 by omega)).trans v)).jump g
  rw [z,g₀] at d
  have gap := RealizeTapeGaps.triple pos d
  rw [pow_succ] at gap
  have e : (initial H).act g (p+2^a) = p+2^b := by omega
  rw [e] at t
  exact ⟨even, powers_even H ((pow_dvd_pow 2 (by omega)).trans u) t⟩

theorem two_before (s : Step P k) (z : ¬s.starts) : 2 ≤ s.lo := by
  have row := s.valid.rows k s.fit
  obtain ⟨sz,stride⟩ := suitable_size row s.suit
  have pos : 0 < (P[k]'s.fit).1.getD 0 0 := Nat.pos_of_ne_zero z
  unfold lo gapLo
  rw [List.getD_eq_getElem _ _ (by omega)] at pos ⊢
  have h := List.pairwise_iff_getElem.mp row.increasing 0 ((P[k]'s.fit).2-1) (by omega) (by omega) (by omega)
  omega

theorem Edge.power (r : s.Edge xs) (f : (initial H).A)
    (eq : s.lo+i = a+1) (le : i ≤ s.span) :
    (initial H).act f (read xs 0+2^a) = s.level H xs f i := by
  have v := s.pins
  unfold span at le
  rw [level,eq,r.earlier _ (by omega)]

theorem Edge.switch (r : s.Edge xs) (d : s.Matches H xs f) (e : s.Matches H xs g)
    (f₀ : s.level H xs f i = s.low xs i) (f₁ : s.low xs (i+1) < s.level H xs f (i+1))
    (g₁ : s.level H xs g (i+1) = s.low xs (i+1)) (v : i+1 < s.span) :
    s.span = i+2 ∧ 2 ∣ s.hi ∧ ¬ 2 ∣ k+s.span := by
  have z := r.fixed_origin d f₁ v
  have u := s.two_before z
  have w := s.pins
  have lens : s.lo+s.span = s.hi := Nat.add_sub_of_le w.2.1.le
  obtain ⟨a,ea⟩ : ∃ a, s.lo+i = a+2 := ⟨s.lo+i-2,by omega⟩
  obtain ⟨b,eb⟩ : ∃ b, k+i = b+1 := ⟨k+i-1,by omega⟩
  have q := e.start_value r.ad
  unfold starts at z
  rw [baseImage,if_neg z] at q
  have f₁' := (r.levels d v.le).resolve_left (Ne.symm f₁.ne)
  have f₂ := r.stays_high d f₁ (Nat.lt_succ_self _) v
  have g₀ := e.before_lower r.ad (s.original_anchor r.ad) (additive_thresholds _ k)
    (r.earlier _ le_rfl).ge g₁ (Nat.le_succ _) v.le
  change s.level H xs g i = s.low xs i at g₀
  have p₀ := r.power (i:=i) (a:=a+1) f ea (by omega)
  have p₁ := r.power (i:=i+1) (a:=a+2) f (by omega) (by omega)
  have p₂ := r.power (i:=i+2) (a:=a+3) f (by omega) (by omega)
  have q₀ := r.power (i:=i) (a:=a+1) g ea (by omega)
  have q₁ := r.power (i:=i+1) (a:=a+2) g (by omega) (by omega)
  rw [f₀,low,eb] at p₀
  rw [f₁',low,show k+(i+1+1)=b+3 by omega] at p₁
  rw [f₂,low,show k+(i+1+1+1)=b+4 by omega] at p₂
  rw [g₀,low,eb] at q₀
  rw [g₁,low,show k+(i+1)=b+2 by omega] at q₁
  obtain ⟨ae,be⟩ := switch_parity (r.divides (by omega)) (r.divides (by omega))
    q p₀ p₁ p₂ q₀ q₁
  by_cases tight : s.span = i+2
  · omega
  have f₃ := r.stays_high d f₁ (show i+1 < i+3 by omega) (by omega)
  have p₃ := r.power (i:=i+3) (a:=a+4) f (by omega) (by omega)
  rw [f₃,low,show k+(i+3+1)=b+5 by omega] at p₃
  have t := carry_triple (even_powers (r.divides (by omega)) (by omega : 2 ∣ a+2)) f
  rw [p₁,p₂,p₃] at t
  have := powers_even H (r.divides (by omega)) t
  omega

theorem Edge.last_only (r : s.Edge xs) (d : s.Matches H xs f) (e : s.Matches H xs g)
    (hi : s.low xs i < s.level H xs f i) (lo : s.level H xs g i = s.low xs i)
    (v : i < s.span) :
    s.span = i+1 ∧ 2 ∣ s.hi ∧ ¬ 2 ∣ k+s.span := by
  induction i with
  | zero =>
    rw [d.level_start,r.earlier _ le_rfl] at hi
    exact (lt_irrefl _ hi).elim
  | succ i ih =>
    rcases r.levels d (show i ≤ s.span by omega) with l|h
    · exact r.switch d e l hi lo v
    have g₀ := e.before_lower r.ad (s.original_anchor r.ad) (additive_thresholds _ k)
      (r.earlier _ le_rfl).ge lo (Nat.le_succ _) v.le
    have u := ih ((s.low_lt xs i).trans_eq h.symm) g₀ (by omega)
    omega

theorem double_failure (s : Step P k) (m : xs ∈ front H P)
    (cap : read xs (k+2) ≤ read xs 0+2^(k+s.span+1))
    (bad : forward H P k xs ∉ front H (target P k)) :
    s.Edge xs ∧ ¬s.starts ∧ s.hi-1 ∈ ask P k ∧ 2 ∣ s.hi ∧ ¬ 2 ∣ k+s.span ∧
    s.level H xs (selectedAction P k H xs) (s.span-1) = s.low xs s.span ∧
    ∃ g, s.Matches H xs g ∧ s.level H xs g (s.span-1) = s.low xs (s.span-1) := by
  have r := s.edge_of_failure m cap bad
  obtain ⟨i,first,g,e,lo⟩ := (boundary_failure_iff m (s.original_anchor r.ad)
    (additive_thresholds _ k) (r.earlier _ le_rfl).ge cap).mp bad
  obtain ⟨hi,h⟩ := first.1
  have d := s.selected_matches H r.ad
  obtain ⟨eq,v⟩ := s.request_offset hi
  obtain ⟨last,even,odd⟩ := r.last_only d e h lo v
  have l : s.hi-1=i := by unfold span at last;omega
  exact ⟨r,r.fixed_origin d h v,l.symm ▸ hi,even,odd,r.high_last d h v,
    g,e,by rw [show s.span-1=i-s.lo by omega];exact lo⟩

theorem forward_double (s : Step P k) (m : xs ∈ front H P)
    (cap : read xs (k+2) ≤ read xs 0+2^(k+s.span+1))
    (avoid : s.hi-1 ∉ ask P k ∨ ¬ 2 ∣ s.hi ∨ 2 ∣ k+s.span) :
    forward H P k xs ∈ front H (target P k) := by
  by_contra bad
  obtain ⟨_,_,hit,even,odd,_⟩ := s.double_failure m cap bad
  exact avoid.elim (· hit) fun h => h.elim (· even) odd

end LogicUnity.CrossRepo.RealizeCompletion.Step

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.double_failure
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.forward_double
