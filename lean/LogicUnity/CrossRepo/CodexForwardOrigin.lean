import LogicUnity.CrossRepo.CodexForwardReverse

/-!
# An aligned block excludes arbitrary boundary steps

At the first possible roof a failure forces the first pin of the row
strictly below every aligned dyadic interval of exponents ending
inside the low segment. In particular no power of two lies between
the gap's lower address and its upper address minus two.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Step

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (read_lt pow_lt pow_le exp_lt)

variable {P : Pat} {k a b i j n c p : ℕ} {xs : List ℕ} {H : Leveled}
variable {s : Step P k} {f g : (initial H).A}

theorem Matches.critical_entry (d : s.Matches H xs g) :
    (initial H).crit g = read xs ((P[k]'s.fit).1.getD 0 0) := by
  have v := (s.valid.rows k s.fit).nontrivial
  rw [List.getD_eq_getElem _ _ (by omega)]
  obtain ⟨⟨b,y⟩,_⟩ := d
  rw [List.getElem_map] at y
  exact y

theorem Edge.propagate (r : s.Edge xs) (d : s.Matches H xs g)
    (fixed : ¬s.starts)
    (low : s.level H xs g (s.span-1) = s.low xs (s.span-1))
    (align : 2^n ∣ a) (lower : s.lo ≤ a+2^n) (upper : a+2^n+2 ≤ s.hi) :
    (initial H).act g (read xs 0+2^a) = read xs 0+2^(a+(k+1-s.lo)) := by
  have pins := s.pins
  have span : s.lo+s.span = s.hi := Nat.add_sub_of_le pins.2.1.le
  have z := d.start_value r.ad
  unfold starts at fixed
  rw [baseImage,if_neg fixed] at z
  have ok (i j : ℕ) (e : s.lo+i = j+1) (l : i ≤ s.span-1) :
      (initial H).act g (read xs 0+2^j) = read xs 0+2^(j+(k+1-s.lo)) := by
    have v := d.before_lower r.ad (s.original_anchor r.ad) (additive_thresholds _ k)
      (r.earlier _ le_rfl).ge low l (by omega)
    change s.level H xs g i = s.low xs i at v
    rw [r.power g e (by omega),v,Step.low,show k+i=j+(k+1-s.lo) by omega]
  exact reverse_block (r.divides (by omega)) align z
    (ok (a+2^n-s.lo) _ (by omega) (by omega))
    (ok (a+2^n+1-s.lo) _ (by omega) (by omega))

theorem double_block (s : Step P k) (m : xs ∈ front H P)
    (cap : read xs (k+2) ≤ read xs 0+2^(k+s.span+1))
    (bad : forward H P k xs ∉ front H (target P k))
    (align : 2^(n+1) ∣ a) (lower : s.lo ≤ a+2^(n+1)) (upper : a+2^(n+1)+2 ≤ s.hi) :
    0 < (P[k]'s.fit).1.getD 0 0 ∧ (P[k]'s.fit).1.getD 0 0 ≤ a ∧
      s.hi-1 < a+(k+1-s.lo) := by
  obtain ⟨r,fixed,_,even,odd,_,g,d,low⟩ := s.double_failure m cap bad
  have pins := s.pins
  have span : s.lo+s.span = s.hi := Nat.add_sub_of_le pins.2.1.le
  have step := r.propagate d fixed low align lower upper
  have x := Nat.pos_of_ne_zero (show (P[k]'s.fit).1.getD 0 0 ≠ 0 from fixed)
  have div : 2 ∣ a := (pow_dvd_pow 2 (show 1 ≤ n+1 by omega)).trans align
  have first := d.first
  rw [show s.hi = s.hi-1+1 by omega,r.earlier _ (by omega)] at first
  have rise := (Nat.add_lt_add_left (pow_lt (show a < a+(k+1-s.lo) by omega))
    (read xs 0)).trans_eq step.symm
  have hit : (P[k]'s.fit).1.getD 0 0 ≤ a+1 := by
    by_contra! gt
    have ht : (P[k]'s.fit).1.getD 0 0 < xs.length := by
      have row := s.valid.rows k s.fit
      have len := row.nontrivial
      rw [List.getD_eq_getElem _ _ (by omega)]
      have h := row.entry_le (List.getElem_mem (by omega : 0 < (P[k]'s.fit).1.length))
      have u := s.fit
      rw [r.ad.length];omega
    have u := read_lt r.ad.sorted gt ht
    rw [r.earlier _ (by omega),←d.critical_entry] at u
    exact rise.ne' ((initial H).crit_fix _ _ u)
  have ae : (P[k]'s.fit).1.getD 0 0 < a+1 := by
    rcases hit.eq_or_lt with h|h
    · rw [h,r.earlier _ (by omega),step] at first
      have e := Nat.pow_right_injective (by decide : 1 < 2) (Nat.add_left_cancel first)
      omega
    exact h
  have h := (initial H).act_strictMono g
    (read_lt r.ad.sorted ae (by have := s.fit;rw [r.ad.length];omega))
  rw [first,r.earlier _ (by omega),step] at h
  exact ⟨x,Nat.le_of_lt_succ ae,exp_lt (Nat.lt_of_add_lt_add_left h)⟩

theorem forward_double_power (s : Step P k) (m : xs ∈ front H P)
    (cap : read xs (k+2) ≤ read xs 0+2^(k+s.span+1))
    (lower : s.lo ≤ 2^n) (upper : 2^n+2 ≤ s.hi) :
    forward H P k xs ∈ front H (target P k) := by
  by_contra bad
  cases n with
  | zero =>
    have v := s.two_before (s.double_failure m cap bad).2.1
    rw [pow_zero] at lower
    omega
  | succ n =>
    obtain ⟨pos,le,_⟩ := s.double_block m cap bad (dvd_zero (2^(n+1)))
      (by simpa using lower) (by simpa using upper)
    omega

end LogicUnity.CrossRepo.RealizeCompletion.Step

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.double_block
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.forward_double_power
