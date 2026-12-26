import LogicUnity.CrossRepo.CodexForwardPrice
import LogicUnity.CrossRepo.RealizeCompletionGapVerdict

/-!
# Rigidity up to the next dyadic bound on any source interval

Suppose an image chart starts at c. Use either the levels c + 2^(a+i),
or, for positive c in [2^b, 2^(b+1)), the levels 2^(b+2^(a+i)).
A step cannot fall below the next level. Starting even one unit above
a level costs a whole extra level at the next step. Equality there
forces the earlier position to be at that extra level already.

Apply these facts to every old position in the missing interval of a
row, including unrequested positions. Strictly below the extra level
at the roof, the whole interior is forced. At the extra level every
interior value lies on one of two adjacent levels, with at most one
change from the lower choice to the upper one.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Step

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (Triple origin read_lt pow_lt pow_le)

variable {P : Pat} {k a b i j n : ℕ} {xs ys : List ℕ} {H : Leveled}
variable {s : Step P k} {f g : (initial H).A} {w : ℕ → ℕ} {c : ℕ}

structure Thresholds (c : ℕ) (w : ℕ → ℕ) : Prop where
  inc : StrictMono w
  grow : ∀ {i x y}, Triple c x y → x < y → w i ≤ x → w (i+1) ≤ y
  skip : ∀ {i x y}, Triple c x y → x < y → w i < x →
    w (i+2) ≤ y ∧ (y = w (i+2) → x = w (i+1))

theorem additive_thresholds (c a : ℕ) : Thresholds c (fun i => c+2^(a+i)) := by
  refine ⟨fun i j l => Nat.add_lt_add_left (pow_lt (Nat.add_lt_add_left l _)) _,?_,?_⟩
  · intro i x y tr _ l
    have := RealizeTapeGaps.triple (show c < x by have := Nat.two_pow_pos (a+i);omega) tr
    rw [←Nat.add_assoc,pow_succ];omega
  intro i x y tr v l
  have h := tr.gap_sharp v l
  change c+2^(a+(i+2)) ≤ y ∧ (y = c+2^(a+(i+2)) → x = c+2^(a+(i+1)))
  rw [←Nat.add_assoc,←Nat.add_assoc a i 1]
  exact ⟨h.1,fun e => (h.2 e).1⟩

theorem exponential_thresholds (l : 2^b ≤ c) (u : c < 2^(b+1)) (a : ℕ) :
    Thresholds c (fun i => 2^(b+2^(a+i))) := by
  refine ⟨fun i j h => pow_lt (Nat.add_lt_add_left (pow_lt (Nat.add_lt_add_left h _)) _),?_,?_⟩
  · intro i x y tr v lower
    have g := (pow_le (show b+1 ≤ b+2^(a+i) by have := Nat.two_pow_pos (a+i);omega)).trans lower
    have high := (Nat.mul_le_mul_left _ lower).trans (tr.ratio (u.trans_le g) v l u lower)
    rw [←pow_add] at high
    rw [←Nat.add_assoc a i 1,pow_succ _ (a+i)]
    exact (pow_le (by omega)).trans high
  intro i x y tr v lower
  have h := tr.price_sharp v l u lower
  rw [←Nat.add_assoc a i 2,←Nat.add_assoc a i 1]
  exact ⟨h.1,fun e => (h.2 e).1⟩

/-- A second origin for the row can be used when it has already reached
the image origin through a triple ending at the penultimate pin. -/
def Anchor (s : Step P k) (xs : List ℕ) (c : ℕ) : Prop :=
  c = s.baseImage xs ∨ c < s.baseImage xs ∧ s.baseImage xs < read xs (k+1) ∧
    Triple c (s.baseImage xs) (read xs (k+1))

theorem image_anchor (s : Step P k) (xs : List ℕ) : s.Anchor xs (s.baseImage xs) :=
  Or.inl rfl

theorem original_anchor (s : Step P k) (ad : Admitted P xs) : s.Anchor xs (read xs 0) := by
  have size := ad.length
  have valid := s.fit
  have p := s.pins
  unfold Anchor baseImage
  split
  · exact Or.inr ⟨read_lt ad.sorted (p.1.trans p.2.1) (by omega),
      read_lt ad.sorted p.2.2 (by omega), origin ad (p.1.trans p.2.1) p.2.2 (by omega)⟩
  exact Or.inl rfl

theorem Matches.triple (d : s.Matches H xs f) (ad : Admitted P xs)
    (atC : s.Anchor xs c) (li : s.lo ≤ i) (ij : i < j) (jh : j ≤ s.hi) :
    Triple c ((initial H).act f (read xs i)) ((initial H).act f (read xs j)) ∧
      (initial H).act f (read xs i) < (initial H).act f (read xs j) := by
  have p := s.pins
  have size := ad.length
  have fit := s.fit
  have b := origin (map_admitted ad f) (p.1.trans_le li) ij (by rw [List.length_map];omega)
  rw [read_map (by omega : 0 < xs.length),d.start_value ad,read_map (by omega : i < xs.length),
    read_map (by omega : j < xs.length)] at b
  have t := (initial H).act_strictMono f (read_lt ad.sorted ij (by omega))
  refine ⟨?_,t⟩
  rcases atC with rfl|⟨l,v,u⟩
  · exact b
  apply b.back t u l v
  rw [←d.bounds.1]
  apply ((initial H).act_strictMono f).monotone
  rcases li.eq_or_lt with rfl|l'
  · exact le_rfl
  exact (read_lt ad.sorted l' (by omega)).le

/-- Offset i counts old addresses from the lower pin, with no deletion. -/
noncomputable def level (s : Step P k) (H : Leveled) (xs : List ℕ) (f : (initial H).A) (i : ℕ) :=
  (initial H).act f (read xs (s.lo+i))

theorem Matches.level_start (d : s.Matches H xs f) :
    s.level H xs f 0 = read xs (k+1) := d.bounds.1

theorem Matches.level_end (d : s.Matches H xs f) :
    s.level H xs f s.span = read xs (k+2) := by
  rw [level,span,Nat.add_sub_of_le s.pins.2.1.le,d.bounds.2]

theorem Matches.level_step (d : s.Matches H xs f) (ad : Admitted P xs)
    (atC : s.Anchor xs c) (v : i < s.span) :
    Triple c (s.level H xs f i) (s.level H xs f (i+1)) ∧
      s.level H xs f i < s.level H xs f (i+1) := by
  unfold span at v
  exact d.triple ad atC (Nat.le_add_right ..) (by omega) (by omega)

theorem Matches.propagate (d : s.Matches H xs f) (ad : Admitted P xs)
    (atC : s.Anchor xs c) (h : Thresholds c w) (l : w (i+n) ≤ s.level H xs f i)
    (ij : i ≤ j) (jv : j ≤ s.span) : w (j+n) ≤ s.level H xs f j := by
  induction j,ij using Nat.le_induction with
  | base => exact l
  | succ j _ ih =>
    obtain ⟨t,g⟩ := d.level_step ad atC (show j < s.span by omega)
    rw [show j+1+n = j+n+1 by omega]
    exact h.grow t g (ih (by omega))

theorem Matches.above (d : s.Matches H xs f) (ad : Admitted P xs)
    (atC : s.Anchor xs c) (h : Thresholds c w) (l : w 0 ≤ read xs (k+1)) (v : i ≤ s.span) :
    w i ≤ s.level H xs f i :=
  d.propagate (i:=0) (n:=0) ad atC h (by rw [d.level_start];exact l) (Nat.zero_le _) v

theorem Matches.overshoot (d : s.Matches H xs f) (ad : Admitted P xs)
    (atC : s.Anchor xs c) (h : Thresholds c w) (l : w i < s.level H xs f i)
    (ij : i < j) (jv : j ≤ s.span) : w (j+1) ≤ s.level H xs f j := by
  obtain ⟨t,g⟩ := d.level_step ad atC (ij.trans_le jv)
  exact d.propagate ad atC h (h.skip t g l).1 ij jv

theorem Matches.below_next (d : s.Matches H xs f) (ad : Admitted P xs)
    (atC : s.Anchor xs c) (h : Thresholds c w) (l : w 0 ≤ read xs (k+1))
    (cap : read xs (k+2) < w (s.span+1)) (v : i < s.span) :
    s.level H xs f i = w i := by
  apply le_antisymm _ (d.above ad atC h l v.le)
  by_contra! high
  exact cap.not_ge ((d.overshoot ad atC h high v le_rfl).trans_eq d.level_end)

theorem Matches.at_most_next (d : s.Matches H xs f) (ad : Admitted P xs)
    (atC : s.Anchor xs c) (h : Thresholds c w) (l : w 0 ≤ read xs (k+1))
    (cap : read xs (k+2) ≤ w (s.span+1)) (v : i < s.span) :
    s.level H xs f i = w i ∨ s.level H xs f i = w (i+1) := by
  rcases (d.above ad atC h l v.le).eq_or_lt with e|high
  · exact Or.inl e.symm
  obtain ⟨t,g⟩ := d.level_step ad atC v
  have skipped := h.skip t g high
  refine Or.inr (skipped.2 (le_antisymm ?_ skipped.1))
  by_contra! lt
  rcases (show i+1 ≤ s.span from v).eq_or_lt with e|le
  · rw [show i+2=s.span+1 by omega,e,d.level_end] at lt
    exact cap.not_gt lt
  have b := d.propagate (i:=i+2) (n:=2) ad atC h (by
    obtain ⟨t',g'⟩ := d.level_step ad atC le
    exact (h.skip t' g' lt).1) le le_rfl
  exact (h.inc (Nat.lt_succ_self (s.span+1))).not_ge (b.trans (d.level_end.trans_le cap))

end LogicUnity.CrossRepo.RealizeCompletion.Step
