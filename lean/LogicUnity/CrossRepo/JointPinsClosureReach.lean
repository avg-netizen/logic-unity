import LogicUnity.CrossRepo.JointPinsClosureLoss
import LogicUnity.CrossRepo.JointPinsLaneThresholds

/-!
# Restart on the initial reach interval of a rigid cut

For a high proper pin in a row reached by the cut, test also the
reach from the cut to that pin. If the cut is reach-minimal, its
image cannot fall below the cut. In the absence of such a pin the
whole high suffix consists of the last pair and follows from reach.

These observations allow a fixed prefix to be replaced by a new
lower anchor, without any information on the rows strictly below
the cut.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


open JointPinsCoreHardWalls (Min1E)

def Anchor (a : Ω) (n : ℕ) (x y : ℕ → Ω) :=
  ∀ s ≤ n, a ≤ x s → (∀ i < s, x i = y i) → ∀ w < a,
    E (n-s+1) (cons w (fun j => x (s+j))) (cons w (fun j => y (s+j)))

theorem first_high (e : E n x y) (v : a ≤ x n) :
    ∃ s ≤ n, (∀ i < s, x i < a) ∧ (∀ i, s ≤ i → i ≤ n → a ≤ x i) := by
  have h : ∃ s, a ≤ x s := ⟨n,v⟩
  let s := Nat.find h
  refine ⟨s,Nat.find_min' h v,fun i k => lt_of_not_ge (Nat.find_min h k),?_⟩
  intro i j k
  have m : a ≤ x s := Nat.find_spec h
  rcases j.eq_or_lt with rfl|d
  · exact m
  exact m.trans (e.shape.left _ _ d k).le

/-- Reinsert a low fixed prefix after a copy of the suffix headed by a
stand-in. Only the rows with moving low pairs need separate treatment. -/
theorem restore_with_anchor {F : Finset Ω} {f : Ω → Ω} (e : E n x y)
    (mem : On F n x y) (m : OrderOn F (resetAt a f))
    (v : a ≤ x n) (lo : ∀ i < n, x i < a → x i = y i)
    (keep : a ≤ x 0 → E n (f ∘ x) (f ∘ y)) (w : Ω) (lower : ∀ r ∈ F, r < a → r < w)
    (use : ∀ s, 0 < s → s ≤ n → (∀ i < s, x i = y i) →
      (∀ i, s ≤ i → i ≤ n → a ≤ x i) →
      E (n-s+1) (cons w (fun j => f (x (s+j)))) (cons w (fun j => f (y (s+j))))) :
    E n (resetAt a f ∘ x) (resetAt a f ∘ y) := by
  obtain ⟨s,sn,low,high⟩ := first_high e v
  have R (i) (k : s ≤ i) (d : i ≤ n) : (resetAt a f ∘ x) i = f (x i) :=
    if_neg (high _ k d).not_gt
  have L (i) (k : s ≤ i) (d : i ≤ n) : (resetAt a f ∘ y) i = f (y i) :=
    if_neg ((high _ k d).trans (e.shape.le _ d)).not_gt
  rcases Nat.eq_zero_or_pos s with rfl|hs
  · exact (keep (high _ le_rfl (Nat.zero_le _))).congr (fun i d => (R _ (Nat.zero_le i) d).symm)
      (fun i d => (L _ (Nat.zero_le i) d).symm)
  have eq (i) (j : i < s) := lo _ (j.trans_le sn) (low _ j)
  refine splice hs sn (c:=w) (fun i j => congrArg _ (eq _ j))
    (fun i j ij js => m _ (mem _ ((ij.trans js).le.trans sn)).1 _
      (mem _ (js.le.trans sn)).1 (e.shape.left _ _ ij (js.le.trans sn))) ?_ ?_
  · intro i j
    exact (show resetAt a f (x i) = x i from if_pos (low _ j)).trans_lt
      (lower _ (mem _ (j.le.trans sn)).1 (low _ j))
  refine (use _ hs sn eq high).congr ?_ ?_ <;> rintro (_|i) hi
  · rfl
  · exact (R _ (Nat.le_add_right _ i) (by omega)).symm
  · rfl
  exact (L _ (Nat.le_add_right _ i) (by omega)).symm

theorem keep_with_anchor {F : Finset Ω} {f : Ω → Ω} (e : E n x y)
    (mem : On F n x y) (mono : OrderOn F f)
    (v : a ≤ x n) (lo : ∀ i < n, x i < a → x i = y i)
    (keep : E n (f ∘ x) (f ∘ y)) (w : Ω) (lower : ∀ r ∈ F, r < a → r < w)
    (bound : ∀ r ∈ F, a ≤ r → w ≤ f r)
    (use : ∀ s, 0 < s → s ≤ n → (∀ i < s, x i = y i) →
      (∀ i, s ≤ i → i ≤ n → a ≤ x i) →
      E (n-s+1) (cons w (fun j => f (x (s+j)))) (cons w (fun j => f (y (s+j))))) :
    E n (resetAt a f ∘ x) (resetAt a f ∘ y) := by
  have m : OrderOn F (resetAt a f) := by
    intro p j q k d
    simp only [resetAt]
    split_ifs with hp hq hq
    · exact d
    · exact (lower _ j hp).trans_le (bound _ k (le_of_not_gt hq))
    · exact (hp (d.trans hq)).elim
    exact mono _ j _ k d
  exact restore_with_anchor e mem m v lo (fun _ => keep) w lower use

/-- Keeping the high pin and its reach from the cut forces the image
of the cut back to the high side. -/
theorem ward (minA : Min1E a) (e : E n x y) (r : Reach a (y n))
    (j : s < n) (h : a ≤ x s)
    {F : Finset Ω} (l : ∀ p ∈ F, p < y n) :
    ∃ f, Response n x y E E F f ∧ ∀ p ∈ F, a ≤ p → a ≤ f p := by
  classical
  let G := insert a (insert (y s) F)
  have ay := h.trans (e.shape.le _ j.le)
  have d := e.shape.right _ _ j le_rfl
  have i : a ∈ G := by simp [G]
  have k : y s ∈ G := by simp [G]
  have b : F ⊆ G := fun _ m => by simp [G,m]
  obtain ⟨f,v⟩ := e.respond G (by
    intro p m
    simp only [G,Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    exacts [ay.trans_lt d,d,l _ m])
  have q : Reach (f a) (f (y s)) :=
    v.keep _ _ _ (r.lower ay d.le) (fun _ _ => ⟨i,k⟩)
  have up : a ≤ f a := le_of_not_gt fun g =>
    minA _ g (q.lower g.le (h.trans_eq (v.pin _ j.le k).symm))
  have V := PosCopy.restrict (show PosCopy (x n) (x 0) G f from
    ⟨v.mono,v.fix,v.bound,v.keep⟩) b
  refine ⟨f,⟨V.mono,V.fix,fun _ d m => v.pin _ d (b m),V.bound,V.keep⟩,?_⟩
  intro p m u
  rcases u.eq_or_lt with rfl|t
  · exact up
  exact up.trans (v.mono _ i _ (b m) t).le


theorem level_between (F : Finset Ω) :
    ∃ t w, Level t ∧ t < w ∧ w < S ∧ ∀ r ∈ F, r < S → r ≤ t := by
  classical
  let L := insert (o) (F.filter (· < S))
  have y : L.Nonempty := ⟨o,by simp [L]⟩
  have l : L.max' y < S :=
    (Finset.mem_insert.mp (L.max'_mem y)).elim
      (fun g => g.trans_lt (JointPinsStageTwoTest.stageOne_ne_bot hreg)) (fun j => (Finset.mem_filter.mp j).2)
  obtain ⟨t,w,a,b,c,d⟩ := limitOfTops_stageOne hreg _ l
  exact ⟨t,w,a,c,d,fun r m h => (L.le_max' r
    (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,h⟩))).trans b⟩

theorem rigid_low (H : Rigid (o) S) (e : E n x y) (r : Reach S (y n)) :
    ∀ i < n, x i < S → x i = y i :=
  fun _ j l => at_reached hreg H r e j (noCross_stageOne hreg n _ _ e _ j.le l)

theorem all_low (e : E n x y) (d : y n < a) (f : Ω → Ω) :
    E n (resetAt a f ∘ x) (resetAt a f ∘ y) := by
  have low (i) (j : i ≤ n) : y i < a :=
    j.eq_or_lt.elim (fun k => (congrArg y k).trans_lt d)
      (fun k => (e.shape.right _ _ k le_rfl).trans d)
  exact e.congr (fun i j => (if_pos ((e.shape.le _ j).trans_lt (low i j))).symm)
    (fun i j => (if_pos (low i j)).symm)

omit [WellFoundedLT Ω] in
theorem anchor_shape (sh : Shape n x y) (j : s ≤ n) (b : a ≤ x s) (h : p < a) :
    Shape (n-s+1) (cons p (fun i => x (s+i))) (cons p (fun i => y (s+i))) := by
  have inc (z : ℕ → Ω) (incZ : ∀ i k, i < k → k ≤ n → z i < z k) (u : p < z s) :
      ∀ i k, i < k → k ≤ n-s+1 →
      cons p (fun j => z (s+j)) i < cons p (fun j => z (s+j)) k := by
    rintro (_|i) (_|k) d v
    · omega
    · rcases Nat.eq_zero_or_pos k with rfl|l
      · exact u
      exact u.trans (incZ _ (s+k) (by omega) (by omega))
    · omega
    exact incZ (s+i) (s+k) (by omega) (by omega)
  refine ⟨inc _ sh.left (h.trans_le b),inc _ sh.right (h.trans_le (b.trans (sh.le _ j))),?_⟩
  rintro (_|i) d
  · exact le_rfl
  exact sh.le (s+i) (by omega)

/-- When low pairs move, require the reset directly. Fixed prefixes
can instead be handled by induction. -/
def CanReset (a : Ω) : Prop :=
  ∀ n (x y : ℕ → Ω), E n x y → Reach a (y n) → a ≤ x n →
    ∀ f : Ω → Ω, E n (f ∘ x) (f ∘ y) → a ≤ f (x n) → Reach a (f (y n)) →
      E n (resetAt a f ∘ x) (resetAt a f ∘ y) ∨ (∀ i < n, x i < a → x i = y i)

theorem anchor_of_reset (H : CanReset (S)) (e : E n x y) (r : Reach S (y n)) :
    Anchor S n x y := by
  classical
  suffices main : ∀ b, ∀ n (x y : ℕ → Ω), E n x y → y n = b → Reach S b →
      Anchor S n x y from main _ n _ _ e rfl r
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro n x y e eq r s sn hi _fixed w ws
    subst b
    rcases sn.eq_or_lt with rfl|sn
    · have u := JointPinsLaneThresholds.E1_of_reach ws hi (e.shape.le _ le_rfl) r
      simp only [Nat.sub_self]
      refine u.congr ?_ ?_ <;> intro i d <;> interval_cases i <;> rfl
    refine unfold_E.mpr ⟨anchor_shape e.shape sn.le hi ws,?_⟩
    intro F l
    have eqn : s+(n-s) = n := by omega
    simp only [cons,eqn] at l
    obtain ⟨f,G,U⟩ := ward (min1E_iterCore hreg 1) e r sn hi l
    obtain ⟨t,v,_,k,d,K⟩ := level_between hreg F
    have low (z) (j : z ∈ F) (b : z < S) := (K _ j b).trans_lt k
    have xmax : S ≤ x n := hi.trans (e.shape.left _ _ sn le_rfl).le
    refine ⟨resetAt S f,reset_order G.mono K
      (fun _ j h => (k.trans d).trans_le (U _ j h)),?_,?_,?_,?_⟩
    · intro p _ h
      exact if_pos (lt_trans h ws)
    · rintro (_|i) j m
      · exact if_pos ws
      have b : s+i ≤ n := by omega
      have h : S ≤ x (s+i) := by
        rcases Nat.eq_zero_or_pos i with rfl|u
        · exact hi
        exact hi.trans (e.shape.left s (s+i) (by omega) b).le
      exact (if_neg ((h.trans (e.shape.le _ b)).not_gt)).trans (G.pin _ b m)
    · intro z m
      simp only [cons,eqn]
      rcases lt_or_ge z S with h|h
      · exact (show resetAt S f z = z from if_pos h).trans_lt (h.trans_le xmax)
      exact (show resetAt S f z = f z from if_neg h.not_gt).trans_lt (G.bound _ m)
    intro m X Y V mem
    rcases lt_or_ge (Y m) S with a|a
    · exact all_low V a _
    have R := r.lower a (l _ (mem _ le_rfl).2).le
    have q := G.keep _ _ _ V mem
    have u : S ≤ X m := le_of_not_gt fun b =>
      a.not_gt (noCross_stageOne hreg _ _ _ V _ le_rfl b)
    have fm : f (Y m) < y n := (G.bound _ (mem _ le_rfl).2).trans_le (e.shape.le _ le_rfl)
    have fc := r.lower (U _ (mem m le_rfl).2 a) fm.le
    rcases H _ _ _ V R u f q (U _ (mem m le_rfl).1 u) fc with ok|fixed
    · exact ok
    refine keep_with_anchor V mem G.mono u fixed q v low
      (fun _ j h => d.le.trans (U _ j h)) ?_
    intro i _ im B large
    have g := U _ (mem i im).1 (large i le_rfl im)
    exact ih _ fm m _ _ q rfl fc i im g (fun j h => congrArg f (B _ h)) v d

theorem anchor_reach (H : Rigid (o) S) (e : E n x y) (r : Reach S (y n)) :
    Anchor S n x y :=
  anchor_of_reset hreg (fun _ _ _ v R _ _ _ _ _ => .inr (rigid_low hreg H v R)) e r

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ward
#print axioms LogicUnity.CrossRepo.JointPinsClosure.anchor_reach
