import LogicUnity.CrossRepo.JointPinsClosureLong

/-!
# The terminal recurrence test in the absence of mixed proper pins

Only rows ending at the cut, with at least one low movement, enter the
low part of this test. Separately retain the diagram of a high set with
one point below the cut. The high set includes the cut itself. Its image
reaches the whole high image, so positive transfers at that single point
suffice at all pairs of high images.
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


variable {F G : Finset Ω} {f : Ω → Ω}

theorem reset_of_separate (D : Separate S) : CanReset S := by
  intro n x y e R u f k v w
  by_cases hi : ∃ j < n, S ≤ x j
  · exact .inr fun i j l => D _ _ _ e R hi i j (noCross_stageOne hreg _ _ _ e _ j.le l)
  rcases Nat.eq_zero_or_pos n with rfl|j
  · exact .inr (by omega)
  have low (i) (b : i < n) := noCross_stageOne hreg _ _ _ e _ b.le
    (lt_of_not_ge fun m => hi ⟨i,b,m⟩)
  exact .inl (carried e R j u low v (k.shape.le _ le_rfl) w)

def TerminalTest (a : Ω) : Prop :=
  ∀ (F G : Finset Ω) (w : Ω), w < a → (∀ z ∈ F, z < w) → (∀ z ∈ G, a ≤ z) →
    ∃ f, PosCopy a w (insert w (insert a G)) f ∧
      (∀ z ∈ F, z < f w) ∧ Repeats a F (f a)

theorem core_test [NoMaxOrder Ω] (H : Core a) : TerminalTest a := by
  classical
  intro F G w d low _
  let T := insert w (insert a G)
  let B := F ∪ T
  have sub : T ⊆ B := Finset.subset_union_right
  have i : w ∈ B := sub (by simp [T])
  have j : a ∈ B := sub (by simp [T])
  have k : F ⊆ B := Finset.subset_union_left
  obtain ⟨f,m,l,b,u⟩ := H.reflect B
  have V : PosCopy a a B f := ⟨m,l,b,u⟩
  have U := V.restrict sub
  refine ⟨f,⟨U.mono,fun _ r v => U.fix _ r (v.trans d),U.bound,U.keep⟩,?_,?_⟩
  · intro z r
    exact (l z (k r) ((low z r).trans d)).symm.trans_lt (m _ (k r) _ i (low _ r))
  intro n x y t
  exact t.map (V.restrict (Finset.insert_subset j k)) (fun _ r => (low _ r).trans d)

theorem marked_roof (e : E n x y) (R : Reach a (y n))
    (u : a ≤ x n) (v : ∃ i < n, x i < y i)
    (low : ∀ z ∈ F, z < a) (mem : ∀ i < n, x i ∈ F ∧ y i ∈ F) :
    Fits a F n (Function.update x n a) (Function.update y n a) := by
  obtain ⟨i,j,l⟩ := v
  refine ⟨terminal_at e R (Nat.zero_lt_of_lt j) u mem low,
    Function.update_self ..,Function.update_self ..,?_,i,j,?_⟩
  · intro r b
    rw [Function.update_of_ne b.ne,Function.update_of_ne b.ne]
    exact mem _ b
  rw [Function.update_of_ne j.ne,Function.update_of_ne j.ne]
  exact l

theorem repeat_reset (e : E n x y) (R : Reach a (y n))
    (u : a ≤ x n) (v : ∃ i < n, x i < y i)
    (low : ∀ z ∈ F, z < a) (mem : ∀ i < n, x i ∈ F ∧ y i ∈ F)
    (t : Repeats a F b) (g : ∀ z ∈ F, z < b)
    (L : Reach b (f (y n))) (i : b ≤ f (x n)) (j : f (x n) ≤ f (y n)) :
    E n (resetAt a f ∘ x) (resetAt a f ∘ y) := by
  have V : At n x y b b := by
    have P := t _ _ _ (marked_roof e R u v low mem)
    simpa only [At,Function.update_idem] using P
  obtain ⟨_,h,_⟩ := v
  have W := (interval_type L g i j le_rfl n x y (Nat.zero_lt_of_lt h) mem).mpr V
  refine E.congr W ?_ ?_
  · intro s k
    rcases k.eq_or_lt with rfl|k
    · simp [resetAt,u.not_gt]
    simp [k.ne,resetAt,low _ (mem _ k).1]
  intro s k
  rcases k.eq_or_lt with rfl|k
  · simp [resetAt,(u.trans (e.shape.le _ le_rfl)).not_gt]
  simp [k.ne,resetAt,low _ (mem _ k).2]

theorem high_order {w : Ω} (K : PosCopy a w (insert w (insert a G)) f)
    (l : ∀ z ∈ F, z < a → z < f w) (t : w < a)
    (j : ∀ z ∈ F, a ≤ z → z ∈ G) :
    OrderOn F (resetAt a f) := by
  classical
  have i : w ∈ insert w (insert a G) := by simp
  have h (z) (m : z ∈ F) (v : a ≤ z) : z ∈ insert w (insert a G) := by simp [j _ m v]
  intro p r q s d
  simp only [resetAt]
  split_ifs with hp hq hq
  · exact d
  · exact (l p r hp).trans (K.mono _ i _ (h _ s (le_of_not_gt hq))
      (t.trans_le (le_of_not_gt hq)))
  · exact (hp (d.trans hq)).elim
  exact K.mono _ (h _ r (le_of_not_gt hp)) _ (h _ s (le_of_not_gt hq)) d


/-- The anchor may be chosen after seeing the finite sets. -/
def TerminalOnce (a : Ω) : Prop :=
  ∀ F G : Finset Ω, (∀ z ∈ F, z < a) → (∀ z ∈ G, a ≤ z) →
    ∃ w < a, ∃ f, PosCopy a w (insert w (insert a G)) f ∧
      (∀ z ∈ F, z < f w) ∧ Repeats a F (f a)

theorem core_of_one_anchor (D : Separate S) (T : TerminalOnce S) : Core S := by
  classical
  suffices main : ∀ c, S ≤ c → Reach S c from fun _ h => main _ h.le
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro sc
    refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => sc⟩,?_⟩
    intro F l
    let L := F.filter (· < S)
    let U := F.filter (S ≤ ·)
    have hi (z) (j : z ∈ F) (k : S ≤ z) : z ∈ U := Finset.mem_filter.mpr ⟨j,k⟩
    have lo (z) (j : z ∈ F) (k : z < S) : z ∈ L := Finset.mem_filter.mpr ⟨j,k⟩
    have low (z) (j : z ∈ L) : z < S := (Finset.mem_filter.mp j).2
    obtain ⟨w,ws,f,K,W,A⟩ := T L U low (fun _ j => (Finset.mem_filter.mp j).2)
    let B := insert w (insert (S) U)
    have J : S ∈ B := by simp [B]
    have I (z) (j : z ∈ F) (k : S ≤ z) : z ∈ B := by simp [B,hi _ j k]
    have order := high_order K (fun _ j v => W _ (lo _ j v)) ws hi
    refine ⟨resetAt S f,order,fun _ _ h => if_pos h,
      fun _ _ r => (lt_irrefl c (l _ r)).elim,?_,?_⟩
    · intro z m
      rcases lt_or_ge z S with h|h
      · exact (show resetAt S f z = z from if_pos h).trans_lt h
      exact (show resetAt S f z = f z from if_neg h.not_gt).trans_lt (K.bound _ (I _ m h))
    intro n x y e M
    rcases lt_or_ge (y n) S with d|d
    · exact all_low e d _
    have R := ih _ (l _ (M _ le_rfl).2) d
    have u : S ≤ x n := le_of_not_gt fun p =>
      d.not_gt (noCross_stageOne hreg _ _ _ e _ le_rfl p)
    have y' (i) (v : i ≤ n) (h : S ≤ x i) := h.trans (e.shape.le i v)
    by_cases move : ∃ i < n, x i < S ∧ x i < y i
    · obtain ⟨i,j,h,v⟩ := move
      have small (s) (k : s < n) : x s < S :=
        lt_of_not_ge fun p => v.ne (D _ _ _ e R ⟨s,k,p⟩ _ j
          (noCross_stageOne hreg _ _ _ e _ j.le h))
      have mem (s) (k : s < n) : x s ∈ L ∧ y s ∈ L :=
        ⟨lo _ (M _ k.le).1 (small _ k),lo _ (M _ k.le).2
          (noCross_stageOne hreg _ _ _ e _ k.le (small _ k))⟩
      have yb := I _ (M _ le_rfl).2 d
      have xb := I _ (M _ le_rfl).1 u
      have g : Reach (f (S)) (f (y n)) := K.keep _ _ _ R (fun _ _ => ⟨J,yb⟩)
      have m : f (S) ≤ f (x n) := u.eq_or_lt.elim
        (fun r => (congrArg f r).le) fun r => (K.mono _ J _ xb r).le
      have k : f (x n) ≤ f (y n) := (e.shape.le _ le_rfl).eq_or_lt.elim
        (fun r => (congrArg f r).le) fun r => (K.mono _ xb _ yb r).le
      exact repeat_reset e R u ⟨_,j,v⟩ low mem A
        (fun _ r => (W _ r).trans (K.mono _ (by simp) _ J ws)) g m k
    have fixed (i) (j : i < n) (h : x i < S) : x i = y i :=
      (e.shape.le _ j.le).eq_or_lt.resolve_right fun v => move ⟨_,j,h,v⟩
    have mem (s) (v : S ≤ x s) (i) (k : s ≤ i) (b : i ≤ n) : x i ∈ B ∧ y i ∈ B := by
      have t : S ≤ x i := k.eq_or_lt.elim
        (fun r => v.trans_eq (congrArg x r)) fun r => v.trans (e.shape.left _ _ r b).le
      exact ⟨I _ (M _ b).1 t,I _ (M _ b).2 (y' _ b t)⟩
    refine restore_with_anchor e M order u fixed (fun b => K.keep _ _ _ e
      (fun _ j => mem 0 b _ (Nat.zero_le _) j)) (f w) (fun _ j b => W _ (lo _ j b)) ?_
    intro s _ sn eq high
    have a := high s le_rfl sn
    have g := anchor_of_reset hreg (reset_of_separate hreg D) e R s sn a eq w ws
    have q := K.keep _ _ _ g (by
      rintro (_|j) b
      · exact ⟨by simp [cons],by simp [cons]⟩
      exact mem s a (s+j) (Nat.le_add_right _ _) (by omega))
    refine q.congr ?_ ?_ <;> rintro (_|j) _ <;> rfl

theorem core_of_terminal (D : Separate S) (T : TerminalTest S) : Core S := by
  refine core_of_one_anchor hreg D ?_
  intro F G l u
  obtain ⟨_,w,_,d,ws,b⟩ := level_between hreg F
  exact ⟨w,ws,T F G w ws (fun _ j => (b _ j (l _ j)).trans_lt d) u⟩

theorem test_iff (D : Separate S) : S = C ↔ TerminalTest S := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rw [iterCore_eq_coreLimit_iff_core]
  exact ⟨core_test,core_of_terminal hreg D⟩

theorem short_iff (H : Short (o) S) : S = C ↔ TerminalTest S :=
  test_iff hreg (separate_of_short hreg (min1E_iterCore hreg 1) H)

theorem gap_or_long (gap : S < C) (T : TerminalTest S) :
    ∃ p < S, ∀ k, Chain (o) S k p := by
  by_contra! H
  exact gap.ne ((short_iff hreg H).mpr T)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.reset_of_separate
#print axioms LogicUnity.CrossRepo.JointPinsClosure.core_test
#print axioms LogicUnity.CrossRepo.JointPinsClosure.repeat_reset
#print axioms LogicUnity.CrossRepo.JointPinsClosure.core_of_terminal
#print axioms LogicUnity.CrossRepo.JointPinsClosure.short_iff
#print axioms LogicUnity.CrossRepo.JointPinsClosure.gap_or_long

