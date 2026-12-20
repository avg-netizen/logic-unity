import LogicUnity.CrossRepo.JointPinsClosureTerminal

/-!
# Testing the terminal rows on the first points of finite full charts

Assume an infinite full chart exists somewhere. If mixed proper pins
are absent on the initial reach interval, stage one is the core exactly
when each finite family of moving terminal rows repeats cofinally at
first points of arbitrarily large finite full charts.

For the sufficient direction all chart assumptions are internal to the
initial segment below stage one.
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


open JointPinsFullDemandReduction
variable {X : ℕ → Ω} {F G : Finset Ω}

def ChartHeads (a : Ω) : Prop :=
  ∀ F : Finset Ω, (∀ r ∈ F, r < a) → ∀ b < a, ∀ k : ℕ,
    ∃ w : Fin (k+1) → Ω, Realizes (FullDemand k) w ∧ b < w 0 ∧
      w (Fin.last k) < a ∧ Repeats a F (w 0)

theorem chart_map (B : Finset Ω) (u : ∀ r ∈ B, a ≤ r) {k : ℕ}
    (h : B.card ≤ k) (d : p < a)
    {w : Fin (k+1) → Ω} (e : Realizes (FullDemand k) w)
    (start : p < w 0) (finish : w (Fin.last k) < a) :
    ∃ g, HighCopy a (insert p B) g ∧ g a = w 0 := by
  classical
  let r : Ω → Fin (k+1) := fun x => ⟨(B.filter (· < x)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans h)⟩
  have lt (x) (j : x ∈ B) (y) (l : x < y) : r x < r y := by
    apply Finset.card_lt_card
    refine ⟨fun _ z => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp z).1,(Finset.mem_filter.mp z).2.trans l⟩,?_⟩
    intro v
    exact lt_irrefl x (Finset.mem_filter.mp (v (Finset.mem_filter.mpr ⟨j,l⟩))).2
  let g (x : Ω) := if x < a then x else w (r x)
  have gp : g p = p := if_pos d
  have high (x) (j : a ≤ x) : g x = w (r x) := if_neg j.not_gt
  have only (x) (j : x ∈ insert p B) (l : x < a) : x = p :=
    (Finset.mem_insert.mp j).resolve_right fun m => l.not_ge (u x m)
  have m : OrderOn (insert p B) g := by
    intro x i y j xy
    have v : a ≤ y := le_of_not_gt fun t => by
      have q := only x i (xy.trans t)
      exact xy.ne (q.trans (only y j t).symm)
    rw [high _ v]
    rcases lt_or_ge x a with l|l
    · rw [only _ i l,gp]
      exact start.trans_le (e.1.monotone (Fin.zero_le _))
    rw [high _ l]
    exact e.1 (lt _ ((Finset.mem_insert.mp i).resolve_left
      fun t => l.not_gt (t.trans_lt d)) _ xy)
  refine ⟨g,⟨m,fun _ _ h => if_pos h,?_,?_⟩,?_⟩
  · intro x _
    rcases lt_or_ge x a with l|l
    · exact (show g x = x from if_pos l).trans_lt l
    rw [high _ l]
    exact (e.1.monotone (Fin.le_last _)).trans_lt finish
  · intro n x y sh j
    refine in_chart e ⟨fun i k b v => m _ (j _ (b.trans_le v).le).1 _ (j _ v).1
      (sh.left _ _ b v),fun i k b v => m _ (j _ (b.trans_le v).le).2.1 _ (j _ v).2.1
      (sh.right _ _ b v),?_⟩ ?_
    · intro i v
      exact (sh.le _ v).eq_or_lt.elim (fun u => (congrArg g u).le)
        fun u => (m _ (j _ v).1 _ (j _ v).2.1 u).le
    intro i v
    exact ⟨⟨_,(high _ (j _ v).2.2).symm⟩,
      ⟨_,(high _ ((j _ v).2.2.trans (sh.le _ v))).symm⟩⟩
  rw [high _ le_rfl]
  refine congrArg w (Fin.ext ?_)
  change (B.filter (· < a)).card = 0
  exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun _ j =>
    (Finset.mem_filter.mp j).2.not_ge (u _ (Finset.mem_filter.mp j).1))

theorem test_of_charts (H : ChartHeads S) : TerminalTest S := by
  classical
  intro F G p d l v
  let B := insert (S) G
  have u (r) (j : r ∈ B) : S ≤ r :=
    (Finset.mem_insert.mp j).elim (fun i => i.ge) (v _)
  obtain ⟨w,e,t,h,k⟩ := H F (fun _ j => (l _ j).trans d) p d B.card
  obtain ⟨f,A,M⟩ := chart_map B u le_rfl d e t h
  have fixed (r) (i : r ∈ insert p B) (b : r < S) : r = p :=
    (Finset.mem_insert.mp i).resolve_right fun m => b.not_ge (u r m)
  refine ⟨f,⟨A.mono,fun _ j b => A.fix _ j (b.trans d),A.bound,?_⟩,?_,M.symm ▸ k⟩
  · intro n x y r j
    refine A.keeps hreg r j ?_
    intro _ i z a
    exact (fixed _ (j _ z.le).1 ((r.shape.le _ z.le).trans_lt a)).trans
      (fixed _ (j _ z.le).2 a).symm
  intro r j
  exact (l _ j).trans_eq (A.fix _ (Finset.mem_insert_self _ _) d).symm

theorem repeat_of_type (h : SameRoofType F a b b) : Repeats a F b := by
  rintro n x y ⟨e,u,v,j,i,k,_⟩
  exact (h _ x y (Nat.zero_lt_of_lt k) j).mpr (by simpa only [u,v] using At.source e)

theorem chart_iff (D : Separate S) (v : Full X) : S = C ↔ ChartHeads S := by
  refine ⟨?_,fun h => (test_iff hreg D).mpr (test_of_charts hreg h)⟩
  intro eq F low b d k
  have h := (iterCore_eq_coreLimit_iff_core hreg 1).mp eq
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  classical
  let A := Finset.univ.image (fun i : Fin (k+1) => X i.val)
  let G := insert b (F ∪ A)
  have m (i : Fin (k+1)) : X i.val ∈ G := by simp [G,A]
  have s : F ⊆ G := fun _ j => by simp [G,j]
  have i : X 0 ∈ G := m 0
  have j : b ∈ G := by simp [G]
  have U := full_high hreg v
  obtain ⟨f,mono,fix,B,K⟩ := h.reflect G
  have W := (fullDemand_realizable_of_full v k).map m mono K
  refine ⟨_,W,(fix _ j d).symm.trans_lt (mono _ j _ i (d.trans_le U)),B _ (m _),?_⟩
  have R : Reach S (X 0) := U.eq_or_lt.elim
    (fun t => t ▸ JointPinsCoreHardWalls.reach_refl _) (h _)
  intro n x y fit
  have y' := (interval_type R low U le_rfl le_rfl n x y
    (Nat.zero_lt_of_lt fit.2.2.2.2.choose_spec.1) fit.2.2.2.1).mpr
      (show At n x y S S from by simpa only [fit.2.1,fit.2.2.1] using At.source fit.1)
  refine E.congr (K _ _ _ y' ?_) ?_ ?_
  · intro z t
    rcases t.eq_or_lt with rfl|t
    · simp [i]
    simp [t.ne,s (fit.2.2.2.1 _ t).1,s (fit.2.2.2.1 _ t).2]
  · intro z t
    rcases t.eq_or_lt with rfl|t
    · simp
    simp [t.ne,fix _ (s (fit.2.2.2.1 _ t).1) (low _ (fit.2.2.2.1 _ t).1)]
  intro z t
  rcases t.eq_or_lt with rfl|t
  · simp
  simp [t.ne,fix _ (s (fit.2.2.2.1 _ t).2) (low _ (fit.2.2.2.1 _ t).2)]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.test_of_charts
#print axioms LogicUnity.CrossRepo.JointPinsClosure.chart_iff

