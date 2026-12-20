import LogicUnity.CrossRepo.JointPinsClosureAbsolute

/-!
# Greatest moving input among the common starts

The supremum of moving inputs that reach the same endpoint is
itself such an input. Given a finite test below its successor, send
the supremum to a sufficiently late input and use that motion.
Changing the last point preserves all rows by the reach relation.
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


variable {r δ : Ω}

theorem motion_at_sup (g : o < d) (h : d < a) (w : a ⋖ p)
    (L : ∀ z < a, ∃ r, z < r ∧ Reach r a ∧ AnyMotion (o) d r) :
    Motion (o) p d a := by
  classical
  refine ⟨h,unfold_E.mpr ⟨trip_shape g h.le w.lt,?_⟩⟩
  intro F low
  let A := insert d (F.filter (· < a))
  have m : A.Nonempty := Finset.insert_nonempty _ _
  have l : A.max' m < a := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun e => e.trans_lt h) (fun k => (Finset.mem_filter.mp k).2)
  obtain ⟨r,j,R,c,N⟩ := L _ l
  let f := Function.update id a r
  have B (z) (k : z ∈ F) := w.le_of_lt (low _ k)
  have C' (z) (k : z ∈ F) (u : z < a) : z < r :=
    (A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨k,u⟩))).trans_lt j
  have fa : f a = r := Function.update_self ..
  have D (z) (k : z ∈ F) : f z ≤ r := by
    rcases (B _ k).eq_or_lt with rfl|t
    · exact fa.le
    exact (show f z = z from Function.update_of_ne t.ne _ _).le.trans (C' _ k t).le
  have O : OrderOn F f := by
    intro z k b v u
    have y := u.trans_le (B _ v)
    refine (show f z = z from Function.update_of_ne y.ne _ _).trans_lt ?_
    rcases (B _ v).eq_or_lt with rfl|t
    · exact (C' _ k y).trans_eq fa.symm
    exact u.trans_eq (show f b = b from Function.update_of_ne t.ne _ _).symm
  let G := insert r (F.image f)
  have J : r ∈ G := Finset.mem_insert_self _ _
  obtain ⟨k,H,V,Y⟩ := N.copy hreg (F:=G) (by
    intro z s
    rcases Finset.mem_insert.mp s with rfl|s
    · exact N.hi
    obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp s
    exact (D _ m).trans_lt N.hi)
  have I (z) (m : z ∈ F) : f z ∈ G := Finset.mem_insert_of_mem (Finset.mem_image_of_mem f m)
  refine ⟨k ∘ f,fun _ m _ u j => H.mono _ (I _ m) _ (I _ u) (O _ m _ u j),
    fun _ _ v => (no_bottom hreg _ v).elim,?_,?_,?_⟩
  · intro i j m
    interval_cases i
    · exact (congrArg k (show f (o) = (o) from
        Function.update_of_ne (g.trans h).ne _ _)).trans V
    · exact (congrArg k fa).trans Y
    exact (lt_irrefl p (low _ m)).elim
  · intro z s
    rcases (D _ s).eq_or_lt with l|l
    · exact ((congrArg k l).trans Y).trans_lt (h.trans w.lt)
    exact ((H.mono _ (I _ s) _ J l).trans_eq Y).trans (h.trans w.lt)
  intro n x y e U
  have G : E n (f ∘ x) (f ∘ y) := by
    refine (top_iff O B U (show Reach (f a) a from fa.symm ▸ R)).mp ?_
    have Z : Function.update f a a = id := by
      rw [show f = Function.update id a r from rfl,Function.update_idem]
      exact Function.update_eq_self ..
    rw [Z]
    exact e
  exact H.keep _ _ _ G (fun _ v => ⟨I _ (U _ v).1,I _ (U _ v).2⟩)

structure MovingMaximum (z d a t : Ω) : Prop where
  lower : d ≤ a
  reaches : Reach a t
  moves : d < a → AnyMotion z d a
  greatest : ∀ r, Reach r t → AnyMotion z d r → r ≤ a

theorem moving_maximum (g : o < d) (R : Reach d t) :
    ∃ a, MovingMaximum (o) d a t := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  let A := {a | d ≤ a ∧ ∀ r, Reach r t → AnyMotion (o) d r → r ≤ a}
  have V : t ∈ A := ⟨R.shape.le 0 le_rfl,fun _ H _ => H.shape.le 0 le_rfl⟩
  obtain ⟨a,⟨j,U⟩,N⟩ := (@wellFounded_lt Ω _ _).has_min A ⟨_,V⟩
  have k := le_of_not_gt (N _ V)
  rcases j.eq_or_lt with rfl|h
  · exact ⟨_,le_rfl,R,fun s => (lt_irrefl _ s).elim,U⟩
  have L (z) (u : z < a) : ∃ r, z < r ∧ r ≤ a ∧ Reach r t ∧ AnyMotion (o) d r := by
    have m : ¬∀ r, Reach r t → AnyMotion (o) d r → r ≤ max d z :=
      fun B => N _ ⟨le_max_left _ _,B⟩ (max_lt h u)
    push Not at m
    obtain ⟨r,T,M,w⟩ := m
    exact ⟨r,(max_lt_iff.mp w).2,U _ T M,T,M⟩
  refine ⟨a,h.le,reach_of_ages hreg (g.trans h) k ?_,?_,U⟩
  · intro z v
    obtain ⟨r,w,b,T,_⟩ := L _ v
    exact JointPinsLaneThresholds.E1_of_reach w b k T
  intro _
  obtain ⟨p,W⟩ := exists_covBy_of_noMaxOrder a
  refine ⟨_,motion_at_sup hreg g h W ?_⟩
  intro z v
  obtain ⟨r,w,b,T,M⟩ := L _ v
  exact ⟨r,w,T.lower b k,M⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.motion_at_sup
#print axioms LogicUnity.CrossRepo.JointPinsClosure.moving_maximum
