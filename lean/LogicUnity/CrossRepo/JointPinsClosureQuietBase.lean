import LogicUnity.CrossRepo.JointPinsClosureQuietStep

/-!
# Keeping the limit fixed at every reached proper pin

Induct on the roof of the response. A positive test with one
proper pin in the initial reach above the limit has a response
fixing the limit. No hypothesis on the number of reach
predecessors is used.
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


variable {F : Finset Ω} {f : Ω → Ω}

theorem update_lower (G : PosCopy a q F f) (Q : q ∈ F) (v : q ≤ f q) :
    OrderOn F (Function.update f q q) := by
  intro x i y j l
  by_cases h : x = q
  · subst x
    rw [Function.update_self,Function.update_of_ne l.ne']
    exact v.trans_lt (G.mono _ Q _ j l)
  rw [Function.update_of_ne h]
  by_cases k : y = q
  · subst y
    rw [Function.update_self,G.fix _ i l]
    exact l
  rw [Function.update_of_ne k]
  exact G.mono _ i _ j l

theorem StartReach.ready (T : StartReach (o) q p t) (L : LimitOfTops q)
    (Q : Quiet q c) (nz : o < q) (e : E n x y) (b : y n < c) :
    Ready q t n x y := by
  classical
  suffices main : ∀ a < c, ∀ n (x y : ℕ → Ω), E n x y → y n = a → Ready q t n x y
    from main _ b n _ _ e rfl
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro b n x y e h i j u v F low
    subst a
    have k := e.shape.right _ _ j le_rfl
    let W := insert q F
    have z : q ∈ W := Finset.mem_insert_self _ _
    have d : F ⊆ W := Finset.subset_insert _ _
    obtain ⟨f,H,g,r,G⟩ := T.low_copy hreg L Q nz e j u v b (F:=W) (by
      intro z m
      rcases Finset.mem_insert.mp m with rfl|m
      exacts [u.trans k,low _ m])
    have J := update_lower G z g
    refine ⟨Function.update f q q,⟨fun _ l _ h => J _ (d l) _ (d h),?_,?_,?_,?_⟩,
      Function.update_self _ _ _⟩
    · intro z m l
      by_cases t : z = q
      · simp [t]
      rw [Function.update_of_ne t]
      exact H.fix _ (d m) l
    · intro s m w
      by_cases t : y s = q
      · have j' := m.lt_of_ne (fun l => (lt_irrefl _) (low _ (l ▸ w : y n ∈ F)))
        rw [t,Function.update_self,(T.q_iff hreg e j').mpr t]
      rw [Function.update_of_ne t]
      exact H.pin _ m (d w)
    · intro u m
      by_cases t : u = q
      · rw [t,Function.update_self]; exact g.trans_lt (H.bound _ z)
      rw [Function.update_of_ne t]
      exact H.bound _ (d m)
    intro m X Y D mem
    have M : On W m X Y := fun _ j => ⟨d (mem _ j).1,d (mem _ j).2⟩
    have A := (H.bound _ (M _ le_rfl).2).trans_le (e.shape.le _ le_rfl)
    exact T.keep_limit hreg Q D ((low _ (mem _ le_rfl).2).trans b) M G z g r
      (ih _ A (A.trans b) m _ _ (H.keep _ _ _ D M) rfl)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.ready
