import LogicUnity.CrossRepo.JointPinsClosurePairKeep

/-!
# Cofinal liftable limits force a two-step reach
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


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}

omit [WellFoundedLT Ω] in
theorem PairDrop.make (H : j ⋖ k) (G : z' ⋖ s') (A : z' < j) (B : ∀ z ∈ F, z ≤ k)
    (L : ∀ z ∈ F, z < j → z < z') : ∃ f, PairDrop F f j k z' s' := by
  classical
  let f (z : Ω) := if z < j then z else if z = j then z' else s'
  have M (z) (_ : z ∈ F) (g : z < j) : f z = z := if_pos g
  have J : f j = z' := by simp [f]
  have K : f k = s' := by simp [f,H.lt.not_gt,H.lt.ne']
  refine ⟨f,H,G,A,?_,L,M,J,K⟩
  intro x m y n h
  have X := H.le_of_lt (h.trans_le (B _ n))
  rcases lt_or_ge y j with b|b
  · rwa [M _ m (h.trans b),M _ n b]
  rcases b.eq_or_lt with rfl|b
  · rw [J,M _ m h]
    exact L _ m h
  have Y := le_antisymm (B _ n) (le_of_not_gt (H.2 b))
  rw [Y,K]
  rcases X.eq_or_lt with rfl|X
  · exact J.trans_lt G.lt
  exact (M _ m X).trans_lt ((L _ m X).trans G.lt)

variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
include D

theorem ShieldedWindow.two_step (L : LiftableRoof u j) (H : j ⋖ k) (G : k ⋖ l)
    (A : Reach j k) (T : k ≤ v)
    (Z : ∀ x < j, ∃ z, x < z ∧ z < j ∧ ¬Step z ∧ LiftableRoof u z) :
    Reach j l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => H.le.trans G.le⟩,?_⟩
  intro F low
  let B := insert u (F.filter (· < j))
  have I : B.Nonempty := Finset.insert_nonempty _ _
  have m : B.max' I < j := (Finset.mem_insert.mp (B.max'_mem I)).elim
    (fun e => e.trans_lt L.lt) (fun p => (Finset.mem_filter.mp p).2)
  obtain ⟨z,g,h,N,P⟩ := Z _ m
  obtain ⟨s',W⟩ := exists_covBy_of_noMaxOrder z
  have t := H.le.trans T
  have U := (D.reach hreg).lower L.lt.le t
  have R : Reach z s' := (next_iff W).mpr (P.recurrent (U.lower P.lt.le h.le) (by
    intro y b
    by_contra! q
    exact N ⟨_,b,fun _ v k => (q _ v).not_gt k⟩))
  have q := le_of_not_gt (W.2 h)
  have V := q.lt_of_ne fun a => by
    obtain ⟨_,p,t,_⟩ := Z _ h
    exact W.2 p (t.trans_eq a.symm)
  have B' (x) (p : x ∈ F) := G.le_of_lt (low _ p)
  obtain ⟨f,Q⟩ := PairDrop.make H W h B' (fun x p b =>
    (B.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨p,b⟩))).trans_lt g)
  refine ⟨f,Q.order,Q.fix,fun _ _ p => (lt_irrefl _ (low _ p)).elim,?_,?_⟩
  · intro x p
    rcases (B' _ p).eq_or_lt with rfl|b
    · exact Q.two.trans_lt V
    rcases (H.le_of_lt b).eq_or_lt with rfl|y
    · exact Q.one.trans_lt h
    exact (Q.fix _ p y).trans_lt y
  exact fun _ _ _ e a => D.pair_keep hreg L t T A Q (P.terminal U h.le) R P.lt.le
    e a (B' _ (a _ le_rfl).2)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.PairDrop.make
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.two_step
