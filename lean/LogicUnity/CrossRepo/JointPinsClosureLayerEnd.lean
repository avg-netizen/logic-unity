import LogicUnity.CrossRepo.JointPinsClosureUnboundedStart

/-!
# The first point beyond all finite successors

At this point any row carrying a proper input in the
finite layer is the identity. All other tests with a
moving proper pair have lower supports and can be shortened.
Consequently this endpoint is recurrent.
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


variable {r : Ω} {i : ℕ}

structure LayerEnd (d a : Ω) : Prop where
  out : ¬NearLayer d a
  all : ∀ z < a, NearLayer d z

theorem layer_end (h : ¬NearLayer d t) : ∃ a ≤ t, LayerEnd d a := by
  obtain ⟨a,k,B⟩ := (@wellFounded_lt Ω _ _).has_min {z | ¬NearLayer d z} ⟨t,h⟩
  exact ⟨a,le_of_not_gt (B _ h),k,fun _ l => Classical.byContradiction fun m => B _ m l⟩

omit [WellFoundedLT Ω] in
theorem LayerEnd.lt (L : LayerEnd d a) : d < a :=
  NearLayer.apart (NearLayer.of_le le_rfl) L.out

include hreg in
theorem LayerEnd.limit (L : LayerEnd d a) (k : r < a) : ∃ z, r < z ∧ z < a := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨z,w⟩ := exists_covBy_of_noMaxOrder r
  exact ⟨z,w.lt,NearLayer.apart ((L.all _ k).step w) L.out⟩

theorem LayerEnd.identity (L : LayerEnd d a) (U : RegionLimit q d t S)
    (v : a ≤ t) (h : t < S) (e : E n x y) (Y : y n = a) (j : i < n) (m : d ≤ y i) :
    ∀ s ≤ n, x s = y s := by
  have D := U.finite hreg (fun z => L.out (z.down v)) h
  have l (s) (w : s < n) := (e.shape.right _ _ w le_rfl).trans_eq Y
  have X (s) (w : s < n) (r : d ≤ y s) : x s = y s :=
    D.fixed hreg e w ((L.all _ (l _ w)).resolve_left r.not_gt)
      (Y.symm ▸ L.out)
  intro s k
  rcases k.eq_or_lt with rfl|k
  · have K := X _ j m
    rcases (e.shape.le _ le_rfl).eq_or_lt with r|r
    · exact r
    have g := m.trans_eq K.symm
    have u := g.trans (e.shape.left _ _ j le_rfl).le
    exact marked_finite e (anchor_mark e j rfl K.symm) le_rfl
      (((L.all _ (r.trans_eq Y)).resolve_left u.not_gt).suffix g (e.shape.left _ _ j le_rfl).le)
  rcases lt_or_ge (y s) d with z|z
  · have s' : s < i := by
      by_contra! u
      rcases u.eq_or_lt with rfl|u
      exacts [z.not_ge m,z.not_ge (m.trans (e.shape.right _ _ u k.le).le)]
    exact U.prior e (Y.trans_lt (v.trans_lt h)) j m ((l _ j).le.trans v) s' z
  exact X _ k z

theorem LayerEnd.recurrent (L : LayerEnd d a) (U : RegionLimit q d t S)
    (v : a ≤ t) (h : t < S) : Recurrent a := by
  classical
  intro F low
  let B := insert d F
  have m : B.Nonempty := Finset.insert_nonempty _ _
  have K : B.max' m < a := (Finset.mem_insert.mp (B.max'_mem m)).elim
    (fun e => e.trans_lt L.lt) (low _)
  obtain ⟨b,g,k⟩ := L.limit hreg K
  have D := (B.le_max' _ (Finset.mem_insert_self _ _)).trans_lt g
  refine ⟨b,k,fun _ r => (B.le_max' _ (Finset.mem_insert_of_mem r)).trans_lt g,?_⟩
  rintro n x y ⟨e,X,Y,_,i,j,u⟩
  have R := (U.reach hreg (L.lt.le.trans v)).2.lower L.lt.le v
  have G (s) (p : s < n) : y s < d :=
    lt_of_not_ge fun l => u.ne (L.identity hreg U v h e Y p l _ j.le)
  exact shorten_terminal e (Nat.zero_lt_of_lt j) (Y.symm ▸ R)
    (L.lt.le.trans_eq X.symm) G D.le le_rfl (k.le.trans_eq Y.symm)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LayerEnd.recurrent
