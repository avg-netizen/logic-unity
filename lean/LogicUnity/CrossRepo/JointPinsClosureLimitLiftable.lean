import LogicUnity.CrossRepo.JointPinsClosureFirstUnpassed

/-!
# The first limit above a proper end is liftable and recurrent

Every proper input above the new start lies in its finite layer.
The intervening positions below the roof preclude immediate
descents, so both the old and new starts are marked.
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

variable {u : Ω}

theorem ProperBand.limit_liftable (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (L : LayerEnd a b) (v : b ≤ c) :
    LiftableRoof a b := by
  refine ⟨L.lt,?_,?_⟩
  · intro n x y e Y i j g
    have k := Y.trans_lt ((v.trans B.high).trans_lt U.base.bound)
    have l (s) (w : s < n) := (e.shape.right _ _ w le_rfl).trans_eq Y
    have C' (s) (w : s < n) := (l _ w).le.trans v
    have V (s) (w : s < n) (h : d ≤ y s) :=
      U.limit.floor e k w h ((C' _ w).trans B.high)
    have G := B.first.lt.le.trans g
    have W := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
      ((U.limit.reach hreg U.lt.le).2.lower (V _ j G)
        ((e.shape.le _ j.le).trans ((C' _ j).trans B.high)))
    obtain ⟨z,s',t'⟩ := L.limit hreg (l _ j)
    have M := W.interior hreg (U.limit.rigid hreg U.lt U.base.bound) s' (t'.trans_eq Y.symm)
    have A := L.lt.le.trans_eq Y.symm
    have X (s) (w : s < n) (r : d ≤ y s) : x s = y s := by
      have h := V _ w r
      rcases lt_or_ge (x s) a with b'|b'
      · exact (B.first.hold hreg e A k w h b' M).1
      have R := (L.all _ ((e.shape.le _ w.le).trans_lt (l _ w))).resolve_left b'.not_gt
      exact marked_finite e (B.new_mark hreg U e w b' (C' _ w) M) w.le R
    intro s h
    rcases h.eq_or_lt with rfl|h
    · rcases (e.shape.le _ le_rfl).eq_or_lt with r|r
      · exact r
      have u := g.trans_eq (X _ j G).symm
      have D := (L.all _ (r.trans_eq Y)).resolve_left
        (u.trans (e.shape.left _ _ j le_rfl).le).not_gt
      exact marked_finite e (B.new_mark hreg U e j u (C' _ j) M) le_rfl D
    rcases lt_or_ge (y s) d with z|z
    · have s' : s < i := by
        by_contra! w
        rcases w.eq_or_lt with rfl|w
        exacts [z.not_ge G,z.not_ge (G.trans (e.shape.right _ _ w h.le).le)]
      exact U.limit.prior e k j G ((C' _ j).trans B.high) s' z
    exact X _ h z
  intro z g k
  exact ((L.all _ k).resolve_left g.not_gt).no_reach g k

theorem LiftableRoof.recurrent (D : LiftableRoof a b)
    (R : Reach a b) (L : ∀ z < b, ∃ u, z < u ∧ u < b) : Recurrent b := by
  classical
  intro F low
  let B := insert a F
  have m : B.Nonempty := Finset.insert_nonempty _ _
  have K : B.max' m < b := (Finset.mem_insert.mp (B.max'_mem m)).elim
    (fun e => e.trans_lt D.lt) (low _)
  obtain ⟨u,g,k⟩ := L _ K
  have T := (B.le_max' _ (Finset.mem_insert_self _ _)).trans_lt g
  refine ⟨u,k,fun _ r => (B.le_max' _ (Finset.mem_insert_of_mem r)).trans_lt g,?_⟩
  rintro n x y ⟨e,X,Y,_,i,j,w⟩
  have G (s) (r : s < n) : y s < a :=
    lt_of_not_ge fun l => w.ne (D.proper _ _ _ e Y _ r l _ j.le)
  exact shorten_terminal e (Nat.zero_lt_of_lt j) (Y.symm ▸ R)
    (D.lt.le.trans_eq X.symm) G T.le le_rfl (k.le.trans_eq Y.symm)

theorem ProperBand.limit_recurrent (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (L : LayerEnd a b) (v : b ≤ c) :
    Recurrent b :=
  (B.limit_liftable hreg U L v).recurrent (Reach.lower B.top.1 L.lt.le v) (fun _ => L.limit hreg)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.limit_liftable
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.limit_recurrent
