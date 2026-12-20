import LogicUnity.CrossRepo.JointPinsClosureLastMotion

/-!
# Finite outputs force the old start to stay fixed

A marked response carrying an input to a finite position above the
new start cannot push the old start across it. The absence of an
intermediate reach then pins the old start exactly.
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
open JointPinsFiniteGapRigidity
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

omit [WellFoundedLT Ω] in
theorem backwards_steps (H : IterSucc m a b) (O : OrderOn F f)
    (L : ∀ z, a ≤ z → z ≤ b → z ∈ F) (k : f b ≤ b) : f a ≤ a := by
  induction m generalizing b with
  | zero =>
    obtain rfl := iterSucc_zero.mp H
    exact k
  | succ m ih =>
    obtain ⟨u,J,w⟩ := H
    have l := iterSucc_le J
    exact ih J (fun _ i j => L _ i (j.trans w.le)) (w.le_of_lt
      ((O _ (L _ l w.le) _ (L _ (l.trans w.le) le_rfl) w.lt).trans_le k))

theorem ProperEnd.fixed_finite (B : ProperEnd (o) d a t δ)
    (U : QuietObstruction q d t δ)
    (e : E n x y) (v : y n < δ) (j : i < n)
    (A : FiniteLayer a (x i)) (h : x i ≤ t)
    (W : Marked (Response n x y E E) (y n) d d) : FixThrough d n x y := by
  classical
  have X := B.lt.le.trans A.le
  have Y := X.trans (e.shape.le _ j.le)
  have H := U.base.proper _ _ _ e v _ j (U.limit.1.le.trans X) h
  have R := (U.limit.reach hreg U.lt.le).2.lower Y H
  obtain ⟨m,V⟩ := A
  have J := finite_interval V
  intro F low
  let G := insert d (insert (y i) (F ∪ J.toFinset))
  have D : d ∈ G := by simp [G]
  have P : y i ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ s => by simp [G,s]
  have L (z) (l : a ≤ z) (u : z ≤ x i) : z ∈ G :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (J.mem_toFinset.mpr ⟨l,u⟩)))
  have t' := e.shape.right _ _ j le_rfl
  obtain ⟨f,K,Q,fd⟩ := U.local_respond e v j Y H W G (by
    intro z s
    simp only [G,Finset.mem_insert,Finset.mem_union] at s
    rcases s with rfl|rfl|s|s
    exacts [Y.trans_lt t',t',low _ s,
      (J.mem_toFinset.mp s).2.trans_lt ((e.shape.le _ j.le).trans_lt t')])
  have T := K.pin _ j.le P
  have u := iterSucc_le V
  have k : f (x i) ≤ x i := (e.shape.le _ j.le).eq_or_lt.elim
    (fun l => ((congrArg f l).trans T).le)
    (fun l => ((Q.mono _ (L _ u le_rfl) _ P l).trans_eq T).le)
  have fa := backwards_steps V Q.mono L k
  have b := (Q.mono _ D _ (L _ le_rfl u) B.lt).trans_le fa
  have E' : Reach (f d) (f (y i)) := Q.keep _ _ _ R (fun _ _ => ⟨D,P⟩)
  rw [T] at E'
  have z := fd.eq_or_lt.resolve_right fun l =>
    (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg B U).zero _ l b
      (E'.lower b.le u)
  have P' := Q.restrict Z
  refine ⟨f,⟨P'.mono,fun _ m => K.fix _ (Z m),fun _ h m => K.pin _ h (Z m),
    P'.bound,P'.keep⟩,?_⟩
  intro r s g
  rcases g.eq_or_lt with rfl|g
  exacts [z.symm,P'.fix _ s g]

theorem FixThrough.pin_level (J : FixThrough d n x y) (e : E n x y)
    (j : i < n) (V : PrefixLevel d b) (X : x i ≤ b) : y i ≤ b := by
  classical
  by_contra! k
  obtain ⟨A,L,S'⟩ := V
  let F := insert b (insert (y i) A)
  have B : b ∈ F := by simp [F]
  have Y : y i ∈ F := by simp [F]
  have T := e.shape.right _ _ j le_rfl
  obtain ⟨f,H,Z⟩ := J F (by
    intro z m
    simp only [F,Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    exacts [k.trans T,T,(L _ m).trans_lt (k.trans T)])
  have Q : PosCopy (x n) (x 0) F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have W := S' _ (fun _ m => by simp [F,m]) _ _ _ Q Z
  exact X.not_gt ((W.trans_lt (Q.mono _ B _ Y k)).trans_eq (H.pin _ j.le Y))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperEnd.fixed_finite
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FixThrough.pin_level
