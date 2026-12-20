import LogicUnity.CrossRepo.JointPinsClosureSecondFailure

/-!
# Lowering two adjacent points when the earlier pin moves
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

structure PairDrop (F : Finset Ω) (f : Ω → Ω) (j k r s' : Ω) : Prop where
  top : j ⋖ k
  bot : r ⋖ s'
  lt : r < j
  order : OrderOn F f
  small : ∀ z ∈ F, z < j → z < r
  fix : ∀ z ∈ F, z < j → f z = z
  one : f j = r
  two : f k = s'

variable (D : PairDrop F f j k r s')
include D

theorem PairDrop.moved (L : TerminalLift r j) (e : E n x y) (m : On F n x y)
    (Y : y n = k) (h : i < n) (A : y i = j) (B : x i < j) :
    E n (f ∘ x) (f ∘ y) := by
  classical
  have W := D.top.lt.trans_eq Y.symm
  have X := D.small _ (m _ h.le).1 B
  have I (p) (l : p < n) : p ≤ i := le_of_not_gt fun v => D.top.2
    (A.symm.trans_lt (e.shape.right _ _ v l.le)) ((e.shape.right _ _ l le_rfl).trans_eq Y)
  have H := image_shape e.shape D.order m
  refine unfold_E.mpr ⟨H,?_⟩
  intro U low
  let g := Function.update id r j
  have Z : g r = j := Function.update_self ..
  have K (z) (u : z < r) : g z = z := Function.update_of_ne u.ne _ _
  have T (z) (u : z ∈ U) := D.bot.le_of_lt
    ((low z u).trans_eq ((congrArg f Y).trans D.two))
  let G := insert j (U.image g)
  have J : j ∈ G := Finset.mem_insert_self _ _
  have M (z) (u : z ∈ U) : g z ∈ G := Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ u)
  have R (z) (u : z ∈ U) : g z ≤ j :=
    (T _ u).eq_or_lt.elim (fun a => ((congrArg g a).trans Z).le)
      (fun a => ((K _ a).trans_lt (a.trans D.lt)).le)
  obtain ⟨v,P⟩ := e.respond G (by
    intro z b
    rcases Finset.mem_insert.mp b with rfl|b
    · exact W
    obtain ⟨_,t,rfl⟩ := Finset.mem_image.mp b
    exact (R _ t).trans_lt W)
  have pin := (congrArg v A.symm).trans (P.pin _ h.le (A.symm ▸ J))
  have FX := D.fix _ (m _ h.le).1 B
  refine ⟨v ∘ g,fun _ t _ l b => P.mono _ (M _ t) _ (M _ l)
    (OrderOn.top (f:=id) (fun _ _ _ _ a => a) T D.lt.le _ t _ l b),?_,?_,?_,?_⟩
  · intro z t a
    have p : x 0 ≤ x i := (Nat.zero_le i).eq_or_lt.elim
      (fun t => (congrArg x t).le) (fun t => (e.shape.left _ _ t h.le).le)
    have b := a.trans_eq (D.fix _ (m _ (Nat.zero_le n)).1 (p.trans_lt B))
    have c := K _ (b.trans_le (p.trans X.le))
    exact (congrArg v c).trans (P.fix _ (c ▸ M _ t) b)
  · intro a p t
    have l := p.lt_of_ne fun e => by subst a; exact lt_irrefl _ (low _ t)
    rcases (I _ l).eq_or_lt with rfl|s
    · exact (congrArg v ((congrArg g ((congrArg f A).trans D.one)).trans Z)).trans
        (pin.trans FX.symm)
    have b := (e.shape.right _ _ s h.le).trans_eq A
    have c := (congrArg g (D.fix _ (m _ p).2 b)).trans (K _ (D.small _ (m _ p).2 b))
    exact (congrArg v c).trans ((P.pin _ p (c ▸ M _ t)).trans
      (D.fix _ (m _ p).1 ((e.shape.le _ p).trans_lt b)).symm)
  · intro z u
    have q : v (g z) ≤ x i := (R _ u).eq_or_lt.elim
      (fun t => ((congrArg v t).trans pin).le)
      (fun t => ((P.mono _ (M _ u) _ J t).trans_eq pin).le)
    exact (q.trans_eq FX.symm).trans_lt (H.left _ _ h le_rfl)
  exact fun _ _ _ d b => P.keep _ _ _ (L _ _ _ d (T _ (b _ le_rfl).2))
    (fun _ h => ⟨M _ (b _ h).1,M _ (b _ h).2⟩)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.PairDrop.moved
