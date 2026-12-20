import LogicUnity.CrossRepo.JointPinsClosureRegionLayer

/-!
# A sliding successor excludes all earlier motion at its fixed anchor

Restrict to the row ending one step after the anchor. Sliding that
last point upward makes the whole restricted row available inside
a response. A moving earlier pair would then yield one with strictly
smaller source before the very same fixed anchor.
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


open JointPinsFiniteGapRigidity
open JointPinsSuccInsertInduction (CanSlideUp)
variable {i j : ℕ}

theorem under_anchor (e : E n x y) (u : i < n) (X : x i = q) (Y : y i = q)
    (w : q ⋖ p) : E (i+1) (Function.update x (i+1) p) (Function.update y (i+1) p) := by
  have a : E (i+1) x y := e.restrict (φ:=id) (fun _ _ h _ => h) rfl u
  exact shorten_after_pin w a (Nat.lt_succ_self i) X Y (by
    intro r h
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|k
    · exact Y.trans_lt w.lt
    exact (e.shape.right _ _ k u.le).trans (Y.trans_lt w.lt))

theorem anchor_drop (A : CanSlideUp a p) (w : q ⋖ p)
    (e : E n x y) (h : j < i) (u : i < n)
    (X : x i = q) (Y : y i = q) (l : x j < y j) :
    ∃ m U V, E m U V ∧ i < m ∧ U i = q ∧ V i = q ∧ U j < V j ∧ V j = x j := by
  classical
  let P := Function.update x (i+1) p
  let Q := Function.update y (i+1) p
  have M : E (i+1) P Q := under_anchor e u X Y w
  let F := rowSupport (i+1) P Q
  have L : On F (i+1) P Q := fun _ v =>
    ⟨mem_rowSupport_left v,mem_rowSupport_right v⟩
  have pi : P i = q := (Function.update_of_ne (Nat.lt_succ_self i).ne _ _).trans X
  have qi : Q i = q := (Function.update_of_ne (Nat.lt_succ_self i).ne _ _).trans Y
  have ri := Nat.le_succ i
  have rj := h.le.trans ri
  have pj : P j = x j := Function.update_of_ne (h.trans (Nat.lt_succ_self i)).ne _ _
  have qj : Q j = y j := Function.update_of_ne (h.trans (Nat.lt_succ_self i)).ne _ _
  have top : Q (i+1) = p := Function.update_self ..
  obtain ⟨f,G,g⟩ := A F (top ▸ (L _ le_rfl).2)
  have R := G.2.2.2 _ _ _ M L
  have r : Q (i+1) < (f ∘ Q) (i+1) := by simpa [top] using g
  obtain ⟨k,H⟩ := R.respond F (rowSupport_lt_of_roof_lt M r)
  have P0 := (G.2.1 _ (L _ ri).1 (pi.trans_lt w.lt)).trans pi
  have Q0 := (G.2.1 _ (L _ ri).2 (qi.trans_lt w.lt)).trans qi
  have b := qj.trans_lt ((e.shape.right _ _ h u.le).trans (Y.trans_lt w.lt))
  have P1 := (G.2.1 _ (L _ rj).1 (pj.trans_lt (l.trans (qj.symm.trans_lt b)))).trans pj
  have Q1 := G.2.1 _ (L _ rj).2 b
  have ki : k q = q := (congrArg k Q0.symm).trans
    ((H.pin i ri (show f (Q i) ∈ F from (Q0.trans qi.symm).symm ▸ (L _ ri).2)).trans P0)
  have kj : k (Q j) = x j := (congrArg k Q1.symm).trans
    ((H.pin j rj (show f (Q j) ∈ F from Q1.symm ▸ (L _ rj).2)).trans P1)
  exact ⟨_,_,_,H.keep _ _ _ M L,Nat.lt_succ_self i,(congrArg k pi).trans ki,
    (congrArg k qi).trans ki,H.mono _ (L _ rj).1 _ (L _ rj).2
      (pj.trans_lt (l.trans_eq qj.symm)),kj⟩

theorem slide_before (A : CanSlideUp a p) (w : q ⋖ p)
    (e : E n x y) (h : j < i) (u : i < n) (X : x i = q) (Y : y i = q) :
    x j = y j := by
  let D := {b | ∃ (n : ℕ) (x y : ℕ → Ω), E n x y ∧ i < n ∧ x i = q ∧ y i = q ∧
    x j < y j ∧ x j = b}
  refine (e.shape.le _ (h.le.trans u.le)).eq_or_lt.resolve_right ?_
  intro g
  obtain ⟨b,⟨m,X',Y',E',k,t,v,l,r⟩,K⟩ :=
    (@wellFounded_lt Ω _ _).has_min D ⟨x j,n,x,y,e,u,X,Y,g,rfl⟩
  obtain ⟨s,U,V,H,z,a,b',m',d⟩ := anchor_drop A w E' h k t v l
  exact K _ ⟨s,U,V,H,z,a,b',m',rfl⟩ (m'.trans_eq (d.trans r))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.slide_before
