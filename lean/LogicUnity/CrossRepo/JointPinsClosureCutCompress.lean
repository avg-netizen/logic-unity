import LogicUnity.CrossRepo.JointPinsClosureCutEnd

/-!
# Compression through the successor of the last tested limit

At the supremum, all finite tests through its successor can
be copied back below the supremum with the open lower interval
fixed. Either the start stays fixed or its image can be chosen
arbitrarily high. Both alternatives carry a recurrent motion.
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



variable {F : Finset Ω} {f : Ω → Ω} {r : Ω}

theorem CutEnd.compress (L : CutEnd d a t) (U : RestartObstruction q d t S)
    (w : a ⋖ p) (k : r < a) (F : Finset Ω) (low : ∀ z ∈ F, z ≤ p) :
    ∃ f, PosCopy a d F f ∧ d ≤ f d ∧ (f d = d ∨ r < f d) ∧
      r < f a ∧ f p < a ∧ Reach (f d) (f p) ∧ Reach (f a) (f p) ∧
      Motion (o) (f p) (f d) (f a) := by
  classical
  obtain ⟨b,g,l,A⟩ := L.below _ k
  obtain ⟨B,m,K⟩ := A.2 _ A.1 le_rfl
  have N := L.critical w
  unfold RaisedTest at N
  push Not at N
  let G := insert (o) (insert d (insert b (insert a (insert p (B ∪ F)))))
  have D : d ∈ G := by simp [G]
  have O : o ∈ G := by simp [G]
  have H : b ∈ G := by simp [G]
  have Y : a ∈ G := by simp [G]
  have P : p ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ j => by simp [G,j]
  have M : ∀ z ∈ G, z ≤ p := by
    intro z j
    simp only [G,Finset.mem_insert,Finset.mem_union] at j
    rcases j with rfl|rfl|rfl|rfl|rfl|j|j
    exacts [botElem_le hreg _,(L.lt.trans w.lt).le,(l.trans w.lt).le,
      w.le,le_rfl,(m _ j).trans (l.trans w.lt).le,low _ j]
  obtain ⟨J,I,u,v,f,T,h,x⟩ := N G M
  have f' := T.restrict I
  have b' := K G (fun _ h => by simp [G,h]) _ _ _ f' h
  have fA := b'.trans_lt (f'.mono _ H _ Y l)
  have dv := h.trans_lt (f'.mono _ D _ Y L.lt)
  have R : Reach (f a) (f p) := f'.keep _ _ _
    ((next_iff w).mpr (L.recurrent hreg U)) (fun _ _ => ⟨Y,P⟩)
  have z' := le_of_not_gt (w.2 L.bound)
  have W : Reach (f d) (f p) := f'.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (L.lt.trans w.lt).le z') (fun _ _ => ⟨D,P⟩)
  obtain ⟨c,g',l',A'⟩ := L.below _ x
  have m' := (A'.level.blocks (R.param dv) g'.le).trans_lt l'
  have gD : f d = d ∨ r < f d := by
    rcases h.eq_or_lt with v'|v'
    · exact Or.inl v'.symm
    exact Or.inr (g.trans (lt_of_not_ge fun k =>
      fA.not_ge ((f'.mono _ Y _ P w.lt).le.trans (A.level.blocks (W.param v') k))))
  have z (s) (j : s ∈ G) : f s < a := (M _ j).eq_or_lt.elim
    (fun k => (congrArg f k).trans_lt m') (fun k => (f'.mono _ j _ P k).trans m')
  have Q : PosCopy a v G f := ⟨f'.mono,f'.fix,z,f'.keep⟩
  have E (s) (j : s ∈ G) (u : d ≤ s) : d ≤ f s :=
    u.eq_or_lt.elim (fun t => h.trans_eq (congrArg f t))
      (fun t => h.trans (Q.mono _ D _ j t).le)
  have V := U.limit.clip hreg U.lt.le U.base.bound Q
    (fun _ j => (M _ j).trans z') (fun _ j => ((z _ j).trans L.bound).le) E L.lt.le
  have t' := (L.motion hreg U w).map V O D Y P
  have e : resetAt d f (o) = (o) := V.fix _ O ((botElem_le hreg _).trans_lt U.limit.1)
  refine ⟨resetAt d f,V.restrict Z,?_⟩
  rw [e] at t'
  refine ⟨?_,?_,?_,?_,?_,?_,t'⟩ <;>
    simp only [resetAt,if_neg (lt_irrefl d),if_neg L.lt.not_gt,if_neg (L.lt.trans w.lt).not_gt]
  exacts [h,gD,g.trans fA,m',W,R]

theorem CutEnd.moving_recurrent (L : CutEnd d a t) (U : RestartObstruction q d t S)
    (k : r < a) :
    ∃ z y b, d ≤ z ∧ (z = d ∨ r < z) ∧ r < y ∧ b < a ∧
      Reach z b ∧ Recurrent y ∧ Motion (o) b z y := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder a
  obtain ⟨f,_,g,h,k',m,W,R,N⟩ := L.compress hreg U w k ∅ (by simp)
  exact ⟨_,_,_,g,h,k',m,W,JointPinsRoom.recurrent R N.hi,N⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.CutEnd.compress
#print axioms LogicUnity.CrossRepo.JointPinsClosure.CutEnd.moving_recurrent
