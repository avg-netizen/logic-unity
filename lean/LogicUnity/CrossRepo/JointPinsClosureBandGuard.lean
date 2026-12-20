import LogicUnity.CrossRepo.JointPinsClosureBandRestore

/-!
# A finite lower test at the end of the new interval

A copy that fixes d preserves the existing prefix test.
If d moves at least to a, the motion at a forces its image
past a. Restoring the prefix through p then gives the same
bound on the endpoint. The resulting support also controls
proper pins in marked responses.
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



variable {i : ℕ}

def BandTest (d a c : Ω) :=
  ∃ A : Finset Ω, (∀ z ∈ A, z ≤ c) ∧ ∀ F, A ⊆ F →
    ∀ r f, PosCopy r d F f → (f d = d ∨ a ≤ f d) → c ≤ f c

variable {δ : Ω}

theorem ProperBand.test (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) : BandTest d a c := by
  classical
  obtain ⟨A,L,H⟩ := B.level
  let G := insert (o) (insert d (insert a (insert p (insert c A))))
  have O : o ∈ G := by simp [G]
  have D : d ∈ G := by simp [G]
  have X : a ∈ G := by simp [G]
  have P : p ∈ G := by simp [G]
  have C' : c ∈ G := by simp [G]
  have I : A ⊆ G := fun _ m => by simp [G,m]
  have h := B.step.le.trans B.low
  have T : ∀ z ∈ G, z ≤ c := by
    intro z m
    simp only [G,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|m
    exacts [botElem_le hreg _,B.first.lt.le.trans h,h,B.low,le_rfl,L _ m]
  refine ⟨G,T,?_⟩
  intro F Z u f K fd
  have Q := K.restrict Z
  rcases fd with v|v
  · refine H _ I _ _ _ Q ?_
    intro z m l
    rcases l.eq_or_lt with rfl|l
    exacts [v, Q.fix _ m l]
  by_contra! k
  have V (z) (m : z ∈ G) : f z ≤ c := (T _ m).eq_or_lt.elim
    (fun z => ((congrArg f z).trans_lt k).le)
    (fun z => ((Q.mono _ m _ C' z).trans k).le)
  have s : a < f d := v.lt_of_ne (by
    intro s
    have N := (B.first.motion hreg U B.step).map Q O D X P
    rw [Q.fix _ O ((botElem_le hreg _).trans_lt U.limit.1),← s] at N
    exact B.still hreg U (V a X) ⟨_,N⟩)
  have W := B.restore hreg U Q D P (le_of_not_gt (B.step.2 s)) T V
  have J := H _ I _ _ _ W (fun _ _ l => if_pos (l.trans (B.first.lt.trans B.step.lt).le))
  rcases B.low.eq_or_lt with rfl|e
  · exact k.not_ge ((le_of_not_gt (B.step.2 s)).trans
      (Q.mono _ D _ P (B.first.lt.trans B.step.lt)).le)
  exact J.not_gt ((show restoreThrough p f c = f c from if_neg e.not_ge).trans_lt k)

theorem ProperBand.proper (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (e : E n x y)
    (v : y n < δ) (j : i < n) (g : a ≤ x i) (l : x i ≤ c)
    (M : Marked (Response n x y E E) (y n) d d) : y i ≤ c := by
  classical
  by_contra! h
  have A := B.first.lt.le.trans g
  have u := U.base.proper _ _ _ e v _ j (U.limit.1.le.trans A) (l.trans B.high)
  obtain ⟨W,K,T⟩ := B.test hreg U
  let F := insert d (insert c (insert (y i) W))
  have D : d ∈ F := by simp [F]
  have H : c ∈ F := by simp [F]
  have Y : y i ∈ F := by simp [F]
  have z := e.shape.right _ _ j le_rfl
  obtain ⟨f,V,P,fd⟩ := U.local_respond e v j (A.trans (e.shape.le _ j.le)) u M F (by
    intro x m
    simp only [F,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|m
    exacts [A.trans_lt ((e.shape.le _ j.le).trans_lt z),h.trans z,z,(K _ m).trans_lt (h.trans z)])
  have R : Reach (f d) (f (y i)) := P.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (A.trans (e.shape.le _ j.le)) u)
    (fun _ _ => ⟨D,Y⟩)
  rw [V.pin _ j.le Y] at R
  have W' : f d = d ∨ a ≤ f d := fd.eq_or_lt.elim (fun k => Or.inl k.symm)
    (fun k => Or.inr (le_of_not_gt fun l =>
      (B.first.liftable hreg U).zero _ k l (R.lower l.le g)))
  have c' := T F (fun _ i => by simp [F,i]) _ _ P W'
  exact l.not_gt ((c'.trans_lt (P.mono _ H _ Y h)).trans_eq (V.pin _ j.le Y))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.test
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.proper
