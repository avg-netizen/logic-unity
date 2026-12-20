import LogicUnity.CrossRepo.JointPinsClosureSplitMarked

/-!
# Simultaneous restoration and transfer to full reach

At the chosen cuts one can reset any positive copy fixing the
lower endpoint, even in the presence of arbitrarily late motions
to that endpoint. At their supremum, reach with the lower
endpoint as parameter already implies full reach.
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



theorem SplitCut.restore (B : SplitCut (o) d b t) (U : TowerBoundary q d t S)
    (a : Ω) : SplitRestore (o) d b t a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro F f P
    have h := P.raised.trans_lt (P.copy.bound _ P.cut)
    refine ⟨restore_order P.copy.mono P.cut P.raised,fun _ _ l => if_pos l.le,?_,?_⟩
    · intro z m
      rcases le_or_gt z b with l|l
      · exact (show restoreThrough b f z = z from if_pos l).trans_lt (l.trans_lt h)
      exact (show restoreThrough b f z = f z from if_neg l.not_ge).trans_lt
        (P.copy.bound _ m)
    intro n x y e m
    rcases le_or_gt (y n) b with l|l
    · have Y (i) (j : i ≤ n) : y i ≤ b := j.eq_or_lt.elim
        (fun k => (congrArg y k).le.trans l) (fun k => (e.shape.right _ _ k le_rfl).le.trans l)
      exact e.congr (fun _ j => (show restoreThrough b f _ = _ from
        if_pos ((e.shape.le _ j).trans (Y _ j))).symm)
        (fun _ j => (show restoreThrough b f _ = _ from if_pos (Y _ j)).symm)
    by_cases J : ∃ i < n, d ≤ y i
    · obtain ⟨i,j,g⟩ := J
      by_cases M : Marked (Response n x y E E) (y n) d d
      · exact P.marked hreg B U e m l j g M ih
      exact P.exceptional hreg B U e m l j g M
    push Not at J
    exact P.last hreg B U e m l J

theorem SplitCut.age_copy (B : SplitCut (o) d b t) (U : TowerBoundary q d t S)
    (k : b < a) (R : Age d a c) (v : c ≤ t)
    (F : Finset Ω) (low : ∀ z ∈ F, z < c) :
    ∃ f, PosCopy a b F f ∧ ∀ z ∈ F, z ≤ b → f z = z := by
  classical
  obtain ⟨A,L,M⟩ := B.strong.2 _ B.low.le le_rfl
  let G := insert (o) (insert d (insert b (A ∪ F)))
  have D : d ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ j => by simp [G,j]
  have h := k.trans_le R.le
  have W : ∀ z ∈ G, z < c := by
    intro z m
    simp only [G,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|m|m
    exacts [(botElem_le hreg _).trans_lt h,B.low.trans h,h,(L _ m).trans_lt h,low _ m]
  obtain ⟨f,H⟩ := E.respond R G W
  have Q : PosCopy a d G f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have fd : f d = d := H.pin 0 (by decide) D
  have fb := M _ (fun _ i => by simp [G,i]) _ _ _ Q fd.ge
  have P : SplitCopy (o) d b t a G f :=
    ⟨Q,D,by simp [G],by simp [G],fd,fb,fun _ j => (W _ j).le.trans v,
      fun _ j => (Q.bound _ j).le.trans (R.le.trans v)⟩
  exact ⟨_,(B.restore hreg U _ _ _ P).restrict Z,fun _ _ k => if_pos k⟩

theorem CutEnd.transfer (L : CutEnd d a t) (U : RestartObstruction q d t S)
    (R : Age d a c) (v : c ≤ t) : Reach a c := by
  classical
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => R.le⟩,?_⟩
  intro F low
  let G := insert d (F.filter (· < a))
  have m : G.Nonempty := Finset.insert_nonempty _ _
  have k : G.max' m < a := (Finset.mem_insert.mp (G.max'_mem m)).elim
    (fun e => e.trans_lt L.lt) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨b,g,l,B⟩ := L.split hreg U k
  obtain ⟨f,H,Z⟩ := B.age_copy hreg U.toTowerBoundary l R v F low
  refine ⟨f,H.mono,?_,?_,H.bound,H.keep⟩
  · intro z m h
    exact Z _ m ((G.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨m,h⟩))).trans g.le)
  intro i j z
  exact (lt_irrefl c (low _ z)).elim

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.SplitCut.restore
#print axioms LogicUnity.CrossRepo.JointPinsClosure.CutEnd.transfer
