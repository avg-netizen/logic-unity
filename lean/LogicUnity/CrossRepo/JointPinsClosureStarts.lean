import LogicUnity.CrossRepo.JointPinsClosureCutSuccessors

/-!
# A finite test counting the starting points of strict reaches

In a copy fixing the left endpoint, no source of a strict reach
can move past all preceding sources if there are finitely many.
The same test controls a limit and its immediate successor.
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


variable {r u : Ω} {F : Finset Ω} {f : Ω → Ω}

def Starts (q d : Ω) := {z | q < z ∧ z < d ∧ Recurrent z}

theorem quiet_recurrent (Z : Quiet d c) (l : d < c)
    (h : q < d) (M : ∀ z < d, ∃ w < d, z < w) : Recurrent d := by
  classical
  intro F low
  let A := insert q F
  have m : A.Nonempty := Finset.insert_nonempty _ _
  have k : A.max' m < d := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun t => t.trans_lt h) (low _)
  obtain ⟨w,v,j⟩ := M _ k
  refine ⟨w,v,fun _ b => (A.le_max' _ (Finset.mem_insert_of_mem b)).trans_lt j,?_⟩
  rintro n x y ⟨e,X,Y,_,i,k,g⟩
  exact (g.ne (Z _ _ _ e Y.ge (Y.trans_lt l) _ k
    ((e.shape.left _ _ k le_rfl).trans_eq X))).elim

theorem Starts.lower (h : r ≤ d) : Starts q r ⊆ Starts q d :=
  fun _ m => ⟨m.1,m.2.1.trans_le h,m.2.2⟩

theorem Starts.bound (D : (Starts q d).Finite) (H : PosCopy a u F f)
    (Q : q ∈ F) (K : f q = q) (g : q < d)
    (B : D.toFinset ⊆ F) (m : d ∈ F)
    (R : ∀ z ∈ insert d D.toFinset, Recurrent (f z)) :
    d ≤ f d := by
  classical
  by_contra! l
  have mem (z) : z ∈ D.toFinset ↔ q < z ∧ z < d ∧ Recurrent z := D.mem_toFinset
  refine no_injection_insert (fun j => (lt_irrefl _) ((mem _).mp j).2.1)
    H.mono (Finset.insert_subset m B) ?_
  intro z j
  refine (mem _).mpr ⟨?_,?_,R z j⟩
  · have b : q < z := (Finset.mem_insert.mp j).elim
      (fun t => g.trans_eq t.symm) (fun t => ((mem _).mp t).1)
    exact K.ge.trans_lt (H.mono _ Q _ (Finset.insert_subset m B j) b)
  rcases Finset.mem_insert.mp j with rfl|j
  · exact l
  exact (H.mono _ (B j) _ m ((mem _).mp j).2.1).trans l

include hreg in
theorem Starts.test (D : (Starts q d).Finite) (g : q < d) (w : d ⋖ r)
    (U : Recurrent d) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ r) ∧
      ∀ F, A ⊆ F → ∀ a u f, PosCopy a u F f → f q = q → d ≤ f d := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  choose s h using exists_covBy_of_noMaxOrder (Ω:=Ω)
  let T := insert d D.toFinset
  let A := insert q (T ∪ T.image s)
  have V (z) (j : z ∈ T) : z ≤ d ∧ Recurrent z := by
    rcases Finset.mem_insert.mp j with rfl|j
    · exact ⟨le_rfl,U⟩
    have P : z ∈ Starts q d := D.mem_toFinset.mp j
    exact ⟨P.2.1.le,P.2.2⟩
  refine ⟨A,?_,?_⟩
  · intro z m
    simp only [A,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|m|m
    · exact g.le.trans w.le
    · exact (V z m).1.trans w.le
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp m
    exact le_of_not_gt ((h y).2 ((V y j).1.trans_lt w.lt))
  intro F B a u f H k
  have b : T ⊆ F := fun _ m => B (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))
  refine Starts.bound D H (B (Finset.mem_insert_self _ _)) k g
    (fun _ m => b (Finset.mem_insert_of_mem m)) (b (Finset.mem_insert_self _ _)) ?_
  intro z j
  have M : s z ∈ F := B (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ j)))
  have R := (next_iff (h z)).mpr (V z j).2
  exact recurrent (H.keep _ _ _ R (fun _ _ => ⟨b j,M⟩)) (H.mono _ (b j) _ M (h z).lt)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.quiet_recurrent
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Starts.test
