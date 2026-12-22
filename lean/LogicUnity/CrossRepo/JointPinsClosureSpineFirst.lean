import LogicUnity.CrossRepo.JointPinsClosureSpineLower

/-!
# The least marked input in a cofinal interval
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

variable (U : QuietObstruction q d t δ) (D : GuardTail d j t δ)
variable (T : SpineTests d p j c) (M : AnyMotion (botElem hreg) d j)
include U D T M hreg

theorem SpineTests.at_end (R : IsGreatest {w | Reach j w} v) :
    ClusterBound d p j v c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨a,l,H,Q⟩ := D.cofinal.shared U D.low D.bound
  have X := reach_le (show Reach j v from R.1)
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
  by_contra N
  apply K.lt.not_ge
  apply R.2
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => X.trans K.le⟩,?_⟩
  intro F L
  obtain ⟨s,f,P,W,_,_⟩ := T.lower hreg U D M H Q (show Reach j v from R.1)
    X le_rfl (P:=fun _ _ => True) (F:=insert v F) (by
      intro z m
      exact (Finset.mem_insert.mp m).elim Eq.le (fun i => K.le_of_lt (L _ i))) (by
      intro G l
      obtain ⟨s,f,V,h,b,w⟩ := no_clusterBound N l
      exact ⟨_,_,V,h,b,w,trivial⟩)
  have A := P.restrict (show F ⊆ insert v F from Finset.subset_insert _ _)
  refine ⟨f,A.mono,A.fix,fun _ _ m => (lt_irrefl k (L _ m)).elim,?_,A.keep⟩
  intro z r
  exact (K.le_of_lt (L _ r)).eq_or_lt.elim (fun e => (congrArg f e).trans_lt W)
    (fun h => (P.mono _ (Finset.mem_insert_of_mem r) _ (Finset.mem_insert_self _ _) h).trans W)

theorem SpineTests.first_pin (R : Reach j w) (h : j < w) (K : w ⋖ k)
    (B : ClusterBound d p j w c)
    (Z : ∀ u, j ≤ u → u < w → ¬ClusterBound d p j u c) : DirectPin j w k := by
  classical
  obtain ⟨a,l,H,Q⟩ := D.cofinal.shared U D.low D.bound
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact h.trans K.lt
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact K.lt
  · intro i q
    interval_cases i
    exacts [h.le,le_rfl]
  intro F L
  have W (z) (m : z ∈ F) := K.le_of_lt (L _ m)
  let A := insert j (F.filter (· < w))
  have m := Finset.insert_nonempty j (F.filter (· < w))
  let u := A.max' m
  have g : j ≤ u := A.le_max' _ (Finset.mem_insert_self _ _)
  have b : u < w := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun e => e.trans_lt h) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨s,f,P,fu,X,Y⟩ := T.lower hreg U D M H Q R g b.le (F:=insert u F) (P:=(· ≤ ·))
    (by
      intro z m
      exact (Finset.mem_insert.mp m).elim (fun e => e.le.trans b.le) (W _)) (by
      intro G q
      obtain ⟨A,H',T'⟩ := B
      obtain ⟨s,f,V,t,r,v⟩ := no_clusterBound (Z _ g b) (F:=G ∪ A)
        (fun _ i => (Finset.mem_union.mp i).elim (q _) (H' _))
      exact ⟨_,_,V.restrict Finset.subset_union_left,t,r,v,T' Finset.subset_union_right V t r⟩)
  have I : F ⊆ insert u F := Finset.subset_insert _ _
  have P' := P.restrict I
  have E' (z) (i : z ∈ F) (h' : z < w) : f z < j :=
    (A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨i,h'⟩))).eq_or_lt.elim
      (fun v => (congrArg f v).trans_lt fu)
      (fun v => (P.mono _ (I i) _ (Finset.mem_insert_self _ _) v).trans fu)
  have O : OrderOn F (Function.update f w j) := by
    intro z i t r v
    have a := v.trans_le (W _ r)
    rw [Function.update_of_ne a.ne]
    rcases (W _ r).eq_or_lt with rfl|l
    · rw [Function.update_self]
      exact E' _ i a
    rw [Function.update_of_ne l.ne]
    exact P'.mono _ i _ r v
  have keep (n) (x y) (e : E n x y) (m : On F n x y) :
      E n (Function.update f w j ∘ x) (Function.update f w j ∘ y) := by
    have R' : Reach (Function.update f w j w) (f w) := by
      rw [Function.update_self]
      exact (H.closed hreg D.cofinal).lower X Y
    apply (top_iff O W m R').mp
    rw [Function.update_idem,Function.update_eq_self]
    exact P'.keep _ _ _ e m
  refine ⟨Function.update f w j,O,?_,?_,?_,keep⟩
  · intro z i t
    exact (Function.update_of_ne (t.trans h).ne _ _).trans (P'.fix _ i t)
  · intro i s m
    interval_cases i
    exacts [Function.update_self ..,(lt_irrefl k (L _ m)).elim]
  intro z i
  change Function.update f w j z < k
  rcases (W _ i).eq_or_lt with rfl|v
  · rw [Function.update_self]
    exact h.trans K.lt
  rw [Function.update_of_ne v.ne]
  exact (E' _ i v).trans (h.trans K.lt)

#print axioms SpineTests.at_end
#print axioms SpineTests.first_pin

end LogicUnity.CrossRepo.JointPinsClosure
