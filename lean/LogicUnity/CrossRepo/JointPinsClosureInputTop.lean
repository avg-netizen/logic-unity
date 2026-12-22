import LogicUnity.CrossRepo.JointPinsClosureInputLimit

/-!
# Finite tests below a cut and closure at a flat limit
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

include hreg in
theorem stamp_below (T : ∀ c < j, LastAt p c) (q : v < j) (Y : DirectPin p v k) (g : p < v)
    (K : v ⋖ k) : PinStamp p v k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  induction v using WellFoundedLT.induction generalizing k with
  | ind v ih =>
    suffices H : ∃ A : Finset Ω, (∀ z ∈ A, z ≤ k) ∧
        ∀ ⦃F s b f⦄, A ⊆ F → PosCopy s b F f → f p = p →
          ∀ w l, p < w → w < v → DirectPin p w l → w < f v by
      obtain ⟨A,L,W⟩ := H
      refine ⟨{p,v,k} ∪ A,?_,?_⟩
      · intro z i
        simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
        rcases i with (rfl|rfl|rfl)|i
        exacts [g.le.trans K.le,K.le,le_rfl,L _ i]
      intro F s b f I P X
      have p' : p ∈ F := I (by simp)
      have v' : v ∈ F := I (by simp)
      have Z := Y.map P p' v' (I (by simp))
      rw [X] at Z
      exact le_of_not_gt fun h => lt_irrefl _ (W (fun _ m => I (by simp [m])) P X _ _
        (X.symm.trans_lt (P.mono _ p' _ v' g)) h Z)
    by_cases M : ∃ w l, p < w ∧ w < v ∧ DirectPin p w l
    · obtain ⟨w,l,s,b,H⟩ := M
      obtain ⟨r,a,G,B,Q,E⟩ := T _ q _ _ s b H
      obtain ⟨c,C'⟩ := exists_covBy_of_noMaxOrder r
      obtain ⟨A,L,Z⟩ := ih _ B (B.trans q) (Q.pull (reach_refl _) G C') G C'
      refine ⟨{r,v} ∪ A,?_,?_⟩
      · intro z i
        simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
        rcases i with (rfl|rfl)|i
        exacts [B.le.trans K.le,K.le,(L _ i).trans ((le_of_not_gt (C'.2 B)).trans K.le)]
      intro F s b f I P X w l h V R
      exact (E _ _ h V R).trans_lt ((Z (fun _ m => I (by simp [m])) P X).trans_lt
        (P.mono _ (I (by simp)) _ (I (by simp)) B))
    exact ⟨∅,by simp,fun {_ _ _ _} _ _ _ _ _ h a P => (M ⟨_,_,h,a,P⟩).elim⟩

/-- At a flat cut the top of every finite test can be moved to
a sufficiently late earlier input before applying its pin. -/
theorem InputLimit.pin (T : InputLimit b j) (R : FlatRoof b j) (K : j ⋖ k) :
    DirectPin b j k := by
  classical
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact T.lt.trans K.lt
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact K.lt
  · intro i q
    interval_cases i
    exacts [T.lt.le,le_rfl]
  intro F L
  let A := insert b (F.filter (· < j))
  have m := Finset.insert_nonempty b (F.filter (· < j))
  have z : A.max' m < j := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun e => e.trans_lt T.lt) (fun s => (Finset.mem_filter.mp s).2)
  obtain ⟨w,u,g,h,s,Y⟩ := T.near _ z
  have W (a) (i : a ∈ F) := K.le_of_lt (L _ i)
  have B (a) (i : a ∈ F) (v : a < j) : a < w :=
    (A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨i,v⟩))).trans_lt g
  let f := Function.update id j w
  have D : PosCopy j b F f := R.down T.reach W B s.le h
  have P : PosCopy k b F f := ⟨D.mono,D.fix,fun _ i => (D.bound _ i).trans K.lt,D.keep⟩
  have J : f j = w := Function.update_self ..
  have E' (a) (i : a ∈ F) : f a ≤ w := by
    rcases (W _ i).eq_or_lt with rfl|v
    · exact J.le
    exact (show f a = a from Function.update_of_ne v.ne _ _).le.trans (B _ i v).le
  have I (a) (i : a ∈ F.image f) : a ≤ w := by
    obtain ⟨_,t',rfl⟩ := Finset.mem_image.mp i
    exact E' _ t'
  let F' := insert w (F.image f)
  have W' : w ∈ F' := Finset.mem_insert_self _ _
  have L' (a) (i : a ∈ F') : a ≤ w := (Finset.mem_insert.mp i).elim Eq.le (I _)
  obtain ⟨g,H⟩ := Y.respond F'
    (fun _ i => (L' _ i).trans_lt (Y.shape.right 0 1 (by decide) le_rfl))
  have V : g w = b := H.pin 0 (by decide) W'
  have Q : PosCopy k b F' g := by
    refine ⟨H.mono,H.fix,?_,H.keep⟩
    intro a i
    exact (L' _ i).eq_or_lt.elim (fun e => ((congrArg g e).trans V).trans_lt (T.lt.trans K.lt))
      (fun l => ((H.mono _ i _ W' l).trans_eq V).trans (T.lt.trans K.lt))
  have P' := P.comp (Q.restrict (Finset.subset_insert _ _))
  refine ⟨_,P'.mono,P'.fix,?_,P'.bound,P'.keep⟩
  intro i r n
  interval_cases i
  · exact (congrArg g J).trans V
  exact (lt_irrefl k (L _ n)).elim

#print axioms stamp_below
#print axioms InputLimit.pin

end LogicUnity.CrossRepo.JointPinsClosure
