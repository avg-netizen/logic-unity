import LogicUnity.CrossRepo.JointPinsClosureMinimalMixed

/-!
# The limiting start lies strictly below the moved pair

A response at the least mixed upper endpoint can be required to
fix that endpoint. It then copies a motion there to a lower one,
bounding all admissible starts strictly below the moved output.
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

theorem MinimalMixed.copy (K : MinimalMixed t S)
    (T : Region q t S) (e : E n x y) (h : t < x n) (v : y n < S)
    (j : i < n) (g : q < x i) (l : x i < y i) (u : y i ≤ t)
    (F : Finset Ω) (low : ∀ z ∈ F, z ≤ t) :
    ∃ f, PosCopy (x n) q F f ∧ f q = q ∧ f (y i) = x i ∧ f t = t ∧
      ∀ z ∈ F, z < t → f z < t := by
  classical
  obtain ⟨d,N,J,b⟩ := K.next hreg T e h v j g l u
  have A : Age q (y i) t := JointPinsLaneThresholds.E1_of_reach N.low (b.trans l).le u J.top.1
  have U := T.level hreg
  obtain ⟨W,m,D⟩ := T.level hreg
  let B := insert q (insert (y i) (insert t (W ∪ F)))
  have Q : q ∈ B := by simp [B]
  have Y : y i ∈ B := by simp [B]
  have Z : t ∈ B := by simp [B]
  have I : F ⊆ B := fun _ j => by simp [B,j]
  have L := h.trans_le (e.shape.le _ le_rfl)
  obtain ⟨f,H,V⟩ := T.fixed _ _ _ e v i j (g.trans l).le u B (by
    intro z m'
    simp only [B,Finset.mem_insert,Finset.mem_union] at m'
    rcases m' with rfl|rfl|rfl|m'|m'
    exacts [T.lt.trans L,u.trans_lt L,L,(m _ m').trans_lt L,(low _ m').trans_lt L])
  have P : PosCopy (x n) q B f := ⟨H.mono,fun _ m j => V _ m j.le,H.bound,H.keep⟩
  have R := A.map P Q Y Z
  have fq := V _ Q le_rfl
  have fy := H.pin _ j.le Y
  rw [fq,fy] at R
  have ft := le_antisymm (U.blocks R (l.le.trans u))
    (D _ (fun _ h => by simp [B,h]) _ _ _ P V)
  exact ⟨f,P.restrict I,fq,fy,ft,fun _ m h => (P.mono _ (I m) _ Z h).trans_eq ft⟩

theorem MinimalMixed.lower (K : MinimalMixed t S)
    (T : Region q t S) (e : E n x y) (h : t < x n) (v : y n < S)
    (j : i < n) (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    y i < t ∧ Motion q t (x i) (y i) ∧ ∃ r, Motion q t r (x i) := by
  classical
  let F := ({q,x i,y i,t} : Finset Ω)
  have Q : q ∈ F := by simp [F]
  have X : x i ∈ F := by simp [F]
  have Y : y i ∈ F := by simp [F]
  have Z : t ∈ F := by simp [F]
  obtain ⟨f,G,fq,fy,ft,_⟩ := K.copy hreg T e h v j g l u F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|m
    exacts [T.lt.le,l.le.trans u,u,m.le])
  have L := u.lt_of_ne fun d => l.ne (fy.symm.trans ((congrArg f d).trans (ft.trans d.symm)))
  have R : Motion q t (x i) (y i) := by
    refine ⟨l,unfold_E.mpr ⟨trip_shape g l.le L,?_⟩⟩
    intro A b
    obtain ⟨k,H,xq,xy,_,D⟩ := K.copy hreg T e h v j g l u A
      (fun _ m => (show _ < t from b _ m).le)
    refine ⟨k,H.mono,H.fix,?_,fun _ m => D _ m (b _ m),H.keep⟩
    intro i j m
    interval_cases i
    exacts [xq,xy,(lt_irrefl t (b _ m)).elim]
  have m := R.map G Q X Y Z
  rw [fq,ft,fy] at m
  exact ⟨L,R,_,m⟩

theorem nested_gap (gap : S < C) :
    ∃ q d t p r, Region q t S ∧ MinimalMixed t S ∧ RegionLimit q d t S ∧
      q < d ∧ d < p ∧ p < r ∧ r < t ∧ t < S ∧
      ReachCofinal d t ∧ Reach d t ∧ Motion q t p r ∧
      (∀ b, q ≤ b → Region b t S → b < p → b < d) := by
  obtain ⟨q,t,M,K⟩ := least_mixed hreg gap
  obtain ⟨n,x,y,i,e,h,v,j,g,l,u⟩ := M.witness
  obtain ⟨d,D,a,B⟩ := K.limit hreg M.1 e h v j g l u
  obtain ⟨s,P,r,R⟩ := K.lower hreg M.1 e h v j g l u
  have m : d ≤ r := by
    by_contra! z
    obtain ⟨b,f,k,_,W⟩ := D.2 _ z
    exact f.not_ge (W.over R.2 M.1.bound (i:=1) (by decide)
      (k.trans_le a) (l.le.trans u)).le
  obtain ⟨C',Z⟩ := D.reach hreg (a.trans (l.le.trans u))
  exact ⟨q,d,t,x i,y i,M.1,K,D,D.1,m.trans_lt R.1,l,s,M.1.bound,C',Z,P,B⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MinimalMixed.lower
#print axioms LogicUnity.CrossRepo.JointPinsClosure.nested_gap
