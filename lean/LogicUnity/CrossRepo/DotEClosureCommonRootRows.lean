import LogicUnity.CrossRepo.DotEClosureCommonRootReflection

namespace LogicUnity.CrossRepo.DotEClosureCommonRootRows
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsClosure
  JointPinsRoom JointPinsOriginRigidity JointPinsFiniteGapRigidity
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsSlidingDichotomy
open JointPinsPointwiseLeast (nextSucc covBy_nextSucc nextSucc_le_of_lt)
open DotEClosureCommonRootReflection
open SubtleOmega
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {m:Ω}

/-- Append a literal common roof above all proper root coordinates. -/
def withRoof (n:ℕ) (x:ℕ→Root m) (h:Ω) : ℕ→Ω :=
  fun i=>if i≤n then (x i).1 else h

/-- A root row is witnessed by a native joint row with one
extra last pin. The last proper root is a pin, NOT the external
response roof. This is essential for preserving membership in
the common-cap root order under responses. -/
def RootRow (n:ℕ) (x y:ℕ→Root m) : Prop :=
  ∃ h:Ω,(y n).1<h∧E (n+1) (withRoof n x h) (withRoof n y h)

theorem RootRow.shape {n:ℕ} {x y:ℕ→Root m} (Q:RootRow n x y) :
    Shape n x y := by
  obtain ⟨h,hy,Q⟩:=Q
  refine ⟨?_,?_,?_⟩
  · intro i j ij jn
    have H:=Q.shape.left i j ij (jn.trans (Nat.le_succ _))
    change (x i).1<(x j).1
    simpa [withRoof,ij.le.trans jn,jn] using H
  · intro i j ij jn
    have H:=Q.shape.right i j ij (jn.trans (Nat.le_succ _))
    change (y i).1<(y j).1
    simpa [withRoof,ij.le.trans jn,jn] using H
  · intro i hi
    have H:=Q.shape.le i (hi.trans (Nat.le_succ _))
    change (x i).1≤(y i).1
    simpa [withRoof,hi] using H

/-- Trim a common external roof to the successor of the last
proper right pin. This is legitimate for every width because
the response pins that last proper point, bounding every test
below the new roof. No arbitrary lowering of both roofs. -/
theorem RootRow.trim {n:ℕ} {x y:ℕ→Root m} (Q:RootRow n x y)
    {k:Ω} (K:(y n).1⋖k) :
    E (n+1) (withRoof n x k) (withRoof n y k) := by
  classical
  have sh:=Q.shape
  obtain ⟨h,hy,Q⟩:=Q
  have ky:k≤h:=le_of_not_gt (K.2 hy)
  have shape:Shape (n+1) (withRoof n x k) (withRoof n y k):=by
    refine ⟨?_,?_,?_⟩
    · intro i j ij jn
      have in':i≤n:=by omega
      by_cases jn':j≤n
      · simpa [withRoof,in',jn'] using sh.left i j ij jn'
      have eq:j=n+1:=by omega
      subst j
      have ix:(x i).1≤(x n).1:=in'.eq_or_lt.elim
        (fun e=>(congrArg (fun j=>(x j).1) e).le) (fun l=>(sh.left i n l le_rfl).le)
      simpa [withRoof,in'] using ix.trans_lt ((show (x n).1 ≤ (y n).1 from sh.le n le_rfl).trans_lt K.lt)
    · intro i j ij jn
      have in':i≤n:=by omega
      by_cases jn':j≤n
      · simpa [withRoof,in',jn'] using sh.right i j ij jn'
      have eq:j=n+1:=by omega
      subst j
      have iy:(y i).1≤(y n).1:=in'.eq_or_lt.elim
        (fun e=>(congrArg (fun j=>(y j).1) e).le) (fun l=>(sh.right i n l le_rfl).le)
      simpa [withRoof,in'] using iy.trans_lt K.lt
    · intro i hi
      by_cases hn : n < i
      · have eq:i=n+1:=by omega
        subst i
        simp [withRoof]
      simpa [withRoof,le_of_not_gt hn] using sh.le i (le_of_not_gt hn)
  refine unfold_E.mpr ⟨shape,?_⟩
  intro F Fl
  have Fl':∀ z∈F,z<k:=by simpa [withRoof] using Fl
  let G:=insert (y n).1 F
  have LG:∀ z∈G,z<withRoof n y h (n+1):=by
    intro z hz
    have zl:=Finset.mem_insert.mp hz
    simp only [withRoof,show ¬n+1≤n by omega,if_false]
    exact zl.elim (fun e=>e ▸ hy) (fun h=>(Fl' _ h).trans_le ky)
  obtain ⟨f,P⟩:=Q.respond G LG
  have I:F⊆G:=Finset.subset_insert _ _
  have yG:(y n).1∈G:=by simp [G]
  have fy:f (y n).1=(x n).1:=by
    simpa [withRoof] using P.pin n (by omega) (show withRoof n y h n∈G by simpa [withRoof] using yG)
  refine ⟨f,fun _ p _ q l=>P.mono _ (I p) _ (I q) l,?_,?_,?_,
    fun n u v e onF=>P.keep n u v e (fun i hi=>⟨I (onF i hi).1,I (onF i hi).2⟩)⟩
  · intro z hz zl
    exact P.fix _ (I hz) (by simpa [withRoof] using zl)
  · intro i hi hz
    by_cases iN:i≤n
    · simpa [withRoof,iN] using P.pin i hi (I (by simpa [withRoof,iN] using hz))
    have eq:i=n+1:=by omega
    subst i
    exact (lt_irrefl k (Fl' k (by simpa [withRoof] using hz))).elim
  · intro z hz
    have zl:=K.le_of_lt (Fl' z hz)
    have fx:f z≤(x n).1:=zl.eq_or_lt.elim
      (fun eq=>(congrArg f eq).le.trans_eq fy) (fun l=>(P.mono _ (I hz) _ yG l).le.trans_eq fy)
    simpa [withRoof] using fx.trans_lt ((show (x n).1 ≤ (y n).1 from sh.le n le_rfl).trans_lt K.lt)

/-- Genuine forward E-style response law on the common-root
order, at every joint width. The response preserves smaller
RootRows by loading their literal immediate roofs and trimming
the resulting mapped rows. -/
theorem RootRow.respond (hreg:OmegaRegular Ω) {n:ℕ}
    {x y:ℕ→Root m} (Q:RootRow n x y) (F:Finset (Root m))
    (L:∀ z∈F,z<y n) :
    ∃ g:Root m→Root m,Response n x y RootRow RootRow F g := by
  classical
  haveI:NoMaxOrder Ω:=hreg.noMaxOrder
  let k:=nextSucc (y n).1
  have K:(y n).1⋖k:=covBy_nextSucc _
  have Short:=Q.trim K
  let G:Finset Ω:={(y n).1}∪F.image (fun z=>z.1)∪F.image (fun z=>nextSucc z.1)
  have inc1:∀ z∈F,z.1∈G:=fun z hz=>Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
  have inc2:∀ z∈F,nextSucc z.1∈G:=fun z hz=>Finset.mem_union_right _
    (Finset.mem_image_of_mem _ hz)
  have yG:(y n).1∈G:=by simp [G]
  have LG:∀ z∈G,z<withRoof n y k (n+1):=by
    intro z hz
    simp only [withRoof,show ¬n+1≤n by omega,if_false]
    rcases Finset.mem_union.mp hz with h|h
    · rcases Finset.mem_union.mp h with h|h
      · obtain rfl:=Finset.mem_singleton.mp h
        exact K.lt
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
      exact (show v.1<(y n).1 from L v hv).trans K.lt
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
    exact (nextSucc_le_of_lt (show v.1<(y n).1 from L v hv)).trans_lt K.lt
  obtain ⟨f,P⟩:=Short.respond G LG
  have fy:f (y n).1=(x n).1:=by
    simpa [withRoof] using P.pin n (by omega) (show withRoof n y k n∈G by simpa [withRoof] using yG)
  have below:∀ z∈F,f z.1<(x n).1:=fun z hz=>
    (P.mono _ (inc1 z hz) _ yG (L z hz)).trans_eq fy
  have Rootf:∀ z∈F,f z.1<m∧Reach (f z.1) m:=by
    intro z hz
    have R:Reach z.1 (y n).1:=z.property.2.lower (L z hz).le (y n).property.1.le
    have R':Reach (f z.1) (x n).1:=fy ▸ P.keep 0 _ _ R (fun _ _=>⟨inc1 z hz,yG⟩)
    exact ⟨(below z hz).trans (x n).property.1,reach_trans R' (x n).property.2⟩
  let g (z:Root m):Root m:=if hz:z∈F then ⟨f z.1,Rootf z hz⟩ else x 0
  have gv (z:Root m) (hz:z∈F):(g z).1=f z.1:=by simp [g,hz]
  refine ⟨g,⟨?_,?_,?_,?_,?_⟩⟩
  · intro z hz w hw zw
    change (g z).1<(g w).1
    rw [gv z hz,gv w hw]
    exact P.mono _ (inc1 z hz) _ (inc1 w hw) zw
  · intro z hz za
    apply Subtype.ext
    rw [gv z hz]
    exact P.fix _ (inc1 z hz) (by simpa [withRoof] using za)
  · intro i hi hy
    apply Subtype.ext
    rw [gv _ hy]
    simpa [withRoof,hi] using P.pin i (hi.trans (Nat.le_succ _))
      (show withRoof n y k i∈G by simpa [withRoof,hi] using inc1 _ hy)
  · intro z hz
    change (g z).1<(x n).1
    rw [gv z hz]
    exact below z hz
  · intro l s t E onF
    let r:=nextSucc (t l).1
    have Kr:(t l).1⋖r:=covBy_nextSucc _
    have ER:=E.trim Kr
    have rG:r∈G:=inc2 _ (onF l le_rfl).2
    have S':∀ i≤l+1,withRoof l s r i∈G∧withRoof l t r i∈G:=by
      intro i hi
      by_cases iL:i≤l
      · simpa [withRoof,iL] using And.intro (inc1 _ (onF i iL).1) (inc1 _ (onF i iL).2)
      have eq:i=l+1:=by omega
      subst i
      simp [withRoof,rG]
    have ER':=P.keep (l+1) _ _ ER S'
    refine ⟨f r,?_,?_⟩
    · rw [show ((g∘t) l).1=f (t l).1 from gv _ (onF l le_rfl).2]
      exact P.mono _ (inc1 _ (onF l le_rfl).2) _ rG Kr.lt
    refine ER'.congr ?_ ?_
    · intro i hi
      by_cases iL:i≤l
      · simpa [withRoof,iL] using (gv _ (onF i iL).1).symm
      have eq:i=l+1:=by omega
      subst i
      simp [withRoof]
    · intro i hi
      by_cases iL:i≤l
      · simpa [withRoof,iL] using (gv _ (onF i iL).2).symm
      have eq:i=l+1:=by omega
      subst i
      simp [withRoof]

#print axioms RootRow.shape
#print axioms RootRow.trim
#print axioms RootRow.respond
end LogicUnity.CrossRepo.DotEClosureCommonRootRows
