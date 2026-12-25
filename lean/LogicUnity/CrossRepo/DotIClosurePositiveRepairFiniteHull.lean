import LogicUnity.CrossRepo.DotIClosurePositiveRepairFiniteCoreRestore

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame DotIClosureLinked
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
variable {p q r a b x y z d c:Ω}
variable {l n k:ℕ} {W V:List Ω} {F G:Finset Ω} {f g:Ω→Ω}

def FiniteBandGuard (b y q:Ω) (G:Finset Ω):Prop:=
  (∀ j,run reg y j<q→ run reg y j∈G)∧
  ∀ f,PosCopy b G f→∀ j,run reg y (j+1)<q→
    f (run reg y (j+1))=run reg (f y) (j+1)

theorem FiniteBandGuard.mono (K:FiniteBandGuard reg b y q F) (sub:F⊆G):
    FiniteBandGuard reg b y q G :=
  ⟨fun j H=>sub (K.1 j H),fun f Q=>K.2 f (posCopy_mono_subset Q sub)⟩

/-- The finite guard hull for one genuine finite-width pin.
Includes every right offset below the roof and the actual
auxiliary stride-four guard rows. Every label lies below
the chosen outer roof, not just below some unbounded cap. -/
theorem finite_band_guard_hull (cap:Cap reg n p) (cb:crest reg p≤b)
    (w:Width reg k p y) (cy:crest reg p≤y)
    (eq:q=run reg y (k+1)) (qr:q<r) :
    ∃ G:Finset Ω,(∀ t∈G,t<r)∧FiniteBandGuard reg b y q G := by
  classical
  let A:Finset Ω:=(Finset.range (k+1)).image (run reg y)
  let V (i:ℕ):List Ω:=[p,run reg p (i+1),run reg p (i+1+1),run reg p (i+1+2),
     y,run reg y (i+1),q]
  let B:Finset Ω:=(Finset.range k).biUnion (fun i=>(V i).toFinset)
  let G:=A∪B
  have runq (j:ℕ) (jk:j≤k):run reg y j<q:=
    (run_strict reg y (by omega)).trans_eq eq.symm
  have yq:y<q:=(run_ge reg y 0).trans_lt (runq 0 (by omega))
  have low:∀ t∈G,t<r:=by
    intro t ht
    rcases Finset.mem_union.mp ht with e|e
    · obtain ⟨j,jm,rfl⟩:=Finset.mem_image.mp e
      exact (runq _ (by have :=Finset.mem_range.mp jm;omega)).trans qr
    obtain ⟨i,im,tm⟩:=Finset.mem_biUnion.mp e
    have il:i<k:=Finset.mem_range.mp im
    have M:t∈V i:=List.mem_toFinset.mp tm
    simp only [V,List.mem_cons,List.mem_singleton] at M
    rcases M with e|e|e|e|e|e|e
    · exact e ▸ ((lt_crest reg p).trans_le cy).trans (yq.trans qr)
    · exact e ▸ ((run_lt_crest reg p _).trans_le cy).trans (yq.trans qr)
    · exact e ▸ ((run_lt_crest reg p _).trans_le cy).trans (yq.trans qr)
    · exact e ▸ ((run_lt_crest reg p _).trans_le cy).trans (yq.trans qr)
    · exact e ▸ yq.trans qr
    · exact e ▸ (runq _ (by omega)).trans qr
    · exact e.elim (fun E=>E ▸ qr) (by simp)
  refine ⟨G,low,?_,?_⟩
  · intro j J
    have jk:j≤k:=by
      have H:run reg y j<run reg y (k+1):=J.trans_eq eq
      exact Nat.le_of_lt_succ ((run_strict reg y).lt_iff_lt.mp H)
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩)
  · intro f Q j J
    have jk:j+1≤k:=by
      have H:run reg y (j+1)<run reg y (k+1):=J.trans_eq eq
      exact Nat.le_of_lt_succ ((run_strict reg y).lt_iff_lt.mp H)
    apply finite_offset_guard_forces reg cap cb w cy (by omega) jk Q
    intro t ht
    have mem:t∈V j:=by simpa only [V,eq] using ht
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (by omega),List.mem_toFinset.mpr mem⟩)

/-- The joint finite hull for EVERY actual finite-width old-head
crossing on the original finite challenge F. No uniform cap on
the different old heads is required. The added rows need not
be re-closed under all their own tests; we only restore F. -/
def FiniteGuardHull (b:Ω) (F G:Finset Ω):Prop:=
  ∀ (W:List Ω) (q p y:Ω) (l n:ℕ), (∀ t∈W++[q],t∈F)→
    Fact (W++[q]) l→l+1≤W.length→W.head?=some p→W[l]?=some y→
    p<b→Cap reg n p→crest reg p≤b→(∃ z∈W,b≤z)→FiniteBandGuard reg b y q G

theorem finite_guard_hull (FL:∀ t∈F,t<r):
    ∃ G:Finset Ω,F⊆G∧(∀ t∈G,t<r)∧FiniteGuardHull reg b F G := by
  classical
  let A:=((F.sort (·≤·)).sublists.toFinset ×ˢ F) ×ˢ Finset.range (F.card+1)
  have one (i:A):∃ G:Finset Ω,(∀ t∈G,t<r)∧
      ∀ (p y : Ω) (n : ℕ), Fact (i.val.1.1 ++ [i.val.1.2]) i.val.2 →
        (i.val.2) + 1 ≤ (i.val.1.1).length → (i.val.1.1).head? = some p → (i.val.1.1)[i.val.2]? = some y →
        p < b → Cap reg n p → crest reg p ≤ b → (∃ z ∈ i.val.1.1, b ≤ z) →
        FiniteBandGuard reg b y i.val.1.2 G := by
    let W:=i.val.1.1
    let q:=i.val.1.2
    let l:=i.val.2
    by_cases E:∃ p y n,Fact (W++[q]) l∧l+1≤W.length∧W.head?=some p∧W[l]?=some y∧
      p<b∧Cap reg n p∧crest reg p≤b∧(∃ z∈W,b≤z)
    · obtain ⟨p,y,n,T,L,hd,pin,pb,cap,cb,z,zm,bz⟩:=E
      obtain ⟨k,kn,eq,cy,ns,left,right⟩:=finite_core_crossing_data reg T L hd cap cb zm bz
      have yy:y=W[l]'(by omega):=Option.some.inj (pin.symm.trans (List.getElem?_eq_getElem (by omega)))
      have head':(W++[q])[0]'(by simp <;> omega)=p:=by
        have h:(W++[q]).head?=some p:=by
          obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
          rw [e];simp
        rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp <;> omega),Option.some.injEq] at h
        exact h
      have hy:(W++[q])[l]'(by simp <;> omega)=y:=by rw [yy];apply List.getElem_append_left
      have tr:Fact [p,y,q] 1:=by
        have K:=pivot_triple (c:=q) T (by simp <;> omega) (by simp)
        rwa [head',hy] at K
      have eqy:q=run reg y (k+1):=by rw [yy];exact eq
      have w:Width reg k p y:=⟨q,(run_cov reg y k).1.trans_eq eqy.symm,tr⟩
      have qr:q<r:=FL _ (Finset.mem_product.mp (Finset.mem_product.mp i.prop).1).2
      obtain ⟨G,gLow,H⟩:=finite_band_guard_hull reg cap cb w (yy.symm ▸ cy) eqy qr
      refine ⟨G,gLow,?_⟩
      intro p' y' n' T' len' hd' pin' pb' cap' cb' Z'
      have E':y'=y:=Option.some.inj (pin'.symm.trans pin)
      exact E'.symm ▸ H
    · exact ⟨∅,by simp,fun p y n T L hd pin pb cap cb Z=>(E ⟨p,y,n,T,L,hd,pin,pb,cap,cb,Z⟩).elim⟩
  choose H HL spec using one
  let G:=F∪A.attach.biUnion H
  refine ⟨G,Finset.subset_union_left,?_,?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with J|J
    · exact FL _ J
    obtain ⟨i,_,K⟩:=Finset.mem_biUnion.mp J
    exact HL _ _ K
  intro W q p y l n sub T len hd pin pb cap cb Z
  have Wsub:∀ t∈W,t∈F:=fun t ht=>sub _ (List.mem_append_left _ ht)
  have qF:q∈F:=sub _ (by simp)
  have pw:(W).Pairwise (·<·):=(List.pairwise_append.mp (fact_shape T).1).1
  have row:=sorted_test pw Wsub
  have sz:W.length≤F.card:=by
    have L:=(List.mem_sublists.mp (List.mem_toFinset.mp row)).length_le
    rwa [Finset.length_sort] at L
  have iA:((W,q),l)∈A:=Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨row,qF⟩,Finset.mem_range.mpr (by omega)⟩
  let i:A:=⟨((W,q),l),iA⟩
  have J:=spec i p y n T len hd pin pb cap cb Z
  exact FiniteBandGuard.mono reg J (fun t ht=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_attach _ _,ht⟩))

#print axioms finite_band_guard_hull
#print axioms finite_guard_hull
end LogicUnity.CrossRepo.DotIClosurePositiveRepair