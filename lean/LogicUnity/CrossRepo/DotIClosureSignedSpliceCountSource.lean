
import LogicUnity.CrossRepo.DotIClosureSignedSpliceActualCut
import LogicUnity.CrossRepo.ImageCoreCofinalLiftPull

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {a b c : Ω} {F : Finset Ω} {U : Ultrafilter (Ω→Ω)}

/-- A collapse of a diagram hull in the same ambient order fixes each
member whose initial segment is countable. -/
theorem collapse_fixed_countable {B : Set Ω} {f : Ω→Ω}
    (H : DiagramHull B) (C : Collapse B f) {x : Ω} (hx : x∈B)
    (small : (Set.Iio x).Countable) : f x=x := by
  have I : Collapse (Set.univ : Set Ω) id :=
    ⟨fun _ _ _ _ h=>h,fun x _ a h=>⟨a,Set.mem_univ _,rfl⟩,
      fun zs l _=>by simp⟩
  exact C.agree I H (Set.subset_univ _) hx small

/-- Every finite denied support can be replaced by a genuinely signed
copy on countable source labels, fixing the entire stage prefix.
This preserves the denied step, not merely one row's sign. -/
theorem denied_countable (ab : a≤b) (bS : b<S)
    (N : DeniedStep reg a b F) :
    ∃ G,DeniedStep reg a b G ∧ (∀ z∈G,(Set.Iio z).Countable) := by
  classical
  let A : Set Ω := insert S (↑F : Set Ω)
  have ac : A.Countable := ((F.finite_toSet).countable).insert _
  obtain ⟨B,sub,H⟩:=exists_diagramHull S ac
  obtain ⟨f,C⟩:=H.collapse reg (reg_nomax reg)
  have iS : S∈B := sub (Set.mem_insert _ _)
  have cS : (Set.Iio S).Countable := (next_spec reg (Iio_botI_countable reg)).2.2.1
  have iF (z) (hz : z∈F) : z∈B := sub (Set.mem_insert_of_mem _ hz)
  have iLow (z) (zs : z<S) : z∈B := H.down _ iS cS _ zs
  have fix (z) (zs : z<S) : f z=z :=
    collapse_fixed_countable H C (iLow _ zs) (cS.mono (fun _ t=>t.trans zs))
  let G := F.image f
  have fa := fix a (ab.trans_lt bS)
  have fb := fix b bS
  have bG : b∈G := fb ▸ Finset.mem_image_of_mem _ N.1
  have up (z) (hz : z∈G) : a≤z := by
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    rcases (N.2.1 _ hx).eq_or_lt with e|e
    · exact (fa.symm.trans (congrArg f e)).le
    exact (fa.symm.trans_lt (C.mono _ (iLow _ (ab.trans_lt bS)) _ (iF _ hx) e)).le
  refine ⟨G,⟨bG,up,?_⟩,?_⟩
  · intro g J low
    have ss : stepUp reg b≤S := le_of_not_gt ((cov_step reg b).2 bS)
    have cp : Copy (stepUp reg b) F f :=
      ⟨fun _ x _ y=>C.mono _ (iF _ x) _ (iF _ y),
        fun _ x z=>fix _ (z.trans_le ss),
        fun zs l incl=>C.facts _ _ (fun _ h=>iF _ (incl _ h))⟩
    have subG (z) (hz : z∈F) : f z∈G := Finset.mem_image_of_mem _ hz
    exact N.2.2 _ (cp.comp subG J) (fun z hz=>low _ (subG _ hz))
  · intro z hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    exact C.small H (iF _ hx)

/-- The actual least eventual defective source roof may be chosen
countable. The starting witness is first genuinely collapsed with
the whole stage prefix fixed, then the least defect is selected.
No countability of the ambient well-order is assumed. -/
theorem actual_countable_least_defect (u : BlockSplit reg b c U)
    (v : SignedLimit b S U) (ab : a≤b) (N : DeniedStep reg a b F) :
    ∃ q,c≤q ∧ (Set.Iio q).Countable ∧ EvDefectAt c q U ∧ EvExact c q U := by
  obtain ⟨G,J,small⟩:=denied_countable reg ab (u.lt.trans u.internal) N
  obtain ⟨xs,l,r,C⟩:=u.uniform reg v J
  have ne : xs≠[] := by
    intro e
    have n := r.len
    simp [e] at n
  let z := xs.getLast ne
  have H : EvDefectAt c z U := by
    refine ⟨xs.dropLast,l,?_⟩
    rwa [List.dropLast_append_getLast ne]
  let X : Set Ω := {q|EvDefectAt c q U}
  let q := wellFounded_lt.min X ⟨z,H⟩
  have Q : q∈X := wellFounded_lt.min_mem X ⟨z,H⟩
  have qz : q≤z := wellFounded_lt.min_le (s:=X) H
  have qsmall : (Set.Iio q).Countable :=
    (small _ (r.mem _ (List.getLast_mem ne))).mono (fun _ j=>j.trans_le qz)
  have E : EvExact c q U := by
    intro ys n lo
    by_cases empty : ys=[]
    · subst ys;exact Eventually.of_forall fun _=>by simp
    let y := ys.getLast empty
    have yq := lo _ (List.getLast_mem empty)
    have bad : ¬EvDefectAt c y U := fun J=>wellFounded_lt.not_lt_min X J yq
    have notE : ¬(∀ᶠ f in U.toFilter,Changed c (ys.dropLast++[y]) n id f) :=
      fun K=>bad ⟨_,_,K⟩
    have V := ((U.em (fun f=>Changed c (ys.dropLast++[y]) n id f)).resolve_left notE).mono
      (fun f K=>not_not.mp K)
    change ∀ᶠ f in U.toFilter,Fact (ys.dropLast++[y]) n ↔
      Fact ((ys.dropLast++[y]).map (spliceAt c id f)) n at V
    have eq : ys.dropLast++[y]=ys := List.dropLast_append_getLast empty
    rwa [eq] at V
  exact ⟨q,eventual_defect_ge reg u v Q,qsmall,Q,E⟩

#print axioms collapse_fixed_countable
#print axioms denied_countable
#print axioms actual_countable_least_defect
end LogicUnity.CrossRepo.DotIClosureSignedSplice
