
import LogicUnity.CrossRepo.DotIClosureSignedSpliceFinitePull
import LogicUnity.CrossRepo.DotIClosureSignedSpliceEvExact

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureShiftNative
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {c q : Ω} {W : List Ω} {l : ℕ} {F G : Finset Ω} {σ h : Ω→Ω}

/-- Forward conjugation of a genuine native finite test; the relevant
finite support contains its output values, not a guessed global
extension of the splice. -/
theorem push_test_finite (C : Copy c G σ)
    (lo : ∀ z∈G,z<q) (top : ∀ z∈G,σ z<σ q)
    (sub : F⊆G) (row : ∀ z∈W,z∈G)
    (out : ∀ z∈F,h z∈G)
    (T : Test (BelowR Fact q) W l F h) :
    ∃ k,Test (BelowR Fact (σ q)) (W.map σ) l (F.image σ) k := by
  classical
  let inv (z : Ω) := if E : ∃ x∈F,σ x=z then E.choose else q
  have E (z) (hz : z∈F.image σ) : ∃ x∈F,σ x=z := Finset.mem_image.mp hz
  have iF (z) (hz : z∈F.image σ) : inv z∈F := by
    simp only [inv,dif_pos (E _ hz)]
    exact (E _ hz).choose_spec.1
  have eq (z) (hz : z∈F.image σ) : σ (inv z)=z := by
    simp only [inv,dif_pos (E _ hz)]
    exact (E _ hz).choose_spec.2
  have inv_eq (x) (hx : x∈F) : inv (σ x)=x :=
    copy_injective C (sub (iF _ (Finset.mem_image_of_mem _ hx))) (sub hx)
      (eq _ (Finset.mem_image_of_mem _ hx))
  have reflect (x y) (hx : x∈G) (hy : y∈G) (xy : σ x<σ y) : x<y := by
    by_contra! L
    rcases L.eq_or_lt with e|e
    · exact xy.ne (congrArg σ e.symm)
    exact xy.asymm (C.1 _ hy _ hx e)
  let k := σ∘h∘inv
  refine ⟨k,?_,?_,?_,?_⟩
  · intro x hx y hy xy
    apply C.1 _ (out _ (iF _ hx)) _ (out _ (iF _ hy))
    apply T.1 _ (iF _ hx) _ (iF _ hy)
    exact reflect _ _ (sub (iF _ hx)) (sub (iF _ hy)) (by rw [eq _ hx,eq _ hy];exact xy)
  · intro y hy P
    have L (z) (hz : z∈W) : inv y<z :=
      reflect _ _ (sub (iF _ hy)) (row _ hz) (by rw [eq _ hy];exact P _ (List.mem_map_of_mem hz))
    exact (congrArg σ (T.2.1 _ (iF _ hy) L)).trans (eq _ hy)
  · intro i a b X Y by'
    rw [List.getElem?_map] at X Y
    cases hx : W[i]? with
    | none => simp [hx] at X
    | some x =>
      cases hy : W[i+l]? with
      | none => simp [hy] at Y
      | some y =>
        have ax : σ x=a := by simpa [hx] using X
        have by'' : σ y=b := by simpa [hy] using Y
        have yy : y∈F := by
          obtain ⟨z,hz,e⟩:=Finset.mem_image.mp by'
          exact (copy_injective C (sub hz) (row _ (List.mem_of_getElem? hy))
            (e.trans by''.symm)) ▸ hz
        change σ (h (inv b))=a
        rw [←by'',inv_eq _ yy,T.2.2.1 _ _ _ hx hy yy,ax]
  · intro ys n V supp
    let zs := ys.map inv
    have zsF (z) (hz : z∈zs) : z∈F := by
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
      exact iF _ (supp _ hx)
    have m : zs.map σ=ys := by
      rw [List.map_map]
      exact (List.map_congr_left (g:=id) (fun x hx=>eq _ (supp _ hx))).trans (List.map_id _)
    have A : BelowR Fact q zs n :=
      ⟨(C.2.2 _ _ (fun _ hz=>sub (zsF _ hz))).mpr (m.symm ▸ V.1),
        fun z hz=>lo _ (sub (zsF _ (List.mem_of_getLast? hz)))⟩
    have Q := T.2.2.2 _ _ A zsF
    have onG (z) (hz : z∈zs.map h) : z∈G := by
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
      exact out _ (zsF _ hx)
    have B : BelowR Fact (σ q) ((zs.map h).map σ) n :=
      ⟨(C.2.2 _ _ onG).mp Q.1,fun z hz=>by
        obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_of_getLast? hz)
        exact top _ (onG _ hx)⟩
    simpa only [zs,k,List.map_map,Function.comp_assoc] using B

variable (reg : Reg Ω)
variable {b : Ω} {U : Ultrafilter (Ω→Ω)}

/-- A true source Refl answers every fixed finite mapped pool
eventually at a least defect. Thus any actual failure of an image
reflection must involve a finite test not contained in any chosen
finite mapped pool. -/
theorem source_test_event (u : BlockSplit reg b c U)
    (v : SignedLimit b (stageOneI reg) U) (E : EvExact c q U)
    (row : ∀ z∈W,z<q) (R : Refl (BelowR Fact q) W q l)
    (lo : ∀ z∈F,z<q) :
    ∀ᶠ f in U.toFilter,∃ h,Test (BelowR Fact (spliceAt c id f q))
      (W.map (spliceAt c id f)) l (F.image (spliceAt c id f)) h := by
  classical
  obtain ⟨h,bd,mono,fix,pin,keep⟩:=bounded_refl row R lo
  let G := F∪W.toFinset∪F.image h
  have sF : F⊆G := Finset.subset_union_left.trans Finset.subset_union_left
  have sW (z) (hz : z∈W) : z∈G :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hz))
  have oh (z) (hz : z∈F) : h z∈G := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
  have LG (z) (hz : z∈G) : z<q := by
    rcases Finset.mem_union.mp hz with j|j
    · exact (Finset.mem_union.mp j).elim (lo _) (fun j=>row _ (List.mem_toFinset.mp j))
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp j
    exact bd _ hx
  have T : Test (BelowR Fact q) W l F h :=
    ⟨mono,fix,pin,fun ys n V supp=>⟨keep _ _ V.1 supp,fun z hz=>by
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_of_getLast? hz)
      exact bd _ (supp _ hx)⟩⟩
  refine ((E.copy_event reg u v LG).and (splice_mono_event reg u v (insert q G))).mono ?_
  intro f ⟨C,M⟩
  exact push_test_finite C LG (fun z hz=>M _ (Finset.mem_insert_of_mem hz) _
    (Finset.mem_insert_self _ _) (LG _ hz)) sF sW oh T

#print axioms push_test_finite
#print axioms source_test_event
end LogicUnity.CrossRepo.DotIClosureSignedSplice
