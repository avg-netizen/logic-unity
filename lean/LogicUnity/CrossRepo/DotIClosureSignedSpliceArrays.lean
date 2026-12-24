
import LogicUnity.CrossRepo.ImageCoreCrossingFullStep
import LogicUnity.CrossRepo.DotIClosureEdgeLifetimeBase

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {a b c t : Ω} {F H : Finset Ω} {xs : List Ω} {l : ℕ}
variable {U : Ultrafilter (Ω→Ω)} {f g h : Ω→Ω}

/-- The source support is arbitrary, not just the changed row.
Every external coordinate moves strictly DOWN across each ordered
pair of columns, despite the ability to place all columns high
above any prescribed cutoff. -/
def ExternalDesc (H : Finset Ω) (f g : Ω→Ω) : Prop :=
  ∀ z∈H,S≤z→g z<f z

def ExtendedDiagram (a b c t : Ω) (F H : Finset Ω) (f : Ω→Ω) : Prop :=
  InternalDiagram reg a b c t F f ∧ Copy b H f ∧
    (∀ z∈H,f z<S) ∧ (∀ z∈H,S≤z→t<f z)

def FullArrays (a b c : Ω) (F : Finset Ω) (xs : List Ω) (l : ℕ) (up : Bool) : Prop :=
  ∀ H : Finset Ω, ∀ t<S,∀ n : ℕ,∃ W : ℕ→Ω→Ω,
    (∀ i<n,ExtendedDiagram reg a b c t F H (W i)) ∧
    ∀ i j,i<j→j<n→LowerShift up b c F (W i) (W j) ∧
      OrderedSplice c F (W i) (W j) ∧ Changed c xs l (W i) (W j) ∧
      ExternalDesc reg (F∪H) (W i) (W j)

theorem external_seed (v : SignedLimit b S U) (H : Finset Ω) :
    ∀ᶠ f in U.toFilter, ExternalDesc reg H id f :=
  (v H).mono fun _ k z hz zs=>(k.2 _ hz).trans_le zs

theorem external_keep (v : SignedLimit b S U) (K : ExternalDesc reg H f g) :
    ∀ᶠ h in U.toFilter,ExternalDesc reg H (h∘f) (h∘g) := by
  apply (eventually_all_finset H).mpr
  intro z hz
  by_cases L : S≤z
  · exact (v.preserve_lt reg (K _ hz L)).mono fun _ k _=>k
  exact Eventually.of_forall fun _ q=>(L q).elim

theorem extended_diagram (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (s : LastCut a S) (n : DeniedStep reg a b F) (tS : t<S) (H : Finset Ω) :
    ∀ᶠ f in U.toFilter,ExtendedDiagram reg a b c t F H f := by
  have e : ∀ᶠ f in U.toFilter,∀ z∈H,S≤z→t<f z := by
    apply (eventually_all_finset H).mpr
    intro z hz
    by_cases L : S≤z
    · exact (v.external reg tS L).mono fun _ j _=>j
    exact Eventually.of_forall fun _ j=>(L j).elim
  exact ((u.internal_diagrams reg v s n tS).and ((v H).and e)).mono fun _ k=>
    ⟨k.1,k.2.1.1,k.2.1.2,k.2.2⟩

theorem full_row_arrays (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (e : composeCopies U U=U) (s : LastCut a S) (w : DeniedStep reg a b F) :
    ∃ up : Bool, ∃ xs l,(if up then c=stepUp reg b else a<b ∧ ∀ z,¬z⋖b) ∧
      SplitRow F b c xs l ∧ FullArrays reg a b c F xs l up := by
  obtain ⟨up,j,i⟩:=u.direction reg v s (w.2.1 b w.1) F
  obtain ⟨xs,l,m,K⟩:=u.uniform reg v w
  have O : ∀ᶠ f in U.toFilter,OrderedSplice c F id f :=
    (u.event_high reg F).mono fun _ r _ _ p _ y q=>p.trans_le (r _ y q)
  refine ⟨up,xs,l,j,m,fun H t tS n=>
    array_of_idempotent e
      (fun f g=>LowerShift up b c F f g ∧ OrderedSplice c F f g ∧
        Changed c xs l f g ∧ ExternalDesc reg (F∪H) f g)
      (i.and (O.and (K.and (external_seed reg v _)))) ?_ n _
      (extended_diagram reg u v s w tS H)⟩
  rintro _ _ ⟨A,B,C,D⟩
  exact (v.keep_lower reg A).and ((v.keep_order reg B).and
    ((v.change_after reg C).and (external_keep reg v D)))

theorem LastCut.full_step_arrays (s : LastCut a S) (ab : a≤b) (bS : b<S)
    (w : Covers b S) (n : ¬Covers (stepUp reg b) S) :
    ∃ F c,∃ up : Bool,∃ xs l,DeniedStep reg a b F ∧ b<c ∧ c<S ∧
      (if up then c=stepUp reg b else a<b ∧ ∀ z,¬z⋖b) ∧
      SplitRow F b c xs l ∧ FullArrays reg a b c F xs l up := by
  obtain ⟨F,h⟩:=(s.denied_iff reg ab).mp n
  obtain ⟨U,v⟩:=minimalSigned_iff.mp w
  obtain ⟨c,k⟩:=v.block reg bS n
  obtain ⟨u,xs,l,d,i,j⟩:=full_row_arrays reg k v.free.1 v.idem s h
  exact ⟨F,c,u,xs,l,h,k.lt,k.internal,d,i,j⟩

#print axioms external_seed
#print axioms external_keep
#print axioms full_row_arrays
#print axioms LastCut.full_step_arrays
end LogicUnity.CrossRepo.DotIClosureSignedSplice
