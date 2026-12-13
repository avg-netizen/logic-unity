import LogicUnity.Lanes.AstraA8.WideCopy
import LogicUnity.Lanes.AstraA8.HistoryInterior

namespace LogicUnity.Lanes.AstraA8.Transform.History
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
variable {Γ : List ℕ} {W K D : Pat} {q : R} {n x : ℕ}

/-- A width-six caller has only one possible image strictly past its lower
cut. Determine also the unique input slot that can land there. -/
theorem fresh_image (row : RowAt n q) (width : q.1.length=6) (dom : Dom q x)
    (cut : x<cutLo q) (late : cutLo q<act q x) :
    act q x=q.1.getD 3 0 ∧
      ((q.2=2 ∧ x=q.1.getD 1 0) ∨ (q.2=3 ∧ x=q.1.getD 0 0)) := by
  obtain ⟨y,go⟩ := dom cut
  have he := act_eq row go
  have spec := (Wide.dispatch row).mp go
  have inp : x∈Wide.inputs q := by
    rcases spec.1.2 with low|m|h
    · have fix := Loose.fix row low
      omega
    · exact m
    omega
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem inp
  have ar : j<Wide.arity q := by rwa [(Wide.lengths row).1] at hj
  have xe : x=q.1.getD j 0 := by
    have jj : j<q.1.length := by unfold Wide.arity at ar;omega
    rw [←eq]
    exact (List.getElem_take (h:=hj)).trans (List.getD_eq_getElem _ _ jj).symm
  have img := (Wide.named row ar).2.2.2.2.2.2
  rw [←xe,go,Option.some.injEq] at img
  have img' : act q x=q.1.getD (q.2+j) 0 := he.trans img
  have st : q.2=2 ∨ q.2=3 := by
    have z := row.step
    unfold StepAllowed at z
    omega
  rcases st with a|b
  · have j1 : j≤1 := by unfold Wide.arity at ar;omega
    have nz : j≠0 := by
      intro e
      have cc : cutLo q=q.1.getD 2 0 := by unfold cutLo fromEnd;rw [width,a]
      rw [a,e,Nat.add_zero,←cc] at img'
      omega
    have one : j=1 := by omega
    exact ⟨by rw [img',a,one],.inl ⟨a,by rwa [one] at xe⟩⟩
  · have j0 : j=0 := by unfold Wide.arity at ar;omega
    exact ⟨by rw [img',b,j0],.inr ⟨b,by rwa [j0] at xe⟩⟩

/-- The still-open Fresh test is only needed when there is no supported
simple stem that can supply the receiving names for the simple read. -/
def SimpleStem (W : Pat) (q : R) (Γ : List ℕ) : Prop :=
  ∃ K D, W=K++D ∧ Real Γ K ∧ Six (K++D) ∧ Tight Γ (K.length+1) D ∧
    (∀ t∈D,hd t<3 ∨ hd t=src t) ∧ Fits q (spanRows W q) ∧
    Simple (cutLo q-1) (spanRows W q) ∧
    (∀ t∈spanRows W q, ∀ x∈t.1,3≤x → x<cutLo q → act q x∈Γ ∨ K.length<act q x)

def HardFresh :=
  ∀ (Γ : List ℕ) W q, Real Γ W → Saved Γ q → Horizon Γ q →
    Six (W++[q]) → 3≤hd q → q.1.length=6 → Raw.case (W++[q])=.M →
    (∃ t∈spanRows W q, src t<cutLo q ∧ cutLo q<act q (src t) ∧
      ∀ y∈Γ, y<act q (src t)) → ¬ SimpleStem W q Γ → Ranked (W++[q])

theorem fresh_iff_hard : Fresh ↔ HardFresh := by
  constructor
  · intro a Γ W q r s h ok hd width cs need _
    exact a Γ W q r s h ok hd width cs need
  intro a Γ W q r s h ok hd width cs need
  by_cases ext : SimpleStem W q Γ
  · obtain ⟨K,D,rfl,u,v,cl,sm,fit,z,cover⟩ := ext
    exact rankViaSimpleStem u v cl sm ok.1 hd fit z cover
  exact a Γ W q r s h ok hd width cs need ext

theorem six_iff_hard : LateClosure Six ↔ HardFresh := fresh_iff.trans fresh_iff_hard

#print axioms fresh_image
#print axioms fresh_iff_hard
#print axioms six_iff_hard
end LogicUnity.Lanes.AstraA8.Transform.History

