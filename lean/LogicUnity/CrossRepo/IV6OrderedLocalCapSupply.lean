import LogicUnity.CrossRepo.IV6LocalSelectedBrackets
import Proofs.Dec8.IV6OrderedFiniteMatching

/-! Reduce next-level closure to independent cofinal supply of one
epsilon value at a time. The test at a new source uses only the
already assigned atoms and the trial value of that source. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

abbrev SelectedAbove (a : O) (F : Finset O) :=
  {i : {x : EpsilonAtom // x∈selectedEpsilonSupport a F} // a < i.val.val}

noncomputable def localTrialAtoms (a d : O) (F : Finset O)
    (i : SelectedAbove a F) (prev : {j : SelectedAbove a F // j < i}→O)
    (y : O) (z : EpsilonAtom) : O :=
  if E : z.val=i.val.val.val then y
  else if h : z∈selectedEpsilonSupport a F ∧ a < z.val ∧ z.val < i.val.val.val then
    prev ⟨⟨⟨z,h.1⟩,h.2.1⟩,h.2.2⟩
  else if z.val=a then d else z.val

def localTrialBrackets (hR : presents (·≤1) true R) (a d : O) (F : Finset O)
    (i : SelectedAbove a F) (prev : {j : SelectedAbove a F // j < i}→O) (y : O) : Prop :=
  let x := i.val.val.val
  let H := localTrialAtoms a d F i prev y
  (∀ z∈F,x∈F → z ≤ insideCap hR a 1 x →
    (∀ t∈F,t ≤ insideCap hR a 1 x → t≤z) →
      (EpsTerm.code z).val H ≤ insideCap hR d 1 y) ∧
  (∀ z∈F,x∈F → insideCap hR a 1 x < z → z < nextEpsLevel hR x 0 →
    (∀ t∈F,insideCap hR a 1 x < t → z≤t) →
      insideCap hR d 1 y < (EpsTerm.code z).val H)

def LocalEpsilonBracketSupply (hR : presents (·≤1) true R) (a d : O) (F : Finset O) : Prop :=
  let B := nextEpsLevel hR d 1
  ∀ (i : SelectedAbove a F) (prev : {j : SelectedAbove a F // j < i}→O),
    (∀ j,prev j < B) → ∀ q < B, ∃ y,q < y ∧ y < B ∧ (ω:O)^y=y ∧ localTrialBrackets hR a d F i prev y

theorem selected_local_epsilon_brackets_of_assignment (hR : presents (·≤1) true R)
    {a d : O} {F : Finset O} (ed : (ω:O)^d=d)
    (hF : ∀ x∈F,x < nextEpsLevel hR a 1)
    (old : ∀ i∈selectedEpsilonSupport a F,i.val < a → i.val < d)
    (D : SelectedAbove a F→O) (Dm : StrictMono D)
    (Db : ∀ j,D j < nextEpsLevel hR d 1)
    (Dp : ∀ i,d < D i ∧ (ω:O)^(D i)=D i ∧ localTrialBrackets hR a d F i (fun j=>D j.val) (D i)) :
    ∃ move, SelectedLocalEpsilonBrackets hR a d F move := by
  classical
  let E := selectedEpsilonSupport a F
  let I := SelectedAbove a F
  have dB : d < nextEpsLevel hR d 1 := (nextEpsLevel_isLeast hR d 1).1.2
  let move (i : {x : EpsilonAtom // x∈E}) : O :=
    if hi : a < i.val.val then D ⟨i,hi⟩ else if i.val.val=a then d else i.val.val
  have nm (i : {x : EpsilonAtom // x∈E}) (h : a < i.val.val) : move i=D ⟨i,h⟩ := dif_pos h
  have am (i : {x : EpsilonAtom // x∈E}) (h : i.val.val=a) : move i=d := by
    unfold move
    rw [dif_neg (by rw [h]; exact lt_irrefl _),if_pos h]
  have om (i : {x : EpsilonAtom // x∈E}) (h : i.val.val < a) : move i=i.val.val := by
    unfold move
    rw [dif_neg h.not_gt,if_neg h.ne]
  let expanded (z : EpsilonAtom) : O := if hz : z∈E then move ⟨z,hz⟩ else z.val
  have expand (x : O) (xf : x∈F) :
      moveByEpsilon E move x=(EpsTerm.code x).val expanded := by
    have S := support_le_selectedEpsilonSupport (a:=a) (F:=F) (x:=x) (Finset.mem_insert_of_mem xf)
    rw [moveByEpsilon_apply S,←EpsTerm.val_restrict expanded _ E S]
    congr 1
    funext z
    simp [expanded,z.property]
  have trial (i : I) (z : O) (zf : z∈F) (closeness : z < nextEpsLevel hR i.val.val.val 0) :
      moveByEpsilon E move z=(EpsTerm.code z).val
        (localTrialAtoms a d F i (fun j=>D j.val) (D i)) := by
    rw [expand z zf]
    apply EpsTerm.val_congr_support
    intro j hj
    have je := support_le_selectedEpsilonSupport (a:=a) (F:=F) (x:=z) (Finset.mem_insert_of_mem zf) hj
    have ji := (epsilon_support_le_iff_below_next hR).mpr closeness j hj
    rw [show expanded j=move ⟨j,je⟩ from dif_pos je]
    unfold localTrialAtoms
    rcases ji.lt_or_eq with lt|eq
    · rw [dif_neg lt.ne]
      rcases lt_trichotomy j.val a with ha|ha|ha
      · rw [dif_neg (fun e=>ha.not_gt e.2.1),if_neg ha.ne,om ⟨j,je⟩ ha]
      · rw [dif_neg (fun e=>ha.not_gt e.2.1),if_pos ha,am ⟨j,je⟩ ha]
      · rw [dif_pos ⟨je,ha,lt⟩,nm ⟨j,je⟩ ha]
    · have J : j=i.val.val := Subtype.ext eq
      subst j
      rw [dif_pos rfl,nm ⟨i.val.val,je⟩ i.property]
  refine ⟨move,?_,?_,om,?_,am,?_,?_,?_⟩
  · intro x y xy
    change x.val.val < y.val.val at xy
    rcases lt_trichotomy y.val.val a with yp|ye|ya
    · rw [om x (xy.trans yp),om y yp]
      exact xy
    · rw [om x (xy.trans_eq ye),am y ye]
      exact old x.val x.property (xy.trans_eq ye)
    · rw [nm y ya]
      rcases lt_trichotomy x.val.val a with xp|xe|xa
      · rw [om x xp]
        exact (old x.val x.property xp).trans (Dp ⟨y,ya⟩).1
      · rw [am x xe]
        exact (Dp ⟨y,ya⟩).1
      · rw [nm x xa]
        exact Dm (show (⟨x,xa⟩ : I) < ⟨y,ya⟩ from xy)
  · intro x
    rcases lt_trichotomy x.val.val a with xp|xe|xa
    · simpa only [om x xp] using x.val.property
    · rw [am x xe]
      exact ed
    · rw [nm x xa]
      exact (Dp ⟨x,xa⟩).2.1
  · exact fun i h=>old i.val i.property h
  · intro x hax
    rcases hax.eq_or_lt with he|ha
    · rw [am x he.symm]
      exact dB
    · rw [nm x ha]
      exact Db ⟨x,ha⟩
  · intro x xf ax ex z zf zc last
    let xx : EpsilonAtom := ⟨x,ex⟩
    have e : xx∈E := by
      apply support_le_selectedEpsilonSupport (Finset.mem_insert_of_mem xf)
      rw [show x=xx.val from rfl,EpsTerm.code_eps]
      exact Finset.mem_singleton_self _
    let i : I := ⟨⟨xx,e⟩,ax⟩
    have close : z < nextEpsLevel hR x 0 := zc.trans_lt
      (first_level_inside_cap_local hR ax (hF x xf))
    rw [moveByEpsilon_atom (move:=move) ⟨xx,e⟩,nm ⟨xx,e⟩ ax,trial i z zf close]
    exact (Dp i).2.2.1 z zf xf zc last
  · intro x xf ax ex z zf cz close first
    let xx : EpsilonAtom := ⟨x,ex⟩
    have e : xx∈E := by
      apply support_le_selectedEpsilonSupport (Finset.mem_insert_of_mem xf)
      rw [show x=xx.val from rfl,EpsTerm.code_eps]
      exact Finset.mem_singleton_self _
    let i : I := ⟨⟨xx,e⟩,ax⟩
    rw [moveByEpsilon_atom (move:=move) ⟨xx,e⟩,nm ⟨xx,e⟩ ax,trial i z zf close]
    exact (Dp i).2.2.2 z zf xf cz close first

theorem selected_local_epsilon_brackets_of_supply (hR : presents (·≤1) true R)
    {a d : O} {F : Finset O} (ed : (ω:O)^d=d)
    (hF : ∀ x∈F,x < nextEpsLevel hR a 1)
    (old : ∀ i∈selectedEpsilonSupport a F,i.val < a → i.val < d)
    (supply : LocalEpsilonBracketSupply hR a d F) :
    ∃ move, SelectedLocalEpsilonBrackets hR a d F move := by
  classical
  let E := selectedEpsilonSupport a F
  let I := SelectedAbove a F
  let B := nextEpsLevel hR d 1
  have dB : d < B := (nextEpsLevel_isLeast hR d 1).1.2
  have BP : 0 < B := epsilon_pos (level_epsilon 1 (nextEpsLevel_isLeast hR d 1).1.1)
  let P (i : I) (prev : {j : I // j < i}→O) (y : O) :=
    d < y ∧ (ω:O)^y=y ∧ localTrialBrackets hR a d F i prev y
  have ext (i : I) (prev : {j : I // j < i}→O) (pv : ∀ j,prev j < B) :
      ∃ y < B,(∀ j,prev j < y) ∧ P i prev y := by
    let T := Finset.univ.sup prev
    have Tb : T < B := (Finset.sup_lt_iff BP).mpr (fun j _=>pv j)
    obtain ⟨y,lt,yb,ye,br⟩ := supply i prev pv (max d T) (max_lt dB Tb)
    refine ⟨y,yb,fun j=>?_,(le_max_left _ _).trans_lt lt,ye,br⟩
    exact (Finset.le_sup (f:=prev) (Finset.mem_univ j)).trans_lt ((le_max_right _ _).trans_lt lt)
  obtain ⟨D,Dm,Db,Dp⟩ := ordered_assignment_of_local_extension B P ext
  exact selected_local_epsilon_brackets_of_assignment hR ed hF old D Dm Db Dp

theorem level_two_closed_at_of_cofinal_local_supply (hR : presents (·≤1) true R)
    {a : O} (hn : a∈level R 1)
    (cof : ∀ p<a,∃ d<a,p<d ∧ d∈level R 2)
    (supply : ∀ F : Finset O, a∈F → (∀ x∈F,x<nextEpsLevel hR a 1) → ∀ p<a,
      ∃ d, p<d ∧ d<a ∧ d∈level R 2 ∧ LocalEpsilonBracketSupply hR a d F) :
    a∈level R 2 := by
  apply level_two_closed_at_of_local_selected hR hn cof
  intro F aF FF p pa
  let E := (selectedEpsilonSupport a F).filter (fun z=>z.val<a)
  let b : O := E.sup Subtype.val
  have ba : b<a := (Finset.sup_lt_iff (epsilon_pos (level_epsilon 1 hn))).mpr
    (fun z hz=>(Finset.mem_filter.mp hz).2)
  obtain ⟨d,pd,da,dl,S⟩ := supply F aF FF (max p b) (max_lt pa ba)
  have old (i : EpsilonAtom) (ie : i∈selectedEpsilonSupport a F) (ia : i.val<a) : i.val<d :=
    (Finset.le_sup (f:=Subtype.val) (Finset.mem_filter.mpr ⟨ie,ia⟩)).trans_lt
      ((le_max_right _ _).trans_lt pd)
  obtain ⟨f,br⟩ := selected_local_epsilon_brackets_of_supply hR (level_epsilon 2 dl) FF old S
  exact ⟨d,(le_max_left _ _).trans_lt pd,da,dl,f,br⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.selected_local_epsilon_brackets_of_supply

#print axioms LogicUnity.CrossRepo.level_two_closed_at_of_cofinal_local_supply
