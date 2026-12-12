import LogicUnity.CrossRepo.IV6EpsTermCapComparisons

/-! A closure certificate with only the epsilon atoms of the actual
selected terms. Non-epsilon cap comparisons are automatic, and
epsilon sources need only their two bracketing comparisons. -/
namespace LogicUnity.CrossRepo
open OriginalProblems.Patterns Ordinal Proofs.Dec8 Proofs.N61
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

noncomputable def selectedEpsilonSupport (a : O) (F : Finset O) : Finset EpsilonAtom :=
  (insert a F).biUnion (fun x => (EpsTerm.code x).support)

theorem support_le_selectedEpsilonSupport {a : O} {F : Finset O} {x : O} (hx : x∈insert a F) :
    (EpsTerm.code x).support⊆selectedEpsilonSupport a F :=
  fun _ hi=>Finset.mem_biUnion.mpr ⟨x,hx,hi⟩

private theorem exactCap_nonEpsilon_local {R : Rows} (hR : presents (·≤1) true R)
    {x : O} (h : (ω:O)^x≠x) : RowOneExactCap R x (nonEpsilonCap x) := by
  refine ⟨((rowOne_iff_nonEpsilonCap hR h).mp
    (row_reflexive hR Nat.one_pos le_rfl x)).2,?_⟩
  intro y xy
  rw [rowOne_iff_nonEpsilonCap hR h,and_iff_right xy]

structure SelectedEpsilonBracketAssignment {R : Rows} (hR : presents (· ≤ 1) true R)
    (n : ℕ) (a d : Ord) (F : Finset Ord)
    (move : {i : EpsilonAtom // i∈selectedEpsilonSupport a F}→Ord) : Prop where
  order : StrictMono move
  epsilon : ∀ i,(ω : Ord)^move i=move i
  fixes_old : ∀ i : {i : EpsilonAtom // i∈selectedEpsilonSupport a F}, i.val.val<a → move i=i.val.val
  old_below : ∀ i : {i : EpsilonAtom // i∈selectedEpsilonSupport a F}, i.val.val<a → i.val.val<d
  anchor : ∀ i : {i : EpsilonAtom // i∈selectedEpsilonSupport a F}, i.val.val=a → move i=d
  new_below : ∀ i : {i : EpsilonAtom // i∈selectedEpsilonSupport a F}, a ≤ i.val.val → move i<nextEpsLevel hR d n
  epsilon_lower :
    ∀ x∈F,a<x → (ω:O)^x=x → ∀ y∈F, y ≤ insideCap hR a n x →
      (∀ z∈F,z ≤ insideCap hR a n x → z≤y) →
        moveByEpsilon (selectedEpsilonSupport a F) move y ≤
          insideCap hR d n (moveByEpsilon (selectedEpsilonSupport a F) move x)
  epsilon_upper :
    ∀ x∈F,a<x → (ω:O)^x=x → ∀ y∈F, insideCap hR a n x<y →
      (∀ z∈F,insideCap hR a n x<z → y≤z) →
        insideCap hR d n (moveByEpsilon (selectedEpsilonSupport a F) move x) <
          moveByEpsilon (selectedEpsilonSupport a F) move y

theorem higherBandCapBrackets_of_selectedAssignment {R : Rows} (hR : presents (· ≤ 1) true R)
    (n : ℕ) {a d : Ord} (ha : (ω : Ord)^a=a) {F : Finset Ord}
    (hF : ∀ x∈F,x<nextEpsLevel hR a n)
    {move : {i : EpsilonAtom // i∈selectedEpsilonSupport a F}→Ord}
    (assignment : SelectedEpsilonBracketAssignment hR n a d F move) :
    HigherBandCapBrackets hR n a d F (moveByEpsilon _ move) := by
  let G := insert a F
  let E := selectedEpsilonSupport a F
  let base : {i : EpsilonAtom // i∈E}→Ord := fun x => x.val.val
  have bMono : StrictMono base := fun _ _ h => h
  have bEps (i : {i : EpsilonAtom // i∈E}) : (ω : Ord)^base i=base i := i.val.property
  have aG : a∈G := Finset.mem_insert_self _ _
  have fg (x : Ord) (hx : x∈F) : x∈G := Finset.mem_insert_of_mem hx
  let code (x : G) := (EpsTerm.code x.val).restrict E (support_le_selectedEpsilonSupport x.property)
  let g := moveByEpsilon E move
  have baseVal (x : G) : (code x).val base=x.val := by
    rw [show (code x).val base=(EpsTerm.code x.val).val Subtype.val from
      EpsTerm.val_restrict Subtype.val _ E _]
    exact EpsTerm.val_code x.val
  have gVal (x : G) : (code x).val move=g x.val :=
    (moveByEpsilon_apply (support_le_selectedEpsilonSupport x.property)).symm
  have vBase (x : G) : (code x).Valid base :=
    (EpsTerm.valid_restrict Subtype.val _ E _).mpr (EpsTerm.code_valid x.val)
  have vMove (x : G) : (code x).Valid move :=
    EpsTerm.transfer_valid bMono assignment.order bEps assignment.epsilon _ (vBase x)
  have ord (x y : G) : x.val≤y.val ↔ g x.val≤g y.val := by
    have o := EpsTerm.lt_transport bMono assignment.order bEps assignment.epsilon (vBase y) (vBase x)
      (vMove y) (vMove x)
    simpa only [not_lt,baseVal,gVal] using o.not
  have anchor : g a=d := by
    let i : EpsilonAtom := ⟨a,ha⟩
    have ie : i∈E := by
      apply support_le_selectedEpsilonSupport aG
      rw [show a=i.val from rfl,EpsTerm.code_eps]
      exact Finset.mem_singleton_self _
    exact (moveByEpsilon_atom (move := move) ⟨i,ie⟩).trans (assignment.anchor ⟨i,ie⟩ rfl)
  have range (x : G) : g x.val<nextEpsLevel hR d n := by
    rw [←gVal x]
    apply EpsTerm.val_lt_epsilon_of_support
      (level_epsilon n (nextEpsLevel_isLeast hR d n).1.1) _ (vMove x)
    intro i _
    rcases lt_or_ge i.val.val a with l|u
    · rw [assignment.fixes_old i l]
      exact (assignment.old_below i l).trans (nextEpsLevel_isLeast hR d n).1.2
    · exact assignment.new_below i u
  have notEps (x : G) (h : (ω : Ord)^x.val≠x.val) :
      ¬(code x).IsAtom ∧ (ω : Ord)^g x.val≠g x.val := by
    have no : ¬(code x).IsAtom := fun E => h (by
      simpa only [baseVal] using (EpsTerm.isAtom_iff_epsilon bEps _ (vBase x)).mp E)
    have h' : (ω : Ord)^g x.val≠g x.val := fun Eq => no
      ((EpsTerm.isAtom_iff_epsilon assignment.epsilon _ (vMove x)).mpr (by
        simpa only [gVal] using Eq))
    exact ⟨no,h'⟩
  have nonEps (x y : O) (hx : x∈F) (hy : y∈F) (hax : a<x) (no : (ω:O)^x≠x) :
      y ≤ insideCap hR a n x ↔ g y ≤ insideCap hR d n (g x) := by
    let X : G := ⟨x,fg x hx⟩
    let Y : G := ⟨y,fg y hy⟩
    have NA := notEps X no
    have dx : d<g x := by
      rw [←anchor]
      exact lt_of_not_ge (fun h=>hax.not_ge ((ord X ⟨a,aG⟩).mpr h))
    have orig := (insideCap_spec hR a n hax (hF x hx)).2
    have target := (insideCap_spec hR d n dx (range X)).2
    rw [orig.unique (exactCap_nonEpsilon_local hR no),target.unique (exactCap_nonEpsilon_local hR NA.2)]
    simpa only [baseVal,gVal] using epsTerm_non_epsilon_cap_compares bMono assignment.order
      bEps assignment.epsilon (code X) (code Y) (vBase X) (vBase Y) (vMove X) (vMove Y) NA.1
  refine ⟨?_,?_,anchor,?_,?_,?_,?_⟩
  · intro x hx old
    let X : G := ⟨x,fg x hx⟩
    have gSupport (i : {i : EpsilonAtom // i∈E}) (hi : i∈(code X).support) :
        move i=base i := by
      have ai := EpsTerm.atom_le_val (code X) (vBase X) hi
      rw [baseVal X] at ai
      exact assignment.fixes_old i (ai.trans_lt old)
    exact (gVal X).symm.trans ((EpsTerm.val_congr_support _ gSupport).trans (baseVal X))
  · intro x hx hax
    let X : G := ⟨x,fg x hx⟩
    have le' := (ord ⟨a,aG⟩ X).mp hax
    exact ⟨anchor ▸ le',range X⟩
  · intro x hx y hy
    exact ord ⟨x,fg x hx⟩ ⟨y,fg y hy⟩
  · intro x hx y hy z hz
    let X : G := ⟨x,fg x hx⟩
    let Y : G := ⟨y,fg y hy⟩
    let Z : G := ⟨z,fg z hz⟩
    simpa only [baseVal,gVal] using EpsTerm.sum_eq_transport bMono assignment.order bEps assignment.epsilon
      (code X) (code Y) (code Z) (vBase X) (vBase Y) (vBase Z) (vMove X) (vMove Y) (vMove Z)
  · intro x hx ax y hy yc last
    by_cases E : (ω:O)^x=x
    · exact assignment.epsilon_lower x hx ax E y hy yc last
    · exact (nonEps x y hx hy ax E).mp yc
  · intro x hx ax y hy cy first
    by_cases E : (ω:O)^x=x
    · exact assignment.epsilon_upper x hx ax E y hy cy first
    · exact lt_of_not_ge (fun ge=>cy.not_ge ((nonEps x y hx hy ax E).mpr ge))

theorem level_succ_closed_at_of_selected_assignments {R : Rows} (hR : presents (·≤1) true R)
    (n : ℕ) {a : O} (hn : a∈level R n)
    (cof : ∀ p<a,∃ d<a,p<d ∧ d∈level R (n+1))
    (supply : ∀ F : Finset O, a∈F → (∀ x∈F,x<nextEpsLevel hR a n) → ∀ p<a,
      ∃ d, p<d ∧ d<a ∧ d∈level R (n+1) ∧
        ∃ f,SelectedEpsilonBracketAssignment hR n a d F f) :
    a∈level R (n+1) := by
  apply level_succ_closed_at_of_cap_brackets hR n hn cof
  intro F ha hF p hp
  obtain ⟨d,pd,da,H,f,move⟩ := supply F ha hF p hp
  exact ⟨d,moveByEpsilon _ f,pd,da,H,
    higherBandCapBrackets_of_selectedAssignment hR n (level_epsilon n hn) hF move⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.level_succ_closed_at_of_selected_assignments
