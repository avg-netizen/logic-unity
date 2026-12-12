import LogicUnity.CrossRepo.IV6SelectedEpsilonBrackets

/-! In a level-one band, both meaningful brackets of an epsilon
source are local to its present and earlier epsilon atoms. A tested
endpoint with a later atom remains above the outgoing cap under
every ordered epsilon assignment. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem epsilon_support_le_iff_below_next (hR : presents (·≤1) true R) {a x : O} :
    (∀ i∈(EpsTerm.code x).support,i.val≤a) ↔ x<nextEpsLevel hR a 0 := by
  let b := nextEpsLevel hR a 0
  have B := nextEpsLevel_isLeast hR a 0
  constructor
  · intro H
    have L := EpsTerm.val_lt_epsilon_of_support B.1.1 (EpsTerm.code x)
      (EpsTerm.code_valid x) (fun i hi=>(H i hi).trans_lt B.1.2)
    rwa [EpsTerm.val_code] at L
  · intro H i hi
    have ix := EpsTerm.atom_le_val (EpsTerm.code x) (EpsTerm.code_valid x) hi
    rw [EpsTerm.val_code] at ix
    exact le_of_not_gt (fun ai=>H.not_ge ((B.2 ⟨i.property,ai⟩).trans ix))

private theorem moveByEpsilon_above_atom {E : Finset EpsilonAtom}
    {move : {i : EpsilonAtom // i∈E}→O} (mono : StrictMono move)
    (eps : ∀ i,(ω:O)^move i=move i)
    {x : O} (sup : (EpsTerm.code x).support⊆E) {i : EpsilonAtom}
    (im : i∈(EpsTerm.code x).support) :
    move ⟨i,sup im⟩≤moveByEpsilon E move x := by
  let t := (EpsTerm.code x).restrict E sup
  let v := EpsTerm.eps (⟨i,sup im⟩ : {i : EpsilonAtom // i∈E})
  let base : {i : EpsilonAtom // i∈E}→O := fun q=>q.val.val
  have strict : StrictMono base := fun _ _ h=>h
  have e (q : {i : EpsilonAtom // i∈E}) : (ω:O)^base q=base q := q.val.property
  have F : t.Valid base :=
    (EpsTerm.valid_restrict Subtype.val _ E _).mpr (EpsTerm.code_valid x)
  have M := EpsTerm.transfer_valid strict mono e eps t F
  have old : t.val base=x := (EpsTerm.val_restrict Subtype.val _ E sup).trans (EpsTerm.val_code x)
  have new : t.val move=moveByEpsilon E move x := (moveByEpsilon_apply sup).symm
  have le : v.val base≤t.val base := by
    rw [old]
    have H := EpsTerm.atom_le_val (EpsTerm.code x) (EpsTerm.code_valid x) im
    rwa [EpsTerm.val_code] at H
  have H := EpsTerm.lt_transport strict mono e eps F (show v.Valid base from trivial)
    M (show v.Valid move from trivial)
  rw [←new]
  exact le_of_not_gt (fun gt=>le.not_gt (H.mpr gt))

theorem far_endpoint_stays_past_level_one_cap (hR : presents (·≤1) true R)
    {a d x y : O} {F : Finset O} (hx : x∈F) (hy : y∈F)
    (ex : (ω:O)^x=x) (far : nextEpsLevel hR x 0≤y)
    {move : {i : EpsilonAtom // i∈selectedEpsilonSupport a F}→O} (mono : StrictMono move)
    (eps : ∀ i,(ω:O)^move i=move i)
    (new : let x' := moveByEpsilon (selectedEpsilonSupport a F) move x
      d<x' ∧ x'<nextEpsLevel hR d 1) :
    insideCap hR d 1 (moveByEpsilon (selectedEpsilonSupport a F) move x) <
      moveByEpsilon (selectedEpsilonSupport a F) move y := by
  let E := selectedEpsilonSupport a F
  let g := moveByEpsilon E move
  have no : ¬∀ i∈(EpsTerm.code y).support,i.val≤x :=
    fun H=>far.not_gt ((epsilon_support_le_iff_below_next hR).mp H)
  push_neg at no
  obtain ⟨i,hi,xi⟩ := no
  let j : EpsilonAtom := ⟨x,ex⟩
  have jE : j∈E := by
    apply support_le_selectedEpsilonSupport (Finset.mem_insert_of_mem hx)
    rw [show x=j.val from rfl,EpsTerm.code_eps]
    exact Finset.mem_singleton_self _
  have gx : g x=move ⟨j,jE⟩ := moveByEpsilon_atom (move:=move) ⟨j,jE⟩
  have ys : (EpsTerm.code y).support⊆E :=
    support_le_selectedEpsilonSupport (Finset.mem_insert_of_mem hy)
  have lt : g x<move ⟨i,ys hi⟩ := gx.symm ▸ mono (show (⟨j,jE⟩ : {k : EpsilonAtom // k∈E})<⟨i,ys hi⟩ from xi)
  have N := (nextEpsLevel_isLeast hR (g x) 0).2 ⟨eps ⟨i,ys hi⟩,lt⟩
  exact (first_level_inside_cap_local hR new.1 new.2).trans_le
    (N.trans (moveByEpsilon_above_atom mono eps ys hi))

structure SelectedLocalEpsilonBrackets (hR : presents (·≤1) true R)
    (a d : O) (F : Finset O) (move : {i : EpsilonAtom // i∈selectedEpsilonSupport a F}→O) : Prop where
  order : StrictMono move
  epsilon : ∀ i,(ω:O)^move i=move i
  fixes_old : ∀ i : {i : EpsilonAtom // i∈selectedEpsilonSupport a F}, i.val.val<a → move i=i.val.val
  old_below : ∀ i : {i : EpsilonAtom // i∈selectedEpsilonSupport a F}, i.val.val<a → i.val.val<d
  anchor : ∀ i : {i : EpsilonAtom // i∈selectedEpsilonSupport a F}, i.val.val=a → move i=d
  new_below : ∀ i : {i : EpsilonAtom // i∈selectedEpsilonSupport a F}, a ≤ i.val.val → move i<nextEpsLevel hR d 1
  lower :
    ∀ x∈F,a<x → (ω:O)^x=x → ∀ y∈F, y ≤ insideCap hR a 1 x →
      (∀ z∈F,z ≤ insideCap hR a 1 x → z≤y) →
        moveByEpsilon (selectedEpsilonSupport a F) move y ≤
          insideCap hR d 1 (moveByEpsilon (selectedEpsilonSupport a F) move x)
  upper :
    ∀ x∈F,a<x → (ω:O)^x=x → ∀ y∈F, insideCap hR a 1 x<y →
      y<nextEpsLevel hR x 0 →
      (∀ z∈F,insideCap hR a 1 x<z → y≤z) →
        insideCap hR d 1 (moveByEpsilon (selectedEpsilonSupport a F) move x) <
          moveByEpsilon (selectedEpsilonSupport a F) move y

theorem SelectedLocalEpsilonBrackets.to_selected {hR : presents (·≤1) true R}
    {a d : O} (ea : (ω:O)^a=a) {F : Finset O}
    {move : {i : EpsilonAtom // i∈selectedEpsilonSupport a F}→O}
    (A : SelectedLocalEpsilonBrackets hR a d F move) :
    SelectedEpsilonBracketAssignment hR 1 a d F move := by
  refine ⟨A.order,A.epsilon,A.fixes_old,A.old_below,A.anchor,A.new_below,A.lower,?_⟩
  intro x hx ax ex y hy cy first
  by_cases close : y<nextEpsLevel hR x 0
  · exact A.upper x hx ax ex y hy cy close first
  · apply far_endpoint_stays_past_level_one_cap hR hx hy ex (le_of_not_gt close) A.order A.epsilon
    let E := selectedEpsilonSupport a F
    let i : EpsilonAtom := ⟨a,ea⟩
    let j : EpsilonAtom := ⟨x,ex⟩
    have iE : i∈E := by
      apply support_le_selectedEpsilonSupport (Finset.mem_insert_self _ _)
      rw [show a=i.val from rfl,EpsTerm.code_eps]
      exact Finset.mem_singleton_self _
    have jE : j∈E := by
      apply support_le_selectedEpsilonSupport (Finset.mem_insert_of_mem hx)
      rw [show x=j.val from rfl,EpsTerm.code_eps]
      exact Finset.mem_singleton_self _
    have lt := A.order (show (⟨i,iE⟩ : {k : EpsilonAtom // k∈E})<⟨j,jE⟩ from ax)
    have im : move ⟨i,iE⟩=d := A.anchor ⟨i,iE⟩ rfl
    rw [im] at lt
    change d<moveByEpsilon E move x ∧ moveByEpsilon E move x<nextEpsLevel hR d 1
    rw [show moveByEpsilon E move x=move ⟨j,jE⟩ from moveByEpsilon_atom ⟨j,jE⟩]
    exact ⟨lt,A.new_below ⟨j,jE⟩ ax.le⟩

theorem level_two_closed_at_of_local_selected (hR : presents (·≤1) true R)
    {a : O} (hn : a∈level R 1)
    (cof : ∀ p<a,∃ d<a,p<d ∧ d∈level R 2)
    (supply : ∀ F : Finset O,a∈F → (∀ x∈F,x<nextEpsLevel hR a 1) → ∀ p<a,
      ∃ d,p<d ∧ d<a ∧ d∈level R 2 ∧ ∃ f,SelectedLocalEpsilonBrackets hR a d F f) :
    a∈level R 2 := by
  apply level_succ_closed_at_of_selected_assignments hR 1 hn cof
  intro F ha hF p hp
  obtain ⟨d,dp,da,dl,f,H⟩ := supply F ha hF p hp
  exact ⟨d,dp,da,dl,f,H.to_selected (level_epsilon 1 hn)⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.far_endpoint_stays_past_level_one_cap
#print axioms LogicUnity.CrossRepo.level_two_closed_at_of_local_selected
