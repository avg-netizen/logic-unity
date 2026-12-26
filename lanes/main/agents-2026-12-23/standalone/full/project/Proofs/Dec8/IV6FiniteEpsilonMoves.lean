-- Origin: logic-lineages, module Proofs.Dec8.IV6FiniteEpsilonMoves; 149 of 173 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.Dec8.IV6EpsilonSupport
import Proofs.Dec8.IV6HigherBandCaps

/-! # IV6FiniteEpsilonMoves

10 of the 10 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8:
`bandMovePoints`, `bandMoveSupport`, `support_le_bandMoveSupport`, `moveByEpsilon`, `moveByEpsilon_apply`,
`moveByEpsilon_atom`, `FiniteEpsilonAssignment`, `level_succ_closed_at_of_epsilon_assignments`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Proofs.N61 Proofs.N27 Classical

open scoped Ordinal

set_option maxHeartbeats 3000000

noncomputable def bandMovePoints {R : Rows} (hR : presents (· ≤ 1) true R)
    (a : Ord) (n : ℕ) (F : Finset Ord) :=
  insert a (F ∪ F.image (insideCap hR a n))

noncomputable def bandMoveSupport {R : Rows} (hR : presents (· ≤ 1) true R)
    (a : Ord) (n : ℕ) (F : Finset Ord) : Finset EpsilonAtom :=
  (bandMovePoints hR a n F).biUnion (fun x => (EpsTerm.code x).support)

theorem support_le_bandMoveSupport {R : Rows} (hR : presents (· ≤ 1) true R)
    {a : Ord} {n : ℕ} {F : Finset Ord} {x : Ord} (hx : x∈bandMovePoints hR a n F) :
    (EpsTerm.code x).support⊆bandMoveSupport hR a n F :=
  fun _ hi => Finset.mem_biUnion.mpr ⟨x,hx,hi⟩

noncomputable def moveByEpsilon (E : Finset EpsilonAtom)
    (move : {i : EpsilonAtom // i∈E} → Ord) (x : Ord) : Ord :=
  if h : (EpsTerm.code x).support⊆E then ((EpsTerm.code x).restrict E h).val move else x

theorem moveByEpsilon_apply {E : Finset EpsilonAtom} {move : {i : EpsilonAtom // i∈E} → Ord} {x : Ord}
    (hx : (EpsTerm.code x).support⊆E) :
    moveByEpsilon E move x=((EpsTerm.code x).restrict E hx).val move := dif_pos hx

theorem moveByEpsilon_atom {E : Finset EpsilonAtom} {move : {i : EpsilonAtom // i∈E} → Ord}
    (i : {i : EpsilonAtom // i∈E}) : moveByEpsilon E move i.val.val=move i := by
  unfold moveByEpsilon
  simp only [EpsTerm.code_eps,EpsTerm.support,Finset.singleton_subset_iff,i.property,dif_pos]
  rfl

private theorem exactCap_nonEpsilon {R : Rows} (hR : presents (· ≤ 1) true R)
    {x : Ord} (h : (ω : Ord)^x≠x) : RowOneExactCap R x (nonEpsilonCap x) := by
  refine ⟨((rowOne_iff_nonEpsilonCap hR h).mp
    (row_reflexive hR Nat.one_pos le_rfl x)).2,?_⟩
  intro y xy
  rw [rowOne_iff_nonEpsilonCap hR h,and_iff_right xy]

structure FiniteEpsilonAssignment {R : Rows} (hR : presents (· ≤ 1) true R)
    (n : ℕ) (a d : Ord) (F : Finset Ord)
    (move : {i : EpsilonAtom // i∈bandMoveSupport hR a n F}→Ord) : Prop where
  order : StrictMono move
  epsilon : ∀ i,(ω : Ord)^move i=move i
  fixes_old : ∀ i : {i : EpsilonAtom // i∈bandMoveSupport hR a n F}, i.val.val<a → move i=i.val.val
  old_below : ∀ i : {i : EpsilonAtom // i∈bandMoveSupport hR a n F}, i.val.val<a → i.val.val<d
  anchor : ∀ i : {i : EpsilonAtom // i∈bandMoveSupport hR a n F}, i.val.val=a → move i=d
  new_below : ∀ i : {i : EpsilonAtom // i∈bandMoveSupport hR a n F}, a ≤ i.val.val → move i<nextEpsLevel hR d n
  epsilon_cap :
    ∀ x∈F,a<x → (ω : Ord)^x=x →
      moveByEpsilon (bandMoveSupport hR a n F) move (insideCap hR a n x)=
      insideCap hR d n (moveByEpsilon (bandMoveSupport hR a n F) move x)

theorem higherBandCapMap_of_epsilonAssignment {R : Rows} (hR : presents (· ≤ 1) true R)
    (n : ℕ) {a d : Ord} (ha : (ω : Ord)^a=a) {F : Finset Ord}
    (hF : ∀ x∈F,x<nextEpsLevel hR a n)
    {move : {i : EpsilonAtom // i∈bandMoveSupport hR a n F}→Ord}
    (assignment : FiniteEpsilonAssignment hR n a d F move) :
    HigherBandCapMap hR n a d F (moveByEpsilon _ move) := by
  let G := bandMovePoints hR a n F
  let E := bandMoveSupport hR a n F
  let base : {i : EpsilonAtom // i∈E}→Ord := fun x => x.val.val
  have bMono : StrictMono base := fun _ _ h => h
  have bEps (i : {i : EpsilonAtom // i∈E}) : (ω : Ord)^base i=base i := i.val.property
  have aG : a∈G := by simp [G,bandMovePoints]
  have fg (x : Ord) (hx : x∈F) : x∈G := Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  have cg (x : Ord) (hx : x∈F) : insideCap hR a n x∈G :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  let code (x : G) := (EpsTerm.code x.val).restrict E (support_le_bandMoveSupport hR x.property)
  let g := moveByEpsilon E move
  have baseVal (x : G) : (code x).val base=x.val := by
    rw [show (code x).val base=(EpsTerm.code x.val).val Subtype.val from
      EpsTerm.val_restrict Subtype.val _ E _]
    exact EpsTerm.val_code x.val
  have gVal (x : G) : (code x).val move=g x.val :=
    (moveByEpsilon_apply (support_le_bandMoveSupport hR x.property)).symm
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
      apply support_le_bandMoveSupport hR aG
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
  refine ⟨?_,?_,anchor,?_,?_,?_⟩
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
  · intro x hx hax
    by_cases yes : (ω : Ord)^x=x
    · exact assignment.epsilon_cap x hx hax yes
    let X : G := ⟨x,fg x hx⟩
    let C : G := ⟨insideCap hR a n x,cg x hx⟩
    have NA := notEps X yes
    have dx : d<g x := by
      rw [←anchor]
      exact lt_of_not_ge (fun h => hax.not_ge ((ord X ⟨a,aG⟩).mpr h))
    have orig := (insideCap_spec hR a n hax (hF x hx)).2
    have target := (insideCap_spec hR d n dx (range X)).2
    have O := orig.unique (exactCap_nonEpsilon hR yes)
    have T := target.unique (exactCap_nonEpsilon hR NA.2)
    have eq := EpsTerm.cap_eq_transport bMono assignment.order bEps assignment.epsilon
      (code X) (code C) (vBase X) (vBase C) (vMove X) (vMove C) NA.1
    have cc : nonEpsilonCap ((code X).val base)=(code C).val base := by
      rw [baseVal X,baseVal C]
      exact O.symm
    have out := eq.mp cc
    rw [gVal X,gVal C] at out
    exact out.symm.trans T.symm

theorem level_succ_closed_at_of_epsilon_assignments {R : Rows} (hR : presents (· ≤ 1) true R)
    (n : ℕ) {a : Ord} (pa : 0<a) (hn : a∈level R n)
    (cof : ∀ p<a,∃ d<a,p<d ∧ d∈level R (n+1))
    (supply : ∀ F : Finset Ord, (∀ x∈F,x<nextEpsLevel hR a n) → ∀ p<a,
      ∃ d, p<d ∧ d<a ∧ d∈level R (n+1) ∧
        ∃ f,FiniteEpsilonAssignment hR n a d F f) :
    a∈level R (n+1) := by
  apply level_succ_closed_at_of_cap_moves hR n pa hn cof
  intro F hF p hp
  obtain ⟨d,pd,da,H,f,move⟩ := supply F hF p hp
  exact ⟨d,moveByEpsilon _ f,pd,da,H,
    higherBandCapMap_of_epsilonAssignment hR n (level_epsilon n hn) hF move⟩

end Proofs.Dec8
