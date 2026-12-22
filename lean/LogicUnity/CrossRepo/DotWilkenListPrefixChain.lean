import LogicUnity.CrossRepo.DotWilkenListPrefixBudget

namespace LogicUnity.CrossRepo.DotWilkenListPrefixChain
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open RnCarlsonIncompressible RnKappaRecursion
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord DotWilkenCompositeCoefficientWord
open DotWilkenCompositeCoefficientSupport
open DotWilkenShiftedDegreeWord
open DotWilkenListPrefixBudget DotWilkenListPrefixFirst
open WilkenLocation (CarryChain)
noncomputable section
set_option maxHeartbeats 9000000

def TailWords (R : Rows) (x : O) : List Place→O→O→O→Prop
  | [],s,j,q=>s=j ∧ j ≤ q
  | v::l,s,j,q=>∃ t,ShiftRead R v.degree x v.tags s t q ∧ TailWords R x l t j q

def FullWords (R : Rows) : List Place→O→O→O→Prop
  | [],_,_,_=>False
  | v::l,x,j,q=>∃ t,InitialPrefix R v.degree v.tags x t q ∧ TailWords R x l t j q

def TagsOK (R : Rows) (l : List Place) : Prop :=
  ∀ v∈l,v.tags≠[] ∧ wordValue v.tags=v.coeff ∧ descendingWord v.tags ∧ rankWord R v.tags ∧
    (∀ t∈v.tags,∀ y∈t.2,0 < y ∧ y ≤ lhVal t.1)

theorem tail_tags {R : Rows} {v : Place} {l : List Place} (H : TagsOK R (v::l)) : TagsOK R l :=
  fun u U=>H u (List.mem_cons_of_mem _ U)

theorem tail_words_bounds {R : Rows} {x s j q : O} {l : List Place}
    (OK : TagsOK R l) (H : TailWords R x l s j q) : s ≤ j ∧ j ≤ q := by
  induction l generalizing s with
  | nil => exact ⟨H.1.le,H.2⟩
  | cons v l IH =>
    obtain ⟨t,P,Q⟩ := H
    obtain ⟨ST,TQ,_⟩ := shift_read_bounds (OK v List.mem_cons_self).1 P
    obtain ⟨TJ,JQ⟩ := IH (tail_tags OK) Q
    exact ⟨ST.le.trans TJ,JQ⟩

theorem tail_words_row_two {R : Rows} {x s j q : O} {l : List Place}
    (OK : TagsOK R l) (H : TailWords R x l s j q) (RS : R 2 x s) :
    R 2 x j := by
  induction l generalizing s with
  | nil => rw [←H.1]; exact RS
  | cons v l IH =>
    obtain ⟨t,P,Q⟩ := H
    exact IH (tail_tags OK) Q (shift_read_bounds (OK v List.mem_cons_self).1 P).2.2

theorem full_words_bounds {R : Rows} {x j q : O} {l : List Place}
    (OK : TagsOK R l) (H : FullWords R l x j q) : x < j ∧ j ≤ q ∧ R 2 x j ∧ R 1 x q := by
  cases l with
  | nil => exact H.elim
  | cons v l =>
    obtain ⟨t,P,Q⟩ := H
    obtain ⟨X,_,RT,RQ⟩ := initial_prefix_bounds (OK v List.mem_cons_self).1 P
    obtain ⟨TJ,JQ⟩ := tail_words_bounds (tail_tags OK) Q
    exact ⟨X.trans_le TJ,JQ,tail_words_row_two (tail_tags OK) Q RT,RQ⟩

theorem tail_words_support {R : Rows} {x s j q : O} {l : List Place}
    (XS : x ≤ s) (OK : TagsOK R l) (P : TailWords R x l s j q) :
    ∃ D : Finset O,x∈D ∧ s∈D ∧ j∈D ∧ q∈D ∧ (∀ y∈D,x ≤ y ∧ y ≤ q) ∧
      ∀ f : O→O,IsCovering R D f→TailWords R (f x) l (f s) (f j) (f q) := by
  classical
  induction l generalizing s with
  | nil =>
    obtain ⟨rfl,U⟩ := P
    let D : Finset O := {x,s,q}
    have X : x∈D := by simp [D]
    have S : s∈D := by simp [D]
    have Q : q∈D := by simp [D]
    refine ⟨D,X,S,S,Q,?_,fun f F=>⟨rfl,cover_mono_le F S Q U⟩⟩
    intro y Y
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at Y
    rcases Y with rfl|rfl|rfl
    exacts [⟨le_rfl,XS.trans U⟩,⟨XS,U⟩,⟨XS.trans U,le_rfl⟩]
  | cons v l IH =>
    obtain ⟨t,P,Q⟩ := P
    have ST := (shift_read_bounds (OK v List.mem_cons_self).1 P).1
    obtain ⟨U,X,S,T,Q0,B,M⟩ := shift_read_support XS (XS.trans ST.le) P
    obtain ⟨V,X',T',J,Q',B',M'⟩ := IH (XS.trans ST.le) (tail_tags OK) Q
    have i {y} (Y : y∈U) : y∈U∪V := Finset.mem_union_left _ Y
    have k {y} (Y : y∈V) : y∈U∪V := Finset.mem_union_right _ Y
    refine ⟨U∪V,i X,i S,k J,i Q0,?_,?_⟩
    · intro y Y; rcases Finset.mem_union.1 Y with Y|Y
      · exact B _ Y
      · exact B' _ Y
    · intro f C
      exact ⟨f t,M f (cover_restrict C (fun _ Y=>i Y)),M' f (cover_restrict C (fun _ Y=>k Y))⟩

theorem full_words_support {R : Rows} {x j q : O} {l : List Place}
    (OK : TagsOK R l) (P : FullWords R l x j q) :
    ∃ D : Finset O,x∈D ∧ j∈D ∧ q∈D ∧ (∀ y∈D,x ≤ y ∧ y ≤ q) ∧
      ∀ f : O→O,IsCovering R D f→FullWords R l (f x) (f j) (f q) := by
  cases l with
  | nil => exact P.elim
  | cons v l =>
    obtain ⟨t,P,Q⟩ := P
    have N := (OK v List.mem_cons_self).1
    obtain ⟨U,X,T,Q0,B,M⟩ := initial_prefix_support N P
    obtain ⟨V,X',T',J,Q',B',M'⟩ := tail_words_support (initial_prefix_bounds N P).1.le (tail_tags OK) Q
    have i {y} (Y : y∈U) : y∈U∪V := Finset.mem_union_left _ Y
    have k {y} (Y : y∈V) : y∈U∪V := Finset.mem_union_right _ Y
    refine ⟨U∪V,i X,k J,i Q0,?_,?_⟩
    · intro y Y; rcases Finset.mem_union.1 Y with Y|Y
      · exact B _ Y
      · exact B' _ Y
    · intro f C
      exact ⟨f t,M f (cover_restrict C (fun _ Y=>i Y)),M' f (cover_restrict C (fun _ Y=>k Y))⟩

theorem full_words_anchor {R : Rows} {x j q : O} {l : List Place}
    (OK : TagsOK R l) (P : FullWords R l x j q) : ∃ s,CarryChain R x 0 s ∧ s ≤ j := by
  cases l with
  | nil => exact P.elim
  | cons v l =>
    obtain ⟨t,⟨s,S,C,A,Re⟩,Q⟩ := P
    have M := shift_read_bounds (OK v List.mem_cons_self).1 A
    exact ⟨s,C,M.1.le.trans (tail_words_bounds (tail_tags OK) Q).1⟩

#print axioms full_words_support
end
end LogicUnity.CrossRepo.DotWilkenListPrefixChain
