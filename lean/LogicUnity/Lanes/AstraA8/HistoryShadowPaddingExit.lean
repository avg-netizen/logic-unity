import LogicUnity.Lanes.AstraA8.HistoryShadowLimit

/-! Every actual Clean clause projects while the terminal
is an aligned owner. A receiving rank failure can proceed
only to an actual terminal that lives in the padding. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure RawStablePrefixAccess LogicUnity.Lanes.AstraA8.Wide
variable {P Q : Pat} {r s : R} {g : ℕ→ℕ}

private theorem clean_high_of_M (t : Unbounded.Tape (Q++[s])) (len : 2≤Q.length)
    (m : Raw.case (Q++[s])=.M) : 3≤hd s := by
  rcases clean_tail t.1 t.2 len s (by simp) with ⟨a,b,rfl⟩|⟨c,a,b,_,rfl⟩|high
  · exact ((root_case (List.prefix_of_prefix_length_le t.1.starts (List.prefix_append ..) len)).1 m).elim
  · have k : Raw.kind (Q++[([0,1,2,c,a,b],3)])=.M := by
      unfold Raw.case at m
      split at m
      · contradiction
      split at m
      · contradiction
      exact m
    rw [kind_concat (by omega)] at k
    contradiction
  exact high.1

/-- Pops may require several native calls, but the
native truncation is a strict raw descendant. E and M
use a single native counterpart. -/
theorem shadow_aligned_clean_clause {Y : Pat}
    (h : RoleShadow g (P++[r]) (Q++[s]))
    (endAt : g (P.length+1)=Q.length+1)
    (v : Unbounded.Tape (P++[r])) (w : Unbounded.Tape (Q++[s]))
    (rank : Ranked (P++[r]))
    (child : StepR rawStep Y (Q++[s])) :
    ∃ X f, TransGen (StepR rawStep) X (P++[r]) ∧
      RoleShadow f X Y ∧ Unbounded.Tape X ∧ Unbounded.Tape Y := by
  have qLen : 2≤Q.length := by
    by_contra! small
    have b := w.1.base_len
    rw [List.length_append,List.length_singleton] at b
    have size : (Q++[s]).length=2 := by rw [List.length_append,List.length_singleton];omega
    have zero : Raw.case (Q++[s])=.zero := by unfold Raw.case;rw [if_pos size]
    exact step_zero zero child.choose_spec
  have pLen : 2≤P.length := by
    by_contra! small
    have b := v.1.base_len
    rw [List.length_append,List.length_singleton] at b
    have size : P.length+1=2 := by omega
    rw [size,h.fix _ (by decide)] at endAt
    omega
  have pop (eq : Y=Q) :
      ∃ X f,TransGen (StepR rawStep) X (P++[r]) ∧ RoleShadow f X Y ∧ Unbounded.Tape X ∧ Unbounded.Tape Y := by
    subst Y
    have hp := List.prefix_of_prefix_length_le v.1.starts (List.prefix_append ..) pLen
    have hq := List.prefix_of_prefix_length_le w.1.starts (List.prefix_append ..) qLen
    have hP := Unbounded.closed.pre v (List.prefix_append ..) hp
    have hQ := Unbounded.closed.pre w (List.prefix_append ..) hq
    have e := complete_proper_prefix_strict v.1 (clean_stable v.1 v.2) rank pLen
      (show P.length<(P++[r]).length by simp)
    rw [List.take_left] at e
    exact ⟨P,g,e,(h.drop_terminal endAt).2,hP,hQ⟩
  cases kind : Raw.case (Q++[s]) with
  | zero => exact (step_zero kind child.choose_spec).elim
  | del => exact pop ((step_del kind child.choose_spec).trans (List.dropLast_concat ..))
  | successor => exact pop ((step_succ kind child.choose_spec).trans (List.dropLast_concat ..))
  | limit =>
    obtain ⟨X,f,native,shadow,tx,ty⟩ := shadow_aligned_limit h endAt v w kind child
    exact ⟨X,f,.single native,shadow,tx,ty⟩
  | M =>
    obtain ⟨X,native,tx,ty,shadow⟩ :=
      shadow_aligned_high_M h endAt v w (clean_high_of_M w qLen kind) kind child
    exact ⟨X,_,.single native,shadow,tx,ty⟩

def AlignedCleanStep (y x : PaddedState) : Prop :=
  TransGen (StepR rawStep) y.native x.native ∧ StepR rawStep y.receiving x.receiving ∧
    x.owners x.native.length=x.receiving.length

theorem aligned_clean_can_follow (x : PaddedState) {Y : Pat}
    (endAt : x.owners x.native.length=x.receiving.length)
    (rank : Ranked x.native) (edge : StepR rawStep Y x.receiving) :
    ∃ y : PaddedState,y.receiving=Y ∧ AlignedCleanStep y x := by
  rcases nil_or_last x.native with empty|⟨P,r,eP⟩
  · have len := x.validNative.1.base_len
    rw [empty] at len
    contradiction
  rcases nil_or_last x.receiving with empty|⟨Q,s,eQ⟩
  · have len := x.validReceiving.1.base_len
    rw [empty] at len
    contradiction
  have e : x.owners (P.length+1)=Q.length+1 := by simpa [eP,eQ] using endAt
  have v := x.validNative
  have w := x.validReceiving
  have same := x.placement
  rw [eQ] at edge w
  rw [eP,eQ] at same
  rw [eP] at v rank
  obtain ⟨W,f,step,shadow,vW,vY⟩ := shadow_aligned_clean_clause same e v w rank edge
  let y : PaddedState := ⟨W,Y,f,shadow,vW,vY⟩
  exact ⟨y,rfl,by rw [eP];exact step,by rw [eQ];exact edge,endAt⟩

theorem aligned_clean_accessible (x : PaddedState) (a : A x.native) : Acc AlignedCleanStep x := by
  have all : ∀ P,Acc (TransGen (StepR rawStep)) P → ∀ x : PaddedState,x.native=P →
      Acc AlignedCleanStep x := by
    intro P ap
    induction ap with
    | intro P _ ih =>
      intro x eq
      refine .intro _ (fun y go=>?_ )
      have native := go.1
      rw [eq] at native
      exact ih _ native y rfl
  exact all _ (acc_transGen_iff.mpr a) x rfl

/-- If the native tape is ranked but the receiving tape is
not, native rank descends until the receiving terminal
has no native owner. The exit is an actual padding row. -/
theorem shadow_failure_reaches_padding (x : PaddedState)
    (rank : A x.native) (bad : ¬A x.receiving) :
    ∃ y : PaddedState, ReflTransGen AlignedCleanStep y x ∧
      A y.native ∧ ¬A y.receiving ∧ ∀ i ≤ y.native.length,y.owners i < y.receiving.length := by
  have all : ∀ x, Acc AlignedCleanStep x → A x.native → ¬A x.receiving →
      ∃ y, ReflTransGen AlignedCleanStep y x ∧
        A y.native ∧ ¬A y.receiving ∧ ∀ i ≤ y.native.length,y.owners i < y.receiving.length := by
    intro x a
    induction a with
    | intro x _ ih =>
      intro rk no
      by_cases align : x.owners x.native.length=x.receiving.length
      · have existsBad : ∃ Y,StepR rawStep Y x.receiving ∧ ¬A Y := by
          by_contra! all
          exact no (.intro _ all)
        obtain ⟨Y,edge,failed⟩ := existsBad
        obtain ⟨y,eq,go⟩ := aligned_clean_can_follow x align
          ((ranked_iff_acc x.validNative.1).mpr rk) edge
        obtain ⟨z,routes,rkZ,noZ,pad⟩ := ih y go
          (acc_transGen_iff.mp ((acc_transGen_iff.mpr rk).inv go.1)) (eq.symm ▸ failed)
        exact ⟨z,routes.trans (.single go),rkZ,noZ,pad⟩
      have base := x.validNative.1.base_len
      exact ⟨x,.refl,rk,no,x.placement.padding_terminal (by omega) align⟩
  exact all _ (aligned_clean_accessible x rank) rank bad

#print axioms shadow_aligned_clean_clause
#print axioms shadow_failure_reaches_padding
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
