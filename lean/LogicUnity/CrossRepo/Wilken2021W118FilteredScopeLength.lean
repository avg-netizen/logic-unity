import LogicUnity.CrossRepo.Wilken2021W117RetainedVirtualAnchor

namespace LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
noncomputable section

theorem segment_of_floor {C : Block} {z : O} (L : C.floor ≤ z) (U : z < infOp C.floor) :
    upsilonSeg z=(C.limit,C.width) :=
  upsilonSeg_unique C.valid ((le_max_left _ _).trans L) (U.trans_eq (upsilon_add_one _).symm)

theorem floor_of_interval {C : Block} {z : O} (L : C.floor ≤ z) (U : z < infOp C.floor) :
    floorBase z=C.floor := by
  unfold floorBase Block.floor
  rw [segment_of_floor L U]

theorem same_block {C D : Block} {z : O}
    (LC : C.floor ≤ z) (UC : z < infOp C.floor)
    (LD : D.floor ≤ z) (UD : z < infOp D.floor) : C=D := by
  have H := (segment_of_floor LC UC).symm.trans (segment_of_floor LD UD)
  obtain ⟨a,b⟩ := Prod.mk.inj H
  cases C
  cases D
  dsimp only at a b
  subst_vars
  rfl

theorem segprefix_root (l : O) (n : ℕ) : ∀ q∈segPrefix l n,
    q ∈ range upsilon ∧ q ≤ upsilon (l+(n:O)) := by
  induction n with
  | zero => simp [segPrefix]
  | succ n ih =>
    intro q h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨V,W⟩ := ih q h
      exact ⟨V,W.trans (upsilon_strictMono.monotone (by
        rw [Nat.cast_succ,← add_assoc]; exact le_self_add))⟩
    · have E := List.mem_singleton.1 h
      exact ⟨⟨_,E.symm⟩,by rw [E,Nat.cast_succ,← add_assoc]⟩

theorem inner_ref_data {C : Block} {s : Stack C} (L : s.Legal) :
    ∀ a∈s.refs,C.floor < a ∧ a < infOp C.floor := by
  induction s with
  | unit => simp [Stack.refs]
  | push s a ih =>
    intro b h
    rcases List.mem_append.1 h with h | h
    · exact ih L.1 b h
    · obtain rfl := List.mem_singleton.1 h
      exact ⟨(s.floor_le L.1).trans_lt L.2.2.1,L.2.2.2.1.trans_eq (s.shared_inf L.1)⟩

theorem inner_ref_not_root {C : Block} {s : Stack C} (L : s.Legal) {a : O} (A : a∈s.refs) :
    a ∉ range upsilon := by
  obtain ⟨lo,hi⟩ := inner_ref_data L a A
  rintro ⟨j,rfl⟩
  have L := upsilon_strictMono.lt_iff_lt.1 ((le_max_left _ _).trans_lt lo)
  have U := upsilon_strictMono.lt_iff_lt.1 (hi.trans_eq (upsilon_add_one _).symm)
  exact L.not_ge (Order.lt_add_one_iff.1 U)

theorem all_roots_unit {C : Block} {s : Stack C} (L : s.Legal)
    (R : ∀ a∈s.fullRefs,a∈range upsilon) : s=.unit := by
  cases s with
  | unit => rfl
  | push s a =>
    exact (inner_ref_not_root L (a := a) (by simp [Stack.refs]) (R a (by simp [Stack.fullRefs,Stack.refs]))).elim

theorem refs_injective {C : Block} : Function.Injective (@Stack.refs C) := by
  intro a
  induction a with
  | unit =>
    intro b eq
    cases b with
    | unit => rfl
    | push b x => simp [Stack.refs] at eq
  | push a x ih =>
    intro b eq
    cases b with
    | unit => simp [Stack.refs] at eq
    | push b y =>
      have ⟨e1,e2⟩ := List.append_singleton_inj.1 (show a.refs++[x]=b.refs++[y] from eq)
      rw [ih e1,e2]

theorem earlier_floor_transfer {C D : Block} (s : State C) (t : State D)
    (low : t.x < C.floor) (T : t.stack=.unit) (B : t.stack.base ≤ t.x) :
    termRank t t.x=termRank s t.x := by
  have L : D.floor ≤ t.x := (t.stack.floor_le t.legal).trans B
  have U := t.inside.trans_eq (t.stack.shared_inf t.legal)
  have F := floor_of_interval L U
  unfold termRank at *
  rw [T,Stack.bases,Stack.base,← F]
  exact lower_floor_same_code s low

theorem filtered_transfer {C D : Block} (s : State C) (t : State D)
    (old : t.x < infOp s.stack.base) (B : t.stack.base ≤ t.x)
    (align : t.stack.fullRefs=s.stack.fullRefs.filter (fun a => decide (a ≤ t.x))) :
    termRank t t.x=termRank s t.x := by
  by_cases low : t.x < C.floor
  · have T : t.stack=.unit := by
      apply all_roots_unit t.legal
      intro a am
      rw [align,List.mem_filter] at am
      rcases List.mem_append.1 am.1 with h | h
      · exact (segprefix_root _ _ _ h).1
      · exact False.elim ((inner_ref_data s.legal _ h).1.not_ge
          ((of_decide_eq_true am.2 : a ≤ t.x).trans low.le))
    exact earlier_floor_transfer s t low T B
  · have LD := (t.stack.floor_le t.legal).trans B
    have K := same_block (le_of_not_gt low) (old.trans_eq (s.stack.shared_inf s.legal))
      LD (t.inside.trans_eq (t.stack.shared_inf t.legal))
    subst D
    have seg : (segPrefix C.limit C.width).filter (fun a => decide (a ≤ t.x))=
        segPrefix C.limit C.width := by
      apply List.filter_eq_self.2
      intro a am
      exact decide_eq_true (((segprefix_root _ _ _ am).2.trans (le_max_left _ _)).trans (le_of_not_gt low))
    simp only [Stack.fullRefs,List.filter_append,seg,List.append_cancel_left_eq] at align
    obtain ⟨v,_,P,R⟩ := filter_stack s.legal t.x
    have E : t.stack=v := refs_injective (align.trans R.symm)
    unfold termRank
    rw [E]
    exact (prune_length s.legal old P).symm
theorem empty_named_transfer {C D : Block} (s : State C) (t : State D)
    (old : t.x < infOp s.stack.base) (base : t.stack.base ≤ t.x)
    (unit : t.stack=.unit) (high : ∀ a∈s.stack.refs, t.x < a) :
    termRank t t.x=termRank s t.x := by
  by_cases low : t.x < C.floor
  · exact earlier_floor_transfer s t low unit base
  · have K := same_block (le_of_not_gt low) (old.trans_eq (s.stack.shared_inf s.legal))
      ((t.stack.floor_le t.legal).trans base) (t.inside.trans_eq (t.stack.shared_inf t.legal))
    subst D
    apply filtered_transfer s t old base
    have F : s.stack.refs.filter (fun a => decide (a ≤ t.x))=[] := by
      apply List.filter_eq_nil_iff.2
      intro a h
      simp [(high a h).not_ge]
    have Q : (segPrefix C.limit C.width).filter (fun a => decide (a ≤ t.x))=
        segPrefix C.limit C.width := by
      apply List.filter_eq_self.2
      intro a am
      exact decide_eq_true (((segprefix_root _ _ _ am).2.trans (le_max_left _ _)).trans (le_of_not_gt low))
    simp [unit,Stack.fullRefs,Stack.refs,List.filter_append,F,Q]

end
end LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
#print axioms same_block
#print axioms all_roots_unit
#print axioms earlier_floor_transfer
#print axioms filtered_transfer
#print axioms empty_named_transfer
