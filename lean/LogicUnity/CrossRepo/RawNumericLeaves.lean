import LogicUnity.CrossRepo.RawMacroLeaves

/-! In a successor-free macro grammar the ordinal budget is
only for descent. The numerical rank is the supremum of
the ranks at its actual bare exits. -/
namespace LogicUnity.CrossRepo.RawNumericLeaves

open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawMacroLeaves

noncomputable def value (P : Pat) : Ordinal.{0} := by
  classical
  exact if h : Ranked P then Classical.choose h else 0

theorem value_rank {P : Pat} (h : Ranked P) : HasRankRaw P (value P) := by
  classical
  rw [value,dif_pos h]
  exact Classical.choose_spec h

theorem value_eq {P : Pat} {α : Ordinal.{0}} (h : HasRankRaw P α) : value P=α :=
  hasRankRaw_unique (value_rank ⟨α,h⟩) h

universe v

def Leaves {S : Type} (G : Grammar.{0,v} S) (s : S) :=
  {P : Pat // ∃ t,ReflTransGen G.next t s ∧ G.exit t=some P}

structure Numeric {S : Type} (G : Grammar.{0,v} S) : Prop where
  atExit : ∀ {s p},G.exit s=some p → Ranked (G.code s) → value (G.code s)=value p
  atBranch : ∀ {s},G.exit s=none → Ranked (G.code s) →
    value (G.code s)=⨆ t : {t // G.next t s}, value (G.code t.1)

theorem Numeric.value_eq_sup_leaves {S : Type} {G : Grammar.{0,v} S} (N : Numeric G)
    (s : S) (rank : Ranked (G.code s)) :
    value (G.code s)=⨆ p : Leaves G s,value p.1 := by
  have wf : WellFounded (fun t s : S=>G.budget t<G.budget s) :=
    InvImage.wf G.budget Ordinal.lt_wf
  induction s using wf.induction with
  | h s ih =>
    cases ex : G.exit s with
    | some p =>
      rw [N.atExit ex rank]
      refine le_antisymm (Ordinal.le_iSup _ (⟨p,s,.refl,ex⟩ : Leaves G s)) ?_
      apply Ordinal.iSup_le
      rintro ⟨q,t,path,eq⟩
      cases path with
      | refl => exact (congrArg value (Option.some.inj (eq.symm.trans ex))).le
      | tail path e => exact False.elim (G.noNext ex _ e)
    | none =>
      rw [N.atBranch ex rank]
      apply le_antisymm
      · apply Ordinal.iSup_le
        rintro ⟨t,e⟩
        change value (G.code t)≤_
        rw [ih t (G.lower e) (G.rank_child e rank)]
        apply Ordinal.iSup_le
        rintro ⟨P,r,path,leaf⟩
        exact Ordinal.le_iSup _ (⟨P,r,.tail path e,leaf⟩ : Leaves G s)
      · apply Ordinal.iSup_le
        rintro ⟨P,t,path,leaf⟩
        cases path with
        | refl => rw [ex] at leaf; cases leaf
        | @tail mid _ path e =>
          refine le_trans ?_ (Ordinal.le_iSup _ (⟨mid,e⟩ : {t // G.next t s}))
          change value P≤value (G.code mid)
          rw [ih mid (G.lower e) (G.rank_child e rank)]
          exact Ordinal.le_iSup _ (⟨P,t,path,leaf⟩ : Leaves G mid)

theorem Numeric.raw_rank_eq_sup_leaves {S : Type} {G : Grammar.{0,v} S} (N : Numeric G)
    {s : S} {α : Ordinal.{0}} (h : HasRankRaw (G.code s) α) :
    α=⨆ p : Leaves G s,value p.1 :=
  (value_eq h).symm.trans (N.value_eq_sup_leaves s ⟨α,h⟩)

end LogicUnity.CrossRepo.RawNumericLeaves

#print axioms LogicUnity.CrossRepo.RawNumericLeaves.Numeric.raw_rank_eq_sup_leaves
