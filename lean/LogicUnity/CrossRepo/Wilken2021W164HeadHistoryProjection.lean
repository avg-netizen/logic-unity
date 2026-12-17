import LogicUnity.CrossRepo.Wilken2021W163KappaUnitFallback

namespace LogicUnity.CrossRepo.Wilken2021W164HeadHistoryProjection
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W106UnitSelectedHistorySuffix
open LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W117RetainedVirtualAnchor
open LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
noncomputable section

theorem history_step (g : Grid) {i : ℕ} (I : i < g.length) :
    beforeHistory g (i+1)=rowEvents i (rowAt g (i+1))++beforeHistory g i := by
  unfold beforeHistory
  rw [List.take_succ_eq_append_getElem I,historyAt_append]
  simp [historyAt,rowAt,List.getElem?_eq_getElem I,List.length_take,min_eq_left I.le]

theorem full_partial_history (g : Grid) {i : ℕ} (I : i<g.length) {j : ℕ}
    (J : j+1=(rowAt g (i+1)).length) :
    partialHistory g i (j-1)=beforeHistory g (i+1) := by
  rw [partialHistory,history_step g I]
  have w : ((g[i]?).getD [])=rowAt g (i+1) := by simp [rowAt]
  rw [w,List.take_of_length_le (by omega),beforeHistory]

theorem head_eval_view (c : IndexChain) (N : NuRegularRows c.rows) {i : ℕ} (I : i<c.rows.length) :
    let H := compress (beforeHistory c.rows i)
    (ers c.rows (i+1) 1=[] ∧ H=[]) ∨
      ∃ k < i, ers c.rows (i+1) 1=virtualAt c.rows (origin k H)++values H ∧ H≠[] := by
  induction i with
  | zero => exact .inl ⟨rfl,rfl⟩
  | succ i ih =>
    have ib : i<c.rows.length := i.lt_succ_self.trans I
    let r := rowAt c.rows (i+1)
    have rn : r≠[] := c.nonemptyRow r (List.mem_of_getElem? (row_lookup (by omega) (by omega)))
    have eq : beforeHistory c.rows (i+1)=rowEvents i r++beforeHistory c.rows i := history_step _ ib
    have rp : 1 ≤ r.length := List.length_pos_iff.2 rn
    rcases eq_or_lt_of_le rp with one | wide
    · have no : rowEvents i r=[] := by unfold rowEvents; rw [← one]; rfl
      have e : ref c.rows (i+2) 1=ref c.rows (i+1) 1 := ref_skips_singleton _ one.symm
      have E : ers c.rows (i+2) 1=ers c.rows (i+1) 1 := by unfold ers; rw [e]
      rw [eq,no,List.nil_append,E]
      rcases ih ib with H | ⟨k,K,V,S⟩
      · exact .inl H
      · exact .inr ⟨k,K.trans i.lt_succ_self,V,S⟩
    · let j := r.length-1
      have jp : 1≤j := by dsimp [j]; omega
      have jl : j<r.length := by dsimp [j]; omega
      have F : ref c.rows (i+2) 1=(i+1,j) := by
        rw [ref,if_pos le_rfl]
        cases i with
        | zero => rfl
        | succ i => rw [ref,if_neg wide.not_ge]
      have nonzero : (i+1,j)≠((1,0):Pos) := by intro E; have h := congrArg Prod.snd E; simp at h; omega
      have V : ers c.rows (i+2) 1=rs c.rows (i+1) j := by
        unfold ers
        rw [F,if_neg nonzero]
      have U := (actual_refs_origin c.rows N i ib).2 j jp jl
      have C := full_partial_history c.rows ib (j := j) (by change j+1=r.length; dsimp [j]; omega)
      rw [C] at U
      have nn : compress (beforeHistory c.rows (i+1))≠[] := by
        rw [eq]
        have rn : rowEvents i r ≠ [] := by
          intro z
          have Q := congrArg List.length z
          simp [rowEvents] at Q
          omega
        cases h : rowEvents i r with
        | nil => exact (rn h).elim
        | cons a q => simp [compress]
      exact .inr ⟨i,i.lt_succ_self,V.trans U,nn⟩

def SelectedView (g : Grid) (i : ℕ) : Prop :=
  let x := headArg g i
  (rs g (i+1) 0 = (ers g (i+1) 1).filter (fun a => decide (a≤x))) ∨
    ((∀ b∈rs g (i+1) 0,b∈range upsilon) ∧
      ∀ b∈ers g (i+1) 1, b≤x → b∈range upsilon)

theorem head_selected_view (c : IndexChain) (N : NuRegularRows c.rows)
    {i : ℕ} (I : i<c.rows.length)
    (ordered : (ers c.rows (i+1) 1).Pairwise (· < ·)) :
    SelectedView c.rows i := by
  let g := c.rows
  let H := compress (beforeHistory g i)
  let x := headArg g i
  let K := prune x H
  have V : values K=(values H).filter (fun a => decide (a≤x)) := values_prune _ _
  have goal := (actual_refs_origin g N i I).1
  change rs g (i+1) 0=virtualAt g (origin i K)++values K at goal
  rcases head_eval_view c N I with ⟨empty,he⟩ | ⟨k,_,Src,_⟩
  · right
    have kk : K=[] := by unfold K H; rw [he]; rfl
    rw [goal,kk]
    exact ⟨by simpa [values] using virtual_roots g (origin i []),by simp [empty]⟩
  · cases kn : K with
    | nil =>
      right
      refine ⟨by rw [goal,kn]; simpa [values] using virtual_roots g (origin i []),?_⟩
      intro b bm bx
      rw [Src,List.mem_append] at bm
      rcases bm with m | m
      · exact virtual_roots g _ _ m
      · have Z : b∈(values H).filter (fun a => decide (a≤x)) := List.mem_filter.2 ⟨m,decide_eq_true bx⟩
        rw [← V,kn] at Z
        simp [values] at Z
    | cons a q =>
      left
      have nn : K≠[] := by rw [kn]; simp
      obtain ⟨b,B⟩ : ∃ b, K.getLast?=some b := ⟨_,List.getLast?_eq_some_getLast nn⟩
      have HB := prune_retained_last x H B
      have O : origin k H=origin i K := by simp [origin,HB,B]
      have M : a.2∈values K := by rw [kn]; simp [values]
      rw [V,List.mem_filter] at M
      have ff : (virtualAt g (origin k H)).filter (fun b => decide (b≤x))=virtualAt g (origin k H) := by
        apply List.filter_eq_self.2
        intro b bm
        rw [Src] at ordered
        exact decide_eq_true (((List.pairwise_append.1 ordered).2.2 _ bm _ M.1).le.trans
          (of_decide_eq_true M.2))
      rw [goal,Src,List.filter_append,ff,← V,O]

#print axioms head_eval_view
#print axioms head_selected_view
end
end LogicUnity.CrossRepo.Wilken2021W164HeadHistoryProjection
