import LogicUnity.CrossRepo.RawFiniteReach

/-! Memoization is important for window search: a single bounded
closure answers every query against the next layer of lifts. -/
namespace LogicUnity.CrossRepo.RawFiniteReach

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawLiteralReach RawBLPWellFormed RawMacroLeaves RawMinimalBadSpine

abbrev Memo := List (Pat × List Pat)

private def Memo.Valid (L : ℕ) (map : Memo) : Prop :=
  ∀ p zs, (p,zs)∈map → ∀ q, q∈zs ↔ CapReach L p q

private def collect {α : Type} (call : α → Memo → List Pat × Memo) :
    List α → Memo → List Pat × Memo
  | [],memo => ([],memo)
  | x::xs,memo =>
    let h := call x memo
    let t := collect call xs h.2
    ((h.1++t.1).eraseDups,t.2)

private theorem collect_correct {α : Type} {L : ℕ} (call : α → Memo → List Pat × Memo)
    (hit : α → Pat → Prop) (xs : List α) (memo : Memo)
    (ok : memo.Valid L)
    (work : ∀ x∈xs,∀ M, M.Valid L →
      (call x M).2.Valid L ∧ ∀ q,q∈(call x M).1 ↔ hit x q) :
    (collect call xs memo).2.Valid L ∧
    ∀ q,q∈(collect call xs memo).1 ↔ ∃ x∈xs,hit x q := by
  induction xs generalizing memo with
  | nil => exact ⟨ok,by simp [collect]⟩
  | cons x xs ih =>
    have h := work x (by simp) memo ok
    have t := ih (call x memo).2 h.1 (fun y ym=>work y (List.mem_cons_of_mem _ ym))
    refine ⟨t.1,fun q=>?_⟩
    change q∈((call x memo).1++(collect call xs (call x memo).2).1).eraseDups ↔ _
    rw [List.mem_eraseDups,List.mem_append,h.2,t.2]
    constructor
    · rintro (here|⟨y,inY,hy⟩)
      · exact ⟨x,by simp,here⟩
      · exact ⟨y,List.mem_cons_of_mem _ inY,hy⟩
    · rintro ⟨y,m,hy⟩
      rcases List.mem_cons.mp m with rfl|h'
      · exact .inl hy
      · exact .inr ⟨y,h',hy⟩

/-- Verified cached closure, with the same finite search graph.
The cache is local to a query cap; it is not carried to other caps. -/
def capClosureMemo {L : ℕ} (P : CapState L) (memo : Memo) : List Pat × Memo :=
  match memo.find? (fun e => decide (e.1=P.tape)) with
  | some e => (e.2,memo)
  | none =>
    let got := collect (fun x T=>capClosureMemo (nextState P x) T)
      (cappedSuccessors L P.tape).attach memo
    let z := P.tape::got.1
    (z,(P.tape,z)::got.2)
termination_by P
decreasing_by exact (mem_cappedSuccessors P.valid).1 x.prop |>.1

theorem capClosureMemo_correct {L : ℕ} (P : CapState L) (memo : Memo) (ok : memo.Valid L) :
    (capClosureMemo P memo).2.Valid L ∧
    ∀ q,q∈(capClosureMemo P memo).1 ↔ CapReach L P.tape q := by
  induction P using (capRel_wf L).induction generalizing memo with
  | h P ih =>
    rw [capClosureMemo]
    split
    · rename_i e find
      have yes := List.find?_some (p:=fun t : Pat × List Pat => decide (t.1=P.tape)) find
      have eq : e.1=P.tape := of_decide_eq_true yes
      refine ⟨ok,fun q=>?_⟩
      exact eq ▸ ok e.1 e.2 (List.mem_of_find?_eq_some find) q
    · let f := fun (x : {q : Pat // q∈cappedSuccessors L P.tape}) T=>capClosureMemo (nextState P x) T
      let got := collect f (cappedSuccessors L P.tape).attach memo
      have good := collect_correct f (fun y q=>CapReach L y.val q)
        (cappedSuccessors L P.tape).attach memo ok
        (fun x _ T okT=>ih (nextState P x) ((mem_cappedSuccessors P.valid).1 x.prop).1 T okT)
      have reaches_exact (q : Pat) : q∈P.tape::got.1 ↔ CapReach L P.tape q := by
        rw [List.mem_cons]
        rw [show q∈got.1 ↔ _ from good.2 q]
        constructor
        · rintro (rfl|⟨x,_,reach⟩)
          · exact .refl
          · have edge := (mem_cappedSuccessors P.valid).1 x.prop
            exact reach.tail ⟨edge.1,edge.2,P.within⟩
        · intro h
          rcases reflTransGen_iff_eq_or_transGen.mp h with eq|strict
          · exact .inl eq.symm
          · obtain ⟨R,earlier,last⟩ := TransGen.tail'_iff.mp strict
            have mem := (mem_cappedSuccessors P.valid).2 ⟨last.1,last.2.1⟩
            exact .inr ⟨⟨R,mem⟩,by simp,earlier⟩
      refine ⟨?_,reaches_exact⟩
      intro p zs mem q
      rcases List.mem_cons.1 mem with eq|old
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq.symm
        exact reaches_exact q
      · exact good.1 p zs old q

def cappedClosure (L : ℕ) {P : Pat} (v : Valid P) (st : Stable P) (baseCap : 2≤L) : List Pat :=
  (capClosureMemo (boundedStart v st baseCap) []).1

theorem mem_cappedClosure {L : ℕ} {P Q : Pat} (v : Valid P) (st : Stable P) (baseCap : 2≤L) :
    Q∈cappedClosure L v st baseCap ↔ CapReach L (P.take L) Q :=
  (capClosureMemo_correct (boundedStart v st baseCap) [] (by simp [Memo.Valid])).2 Q

theorem mem_cappedClosure_reaches {P Q : Pat} (v : Valid P) (st : Stable P) (r : Ranked P)
    (b : 2≤Q.length) : Q∈cappedClosure Q.length v st b ↔ Reaches P Q :=
  (mem_cappedClosure v st b).trans (cap_reaches_exact v st r b).symm

end LogicUnity.CrossRepo.RawFiniteReach
