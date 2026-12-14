import LogicUnity.CrossRepo.RawMinimalBadSpine

/-! A finite prefix graph decides reachability between ranked complete
tapes. Long excursions cannot change the retained prefix until they
return. The graph can list all its one-step successors with one raw
call and a finite list of cuts. -/
namespace LogicUnity.CrossRepo.RawFiniteReach

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawMacroLeaves RawCallOrder RawLiteralReach
open LogicUnity.CrossRepo.RawStableFrontier RawStablePrefixAccess RawPersistentPrefix
open LogicUnity.CrossRepo.RawMinimalBadSpine CheckedRawCallOrder RawLimitCofinal
open LogicUnity.CrossRepo.RawBoundaryCompletion RawBoundaryCore RawProtectedBoundary
open LogicUnity.CrossRepo.RawInfiniteDichotomy

def CapCut (L : ℕ) (Q P : Pat) : Prop := CutMove Q P ∧ Q.length≤L ∧ P.length≤L

abbrev CapReach (L : ℕ) (P Q : Pat) := ReflTransGen (CapCut L) Q P

private theorem valid_complete_on_step {P Q : Pat} (v : Valid P) (st : Stable P)
    (go : StepR rawStep Q P) : Valid Q ∧ Stable Q :=
  ⟨raw_call_valid v go.choose_spec,raw_stable v st go⟩

private theorem valid_complete_on_path {P Q : Pat} (go : Reaches P Q)
    (v : Valid P) (st : Stable P) : Valid Q ∧ Stable Q := by
  induction go with
  | refl => exact ⟨v,st⟩
  | tail _ call ih =>
    obtain ⟨cv,cs⟩ := valid_complete_on_step v st call
    exact ih cv cs

theorem clip_step {P Q : Pat} {L : ℕ} (cap : 2≤L)
    (v : Valid P) (st : Stable P) (go : StepR rawStep Q P) :
    P.take L=Q.take L ∨ CapCut L (Q.take L) (P.take L) := by
  by_cases h : P.length≤L
  · rw [List.take_of_length_le h]
    have vq := (valid_complete_on_step v st go).1
    have ql : 2≤(Q.take L).length := by simp [List.length_take,cap,vq.base_len]
    exact .inr ⟨⟨Q,go,List.take_prefix ..,ql⟩,by simp [List.length_take],h⟩
  · have lower : L≤P.dropLast.length := by rw [List.length_dropLast]; omega
    exact .inl ((prefix_take (List.dropLast_prefix P) lower).symm.trans
      (prefix_take (stable_step_prefix v st go) lower))

/-- Forward projection needs no rank premise. -/
theorem clips_of_reaches {P Q : Pat} {L : ℕ} (cap : 2≤L)
    (v : Valid P) (st : Stable P) (go : Reaches P Q) :
    CapReach L (P.take L) (Q.take L) := by
  induction go with
  | refl => exact .refl
  | tail _ call ih =>
    obtain ⟨cv,cs⟩ := valid_complete_on_step v st call
    rcases clip_step cap v st call with same|proj
    · exact same.symm ▸ ih cv cs
    · exact (ih cv cs).tail proj

private theorem lifts_cap_trace {P Q : Pat} {L : ℕ} (go : CapReach L P Q)
    (v : Valid P) (st : Stable P) (r : Ranked P) : Reaches P Q := by
  induction go with
  | refl => exact .refl _
  | tail _ call ih =>
    have path : Reaches _ _ := (cut_refines_ranked v st r call.1).to_reflTransGen
    have ⟨cv,cs⟩ := valid_complete_on_path path v st
    exact path.trans (ih cv cs (path.ranked r))

theorem cap_reaches_exact {P Q : Pat} (v : Valid P) (st : Stable P) (r : Ranked P)
    (baseQ : 2≤Q.length) :
    Reaches P Q ↔ CapReach Q.length (P.take Q.length) Q := by
  refine ⟨fun go=>by simpa using clips_of_reaches baseQ v st go,?_⟩
  intro trace
  have start : Reaches P (P.take Q.length) := by
    by_cases short : Q.length≤P.length
    · exact complete_prefix_reached v st r baseQ short
    · rw [List.take_of_length_le (by omega)]
      exact .refl _
  have ⟨vv,ss⟩ := valid_complete_on_path start v st
  exact start.trans (lifts_cap_trace trace vv ss (start.ranked r))

/-- One expanding child is long enough to represent all possible
bounded prefixes. No need to evaluate the other E indices. -/
def representative (L : ℕ) (P : Pat) : Option Pat :=
  rawStep P (if case P=.limit then L.log2 else 0)

def cappedSuccessors (L : ℕ) (P : Pat) : List Pat :=
  match representative L P with
  | none => []
  | some Q => (List.range (min L Q.length+1)).filterMap fun k =>
      if 2≤k then some (Q.take k) else none

private theorem above_representative_length {P R : Pat} {L : ℕ}
    (L0 : 0<L) (v : Valid P) (lim : case P=.limit)
    (e : rawStep P L.log2=some R) : L≤R.length := by
  obtain ⟨Y,a,form,a3,aY⟩ := RawTransientClosure.limit_node v lim
  have z := RawTransientClosure.node_step (form ▸ v) a3 aY L.log2
  rw [←form,e] at z
  have endR := Option.some.inj z
  have pow : L < 2^(L.log2+1) :=
    (Nat.log2_lt (by omega : L≠0)).1 (Nat.lt_succ_self _)
  have blk : 0 < (Y.drop (a-1)).length := by rw [List.length_drop]; omega
  rw [endR,List.length_append,RawTransientClosure.copies_len]
  exact pow.le.trans ((Nat.le_mul_of_pos_left _ blk).trans (Nat.le_add_left ..))

private theorem cut_into_representative {P Q : Pat} {L : ℕ}
    (v : Valid P) (size : Q.length≤L) (go : CutMove Q P) :
    ∃ R,representative L P=some R ∧ Q <+: R := by
  obtain ⟨T,⟨j,move⟩,pre,base⟩ := go
  by_cases lim : case P=.limit
  · obtain ⟨R,e,_⟩ := required_valid_call v (i:=L.log2) (by simp [needs,lim])
    refine ⟨R,by simpa [representative,lim] using e,?_⟩
    rcases le_total j L.log2 with small|large
    · exact pre.trans (children_nested v lim small move e)
    · have len := above_representative_length (by omega : 0<L) v lim e
      exact List.prefix_of_prefix_length_le pre (children_nested v lim large e move) (size.trans len)
  · have j0 : j=0 := by
      have need := successful_needs move
      cases c : case P <;> simp_all [needs]
    subst j
    exact ⟨T,by simpa [representative,lim] using move,pre⟩

/-- This is an executable, exhaustive list; it has at most L entries. -/
theorem mem_cappedSuccessors {P Q : Pat} {L : ℕ} (v : Valid P) :
    Q∈cappedSuccessors L P ↔ CutMove Q P ∧ Q.length≤L := by
  constructor
  · intro mem
    unfold cappedSuccessors at mem
    split at mem
    · contradiction
    · rename_i R e
      obtain ⟨k,kr,keep⟩ := List.mem_filterMap.mp mem
      split at keep
      · rename_i base
        have eq := Option.some.inj keep
        have len : k≤min L R.length := by simpa using kr
        have go : StepR rawStep R P := ⟨_,e⟩
        rw [←eq]
        exact ⟨⟨R,go,List.take_prefix ..,by simp [List.length_take,base,len.trans (min_le_right ..)]⟩,
          (List.length_take_le _ _).trans (len.trans (min_le_left ..))⟩
      · contradiction
  · rintro ⟨go,size⟩
    obtain ⟨R,e,pre⟩ := cut_into_representative v size go
    have fit : Q.length≤min L R.length := le_min size pre.length_le
    obtain ⟨_,_,_,base⟩ := go
    unfold cappedSuccessors
    rw [e]
    apply List.mem_filterMap.mpr
    exact ⟨Q.length,List.mem_range.mpr (Nat.lt_succ_of_le fit),
      by simp [base,←List.prefix_iff_eq_take.mp pre]⟩

private theorem valid_on_cut {P Q : Pat} (v : Valid P) (go : CutMove Q P) : Valid Q := by
  obtain ⟨T,⟨j,e⟩,pre,b⟩ := go
  have vt := raw_call_valid v e
  exact vt.prefix (List.prefix_of_prefix_length_le vt.starts pre (by simpa [base] using b)) pre

private theorem stable_on_cut {P Q : Pat} (v : Valid P) (st : Stable P)
    (go : CutMove Q P) : Stable Q := by
  obtain ⟨T,move,pre,_⟩ := go
  have vt := valid_complete_on_step v st move
  exact stable_prefix vt.1 vt.2 pre

private theorem cut_keeps_before {P Q : Pat} {j : ℕ} (v : Valid P)
    (st : Stable P) (old : j<P.length) (new : j≤Q.length)
    (go : CutMove Q P) : P.take j=Q.take j := by
  obtain ⟨T,step,pre,_⟩ := go
  have room : j≤P.dropLast.length := by rw [List.length_dropLast]; omega
  exact (prefix_take (List.dropLast_prefix P) room).symm.trans
    ((prefix_take (stable_step_prefix v st step) room).trans (prefix_take pre new).symm)

private theorem cut_budget {P Q : Pat} {j : ℕ} (v : Valid P)
    (st : Stable P) (old : j<P.length) (new : j<Q.length)
    (go : CutMove Q P) :
    Weak (atBudget Q j) (atBudget P j) ∧
      (P.length=j+1 → Less (atBudget Q j) (atBudget P j)) := by
  obtain ⟨T,step,pre,len⟩ := go
  have same := (cut_keeps_before v st old new.le ⟨T,step,pre,len⟩).trans (prefix_take pre new.le)
  have budget := boundary_budget v old (new.trans_le pre.length_le) same step
  have e : atBudget Q j=atBudget T j :=
    atBudget_same (prefix_take pre (Nat.succ_le_of_lt new)) (Nat.lt_succ_self _)
  rwa [e]

/-- The earlier no-cycle argument survives arbitrary prefix
shortcuts. This does not use numerical ranks or assume I-1. -/
theorem every_cut_path_grows (w : ℕ → Pat)
    (good : ∀ n,Valid (w n) ∧ Stable (w n)) (go : ∀ n,CutMove (w (n+1)) (w n)) :
    Grows w := by
  classical
  by_contra no
  let low := fun k => ∀ N,∃ n,N≤n ∧ (w n).length≤k
  have someLow : ∃ k,low k := by
    unfold Grows at no
    push Not at no
    exact no
  let b := Nat.find someLow
  have many : low b := Nat.find_spec someLow
  have b2 : 2≤b := by
    obtain ⟨n,_,len⟩ := many 0
    exact (good n).1.base_len.trans len
  let j := b-1
  have jb : j+1=b := by dsimp [j]; omega
  have lower : ¬low j := by
    intro h
    have ge := Nat.find_min' someLow h
    change b≤j at ge
    omega
  change ¬∀ N,∃ n,N≤n ∧ (w n).length≤j at lower
  push Not at lower
  obtain ⟨N,room⟩ := lower
  have across {u v : ℕ} (startAt : N≤u) (travel : u≤v) :
      Weak (atBudget (w v) j) (atBudget (w u) j) := by
    induction v,travel using Nat.le_induction with
    | base => exact .inl rfl
    | succ t ut ih =>
      have one := cut_budget (good t).1 (good t).2 (room t (startAt.trans ut))
        (room (t+1) ((startAt.trans ut).trans (Nat.le_succ _))) (go t)
      exact one.1.trans ih
  choose visit past size using many
  let ix : ℕ → ℕ := Nat.rec (visit N) (fun _ t => visit (t+1))
  have inc (k : ℕ) : ix k + 1 ≤ ix (k+1) := past _
  have here (k : ℕ) : N ≤ ix k := by
    induction k with
    | zero => exact past N
    | succ k ih => exact (ih.trans (Nat.le_succ _)).trans (inc k)
  have exactLen (k : ℕ) : (w (ix k)).length=j+1 := by
    have wide := room _ (here k)
    have slim : (w (ix k)).length≤b := by
      cases k with
      | zero => exact size N
      | succ k => exact size _
    omega
  let score (k : ℕ) := atBudget (w (ix k)) j
  have down (k : ℕ) : Less (score (k+1)) (score k) := by
    have st := here k
    have nxt := st.trans (Nat.le_succ _)
    have first := (cut_budget (good (ix k)).1 (good (ix k)).2
      (room _ st) (room _ nxt) (go (ix k))).2 (exactLen k)
    exact (across nxt (inc k)).strict first
  exact (not_acc_iff_exists_descending_chain.mpr ⟨score,rfl,down⟩) (less_wf.apply (score 0))

structure CapState (L : ℕ) where
  tape : Pat
  valid : Valid tape
  complete : Stable tape
  within : tape.length≤L

private def capRel {L : ℕ} (Q P : CapState L) : Prop := CutMove Q.tape P.tape

private theorem capRel_wf (L : ℕ) : WellFounded (@capRel L) := by
  constructor
  intro P
  by_contra bad
  obtain ⟨w,_,go⟩ := not_acc_iff_exists_descending_chain.mp bad
  have grows := every_cut_path_grows (fun n => (w n).tape)
    (fun n=>⟨(w n).valid,(w n).complete⟩) go
  obtain ⟨N,wide⟩ := grows L
  exact (Nat.not_lt.mpr (w N).within) (wide N le_rfl)

private instance (L : ℕ) : WellFoundedRelation (CapState L) :=
  ⟨capRel,capRel_wf L⟩

private def nextState {L : ℕ} (P : CapState L)
    (Q : {q : Pat // q∈cappedSuccessors L P.tape}) : CapState L :=
  let go := (mem_cappedSuccessors P.valid).1 Q.prop
  ⟨Q.val,valid_on_cut P.valid go.1,stable_on_cut P.valid P.complete go.1,go.2⟩

/-- Executable depth-first search on the finite prefix graph. No
numerical rank or accessibility of the uncut calls is required. -/
def capQuery {L : ℕ} (Q : Pat) (P : CapState L) : Bool :=
  decide (P.tape=Q) || (cappedSuccessors L P.tape).attach.any fun x =>
    capQuery Q (nextState P x)
termination_by P
decreasing_by
  exact (mem_cappedSuccessors P.valid).1 x.prop |>.1

theorem capQuery_correct {L : ℕ} (P : CapState L) (Q : Pat) :
    capQuery Q P = true ↔ CapReach L P.tape Q := by
  induction P using (capRel_wf L).induction with
  | h P ih =>
    rw [capQuery,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq]
    constructor
    · rintro (eq|⟨x,_,yes⟩)
      · exact eq ▸ .refl
      · have use := (mem_cappedSuccessors P.valid).1 x.prop
        have edge : CapCut L x.val P.tape := ⟨use.1,use.2,P.within⟩
        exact ((ih (nextState P x) use.1).1 yes).tail edge
    · intro path
      rcases reflTransGen_iff_eq_or_transGen.mp path with eq|strict
      · exact .inl eq
      · obtain ⟨R,earlier,last⟩ := TransGen.tail'_iff.mp strict
        have Rm := (mem_cappedSuccessors P.valid).2 ⟨last.1,last.2.1⟩
        refine .inr ⟨⟨R,Rm⟩,by simp,?_⟩
        exact (ih (nextState P ⟨R,Rm⟩) last.1).2 earlier

private def boundedStart {L : ℕ} {P : Pat} (v : Valid P) (st : Stable P)
    (cap : 2≤L) : CapState L :=
  let pre : P.take L <+: P := List.take_prefix ..
  let keep : base <+: P.take L := List.prefix_of_prefix_length_le v.starts pre (by
    simp [base,List.length_take,cap,v.base_len])
  ⟨P.take L,v.prefix keep pre,stable_prefix v st pre,List.length_take_le ..⟩

def rankFreeReachQuery (P Q : Pat) (v : Valid P) (st : Stable P)
    (baseQ : 2≤Q.length) : Bool :=
  capQuery Q (boundedStart v st baseQ)

theorem rankFreeReachQuery_necessary {P Q : Pat} (v : Valid P) (st : Stable P)
    (baseQ : 2≤Q.length) (go : Reaches P Q) :
    rankFreeReachQuery P Q v st baseQ = true :=
  (capQuery_correct ..).2 (by simpa [boundedStart] using clips_of_reaches baseQ v st go)

theorem rankedReachQuery_correct {P Q : Pat} (v : Valid P) (st : Stable P) (r : Ranked P)
    (baseQ : 2≤Q.length) : rankFreeReachQuery P Q v st baseQ = true ↔ Reaches P Q :=
  (capQuery_correct ..).trans (cap_reaches_exact v st r baseQ).symm

end LogicUnity.CrossRepo.RawFiniteReach

#print axioms LogicUnity.CrossRepo.RawFiniteReach.clip_step
#print axioms LogicUnity.CrossRepo.RawFiniteReach.cap_reaches_exact
#print axioms LogicUnity.CrossRepo.RawFiniteReach.mem_cappedSuccessors

#print axioms LogicUnity.CrossRepo.RawFiniteReach.capQuery_correct
#print axioms LogicUnity.CrossRepo.RawFiniteReach.rankedReachQuery_correct

#print axioms LogicUnity.CrossRepo.RawFiniteReach.every_cut_path_grows
#print axioms LogicUnity.CrossRepo.RawFiniteReach.rankFreeReachQuery_necessary
