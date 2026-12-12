import LogicUnity.CrossRepo.WideNativeShortRecall

/-! For an empty payload, the alternating lead and short
recall also consume one preceding copy at a time. At index
zero only the literal first-row history remains, and the
arrival is a single-head limit, not a rank-zero state. -/
namespace LogicUnity.CrossRepo.WideNativeEmptyDescent

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeArchiveCarrier WideNativeEmptyLead WideNativeShortRecall
open LogicUnity.CrossRepo.WideNativePortRecallCopy (forward f_u f_v f_aff)
open LogicUnity.CrossRepo.WideNativePortRecallDescent (copy_zero)
open LogicUnity.CrossRepo.WideFirstHistory WideWarmExit WideWarmRibbon WideNormalizationTrace
open LogicUnity.CrossRepo.WideHeadHistory (step_from_copy)

theorem short_native {u v : ℕ} (lo : 3<u) (uv : u<v) :
    ap ([0,1,2,u,v,v+1] : Row) (shortZ u v (v+1)).1 1=some (nodeRow v (v+1)).1 := by
  let f := forward u v v (v+1)
  have fix (x : ℕ) (h : x<u) : f x=x := if_pos h
  have fu : f u=v := f_u _ _ _ _
  have fv : f v=v+1 := f_v uv
  have f1 : f (v+1)=v+1+1 := f_aff uv 1
  have e : ap ([0,1,2,u,v,v+1] : Row) (shortZ u v (v+1)).1 1=
      some ([0,1,2,u,v,v+1].map f) := by
    apply ap_of_entries
    · simp [shortZ,fromEnd,show v≠0 by omega]
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      exact short_entry uv (Nat.lt_succ_self _) (by omega) (by omega)
  rw [e]
  simp only [List.map_cons,List.map_nil,fix 0 (by omega),fix 1 (by omega),fix 2 (by omega),fu,fv,f1,
    nodeRow,show v≠0 by omega,if_false]

theorem short_shifted {s t u v : ℕ} (st : s<t) (tu : t+2<u) (uv : u<v) :
    ap (firstRow s t u v).1 (shortZ u v (v+1)).1 1=some (firstRow s t v (v+1)).1 := by
  let f := forward u v v (v+1)
  have fix (x : ℕ) (h : x<u) : f x=x := if_pos h
  have fu : f u=v := f_u _ _ _ _
  have fv : f v=v+1 := f_v uv
  have f1 : f (v+1)=v+1+1 := f_aff uv 1
  have e : ap (firstRow s t u v).1 (shortZ u v (v+1)).1 1=
      some ((firstRow s t u v).1.map f) := by
    apply ap_of_entries
    · simp [shortZ,fromEnd,show v≠0 by omega]
    · intro x hx
      simp only [firstRow,X_head,List.mem_cons,List.not_mem_nil,or_false] at hx
      exact short_entry uv (Nat.lt_succ_self _) (by omega) (by omega)
  rw [e]
  simp only [firstRow,X_head,List.map_cons,List.map_nil,fix s (by omega),fix t (by omega),fix (t+1) (by omega),fu,fv,f1]

theorem short_finish {P : Pat} {u v d : ℕ} (H : FirstHistory P u v d)
    (st : Stable P) (baseP : base<+:P) :
    Replay (d+1) (P++[shortZ u v (v+1)]) (P++[nodeRow v (v+1)]) := by
  have big : P.length≠1 := by have e : 2≤P.length := baseP.length_le; omega
  cases H with
  | native lo uv read =>
    have cp : copied (P++[shortZ u v (v+1)])=some (P++[nodeRow v (v+1)]) :=
      one_copy (i:=v) rfl rfl (by decide : 3≤4) big read (short_native lo uv)
        (by simp [nodeRow,show v≠0 by omega])
    exact step_from_copy big st cp (by simp [nodeRow,show v≠0 by omega,suitable])
      (by simp [shortZ]) (by simp [shortZ])
  | @shifted s t u v d prev lo uv read =>
    have cp : copied (P++[shortZ u v (v+1)])=some (P++[firstRow s t v (v+1)]) :=
      one_copy (i:=v) rfl rfl (by decide : 3≤4) big read
        (short_shifted prev.addresses.2 lo uv) rfl
    have one := step_from_copy big st cp (by simp [firstRow,X_head,suitable])
      (by simp [shortZ]) (by simp [shortZ])
    have rest := prev.first_return v (v+1) (by omega) big st
    simpa only [Nat.add_comm] using one.append rest

def shortState {n : ℕ} (C : Carrier n) : Pat := C.before++[shortZ C.u C.v C.port]

def headLimit {n : ℕ} (C : Carrier n) : Pat := C.before++[nodeRow C.v C.port]

theorem head_is_limit {n : ℕ} (C : Carrier n) : case (headLimit C)=.limit := by
  obtain ⟨D,e⟩ := C.base_in
  unfold headLimit
  rw [←e,case_node]
  simp [show C.v≠0 by have := C.u_v; omega]

theorem short_loop {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (d : ℕ)
    (empty : C.word=[]) {h : ℕ} (H : LeadTrace C.before C.s C.t C.p h) :
    ∃ N : Carrier n,N.port=N.v+1 ∧ N.word=[] ∧ N.depth=C.depth ∧
      LeadTrace N.before N.s N.t N.p h ∧
      Replay (h+2) (shortState (C.copy (d+1))) (shortState (N.copy d)) := by
  obtain ⟨N,a,w,e,trace,run⟩ := short_recall C adj (d+1) H
  have noneN := w.trans empty
  rw [N.copy_snoc] at run
  let U := N.copy d
  have en : U.word=[] := noneN
  rw [show (N.copy d).band=[lead U.s U.t U.p U.u U.v U.port] by
    change U.band=_
    simp [Carrier.band,en,WideNativeThirdPort.tape3]] at run
  have ret := lead_to_short (trace.extend (List.prefix_append N.before (N.layout.blocks N.port d)))
    U.u U.v U.port U.stable U.base_in
  refine ⟨N,a,noneN,e,trace,?_⟩
  have total := run.append ret
  rw [show 1+(h+1)=h+2 by omega] at total
  exact total

theorem short_descent {n h : ℕ} :
    ∀ d (C : Carrier n),C.port=C.v+1→C.word=[]→LeadTrace C.before C.s C.t C.p h →
      ∃ N : Carrier n,N.port=N.v+1 ∧ N.word=[] ∧ N.depth=C.depth ∧
        LeadTrace N.before N.s N.t N.p h ∧ Replay (d*(h+2)) (shortState (C.copy d)) (shortState N)
  | 0,C,a,w,H => by
    rw [copy_zero,Nat.zero_mul]
    exact ⟨C,a,w,rfl,H,.done _⟩
  | d+1,C,a,w,H => by
    obtain ⟨U,b,e,l,t,first⟩ := short_loop C a d w H
    obtain ⟨N,c,g,l',t',rest⟩ := short_descent d U b e t
    refine ⟨N,c,g,l'.trans l,t',?_⟩
    rw [show (d+1)*(h+2)=(h+2)+d*(h+2) by rw [Nat.succ_mul,Nat.add_comm]]
    exact first.append rest

theorem empty_to_head {n h : ℕ} (C : Carrier n) (adj : C.port=C.v+1)
    (empty : C.word=[]) (H : LeadTrace C.before C.s C.t C.p h) (m : ℕ) :
    ∃ N : Carrier n,N.port=N.v+1 ∧ N.word=[] ∧ N.depth=C.depth ∧
      LeadTrace N.before N.s N.t N.p h ∧
      ∃ Q,E C.pattern (m+1)=some Q ∧
        Replay (h+1+WideNativePortWarmLanding.copies m*(h+2)+(C.depth+1)) Q (headLimit N) := by
  let d := WideNativePortWarmLanding.copies m
  obtain ⟨Q,eq,first⟩ := empty_child C empty H m
  obtain ⟨N,a,w,dep,trace,rest⟩ := short_descent (h:=h) d C adj empty H
  have finish : Replay (C.depth+1) (shortState N) (headLimit N) := by
    unfold shortState headLimit
    rw [a,←dep]
    exact short_finish N.history N.stable N.base_in
  exact ⟨N,a,w,dep,trace,Q,eq,(first.append rest).append finish⟩

end LogicUnity.CrossRepo.WideNativeEmptyDescent

#print axioms LogicUnity.CrossRepo.WideNativeEmptyDescent.empty_to_head
