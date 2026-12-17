import LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep

namespace LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
noncomputable section

theorem last_refs (p : Grid) (r : List O) (j : ℕ) :
    rs (p++[r]) (p.length+1) j=
      rs (p++[r]) (p.length+1) 0 ++ (r.take j).map tEnd := by
  have E : rowAt (p++[r]) (p.length+1)=r := by simp [rowAt]
  by_cases v : (unit (p++[r]) (p.length+1)).address.2=0
  · simp [rs_virtual _ (by omega : 1≤p.length+1) _ v,rowRefs,E]
  · simp [rs_named _ (by omega : 1≤p.length+1) _ v,rowRefs,E]

theorem append_nu_form (p : Grid) (r : List O) (x : O) :
    append (p++[r]) (.nu x)=p++[r++[x]] := by
  unfold append
  rw [List.dropLast_append_cons,List.getLastD_eq_getLast?,List.getLast?_append]
  simp

theorem core_row_append (p : Grid) (pre : List O) (u v : O)
    (core : (initialSegment (p++[pre++[u]])).1=0) :
    (initialSegment (p++[pre++[u,v]])).1=0 := by
  cases p with
  | cons => exact core
  | nil => cases pre <;> exact core

private theorem keep_pre_final (pre : List O) (u v : O) :
    (pre++[u,v]).take (pre.length+1)=pre++[u] := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
    change (a::(pre++[u,v])).take (pre.length+1+1)=a::(pre++[u])
    simpa only [List.take_succ_cons] using congrArg (List.cons a) ih

theorem nu_entry_aligned (p : Grid) (pre : List O) (u : O) {C : Block} (s : State C)
    (endU : tEnd u=s.x) (e : IsEps s.x) (up : s.stack.base < s.x)
    (N : NuRegularRows (p++[pre++[u]]))
    (core : (initialSegment (p++[pre++[u]])).1=0)
    (align : s.stack.refs=rs (p++[pre++[u]]) (p.length+1) pre.length) :
    let g := p++[pre++[u,s.enter.μ]]
    NuRegularRows g ∧ (initialSegment g).1=0 ∧
    s.enter.refs=rs g (p.length+1) (pre.length+1) := by
  let g := p++[pre++[u,s.enter.μ]]
  have eq : ((pre++[u]).take pre.length)=pre := by simp
  rw [last_refs,eq] at align
  have rN := N (pre++[u]) (by simp)
  have bounds : ∀ x∈pre,tEnd x<s.x := by
    intro x hx
    have mem : tEnd x ∈ s.stack.refs := by rw [align]; exact List.mem_append_right _ (List.mem_map_of_mem hx)
    cases H : s.stack with
    | unit => simp [H,Stack.refs] at mem
    | push r a =>
      have B : tEnd x ∈ s.stack.bases := by
        have aux (t : Stack C) : ∀ y∈t.refs,y∈t.bases := by
          induction t with
          | unit => simp [Stack.refs]
          | push t b ih =>
            intro y hy
            rcases List.mem_append.1 hy with h | h
            · exact List.mem_cons_of_mem _ (ih _ h)
            · exact List.mem_cons.2 (.inl (List.mem_singleton.1 h))
        exact aux _ _ mem
      exact ((s.stack.bases_le s.legal) _ B).trans_lt up
  have ng : NuRegularRows g := by
    intro row m
    rcases List.mem_append.1 m with m | m
    · exact N row (List.mem_append_left _ m)
    · rw [List.mem_singleton.1 m]
      constructor
      · rw [show (pre++[u,s.enter.μ]).dropLast=pre++[u] by simp]
        have P : pre.Pairwise (fun x y => tEnd x < tEnd y) := by
          simpa [List.dropLast_append_cons] using rN.1
        refine List.pairwise_append.2 ⟨P,by simp,?_⟩
        intro a ha b hb
        simpa [List.mem_singleton.1 hb,endU] using bounds a ha
      · rw [show pre++[u,s.enter.μ]=(pre++[u])++[s.enter.μ] by simp]
        refine List.isChain_append.2 ⟨rN.2,by simp,?_⟩
        intro a ha b hb
        have A : u=a := by simpa [List.getLast?_append] using ha
        have B : s.enter.μ=b := by simpa using hb
        simp [← A,← B,NuEdge,endU,e,(mu_data s e up).1]
  have cg := core_row_append p pre u s.enter.μ core
  refine ⟨ng,cg,?_⟩
  change s.stack.refs++[s.x]=rs (p++[pre++[u,s.enter.μ]]) (p.length+1) (pre.length+1)
  rw [last_refs,align,actual_init p _ N core,actual_init p _ ng cg]
  have heads : headVal (pre++[u])=headVal (pre++[u,s.enter.μ]) := by cases pre <;> rfl
  rw [keep_pre_final,heads,List.map_append]
  simp [endU,List.append_assoc]

theorem singleton_nu (p : Grid) (u : O) {C : Block} (s : State C)
    (floor : C.floor=1) (endU : tEnd u=s.x) (e : IsEps s.x) (up : s.stack.base < s.x)
    (N : NuRegularRows (p++[[u]])) (core : (initialSegment (p++[[u]])).1=0)
    (align : s.stack.refs=rs (p++[[u]]) (p.length+1) 0) :
    nextRows (p++[[u]])=some (p++[[u,s.enter.μ]]) := by
  have b : (unit (p++[[u]]) (p.length+1)).value=s.stack.base := by
    rw [actual_unit p [u] N core,← align,stack_base_last,floor]
  have nr : s.x∉range upsilon := by
    have I : s.x < infOp 1 := by simpa only [s.stack.shared_inf s.legal,floor] using s.inside
    rintro ⟨i,h⟩
    have i0 : i≠0 := fun q => (epsP₁₉ e).2 (by simpa [q,upsilon_zero] using h.symm)
    have B : upsilon 1≤upsilon i := upsilon_strictMono.monotone (one_le_iff_pos.2 i0.bot_lt)
    rw [upsilon_one,h] at B
    exact I.not_ge B
  rw [choose_singleton p u,b,endU]
  simp [choose,nr,up,up.ne,e,(mu_data s e up).1,append_nu_form]

theorem continue_nu (p : Grid) (pre : List O) (u : O) {C : Block} (s : State C)
    (endU : tEnd u=s.x) (e : IsEps s.x) (up : s.stack.base < s.x)
    (go : continuedNu s.x s.enter.μ s.enter.cap) :
    let t := (epsilonCall s e up).dst
    nextRows (p++[pre++[u,s.enter.μ]])=some (p++[(pre++[u])++[s.enter.μ,t.enter.μ]]) := by
  let t := (epsilonCall s e up).dst
  have eS := epsilonCall_shape s e up
  have U : t.x=s.enter.μ := eS.2.trans go.2.2.symm
  have es : IsEps t.x := U.symm ▸ go.2.1
  have us : t.stack.base < t.x := by
    change s.x < t.x
    exact U.symm ▸ go.1
  rw [choose_wide,endU,tEnd_of_principal (mu_principal_pos s e up).1.1 (mu_principal_pos s e up).1.2]
  have wide : choose (pre.length+2) s.x s.enter.μ=choose 2 s.x s.enter.μ := by
    simp only [choose,show pre.length+2≠1 by omega,show (2:ℕ)≠1 by decide,if_false]
  rw [wide,after_mu_choice s e up]
  rw [if_neg (mu_principal_pos s e up).2.ne',if_pos go,← U,(mu_data t es us).1]
  simp [append_nu_form,List.append_assoc,t]

theorem exit_nu (p : Grid) (pre : List O) (u : O) {C : Block} (s : State C)
    (floor : C.floor=1) (e : IsEps s.x) (up : s.stack.base < s.x)
    (N : NuRegularRows (p++[pre++[u,s.enter.μ]]))
    (core : (initialSegment (p++[pre++[u,s.enter.μ]])).1=0)
    (align : s.enter.refs=rs (p++[pre++[u,s.enter.μ]]) (p.length+1) (pre.length+1)) :
    let a := s.enter.cap
    let g := (p++[pre++[u,s.enter.μ]])++[[a]]
    NuRegularRows g ∧ (initialSegment g).1=0 ∧
    ∃ t : State C, t.x=tEnd a ∧ t.stack.refs=rs g (p.length+2) 0 ∧
      termRank t t.x < termRank s s.x := by
  let y := (epsilonCall s e up).dst
  let a := s.enter.cap
  let g := (p++[pre++[u,s.enter.μ]])++[[a]]
  have ng : NuRegularRows g := by
    intro r hr
    rcases List.mem_append.1 hr with h | h
    · exact N r h
    · rw [List.mem_singleton.1 h]; simp
  have cg : (initialSegment g).1=0 := by cases p <;> exact core
  refine ⟨ng,cg,?_⟩
  have es := epsilonCall_shape s e up
  have X : y.x=a := es.2
  have pA : 0 < a := (epsP₁₉ e).2.bot_lt.trans_le (mu_data s e up).2.2.2.1
  obtain ⟨b,B,Q,R⟩ := actual_stack (s.enter_legal e up) p (pre++[u,s.enter.μ])
    a (pre.length+1) (by simp [Nat.add_assoc]) (by omega) N ng core cg align
  have H : b.refs=s.enter.refs.filter (fun j => decide (j ≤ tEnd a)) := by
    rw [R,align,actual_transfer p _ a (pre.length+1) (by simp [Nat.add_assoc]) (by omega) N ng core cg]
  have all : ∀ x∈b.refs,x ≤ tEnd a := by
    intro x hx
    rw [H,List.mem_filter] at hx
    exact of_decide_eq_true hx.2
  have cap := (prune_state Q (s.enter_legal e up) (tEnd_le pA.ne') (by
    rw [floor]; exact one_le_iff_pos.2 (tEnd_spec pA.ne').2.bot_lt) all).1
  have zi : tEnd a < infOp s.enter.base := by
    rw [← X,← es.1]
    exact (tEnd_le (X.symm ▸ pA.ne')).trans_lt y.inside
  let t : State C := ⟨b,tEnd a,B,cap,by rw [b.shared_inf B,← s.enter.shared_inf (s.enter_legal e up)]; exact zi⟩
  refine ⟨t,rfl,R,?_⟩
  unfold termRank
  rw [← prune_length (s.enter_legal e up) zi Q,← X,← es.1]
  exact ((endpoint_length_le y le_rfl (X.symm ▸ pA.ne')).1).trans_lt (lambda_strict s e up)

end
end LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment
#print axioms nu_entry_aligned
#print axioms singleton_nu
#print axioms continue_nu
#print axioms exit_nu
