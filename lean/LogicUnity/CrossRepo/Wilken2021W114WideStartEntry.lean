import LogicUnity.CrossRepo.Wilken2021W113FirstCoreStartState

namespace LogicUnity.CrossRepo.Wilken2021W114WideStartEntry
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination
open LogicUnity.CrossRepo.Wilken2021W113FirstCoreStartState
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda
noncomputable section

theorem kappa_start (p : Grid) (r : List O) (j : ℕ) (y : O) {C : Block} (s : Stack C)
    (floor : C.floor=1) (L : s.Legal) (len : r.length=j+1) (jpos : 1 ≤ j)
    (cap : y ≤ s.cap) (inside : y < infOp 1) (nz : y≠0)
    (N : NuRegularRows (p++[r])) (core : (initialSegment (p++[r])).1=0)
    (align : s.refs=rs (p++[r]) (p.length+1) j) :
    Terminates ((p++[r])++[[y]]) := by
  let g := (p++[r])++[[y]]
  have N' : NuRegularRows g := by
    intro q h
    rcases List.mem_append.1 h with h | h
    · exact N q h
    · rw [List.mem_singleton.1 h]; simp
  have core' : (initialSegment g).1=0 := by cases p <;> exact core
  obtain ⟨t,T,Q,R⟩ := actual_stack L p r y j len jpos N N' core core' align
  have eq : t.refs=s.refs.filter (fun a => decide (a ≤ tEnd y)) := by
    rw [R,align,actual_transfer p r y j len jpos N N' core core']
  have all : ∀ a∈t.refs,a≤tEnd y := by
    intro a ha
    rw [eq,List.mem_filter] at ha
    exact of_decide_eq_true ha.2
  have fl : C.floor ≤ tEnd y := by rw [floor]; exact one_le_iff_pos.2 (tEnd_spec nz).2.bot_lt
  have cp := (prune_state Q L ((tEnd_le nz).trans cap) fl all).1
  let U : State C := ⟨t,tEnd y,T,cp,by
    rw [t.shared_inf T,floor]
    exact (tEnd_le nz).trans_lt inside⟩
  have A : U.stack.refs=rs g ((p++[r]).length+1) 0 := by simpa [U,g,Nat.add_assoc] using R
  exact frame_termination floor (.singleton (p++[r]) y U rfl nz N' core' A)

private theorem last_edge (pre : List O) (u v : O) (H : (pre++[u,v]).IsChain NuEdge) :
    NuEdge u v := by
  rw [show pre++[u,v]=(pre++[u])++[v] by simp] at H
  exact (List.isChain_append.1 H).2.2 u (by simp [List.getLast?_append]) v (by simp)

theorem first_mu_strict {a : O} (e : IsEps a) (h : a < infOp 1) : segmentMu a < infOp 1 := by
  have e1 := one_lt_of_eps e
  have one : IsE1 (1:O) := .inl rfl
  have T := evalTheta one (epsP₁₉ e) e1.le h
  have D := epsilon_delta_ne_zero one e e1 T
  rw [segmentMu_one_of e1 h]
  exact ((lemma_3_7_bounds (baseLadder one) (baseLadder (.inr e)) (baseΩ_zero a) T D).2).trans_eq
    (infOp_eq_of_mem_Ico one (.inr e) e1.le h)

private theorem rho_nonzero {a b : O} (e : IsEps a) (P : IsAddPrincipal b)
    (one : 1 < b) (low : b < infOp a) : rhoExt (baseΩ a) b≠0 := by
  rw [rhoExt_of_ne low.ne]
  have Q : 0 < logend b := by
    have E := opow_logend_of_principal P.1 P.2
    have z : logend b≠0 := by
      intro h
      rw [h,opow_zero] at E
      exact one.ne' E.symm
    exact z.bot_lt
  unfold rhoOp
  rw [baseΩ_zero]
  apply ne_of_gt
  apply mul_pos (epsP₁₉ e).2.bot_lt
  by_cases z : limPart (logend b)=0
  · have chi0 : chi (baseΩ a) 0=0 := chi_of_lt ((baseLadder (.inr e)).pos 0)
    simp only [z,chi0,Nat.cast_zero,Ordinal.sub_zero,zero_add]
    have h := limPart_add_mod (logend b)
    rw [z,zero_add] at h
    exact Q.trans_eq h.symm
  · exact (pos_iff_ne_zero.2 z).trans_le le_self_add

theorem wide_aligned (p : Grid) (pre : List O) (u v : O) {C : Block} (s : Stack C)
    (floor : C.floor=1) (L : s.Legal) (base : s.base=tEnd u)
    (inside : tEnd u < infOp 1) (nv : v≠0)
    (N : NuRegularRows (p++[pre++[u,v]])) (core : (initialSegment (p++[pre++[u,v]])).1=0)
    (align : s.refs=rs (p++[pre++[u,v]]) (p.length+1) (pre.length+1)) :
    Terminates (p++[pre++[u,v]]) := by
  let a := tEnd u
  let b := tEnd v
  let g := p++[pre++[u,v]]
  obtain ⟨e,vm⟩ := last_edge pre u v (N _ (by simp)).2
  have bm : b ≤ segmentMu a := (tEnd_le nv).trans vm
  have bi : b < infOp 1 := bm.trans_lt (first_mu_strict e inside)
  have bp : IsAddPrincipal b := tEnd_spec nv
  have noRoot (z : O) (pos : z≠0) (below : z < infOp 1) : z∉range upsilon := by
    rintro ⟨i,hi⟩
    have i0 : i≠0 := fun h => pos (by simpa [h,upsilon_zero] using hi.symm)
    have U := upsilon_strictMono.monotone (one_le_iff_pos.2 i0.bot_lt)
    rw [upsilon_one,hi] at U
    exact below.not_ge U
  have na := noRoot a (epsP₁₉ e).2 inside
  have nb := noRoot b bp.2 bi
  have lam : globalLambda a=segmentLambda a := globalLambda_core inside
  have K : s.cap=segmentLambda a := by
    rw [stack_cap L,base,ceiling,if_neg (one_lt_of_eps e).ne',lam]
  have sl : s≠.unit := by
    intro H
    have U : a=1 := by simpa [H,Stack.base,floor] using base.symm
    exact (one_lt_of_eps e).ne' U
  have KI : s.cap < infOp 1 := by
    simpa [s.shared_inf L,floor] using s.cap_lt L sl
  have KL : segmentLambda a≠0 := by
    let one : IsE1 (1:O) := .inl rfl
    have e1 := one_lt_of_eps e
    have T := evalTheta one (epsP₁₉ e) e1.le inside
    have D := epsilon_delta_ne_zero one e e1 T
    have Q := lemma_3_14c (baseLadder one) (baseLadder (.inr e)) (baseΩ_zero a) T D
    rw [segmentLambda_core inside]
    have M : a ≤ lambdaOp (baseΩ 1) (baseΩ a) a := by
      by_cases h : muOp (baseΩ 1) (baseΩ a) a < a
      · exact (Q.1 h).1
      · exact (Q.2 (le_of_not_gt h) a e).1 (le_of_not_gt h)
    exact ((epsP₁₉ e).2.bot_lt.trans_le M).ne'
  have ch : nextRows g=(choose 2 a b).map (append g) := by
    rw [choose_wide p pre u v]
    change (choose (pre.length+2) a b).map (append g)=(choose 2 a b).map (append g)
    simp only [choose,show pre.length+2≠1 by omega,show (2:ℕ)≠1 by decide,if_false]
  have launcher (y : O) (selected : choose 2 a b=some (.kappa y)) (bd : y≤s.cap) (nz : y≠0) :
      Terminates g := by
    apply terminates_of_step (next := g++[[y]])
    · rw [ch,selected]; rfl
    · exact kappa_start p _ (pre.length+1) y s floor L (by simp [Nat.add_assoc]) (by omega)
        bd (bd.trans_lt KI) nz N core align
  by_cases b1 : b=1
  · have st : choose 2 a b=none := (choose_none_iff _ _ _).2 (.inr (.inr ⟨by decide,b1⟩))
    exact ⟨0,g,rfl,by rw [ch,st]; rfl⟩
  by_cases E : a < b ∧ IsEps b
  · by_cases st : b=segmentMu a ∧ b < segmentLambda a
    · exact launcher _ (by
        unfold choose
        rw [if_neg (fun h => nb h.2),if_neg (by decide),if_neg b1,if_pos E,if_pos st]) K.ge KL
    · have xcap : b≤s.cap := by
        rw [K,←lam]
        exact epsilon_below_globalLambda e E.2 E.1 bm (fun ⟨i,_,hi⟩ => na ⟨i,hi.symm⟩)
      let t : State C := ⟨s,b,L,xcap,by simpa [s.shared_inf L,floor] using bi⟩
      have U : t.stack.base<t.x := by simpa [t,base] using E.1
      obtain ⟨N',core',A⟩ := nu_entry_aligned p (pre++[u]) v t rfl E.2 U
        (by simpa [List.append_assoc] using N) (by simpa [List.append_assoc] using core)
        (by simpa [t,List.append_assoc] using align)
      let f : Frame C := .maximalMu p (pre++[u]) v t rfl E.2 U N' core' A
      apply terminates_of_step (next := f.grid)
      · rw [ch]
        have R : choose 2 a b=some (.nu (segmentMu b)) := by
          unfold choose
          rw [if_neg (fun h => nb h.2),if_neg (by decide),if_neg b1,if_pos E,if_neg st]
        rw [R]
        have mu : segmentMu b=t.enter.μ := (mu_data t E.2 U).1
        simp [mu,append_nu_form,Frame.grid,f,g,List.append_assoc]
      · exact frame_termination floor f
  · by_cases m : b < segmentMu a
    · have rhoLe : rhoExt (baseΩ a) b ≤ segmentLambda a := by
        have H := tailCritical_global (z := b) e (fun ⟨i,_,hi⟩ => na ⟨i,hi.symm⟩)
        rw [lam,tailCritical,if_pos m] at H
        apply Order.lt_add_one_iff.1
        apply lt_of_lt_of_le _ H
        split
        · exact lt_add_of_pos_right _ (epsP₁₉ e).2.bot_lt
        · exact lt_add_one _
      have BI : b < infOp a := by rw [show a=s.base from base.symm,s.shared_inf L,floor]; exact bi
      exact launcher _ (by simp [choose,nb,b1,E,m]) (rhoLe.trans K.ge)
        (rho_nonzero e bp ((one_le_iff_pos.2 bp.2.bot_lt).lt_of_ne (Ne.symm b1)) BI)
    · exact launcher _ (by simp [choose,nb,b1,E,m]) K.ge KL

theorem first_wide_termination (c : IndexChain) (κ : KappaNuUpsilon c) (md : MuDefinedOnRows c.rows)
    (p : Grid) (pre : List O) (u v : O) (shape : c.rows=p++[pre++[u,v]])
    (core : (initialSegment c.rows).1=0) (inside : tEnd u < infOp 1) (nv : v≠0) :
    Terminates c.rows := by
  let i := p.length+1
  let j := pre.length+1
  have il : 1 ≤ i := by simp [i]
  have ih : i ≤ c.rows.length := by simp [i,shape]
  have jl : 1 ≤ j := by simp [j]
  have jh : j < (rowAt c.rows i).length := by simp [i,j,shape,rowAt]
  have E : endpoint c.rows i j=tEnd u := by simp [endpoint,nth,entryAt,i,j,shape]
  have a := (refs_admissibility c κ md i il ih).2 j jl jh
  rw [E] at a
  obtain ⟨C,f,s,L,R,B,_⟩ := first_anchor a inside
  rw [shape]
  exact wide_aligned p pre u v s f L B inside nv (shape ▸ κ.1) (shape ▸ core) (shape ▸ R)
end
end LogicUnity.CrossRepo.Wilken2021W114WideStartEntry
open LogicUnity.CrossRepo.Wilken2021W114WideStartEntry
#print axioms kappa_start
#print axioms first_mu_strict
#print axioms wide_aligned
#print axioms first_wide_termination
