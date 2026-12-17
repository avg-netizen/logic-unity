import LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial

namespace LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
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
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment (append_nu_form)
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination (Terminates terminates_of_step)
open LogicUnity.CrossRepo.Wilken2021W123CompleteKappaDestination
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification
open LogicUnity.CrossRepo.Wilken2021W127AllSegmentCompressedTermination
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
noncomputable section

theorem stack_base_cap {C : Block} {s : Stack C} (L : s.Legal) : s.base ≤ s.cap := by
  cases s with
  | unit => exact (lt_infOp C.floorE).le
  | push r a =>
    let q : State C := ⟨r,a,L.1,L.2.2.2.2.2,L.2.2.2.1⟩
    exact (mu_data q L.2.1 L.2.2.1).2.2.2.1

theorem stack_mu_upper {C : Block} {s : Stack C} (L : s.Legal) (ne : s.fullRefs ≠ []) :
    segmentMu s.base ≤ infOp s.base := by
  rw [← stack_mu L ne]
  cases s with
  | unit => exact le_rfl
  | push r a =>
    let q : State C := ⟨r,a,L.1,L.2.2.2.2.2,L.2.2.2.1⟩
    exact ((mu_data q L.2.1 L.2.2.1).2.2.1.trans_eq (Stack.shared_inf L).symm).le

theorem stack_lambda {C : Block} {s : Stack C} (L : s.Legal)
    (E : IsEps s.base) (N : ¬ IsLimitUpsilonRoot s.base) :
    s.cap=segmentLambda s.base := by
  rw [stack_cap L,ceiling,if_neg (one_lt_of_eps E).ne',globalLambda,dif_neg N]

private theorem last_edge (pre : List O) (u v : O) (H : (pre++[u,v]).IsChain NuEdge) :
    NuEdge u v := by
  rw [show pre++[u,v]=(pre++[u])++[v] by simp] at H
  exact (List.isChain_append.1 H).2.2 u (by simp [List.getLast?_append]) v (by simp)

theorem rho_positive {a b : O} (e : IsEps a) (P : IsAddPrincipal b)
    (one : 1 < b) (low : b < infOp a) : 0 < rhoExt (baseΩ a) b := by
  rw [rhoExt_of_ne low.ne]
  have Q : 0 < logend b := by
    have E := opow_logend_of_principal P.1 P.2
    have z : logend b ≠ 0 := by
      intro h
      rw [h,opow_zero] at E
      exact one.ne' E.symm
    exact z.bot_lt
  unfold rhoOp
  rw [baseΩ_zero]
  apply mul_pos (epsP₁₉ e).2.bot_lt
  by_cases z : limPart (logend b)=0
  · have chi0 : chi (baseΩ a) 0=0 := chi_of_lt ((baseLadder (.inr e)).pos 0)
    simp only [z,chi0,Nat.cast_zero,Ordinal.sub_zero,zero_add]
    have h := limPart_add_mod (logend b)
    rw [z,zero_add] at h
    exact Q.trans_eq h.symm
  · exact (pos_iff_ne_zero.2 z).trans_le le_self_add

theorem arbitrary_wide_aligned (p : Grid) (pre : List O) (u v : O) {C : Block} (s : Stack C)
    (L : s.Legal) (base : s.base=tEnd u) (ne : s.fullRefs ≠ [])
    (md : ¬ IsLimitUpsilonRoot (tEnd u))
    (G : Good (p++[pre++[u,v]]))
    (align : s.fullRefs=rs (p++[pre++[u,v]]) (p.length+1) (pre.length+1)) :
    Terminates (p++[pre++[u,v]]) := by
  let a := tEnd u
  let b := tEnd v
  let g := p++[pre++[u,v]]
  obtain ⟨e,vm⟩ := last_edge pre u v (G.nu _ (by simp)).2
  have nz : v ≠ 0 := G.pos (pre++[u,v]) (by simp) v (by simp)
  have bm : b ≤ segmentMu a := (tEnd_le nz).trans vm
  have bp : IsAddPrincipal b := tEnd_spec nz
  change s.base=a at base
  change IsEps a at e
  change ¬ IsLimitUpsilonRoot a at md
  have K : s.cap=segmentLambda a := by
    rw [← base] at e md ⊢
    exact stack_lambda L e md
  have M : segmentMu a ≤ infOp s.base := by rw [← base]; exact stack_mu_upper L ne
  have LA : 0 < segmentLambda a := by
    rw [← K]
    exact (zero_lt_one.trans_le (s.base_one_le L)).trans_le (stack_base_cap L)
  let s₀ : State C := ⟨s,a,L,base ▸ stack_base_cap L,base ▸ lt_infOp (s.baseE L)⟩
  have ch : nextRows g=(choose 2 a b).map (append g) := by
    rw [choose_wide p pre u v]
    change (choose (pre.length+2) a b).map (append g)=(choose 2 a b).map (append g)
    simp only [choose,show pre.length+2≠1 by omega,show (2:ℕ)≠1 by decide,if_false]
  have launcher (y : O) (selected : choose 2 a b=some (.kappa y)) (cap : y ≤ s.cap) (y0 : y ≠ 0) :
      Terminates g := by
    have S : nextRows g=some (g++[[y]]) := by rw [ch,selected]; rfl
    apply terminates_of_step S
    have T := wide_destination p (pre++[u,v]) (pre.length+1) (by simp [Nat.add_assoc]) (by omega)
      G.rows G.links G.nu G.firstCap s₀ align y y0 ((tEnd_le y0).trans cap)
      (((tEnd_le y0).trans cap).trans (stack_cap_le_inf L))
    have tail := wide_tail_vacuous p pre u v (tEnd y)
    rcases destination_unit G s₀ y tail T with stop | ⟨D,t,X,B,lo,R,_⟩
    · exact ⟨0,_,rfl,stop⟩
    · exact frame_termination (.singleton D g y t X.symm y0 (good_kappa G y y0 tail) B lo R)
  by_cases root : a < b ∧ b∈range upsilon
  · have st : choose 2 a b=none := (choose_none_iff _ _ _).2 (.inl root)
    exact ⟨0,g,rfl,by rw [ch,st]; rfl⟩
  by_cases b1 : b=1
  · have st : choose 2 a b=none := (choose_none_iff _ _ _).2 (.inr (.inr ⟨by decide,b1⟩))
    exact ⟨0,g,rfl,by rw [ch,st]; rfl⟩
  by_cases E : a < b ∧ IsEps b
  · by_cases st : b=segmentMu a ∧ b < segmentLambda a
    · exact launcher _ (by unfold choose; rw [if_neg root,if_neg (by decide),if_neg b1,if_pos E,if_pos st])
        K.ge LA.ne'
    · have cap : b ≤ s.cap := by
        rw [K,← show globalLambda a=segmentLambda a from dif_neg md]
        exact epsilon_below_globalLambda e E.2 E.1 bm md
      have inside : b < infOp s.base := by
        refine (bm.trans M).lt_of_ne (fun h => root ⟨E.1,?_⟩)
        exact ⟨C.limit+(C.width:O)+1, (upsilon_add_one _).trans (s.shared_inf L).symm |>.trans h.symm⟩
      let t : State C := ⟨s,b,L,cap,inside⟩
      have U : t.stack.base < t.x := by change s.base < b; rw [base]; exact E.1
      obtain ⟨N',R⟩ := nu_entry_general p (pre++[u]) v t rfl E.2 U
        (by simpa [List.append_assoc] using G.nu) (by simpa [t,List.append_assoc] using align)
      have G₀ : Good (p++[(pre++[u])++[v]]) := by simpa [List.append_assoc] using G
      let f : Frame := .maximalMu C p (pre++[u]) v t rfl E.2 U
        (good_nu p (pre++[u]) v t.enter.μ G₀ N' (mu_principal_pos t E.2 U).1.2) R
      apply terminates_of_step (next := f.grid)
      · have choice : choose 2 a b=some (.nu (segmentMu b)) := by
          unfold choose
          rw [if_neg root,if_neg (by decide),if_neg b1,if_pos E,if_neg st]
        rw [ch,choice]
        have mu : segmentMu b=t.enter.μ := (mu_data t E.2 U).1
        simp [mu,append_nu_form,Frame.grid,f,g,List.append_assoc]
      · exact frame_termination f
  · by_cases m : b < segmentMu a
    · have rhoLe : rhoExt (baseΩ a) b ≤ segmentLambda a := by
        have H := tailCritical_global (z := b) e md
        rw [show globalLambda a=segmentLambda a from dif_neg md,tailCritical,if_pos m] at H
        apply Order.lt_add_one_iff.1
        apply lt_of_lt_of_le _ H
        split
        · exact lt_add_of_pos_right _ (epsP₁₉ e).2.bot_lt
        · exact lt_add_one _
      exact launcher _ (by unfold choose; rw [if_neg root,if_neg (by decide),if_neg b1,if_neg E]; exact if_pos m) (rhoLe.trans K.ge)
        ((rho_positive e bp ((one_le_iff_pos.2 bp.2.bot_lt).lt_of_ne (Ne.symm b1))
          ((m.trans_le M).trans_eq (congrArg infOp base))).ne')
    · exact launcher _ (by unfold choose; rw [if_neg root,if_neg (by decide),if_neg b1,if_neg E]; exact if_neg m) K.ge LA.ne'

theorem all_segment_wide_start (c : IndexChain) (κ : KappaNuUpsilon c)
    (md : MuDefinedOnRows c.rows) (p : Grid) (pre : List O) (u v : O)
    (shape : c.rows=p++[pre++[u,v]]) (ct : tEnd u < ω₁) (nz : c.rows ≠ [[0]]) :
    Terminates c.rows := by
  let i := p.length+1
  let j := pre.length+1
  have il : 1 ≤ i := by simp [i]
  have ih : i ≤ c.rows.length := by simp [i,shape]
  have jl : 1 ≤ j := by simp [j]
  have jh : j < (rowAt c.rows i).length := by simp [i,j,shape,rowAt]
  have E : endpoint c.rows i j=tEnd u := by simp [endpoint,nth,entryAt,i,j,shape]
  have A := (refs_admissibility c κ md i il ih).2 j jl jh
  rw [E] at A
  obtain ⟨l,L,H⟩ := A
  obtain ⟨C,r,R,B,U,_⟩ := realize_anchor L H ct
  have ne : r.fullRefs ≠ [] := by
    rw [B,rs_append il jl jh.le]
    simp
  have guard : ¬ IsLimitUpsilonRoot (tEnd u) := E ▸ md i j il ih jl jh
  rw [shape]
  exact arbitrary_wide_aligned p pre u v r R U ne guard (shape ▸ good_regular c κ nz) (shape ▸ B)
end
end LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
open LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
#print axioms stack_base_cap
#print axioms stack_mu_upper
#print axioms arbitrary_wide_aligned
#print axioms all_segment_wide_start
