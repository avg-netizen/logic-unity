import LogicUnity.CrossRepo.Wilken2021W195TerminalDepthNormalization
namespace LogicUnity.CrossRepo.Wilken2021W196RepairedScopeErasure
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval)
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
open LogicUnity.CrossRepo.Wilken2021W180PositiveKappa
open LogicUnity.CrossRepo.Wilken2021W187ProperPrefixComparison
open LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail
open LogicUnity.CrossRepo.Wilken2021W188KappaTerminalFactor (public_kappa_terminal)
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness (scopedLength)
open LogicUnity.CrossRepo.Wilken2021W175RetainedCriticalDepth (repaired_lower_depth)
noncomputable section
theorem intrinsic_cut {C : Block} (s : State C) (N : s.x≠0) (P : ¬ IsAddPrincipal s.x) :
    let K := chosenCut s N P
    K.g=ω ^ log ω s.x ∧ K.d=s.x-ω ^ log ω s.x := by
  let K := chosenCut s N P
  let b := ω ^ log ω s.x
  have bl : b ≤ s.x := opow_log_le_self ω N
  have bP : IsAddPrincipal b := ⟨isPrincipal_add_omega0_opow _,(opow_pos _ omega0_pos).ne'⟩
  have gl : K.g ≤ b := by
    obtain ⟨e,E⟩ := principal_eq_opow K.principal.1 K.principal.2
    have h := log_mono_right ω K.gle
    rw [← E,log_opow one_lt_omega0] at h
    exact E ▸ opow_le_opow_right omega0_pos h
  have dl : K.d < s.x := by
    refine K.dle.lt_of_ne ?_
    intro E
    have L := K.d_smaller
    rw [E] at L
    exact (lt_irrefl _) L
  have gb : K.g=b := by
    refine gl.antisymm (le_of_not_gt ?_)
    intro gL
    by_cases db : K.d < b
    · exact (bP.1 gL db).not_ge (bl.trans_eq K.sum_eq.symm)
    · have D : b ≤ K.d := le_of_not_gt db
      have absorb : K.g+K.d=K.d := by
        conv_lhs => arg 2; rw [← Ordinal.add_sub_cancel_of_le D]
        rw [← add_assoc,bP.1.add_eq_right gL,Ordinal.add_sub_cancel_of_le D]
      exact dl.ne (absorb.symm.trans K.sum_eq)
  refine ⟨gb,?_⟩
  change K.d=s.x-b
  have E := congrArg (fun z : O => z-b) K.sum_eq
  rwa [gb,Ordinal.add_sub_cancel] at E

theorem intrinsic_cut_children_lt {C : Block} (s : State C) (N : s.x≠0) (P : ¬ IsAddPrincipal s.x) :
    (chosenCut s N P).g < s.x ∧ (chosenCut s N P).d < s.x := by
  let K := chosenCut s N P
  refine ⟨K.gle.lt_of_ne (fun E => P (E ▸ K.principal)),K.dle.lt_of_ne ?_⟩
  intro E
  have L := K.d_smaller
  rw [E] at L
  exact (lt_irrefl _) L

private theorem same_cut {C D : Block} (s : State C) (t : State D) (E : s.x=t.x)
    (sn : s.x≠0) (tn : t.x≠0) (sp : ¬ IsAddPrincipal s.x) (tp : ¬ IsAddPrincipal t.x) :
    (chosenCut s sn sp).g=(chosenCut t tn tp).g ∧ (chosenCut s sn sp).d=(chosenCut t tn tp).d := by
  rw [(intrinsic_cut s sn sp).1,(intrinsic_cut t tn tp).1,
    (intrinsic_cut s sn sp).2,(intrinsic_cut t tn tp).2,E]
  exact ⟨rfl,rfl⟩

private theorem cut_parent_dst {C : Block} (s t : State C) {a : O}
    (St : s.stack=.push t.stack a) (X : s.x=t.x) (L : C.floor≤s.x) (B : s.x < s.stack.base) :
    (parentCall s L B).dst=t := by
  rcases s with ⟨r,x,ok,cap,ins⟩
  rcases t with ⟨r',y,ok',cap',ins'⟩
  change r=.push r' a at St
  change x=y at X
  subst r
  subst y
  rfl

private theorem depth_one {C : Block} (s : State C) (one : s.x=1) : (localCountableFix s).2=0 := by
  have p : IsAddPrincipal (1:O) := ⟨isPrincipal_add_one,one_ne_zero⟩
  rw [localCountableFix,localFix_unfold,repairedBody,body]
  simp [selectPlan,one,p]

private theorem depth_below_floor {C : Block} (s : State C) (P : IsAddPrincipal s.x)
    (N : s.x≠1) (B : s.x < C.floor) :
    (localCountableFix s).2=(globalFix s.x (B.trans C.small)).2 := by
  have L := B.trans_le (s.stack.floor_le s.legal)
  have ns : ¬(s.x=1 ∨ s.x=s.stack.base) := not_or_intro N L.ne
  rw [localCountableFix,localFix_unfold,repairedBody,body]
  simp [selectPlan,P.2,P,ns,L,B.not_ge]

theorem repaired_principal_erase {C : Block} (s t : State C) (a : O)
    (St : s.stack=.push t.stack a) (X : s.x=t.x) (L : s.x < a) (P : IsAddPrincipal s.x) :
    localCountableFix s=localCountableFix t := by
  have tp : IsAddPrincipal t.x := X ▸ P
  apply Prod.ext
  · by_cases low : C.floor < s.x
    · have q : s.stack.fullRefs=t.stack.fullRefs++[a] := by rw [St]; simp [Stack.fullRefs,Stack.refs,List.append_assoc]
      apply principal_same_strict_refs s t X P low (X ▸ low)
      rw [q,List.filter_append,X]
      simp [show ¬a < t.x from (X ▸ L).not_gt]
    · rw [principal_outside_scope s P (le_of_not_gt low),principal_outside_scope t tp (X ▸ le_of_not_gt low),X]
  · by_cases one : s.x=1
    · rw [depth_one s one,depth_one t (X.symm.trans one)]
    · have hi : 1 < s.x := (one_le_iff_pos.2 P.2.bot_lt).lt_of_ne (Ne.symm one)
      have B : s.x < s.stack.base := by rw [St]; exact L
      by_cases floor : C.floor≤s.x
      · rw [repaired_lower_depth s P hi B floor,cut_parent_dst s t St X floor B]
      · have L' := lt_of_not_ge floor
        have R' := X ▸ L'
        rw [depth_below_floor s P one L',depth_below_floor t tp (X ▸ one) R']
        congr

theorem repaired_erase_above {C : Block} (x : O) :
    ∀ (s t : State C) (a : O), s.x=x → t.x=x → s.stack=.push t.stack a → x < a →
    localCountableFix s=localCountableFix t := by
  induction x using Ordinal.lt_wf.induction with
  | h x ih =>
    intro s t a sx tx St upper
    have X : s.x=t.x := sx.trans tx.symm
    by_cases N : x=0
    · have z₁ : s.x=0 := sx.trans N
      have z₂ : t.x=0 := tx.trans N
      unfold localCountableFix
      rw [localFix_unfold _ s,localFix_unfold _ t]
      simp [repairedBody,body,selectPlan,first,z₁,z₂,IsAddPrincipal]
    · have sn : s.x≠0 := sx ▸ N
      have tn : t.x≠0 := tx ▸ N
      by_cases P : IsAddPrincipal x
      · exact repaired_principal_erase s t a St X (sx ▸ upper) (sx ▸ P)
      · have sp : ¬IsAddPrincipal s.x := sx ▸ P
        have tp : ¬IsAddPrincipal t.x := tx ▸ P
        let S := chosenCut s sn sp
        let T := chosenCut t tn tp
        obtain ⟨gg,dd⟩ := same_cut s t X sn tn sp tp
        obtain ⟨gl,dl⟩ := intrinsic_cut_children_lt s sn sp
        have U := fixed_sum (fun y h => (globalFix y (h.trans C.small)).2) s sn sp
        have V := fixed_sum (fun y h => (globalFix y (h.trans C.small)).2) t tn tp
        change localCountableFix s=((localCountableFix (s.cut S.g S.gle)).total+
          (localCountableFix (s.cut S.d S.dle)).1,(localCountableFix (s.cut S.d S.dle)).2) at U
        change localCountableFix t=((localCountableFix (t.cut T.g T.gle)).total+
          (localCountableFix (t.cut T.d T.dle)).1,(localCountableFix (t.cut T.d T.dle)).2) at V
        have EqG : localCountableFix (s.cut S.g S.gle)=localCountableFix (t.cut T.g T.gle) :=
          ih S.g (gl.trans_eq sx) _ _ a rfl gg.symm St ((gl.trans_eq sx).trans upper)
        have EqD : localCountableFix (s.cut S.d S.dle)=localCountableFix (t.cut T.d T.dle) :=
          ih S.d (dl.trans_eq sx) _ _ a rfl dd.symm St ((dl.trans_eq sx).trans upper)
        rw [U,V,EqG,EqD]

#print axioms intrinsic_cut
#print axioms repaired_principal_erase
#print axioms repaired_erase_above
end
end LogicUnity.CrossRepo.Wilken2021W196RepairedScopeErasure
