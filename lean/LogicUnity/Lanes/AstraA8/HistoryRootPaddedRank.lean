import LogicUnity.Lanes.AstraA8.HistoryPaddingProvenance

/-! Arbitrarily placed canonical root padding cannot cause
rank failure. An aligned call consumes strict native rank;
an unowned root terminal pops without spending native rank. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure RawStablePrefixAccess LogicUnity.Lanes.AstraA8.Wide
variable {P Q : Pat} {r s : R} {g : ℕ→ℕ}

private theorem aligned_prefix_lengths
    (h : RoleShadow g (P++[r]) (Q++[s])) (endAt : g (P.length+1)=Q.length+1)
    (v : Unbounded.Tape (P++[r])) (w : Unbounded.Tape (Q++[s]))
    {Y : Pat} (child : StepR rawStep Y (Q++[s])) : 2≤P.length ∧ 2≤Q.length := by
  have qLen : 2≤Q.length := by
    by_contra! small
    have b := w.1.base_len
    rw [List.length_append,List.length_singleton] at b
    have size : (Q++[s]).length=2 := by rw [List.length_append,List.length_singleton];omega
    have zero : Raw.case (Q++[s])=.zero := by unfold Raw.case;rw [if_pos size]
    exact step_zero zero child.choose_spec
  have pLen : 2≤P.length := by
    by_contra! small
    have b := v.1.base_len
    rw [List.length_append,List.length_singleton] at b
    have size : P.length+1=2 := by omega
    rw [size,h.fix _ (by decide)] at endAt
    omega
  exact ⟨pLen,qLen⟩

private theorem aligned_limit_forms
    (h : RoleShadow g (P++[r]) (Q++[s])) (endAt : g (P.length+1)=Q.length+1)
    (v : Unbounded.Tape (P++[r])) (pLen : 2≤P.length) (qLen : 2≤Q.length)
    (kind : Raw.case (Q++[s])=.limit) :
    ∃ a i j, 3≤a ∧ r=([0,1,2,a,i,j],3) ∧ s=([0,1,2,g a,g i,g i+1],3) := by
  obtain ⟨eS,_⟩ := h.drop_terminal endAt
  obtain ⟨c,d,e,pure⟩ := limit_shape qLen kind
  rcases clean_tail v.1 v.2 pLen r (by simp) with ⟨i,j,rfl⟩|⟨a,i,j,lo,rfl⟩|high
  · rw [eS] at pure
    have eq := congrArg (fun t : R=>t.1.length) pure
    rw [role_length (by simp)] at eq
    change 5=6 at eq
    omega
  · refine ⟨a,i,j,lo,rfl,?_⟩
    rw [eS]
    simp [roleRow,fromEnd,h.fix _ (by decide : (0:ℕ)≤2),
      h.fix _ (by decide : (1:ℕ)≤2),h.fix _ (by decide : (2:ℕ)≤2)]
  · rw [eS] at pure
    have z := congrArg hd pure
    rw [role_head (rowAt_last v.1)] at z
    change g (hd r)=0 at z
    have b := high.1.trans (h.mono.id_le (hd r))
    omega

private theorem aligned_M_head
    (w : Unbounded.Tape (Q++[s])) (len : 2≤Q.length)
    (m : Raw.case (Q++[s])=.M) : 3≤hd s := by
  rcases clean_tail w.1 w.2 len s (by simp) with ⟨a,b,rfl⟩|⟨c,a,b,_,rfl⟩|high
  · exact ((root_case (List.prefix_of_prefix_length_le w.1.starts (List.prefix_append ..) len)).1 m).elim
  · have k : Raw.kind (Q++[([0,1,2,c,a,b],3)])=.M := by
      unfold Raw.case at m
      split at m
      · contradiction
      split at m
      · contradiction
      exact m
    rw [kind_concat (by omega)] at k
    contradiction
  exact high.1

private theorem aligned_root_calls {Y : Pat}
    (h : RoleShadow g (P++[r]) (Q++[s]))
    (endAt : g (P.length+1)=Q.length+1)
    (v : Unbounded.Tape (P++[r])) (w : Unbounded.Tape (Q++[s]))
    (rank : Ranked (P++[r])) (roots : RootPadding g (P++[r]) (Q++[s]))
    (child : StepR rawStep Y (Q++[s])) :
    ∃ X f, TransGen (StepR rawStep) X (P++[r]) ∧
      RoleShadow f X Y ∧ Unbounded.Tape X ∧ Unbounded.Tape Y ∧ RootPadding f X Y := by
  obtain ⟨pLen,qLen⟩ := aligned_prefix_lengths h endAt v w child
  have vP : Unbounded.Tape P := Unbounded.closed.pre v (List.prefix_append ..)
    (List.prefix_of_prefix_length_le v.1.starts (List.prefix_append ..) pLen)
  have wQ : Unbounded.Tape Q := Unbounded.closed.pre w (List.prefix_append ..)
    (List.prefix_of_prefix_length_le w.1.starts (List.prefix_append ..) qLen)
  have pop (eq : Y=Q) :
      ∃ X f,TransGen (StepR rawStep) X (P++[r]) ∧ RoleShadow f X Y ∧
        Unbounded.Tape X ∧ Unbounded.Tape Y ∧ RootPadding f X Y := by
    subst Y
    have e := complete_proper_prefix_strict v.1 (clean_stable v.1 v.2) rank pLen
      (show P.length<(P++[r]).length by simp)
    rw [List.take_left] at e
    exact ⟨P,g,e,(h.drop_terminal endAt).2,vP,wQ,roots.aligned_pop endAt⟩
  cases kind : Raw.case (Q++[s]) with
  | zero => exact (step_zero kind child.choose_spec).elim
  | del => exact pop ((step_del kind child.choose_spec).trans (List.dropLast_concat ..))
  | successor => exact pop ((step_succ kind child.choose_spec).trans (List.dropLast_concat ..))
  | limit =>
    obtain ⟨a,i,j,lo,rfl,rfl⟩ := aligned_limit_forms h endAt v pLen qLen kind
    obtain ⟨k,raw⟩ := child
    obtain ⟨high,runN⟩ := node_run lo v.1 k
    obtain ⟨highQ,runQ⟩ := node_run (lo.trans (h.mono.id_le a)) w.1 k
    rw [←duplicateIter_actual (g a) highQ,raw] at runQ
    obtain rfl := Option.some.inj runQ
    rw [←duplicateIter_actual a high] at runN
    obtain ⟨f,shadow,vX,wY,_,_,pads⟩ := root_padding_E_copies
      (h.drop_terminal endAt).2 endAt vP wQ lo high (roots.aligned_pop endAt) (k+1)
    exact ⟨_,f,.single ⟨k,runN⟩,shadow,vX,wY,pads⟩
  | M =>
    have big := aligned_M_head w qLen kind
    obtain ⟨rfl,sh⟩ := h.drop_terminal endAt
    have nativeBig : 3≤hd r := by
      by_contra! small
      rw [role_head (rowAt_last v.1),h.fix _ (by omega)] at big
      omega
    have no : copied (Q++[roleRow g r])≠none := by
      intro malformed
      unfold Raw.case at kind
      split at kind
      · contradiction
      simp at kind
    have fitK := fits_of_copy w.1 big no
    have fit := shadow_read_fits sh v.1 w.1 nativeBig fitK
    obtain ⟨run,runK,shadow,vW,cW,vY,cY⟩ :=
      shadow_clean_M_step sh v.1 w.1 vP.2 wQ.2 endAt nativeBig fitK
    have eq := step_M kind runK child.choose_spec
    have proven := root_padding_M sh v.1 w.1 endAt nativeBig (roots.aligned_pop endAt)
    exact ⟨_,_,.single ⟨0,by rw [rawStep,high_case v.1 nativeBig fit];simpa using run⟩,
      eq.symm ▸ shadow,⟨vW,cW⟩,eq.symm ▸ ⟨vY,cY⟩,eq.symm ▸ proven⟩

private theorem receiver_crop {P Q : Pat} {g : ℕ→ℕ} {t : R}
    (h : RoleShadow g P (Q++[t])) (lt : ∀ i≤P.length,g i<Q.length+1) :
    RoleShadow g P Q := by
  refine ⟨h.mono,h.fix,?_⟩
  intro j hj
  have bef := lt (j+1) (by omega)
  have pos := h.mono (show 0<j+1 by omega)
  rw [h.fix _ (by decide : (0:ℕ)≤2)] at pos
  have eq := (h.atRow j hj).2
  rw [List.getD_append _ _ _ _ (by omega)] at eq
  exact ⟨by omega,eq⟩

private theorem unowned_root_call {Y : Pat}
    (x : PaddedState) (roots : RootPadding x.owners x.native x.receiving)
    (diff : x.owners x.native.length≠x.receiving.length)
    (child : StepR rawStep Y x.receiving) :
    ∃ y : PaddedState, y.native=x.native ∧ y.receiving=Y ∧
      Y.length<x.receiving.length ∧ RootPadding y.owners y.native y.receiving := by
  rcases nil_or_last x.receiving with empty|⟨B,t,eQ⟩
  · have len := x.validReceiving.1.base_len
    rw [empty] at len
    contradiction
  have pos := x.validNative.1.base_len
  have all := x.placement.padding_terminal (by omega) diff
  rw [eQ] at all child roots
  have short : B.length≠1 := by
    intro eq
    have z := all 2 pos
    rw [x.placement.fix _ (by decide),List.length_append,List.length_singleton,eq] at z
    omega
  have big : 2≤B.length := by
    have len := x.validReceiving.1.base_len
    rw [eQ,List.length_append,List.length_singleton] at len
    omega
  obtain ⟨i,j,shape⟩ := roots B.length (by simp) (fun k _ kl neq=>by
    have t := all k kl
    rw [List.length_append,List.length_singleton,neq] at t
    omega)
  simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_singleton] at shape
  have v := x.validReceiving
  rw [eQ] at v
  have baseB := List.prefix_of_prefix_length_le v.1.starts (List.prefix_append ..) big
  have impossible := root_case (i:=i) (j:=j) baseB
  rw [←shape] at impossible
  have eq : Y=B := by
    cases kind : Raw.case (B++[t]) with
    | zero => exact (step_zero kind child.choose_spec).elim
    | del => exact (step_del kind child.choose_spec).trans (List.dropLast_concat ..)
    | successor => exact (step_succ kind child.choose_spec).trans (List.dropLast_concat ..)
    | limit => exact (impossible.2 kind).elim
    | M => exact (impossible.1 kind).elim
  subst Y
  have sh := x.placement
  rw [eQ] at sh
  let y : PaddedState := ⟨x.native,B,x.owners,
    receiver_crop sh (by simpa using all),x.validNative,Unbounded.closed.pre v (List.prefix_append ..) baseB⟩
  exact ⟨y,rfl,rfl,by rw [eQ];simp,roots.receiving_prefix (List.prefix_append ..)⟩

theorem root_padded_rank (x : PaddedState)
    (roots : RootPadding x.owners x.native x.receiving) (rank : A x.native) : A x.receiving := by
  have main : ∀ N, Acc (TransGen (StepR rawStep)) N →
      ∀ x : PaddedState, x.native=N → RootPadding x.owners x.native x.receiving → A x.receiving := by
    intro N a
    induction a with
    | intro N below ih =>
      have smaller : ∀ n, ∀ x : PaddedState, x.receiving.length=n → x.native=N →
          RootPadding x.owners x.native x.receiving → A x.receiving := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n short =>
          intro x len eq roots
          refine .intro _ (fun Y edge=>?_)
          by_cases align : x.owners x.native.length=x.receiving.length
          · rcases nil_or_last x.native with empty|⟨P,r,eP⟩
            · have z := x.validNative.1.base_len
              rw [empty] at z
              contradiction
            rcases nil_or_last x.receiving with empty|⟨Q,s,eQ⟩
            · have z := x.validReceiving.1.base_len
              rw [empty] at z
              contradiction
            have place := x.placement
            have v := x.validNative
            have w := x.validReceiving
            have ax : A x.native := eq.symm ▸ acc_transGen_iff.mp (.intro _ below)
            have rk := (ranked_iff_acc v.1).mpr ax
            rw [eP] at v rk
            rw [eQ] at w edge
            rw [eP,eQ] at place roots align
            simp only [List.length_append,List.length_singleton] at align
            obtain ⟨Z,f,desc,sh,z,y,pads⟩ := aligned_root_calls place align v w rk roots edge
            rw [←eP,eq] at desc
            exact ih Z desc ⟨Z,Y,f,sh,z,y⟩ rfl pads
          obtain ⟨y,eN,eY,ly,pads⟩ := unowned_root_call x roots align edge
          have oy : y.receiving.length<n := by rw [eY,←len];exact ly
          exact eY ▸ short _ oy y rfl (eN.trans eq) pads
      exact fun x eq r=>smaller _ x rfl eq r
  exact main _ (acc_transGen_iff.mpr rank) x rfl roots

#print axioms root_padded_rank
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
