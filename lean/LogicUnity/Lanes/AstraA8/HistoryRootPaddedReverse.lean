import LogicUnity.Lanes.AstraA8.HistoryPaddedFresh

/-! Erasing root padding is also sound. Every native
branch is simulated by a nonempty actual path, even
when the current physical terminal is an extra root. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {g : ℕ→ℕ} {P Q : Pat} {r s : R}

private theorem span_owner_entry (v : Valid (P++[r])) (pos : 0<cutLo r) {i : ℕ}
    (lo : cutLo r≤ i) (hi : i < cutHi r) (p : i-1 < P.length) :
    P[i-1]∈spanRows P r := by
  let k := i-cutLo r
  have len : (spanRows P r).length=cutHi r-cutLo r := by
    have upper : cutHi r≤P.length+1 := (cuts (rowAt_last v)).2
    unfold spanRows
    simp only [List.length_take,List.length_drop]
    omega
  have l : k<(spanRows P r).length := by rw [len];unfold k;omega
  have e := (span_get k l).2
  have same : (spanRows P r)[k]=P[i-1] := e.trans (by congr 1;unfold k;omega)
  exact same ▸ List.getElem_mem l

private theorem old_on_core {i x : ℕ} {t : R} (row : RowAt i t) (lt : x < i+1)
    (m : x∈t.1) : x∈t.1.dropLast := by
  have e : t.1=t.1.dropLast++[i+1] := by
    conv_lhs => rw [row_split_last row]
    conv_rhs =>
      enter [1,1]
      rw [row_split_last row]
    rw [List.dropLast_append_of_ne_nil (by simp)]
    simp [List.append_assoc]
  rw [e] at m
  exact (List.mem_append.mp m).resolve_right (by simpa using lt.ne)

/-- Every actual donor is a native donor or a physical
root gap inside the actual cut. A root gap can add no
domain test: its low references are exactly 0,1,2 and
its owner and successor lie in the affine part. -/
theorem root_padding_read_fits
    (h : RoleShadow g P Q) (roots : RootPadding g P Q)
    (v : Valid (P++[r])) (w : Valid (Q++[roleRow g r])) (big : 3≤hd r)
    (fit : Fits r (spanRows P r)) : Fits (roleRow g r) (spanRows Q (roleRow g r)) := by
  let q := roleRow g r
  have row := rowAt_last v
  have qr := rowAt_last w
  have xb : 3≤hd q := by rw [role_head row];exact big.trans (h.mono.id_le _)
  have c : cutLo q=g (cutLo r) := (role_cuts row).1
  have d : cutHi q=g (cutHi r) := (role_cuts row).2
  have hq : hd q≤cutLo q := head_le_cut qr.increasing qr.step_fits
  have hp : hd r≤cutLo r := head_le_cut row.increasing row.step_fits
  intro t mt x mx
  obtain ⟨k,kl,rfl⟩ := List.getElem_of_mem mt
  obtain ⟨jOK,e⟩ := span_get k kl
  let j := cutLo q-1+k
  have je : (spanRows Q q)[k]=Q[j] := e
  have jlo : cutLo q≤j+1 := by unfold j;omega
  have jhi : j+1<cutHi q := by
    have size : (spanRows Q q).length=cutHi q-cutLo q := by
      have up : cutHi q≤Q.length+1 := (cuts qr).2
      unfold spanRows
      simp only [List.length_take,List.length_drop]
      omega
    change k<(spanRows Q q).length at kl
    rw [size] at kl
    unfold j
    omega
  rw [je] at mx
  have jB : j<Q.length := jOK
  have jA : j<(Q++[q]).length := jB.trans_le (by rw [List.length_append];omega)
  by_cases low : x<cutLo q
  swap
  · have trow := w.rows j jA
    rw [List.getElem_append_left jOK] at trow
    have upper := trow.entry_le mx
    exact ⟨_,entry_affine qr.increasing qr.step_fits (by change cutLo q≤x;omega) (by change x≤cutHi q;omega)⟩
  classical
  by_cases pad : Unowned g P.length (j+1)
  · obtain ⟨a,b,shape⟩ := roots j jOK pad
    have trow := w.rows j jA
    rw [List.getElem_append_left jOK,shape] at trow
    have ea : a=j+1 := trow.own
    have eb : b=j+1+1 := trow.next
    rw [shape] at mx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mx
    have bound : x≤2 := by rcases mx with rfl|rfl|rfl|rfl|rfl <;> omega
    exact (act_ren qr xb).small _ bound low
  unfold Unowned at pad
  push Not at pad
  obtain ⟨i,i0,ip,eq⟩ := pad
  have jP : i-1 < P.length := by omega
  have l : cutLo r≤ i := h.mono.le_iff_le.mp (by rw [←c,eq];exact jlo)
  have u : i < cutHi r := h.mono.lt_iff_lt.mp (by rw [←d,eq];exact jhi)
  have read := span_owner_entry v (by omega) l u jP
  have hAt := (h.atRow (i-1) jP).2
  rw [Nat.sub_add_cancel (by omega),eq,Nat.add_sub_cancel,List.getD_eq_getElem _ _ jOK] at hAt
  rw [hAt] at mx
  have row0 := v.rows (i-1) (by rw [List.length_append];omega)
  rw [List.getElem_append_left jP,Nat.sub_add_cancel (by omega)] at row0
  have row1 := role_rowAt h.mono row0
  have xt : x<g i+1 := by rw [eq];omega
  have core := old_on_core row1 xt mx
  rw [role_core] at core
  obtain ⟨y,ym,rfl⟩ := List.mem_map.mp core
  exact ((role_dom_iff row h.mono).mpr (fit.dom _ read _ ((List.dropLast_sublist _).subset ym))) low

/-- Fittedness itself, not merely the above-save debt,
is invariant under canonical root padding. -/
theorem root_padding_fits_iff
    (h : RoleShadow g P Q) (roots : RootPadding g P Q)
    (v : Valid (P++[r])) (w : Valid (Q++[roleRow g r])) (big : 3≤hd r) :
    Fits (roleRow g r) (spanRows Q (roleRow g r)) ↔ Fits r (spanRows P r) :=
  ⟨shadow_read_fits h v w big,root_padding_read_fits h roots v w big⟩

private theorem root_edge {a b : ℕ} (start : base<+:Q) :
    StepR rawStep Q (Q++[([0,1,2,a,b],2)]) := by
  have ns := root_case (i:=a) (j:=b) start
  cases kind : Raw.case (Q++[([0,1,2,a,b],2)]) with
  | zero =>
    have neq : (Q++[([0,1,2,a,b],2)]).length≠2 := by
      have b : 2≤Q.length := start.length_le
      rw [List.length_append,List.length_singleton]
      omega
    unfold Raw.case at kind
    rw [if_neg neq] at kind
    split at kind
    · contradiction
    have qlen := start.length_le
    rw [kind_concat (by change 2≤Q.length at qlen;omega)] at kind
    contradiction
  | del => exact ⟨0,by simp [rawStep,kind]⟩
  | successor => exact ⟨0,by simp [rawStep,kind]⟩
  | limit => exact (ns.2 kind).elim
  | M => exact (ns.1 kind).elim

private theorem high_del {X : Pat} {t : R} (v : Valid (X++[t]))
    (big : 3≤hd t) (no : ¬Fits t (spanRows X t)) : Raw.case (X++[t])=.del := by
  have absent : copied (X++[t])=none := by
    by_contra some
    exact no (fits_of_copy v big some)
  have row := rowAt_last v
  have a : hd t≤cutLo t := head_le_cut row.increasing row.step_fits
  have b := cuts row
  have neq : (X++[t]).length≠2 := by rw [List.length_append,List.length_singleton];omega
  unfold Raw.case
  rw [if_neg neq,if_pos absent]

private theorem reverse_aligned_clean {X : Pat}
    (h : RoleShadow g (P++[r]) (Q++[s])) (endAt : g (P.length+1)=Q.length+1)
    (v : Unbounded.Tape (P++[r])) (w : Unbounded.Tape (Q++[s]))
    (roots : RootPadding g (P++[r]) (Q++[s]))
    (child : StepR rawStep X (P++[r])) :
    ∃ Y f,StepR rawStep Y (Q++[s]) ∧ RoleShadow f X Y ∧
      Unbounded.Tape X ∧ Unbounded.Tape Y ∧ RootPadding f X Y := by
  obtain ⟨rfl,shadow⟩ := h.drop_terminal endAt
  have pLen : 2≤P.length := by
    have b := v.1.base_len
    rw [List.length_append,List.length_singleton] at b
    by_contra! small
    have len : (P++[r]).length=2 := by rw [List.length_append,List.length_singleton];omega
    have zero : Raw.case (P++[r])=.zero := by unfold Raw.case;rw [if_pos len]
    exact step_zero zero child.choose_spec
  have qLen : 2≤Q.length := by
    have z : P.length+1≤g (P.length+1) := h.mono.id_le _
    omega
  have baseP := List.prefix_of_prefix_length_le v.1.starts (List.prefix_append ..) pLen
  have baseQ := List.prefix_of_prefix_length_le w.1.starts (List.prefix_append ..) qLen
  have vp := Unbounded.closed.pre v (List.prefix_append ..) baseP
  have wq := Unbounded.closed.pre w (List.prefix_append ..) baseQ
  have pads := roots.aligned_pop endAt
  have pop (eq : X=P) (edge : StepR rawStep Q (Q++[roleRow g r])) :
      ∃ Y f,StepR rawStep Y (Q++[roleRow g r]) ∧ RoleShadow f X Y ∧
        Unbounded.Tape X ∧ Unbounded.Tape Y ∧ RootPadding f X Y := by
    subst X
    exact ⟨Q,g,edge,shadow,vp,wq,pads⟩
  rcases clean_tail v.1 v.2 pLen r (by simp) with ⟨a,b,rfl⟩|⟨c,a,b,lo,rfl⟩|high
  · have actual : roleRow g (([0,1,2,a,b],2) : R)=([0,1,2,g a,g a+1],2) := by
      simp [roleRow,fromEnd,h.fix _ (by decide : (0:ℕ)≤2),h.fix _ (by decide : (1:ℕ)≤2),
        h.fix _ (by decide : (2:ℕ)≤2)]
    have no := root_case (i:=a) (j:=b) baseP
    have which : X=P := by
      cases kind : Raw.case (P++[([0,1,2,a,b],2)]) with
      | zero => exact (step_zero kind child.choose_spec).elim
      | del => exact (step_del kind child.choose_spec).trans (List.dropLast_concat ..)
      | successor => exact (step_succ kind child.choose_spec).trans (List.dropLast_concat ..)
      | limit => exact (no.2 kind).elim
      | M => exact (no.1 kind).elim
    exact pop which (actual.symm ▸ root_edge baseQ)
  · have actual : roleRow g (([0,1,2,c,a,b],3) : R)=([0,1,2,g c,g a,g a+1],3) := by
      simp [roleRow,fromEnd,h.fix _ (by decide : (0:ℕ)≤2),h.fix _ (by decide : (1:ℕ)≤2),
        h.fix _ (by decide : (2:ℕ)≤2)]
    obtain ⟨k,run⟩ := child
    obtain ⟨p,runP⟩ := node_run lo v.1 k
    have kValid : Valid (Q++[([0,1,2,g c,g a,g a+1],3)]) := actual ▸ w.1
    obtain ⟨q,runQ⟩ := node_run (lo.trans (h.mono.id_le c)) kValid k
    rw [←duplicateIter_actual c p,run] at runP
    obtain rfl := Option.some.inj runP
    rw [←duplicateIter_actual (g c) q,←actual] at runQ
    obtain ⟨f,rel,tx,ty,_,_,root⟩ := root_padding_E_copies shadow endAt vp wq lo p pads (k+1)
    exact ⟨_,f,⟨k,runQ⟩,rel,tx,ty,root⟩
  · have highQ : 3≤hd (roleRow g r) := by
      rw [role_head (rowAt_last v.1)]
      exact high.1.trans (h.mono.id_le _)
    by_cases fit : Fits r (spanRows P r)
    · have fitK := root_padding_read_fits shadow pads v.1 w.1 high.1 fit
      obtain ⟨run,runK,rel,vN,cN,vC,cC⟩ :=
        shadow_clean_M_step shadow v.1 w.1 vp.2 wq.2 endAt high.1 fitK
      have eq := step_M (high_case v.1 high.1 fit) run child.choose_spec
      have rr := root_padding_M shadow v.1 w.1 endAt high.1 pads
      exact ⟨_,_,⟨0,by simp [rawStep,high_case w.1 highQ fitK,runK]⟩,
        eq.symm ▸ rel,eq.symm ▸ ⟨vN,cN⟩,⟨vC,cC⟩,eq.symm ▸ rr⟩
    have no : ¬Fits (roleRow g r) (spanRows Q (roleRow g r)) :=
      fun f=>fit (shadow_read_fits shadow v.1 w.1 high.1 f)
    exact pop ((step_del (high_del v.1 high.1 fit) child.choose_spec).trans (List.dropLast_concat ..))
      ⟨0,by simp [rawStep,high_del w.1 highQ no]⟩

private theorem trim_unowned_root (x : PaddedState)
    (roots : RootPadding x.owners x.native x.receiving)
    (notEnd : x.owners x.native.length≠x.receiving.length) :
    ∃ y : PaddedState, y.native=x.native ∧ StepR rawStep y.receiving x.receiving ∧
      RootPadding y.owners y.native y.receiving := by
  rcases nil_or_last x.receiving with empty|⟨B,t,full⟩
  · have b := x.validReceiving.1.base_len
    rw [empty] at b
    contradiction
  have n := x.validNative.1.base_len
  have before := x.placement.padding_terminal (by omega) notEnd
  rw [full,List.length_append,List.length_singleton] at before
  have qlen : 2≤B.length := by
    have a := before 2 n
    rw [x.placement.fix _ (by decide)] at a
    omega
  have w := x.validReceiving
  have sh := x.placement
  rw [full] at roots w sh
  have baseB := List.prefix_of_prefix_length_le w.1.starts (List.prefix_append ..) qlen
  have wp := Unbounded.closed.pre w (List.prefix_append ..) baseB
  obtain ⟨a,b,tag⟩ := roots B.length (by simp) (fun i _ il eq=>by have e := before i il;omega)
  simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_singleton] at tag
  have edge : StepR rawStep B (B++[t]) := tag.symm ▸ root_edge baseB
  have sh' : RoleShadow x.owners x.native B := by
    refine ⟨sh.mono,sh.fix,?_⟩
    intro j hj
    have y := (sh.atRow j hj).2
    have b := before (j+1) (by omega)
    have nonz := sh.mono (show 0<j+1 by omega)
    rw [sh.fix 0 (by decide)] at nonz
    rw [List.getD_append _ _ _ _ (by omega)] at y
    exact ⟨by omega,y⟩
  exact ⟨⟨x.native,B,x.owners,sh',x.validNative,wp⟩,rfl,full.symm ▸ edge,
    roots.receiving_prefix (List.prefix_append ..)⟩

theorem root_padded_reverse_rank (x : PaddedState)
    (roots : RootPadding x.owners x.native x.receiving) (rank : A x.receiving) : A x.native := by
  have all : ∀ Y, A Y → ∀ x : PaddedState, x.receiving=Y →
      RootPadding x.owners x.native x.receiving → A x.native := by
    intro Y a
    induction a with
    | intro Y _ ih =>
      intro x eq roots
      by_cases align : x.owners x.native.length=x.receiving.length
      · refine .intro _ (fun X child=>?_)
        rcases nil_or_last x.native with empty|⟨P,r,eP⟩
        · have b := x.validNative.1.base_len
          rw [empty] at b
          contradiction
        rcases nil_or_last x.receiving with empty|⟨Q,s,eQ⟩
        · have b := x.validReceiving.1.base_len
          rw [empty] at b
          contradiction
        have h := x.placement
        have v := x.validNative
        have w := x.validReceiving
        rw [eP,eQ] at h roots align
        simp only [List.length_append,List.length_singleton] at align
        rw [eP] at v child
        rw [eQ] at w
        obtain ⟨U,f,step,rel,xv,yv,pad⟩ := reverse_aligned_clean h align v w roots child
        rw [←eQ,eq] at step
        exact ih U step ⟨X,U,f,rel,xv,yv⟩ rfl pad
      obtain ⟨y,en,step,pad⟩ := trim_unowned_root x roots align
      rw [eq] at step
      exact en ▸ ih _ step y rfl pad
  exact all _ rank x rfl roots

theorem root_padded_rank_iff (x : PaddedState)
    (roots : RootPadding x.owners x.native x.receiving) : A x.receiving ↔ A x.native :=
  ⟨root_padded_reverse_rank x roots,root_padded_rank x roots⟩

#print axioms root_padding_fits_iff
#print axioms root_padded_rank_iff
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
