import LogicUnity.Lanes.AstraA8.HistoryInvertPaddedCaller
import LogicUnity.Lanes.AstraA8.HistoryPayment

/-! Root padding cannot create or discharge the literal
Fresh debt of a matched high caller. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {g : ℕ→ℕ} {P Q : Pat} {r s : R} {Γ : List ℕ}

private theorem role_source {i : ℕ} {t : R} (row : RowAt i t)
    (m : StrictMono g) (fix : ∀ x≤2,g x=x) : src (roleRow g t)=g (src t) := by
  unfold src
  rw [role_head row]
  by_cases lo : hd t<3
  · rw [if_pos lo,if_pos (by rw [fix _ (by omega)];exact lo)]
    exact role_end (by decide) row.nontrivial
  have hi : 3≤g (hd t) := (by omega : 3≤hd t).trans (m.id_le _)
  rw [if_neg lo,if_neg (by omega)]
  exact (role_cuts row).1

private theorem span_interval (v : Valid (P++[r])) (pos : 0<cutLo r) {t : R} :
    t∈spanRows P r ↔ ∃ (j : ℕ) (p : j < P.length), cutLo r≤j+1 ∧ j+1<cutHi r ∧ P[j]=t := by
  have hi := (cuts (rowAt_last v)).2
  have len : (spanRows P r).length=cutHi r-cutLo r := by
    unfold spanRows
    simp only [List.length_take,List.length_drop]
    omega
  constructor
  · intro mem
    obtain ⟨k,hk,e⟩ := List.getElem_of_mem mem
    obtain ⟨jp,lookup⟩ := span_get k hk
    rw [len] at hk
    exact ⟨_,jp,by omega,by omega,lookup.symm.trans e⟩
  rintro ⟨j,jp,left,right,rfl⟩
  let k := j+1-cutLo r
  have kl : k < (spanRows P r).length := by rw [len];unfold k;omega
  obtain ⟨_,e⟩ := span_get k kl
  have posj : cutLo r-1+k=j := by unfold k;omega
  have same : (spanRows P r)[k]=P[j] := e.trans (by congr 1)
  rw [←same]
  exact List.getElem_mem kl

private theorem actual_aligned_donor
    (h : RoleShadow g P Q) (v : Valid (P++[r]))
    (w : Valid (Q++[roleRow g r])) (lo : 0<cutLo r)
    {j : ℕ} (jp : j < P.length) (left : cutLo r≤j+1) (right : j+1<cutHi r) :
    roleRow g P[j]∈spanRows Q (roleRow g r) := by
  obtain ⟨c,d⟩ := role_cuts (g:=g) (rowAt_last v)
  have p : 0<cutLo (roleRow g r) := by rw [c];exact lo.trans_le (h.mono.id_le _)
  have gPos : 0<g (j+1) := by
    have e := h.mono (show 0<j+1 by omega)
    rwa [h.fix 0 (by decide)] at e
  have hJ := h.atRow j jp
  have ok : g (j+1)-1<Q.length := by have := hJ.1;omega
  have left' : cutLo (roleRow g r)≤g (j+1)-1+1 := by
    rw [c,Nat.sub_add_cancel (by omega)]
    exact h.mono.monotone left
  have right' : g (j+1)-1+1<cutHi (roleRow g r) := by
    rw [d,Nat.sub_add_cancel (by omega)]
    exact h.mono right
  exact (span_interval w p).mpr ⟨_,ok,left',right',by
    have e := hJ.2
    rw [List.getD_eq_getElem _ _ ok] at e
    exact e⟩

private theorem fresh_seed_sides
    (h : RoleShadow g P Q) (v : Valid (P++[r])) (pv : Valid P)
    (fit : Fits r (spanRows P r)) {j : ℕ} (jp : j < P.length)
    (inSpan : P[j]∈spanRows P r) :
    (src (roleRow g P[j])<cutLo (roleRow g r) ∧
      cutLo (roleRow g r)<act (roleRow g r) (src (roleRow g P[j])) ∧
      ∀ y∈Γ.map g,y<act (roleRow g r) (src (roleRow g P[j]))) ↔
    (src P[j]<cutLo r ∧ cutLo r<act r (src P[j]) ∧ ∀ y∈Γ,y<act r (src P[j])) := by
  have row := rowAt_last v
  have d := fit.dom _ inSpan _ (src_mem (pv.rows j jp))
  rw [role_source (pv.rows j jp) h.mono h.fix,(role_cuts row).1]
  have lt : g (src P[j])<g (cutLo r) ↔ src P[j]<cutLo r := h.mono.lt_iff_lt
  constructor
  · intro ⟨a,b,c⟩
    have before := lt.mp a
    rw [(role_old_action row h.mono before d).1] at b c
    exact ⟨before,h.mono.lt_iff_lt.mp b,fun y mem=>h.mono.lt_iff_lt.mp (c _ (List.mem_map_of_mem mem))⟩
  · intro ⟨a,b,c⟩
    rw [(role_old_action row h.mono a d).1]
    refine ⟨lt.mpr a,h.mono b,?_⟩
    intro y mem
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
    exact h.mono (c _ m)

/-- An extra canonical root row is never the witness
that wakes a Fresh old target: its source is 2 and
the actual high caller fixes all three base addresses. Every actual Fresh
witness therefore comes from an aligned native donor. -/
theorem padded_fresh_iff
    (h : RoleShadow g P Q) (roots : RootPadding g P Q) (v : Unbounded.Tape (P++[r]))
    (w : Unbounded.Tape (Q++[roleRow g r])) (big : 3≤hd r)
    (ft : Fits (roleRow g r) (spanRows Q (roleRow g r))) :
    History.needsTarget (Γ.map g) Q (roleRow g r) ↔ History.needsTarget Γ P r := by
  have nr := rowAt_last v.1
  have ar := role_rowAt h.mono nr
  have headLo : hd r≤cutLo r := head_le_cut nr.increasing nr.step_fits
  have pos : 0<cutLo r := by omega
  obtain ⟨cl,ch⟩ := role_cuts (g:=g) nr
  have posK : 0<cutLo (roleRow g r) := by rw [cl];exact pos.trans_le (h.mono.id_le _)
  have gBig : 3≤hd (roleRow g r) := by rw [role_head nr];exact big.trans (h.mono.id_le _)
  have pv : Valid P := by
    have l : cutHi r≤P.length+1 := (cuts nr).2
    have k := (cuts nr).1
    apply v.1.prefix _ (List.prefix_append ..)
    apply List.prefix_of_prefix_length_le v.1.starts (List.prefix_append ..)
    change 2≤P.length
    omega
  have fit := shadow_read_fits h v.1 w.1 big ft
  constructor
  · rintro ⟨t,mt,test⟩
    obtain ⟨k,kl,tlo,thi,rfl⟩ := (span_interval w.1 posK).mp mt
    classical
    by_cases pad : Unowned g P.length (k+1)
    · obtain ⟨a,b,e⟩ := roots k kl pad
      rw [e] at test
      have srcBase : src (([0,1,2,a,b],2) : R)=2 := rfl
      rw [srcBase,Loose.fix ar (by omega : 2<hd (roleRow g r))] at test
      omega
    unfold Unowned at pad
    push Not at pad
    obtain ⟨i,i0,il,aligned⟩ := pad
    let j := i-1
    have srcj : j+1=i := by unfold j;omega
    have jp : j<P.length := by unfold j;omega
    have gi : g (j+1)=k+1 := srcj ▸ aligned
    have left : cutLo r≤j+1 := h.mono.le_iff_le.mp (by rw [←cl,gi];exact tlo)
    have right : j+1<cutHi r := h.mono.lt_iff_lt.mp (by rw [←ch,gi];exact thi)
    have read : P[j]∈spanRows P r := (span_interval v.1 pos).mpr ⟨j,jp,left,right,rfl⟩
    have e := (h.atRow j jp).2
    rw [gi,Nat.add_sub_cancel,List.getD_eq_getElem _ _ kl] at e
    rw [e] at test
    exact ⟨P[j],read,(fresh_seed_sides h v.1 pv fit jp read).mp test⟩
  rintro ⟨t,mt,test⟩
  obtain ⟨j,jp,before,after,rfl⟩ := (span_interval v.1 pos).mp mt
  exact ⟨roleRow g P[j],actual_aligned_donor h v.1 w.1 pos jp before after,
    (fresh_seed_sides h v.1 pv fit jp mt).mpr test⟩

private theorem role_big_iff (m : StrictMono g) (fix : ∀ x≤2,g x=x) {x : ℕ} :
    3≤g x ↔ 3≤x := by
  refine ⟨?_,fun z=>z.trans (m.id_le _)⟩
  intro z
  by_contra! low
  rw [fix _ (by omega)] at z
  omega

private theorem core_or_marker {i : ℕ} {t : R} (row : RowAt i t) :
    t.1=t.1.dropLast++[i+1] := by
  have e := row_split_last row
  conv_lhs => rw [e]
  conv_rhs =>
    enter [1,1]
    rw [e]
  rw [List.dropLast_append_of_ne_nil (by simp)]
  simp [List.append_assoc]

theorem role_saved_iff {i : ℕ} (row : RowAt i r)
    (m : StrictMono g) (fix : ∀ x≤2,g x=x) :
    Saved (Γ.map g) (roleRow g r) ↔ Saved Γ r := by
  have thisSrc := role_source row m fix
  have native : src r < i := by have e := src_lt row; rwa [row.own] at e
  have actual : src (roleRow g r)<g i := by rw [thisSrc];exact m native
  constructor
  · intro yes x mx hx small
    rw [core_or_marker row] at mx
    have core := (List.mem_append.mp mx).resolve_right (by
      intro nz
      obtain rfl := List.mem_singleton.mp nz
      omega)
    have got : g x∈(roleRow g r).1 := List.mem_append_left _ (List.mem_map_of_mem core)
    have paid := yes _ got ((role_big_iff m fix).mpr hx) (by rw [thisSrc];exact m.monotone small)
    obtain ⟨y,my,e⟩ := List.mem_map.mp paid
    rwa [m.injective e] at my
  intro yes x got hx small
  change x∈r.1.dropLast.map g++[g (fromEnd r.1 2)+1] at got
  rw [row.own] at got
  have core := (List.mem_append.mp got).resolve_right (by
    intro bad
    obtain rfl := List.mem_singleton.mp bad
    omega)
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp core
  rw [thisSrc] at small
  exact List.mem_map_of_mem (yes _ ((List.dropLast_sublist _).subset my)
    ((role_big_iff m fix).mp hx) (m.le_iff_le.mp small))

theorem role_horizon_iff {i : ℕ} (row : RowAt i r)
    (m : StrictMono g) (fix : ∀ x≤2,g x=x) (old : ∀ a∈Γ,a < i) :
    Horizon (Γ.map g) (roleRow g r) ↔ Horizon Γ r := by
  constructor
  · intro yes y my big new x mx
    rw [core_or_marker row] at my
    rcases List.mem_append.mp my with my|last
    · have got : g y∈(roleRow g r).1 := List.mem_append_left _ (List.mem_map_of_mem my)
      have no : g y∉Γ.map g := by
        intro paid
        obtain ⟨a,ma,e⟩ := List.mem_map.mp paid
        exact new (m.injective e ▸ ma)
      exact m.lt_iff_lt.mp (yes _ got ((role_big_iff m fix).mpr big) no _ (List.mem_map_of_mem mx))
    obtain rfl := List.mem_singleton.mp last
    exact (old _ mx).trans (by omega)
  intro yes y my big new x mx
  change y∈r.1.dropLast.map g++[g (fromEnd r.1 2)+1] at my
  rw [row.own] at my
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mx
  rcases List.mem_append.mp my with my|last
  · obtain ⟨b,mb,rfl⟩ := List.mem_map.mp my
    have notPaid : b∉Γ := fun hd=>new (List.mem_map_of_mem hd)
    exact m (yes _ ((List.dropLast_sublist _).subset mb) ((role_big_iff m fix).mp big) notPaid _ ma)
  obtain rfl := List.mem_singleton.mp last
  exact (m (old _ ma)).trans (by omega)

private theorem shadow_terminal_append
    (h : RoleShadow g P Q)
    (endAt : g (P.length+1)=Q.length+1) :
    RoleShadow g (P++[r]) (Q++[roleRow g r]) := by
  refine ⟨h.mono,h.fix,?_⟩
  intro j hj
  by_cases old : j<P.length
  · have e := h.atRow j old
    have pos := h.mono (show 0<j+1 by omega)
    rw [h.fix 0 (by decide)] at pos
    have b : g (j+1)-1<Q.length := by have := e.1;omega
    rw [List.getD_append _ _ _ _ b,List.getElem_append_left old]
    exact ⟨e.1.trans (by simp),e.2⟩
  have eq : j=P.length := by rw [List.length_append,List.length_singleton] at hj;omega
  subst j
  rw [endAt,Nat.add_sub_cancel,List.getD_eq_getElem _ _ (by simp),
    List.getElem_append_right le_rfl,List.getElem_append_right le_rfl]
  simp

/-- All literal inputs to the high Clean Fresh test,
including the exact above-all-saves debt, reflect to
the native caller. The native rank (if proved) then
pays the receiving caller without another rank test. -/
theorem padded_fresh_frontier
    (h : RoleShadow g P Q) (endAt : g (P.length+1)=Q.length+1)
    (roots : RootPadding g P Q)
    (v : Unbounded.Tape (P++[r])) (w : Unbounded.Tape (Q++[roleRow g r])) (big : 3≤hd r)
    (old : ∀ a∈Γ,a<P.length+1) (fit : Fits (roleRow g r) (spanRows Q (roleRow g r)))
    (saved : Saved (Γ.map g) (roleRow g r)) (horizon : Horizon (Γ.map g) (roleRow g r))
    (fresh : History.needsTarget (Γ.map g) Q (roleRow g r)) :
    Saved Γ r ∧ Horizon Γ r ∧ Raw.case (P++[r])=.M ∧ History.needsTarget Γ P r ∧
      (Ranked (P++[r]) → Ranked (Q++[roleRow g r])) := by
  have row := rowAt_last v.1
  have nativeFit := shadow_read_fits h v.1 w.1 big fit
  have last := shadow_terminal_append (r:=r) h endAt
  refine ⟨(role_saved_iff row h.mono h.fix).mp saved,
    (role_horizon_iff row h.mono h.fix old).mp horizon,high_case v.1 big nativeFit,
    (padded_fresh_iff h roots v w big fit).mp fresh,?_⟩
  intro rank
  have pad : RootPadding g (P++[r]) (Q++[roleRow g r]) := by
    intro j hj no
    have small : j<Q.length := by
      by_contra! last
      have eq : j=Q.length := by rw [List.length_append,List.length_singleton] at hj;omega
      exact no (P.length+1) (by omega) (by simp) (by rw [eq,endAt])
    rw [List.getElem_append_left small]
    exact roots j small (fun k k0 kn eq=>no k k0 (by rw [List.length_append];omega) eq)
  exact (ranked_iff_acc w.1).mpr (root_padded_rank ⟨_,_,g,last,v,w⟩ pad ((ranked_iff_acc v.1).mp rank))

#print axioms padded_fresh_iff
#print axioms padded_fresh_frontier
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
