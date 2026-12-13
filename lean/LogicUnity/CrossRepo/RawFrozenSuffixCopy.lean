import LogicUnity.Lanes.AstraA7.TwoMap
import LogicUnity.CrossRepo.RawCompletionTransport

/-! Above a frozen BO prefix, active rows either
take the native root/node form, or use only active
addresses. Shift that region as a unit. Copying a
high row then commutes even on failed copies, not
only on successful reads of an assumed packet. -/
namespace LogicUnity.CrossRepo.RawFrozenSuffixCopy

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawReplicaSweep
open RawStableCopy RawAffineTransient RawStableFrontier RawTransientClosure
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two

def Lift (d : ℕ) (D : Pat) := D.map (mapRow (sh 3 d))

def inflate (U D : Pat) : Pat := U++Lift (U.length-2) D

def High (t : Row) : Prop := ∀ a∈t,3 ≤ a

inductive Shell : Row×ℕ → Prop
  | high {r : Row×ℕ} : High r.1 → Shell r
  | root {z : Row} : z.length=2 → High z → Shell ([0,1,2]++z,2)
  | node {z : Row} : z.length=3 → High z → Shell ([0,1,2]++z,3)

def Isolated (D : Pat) : Prop := ∀ r∈D,Shell r

theorem lift_snoc (d : ℕ) (D : Pat) (t : Row×ℕ) :
    Lift d (D++[t])=Lift d D++[mapRow (sh 3 d) t] := by simp [Lift]

theorem inflate_snoc (U D : Pat) (t : Row×ℕ) :
    inflate U (D++[t])=inflate U D++[mapRow (sh 3 (U.length-2)) t] := by
  simp [inflate,lift_snoc,List.append_assoc]

theorem high_getD {t : Row} (h : High t) {k : ℕ} (idx : k<t.length) :
    3 ≤ t.getD k 0 := by
  rw [List.getD_eq_getElem _ _ idx]
  exact h _ (List.getElem_mem _)

theorem high_fromEnd {t : Row} (h : High t) {k : ℕ} (pos : 0<k) (fit : k ≤ t.length) :
    3 ≤ fromEnd t k :=
  high_getD h (by omega)

theorem high_head {t : Row} (h : High t) (pos : 0<t.length) : 3 ≤ t.headD 0 := by
  rw [head_getD]
  exact high_getD h pos

theorem keep_low {i : ℕ} {t : Row×ℕ} (u : RowAt i t) (hi : High t.1) {x : ℕ} (low : x<3) :
    apEntry t.1 t.2 x=some x := by
  have a := high_head hi (by have := u.nontrivial;omega)
  have b := high_fromEnd hi (k:=t.2+1) (by omega) (by have := u.step_fits;omega)
  rw [apEntry,if_neg (by omega : ¬fromEnd t.1 (t.2+1)<x),if_pos (by omega : x<t.1.headD 0)]

theorem sends_high {i : ℕ} {t : Row×ℕ} (u : RowAt i t) (hi : High t.1) {x y : ℕ}
    (xhi : 3 ≤ x) (hit : apEntry t.1 t.2 x=some y) : 3 ≤ y := by
  have lt := apEntry_strict u.increasing u.step_pos u.step_fits
    (show 2<x by omega) (keep_low u hi (by decide : 2<3)) hit
  omega

theorem map_high {t : Row} (h : High t) (d : ℕ) : High (t.map (sh 3 d)) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have gy := h _ hy
  rw [sh,if_neg (by omega)]
  omega

theorem row_shift {i d : ℕ} {t : Row×ℕ} (u : RowAt i t) (large : 3 ≤ i) :
    RowAt (i+d) (mapRow (sh 3 d) t) := by
  refine ⟨?_,by simpa [mapRow] using u.nontrivial,?_,?_,by simpa [mapRow] using u.step⟩
  · apply List.pairwise_map.mpr
    exact u.increasing.imp fun e=>shift_mono _ _ e
  · change fromEnd (t.1.map (sh 3 d)) 2=i+d
    rw [fromEnd_map _ _ (by decide) (by have := u.nontrivial;omega),u.own,sh,if_neg (by omega)]
  · change fromEnd (t.1.map (sh 3 d)) 1=i+d+1
    rw [fromEnd_map _ _ (by decide) (by have := u.nontrivial;omega),u.next,sh,if_neg (by omega)]
    omega

theorem inflate_valid {U D : Pat} (u : Valid U) (v : Valid (base++D)) :
    Valid (inflate U D) := by
  have len := u.base_len
  refine ⟨u.starts.trans (List.prefix_append ..),?_⟩
  intro i fit
  by_cases old : i<U.length
  · simpa only [inflate,List.getElem_append_left old] using u.rows i old
  have j : i-U.length<D.length := by
    simp only [inflate,Lift,List.length_append,List.length_map] at fit
    omega
  have atD : RowAt (2+(i-U.length)+1) D[i-U.length] := by
    have idx : base.length+(i-U.length)<(base++D).length := by simpa only [List.length_append] using Nat.add_lt_add_left j base.length
    have h := v.rows _ idx
    simp only [List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left] at h
    exact h
  have moved := row_shift (d:=U.length-2) atD (by omega)
  simpa only [inflate,Lift,List.getElem_append_right (by omega : U.length ≤ i),List.getElem_map,
    show 2+(i-U.length)+1+(U.length-2)=i+1 by omega] using moved

private theorem row_unshift {i d : ℕ} {t : Row×ℕ} (u : RowAt (i+d) (mapRow (sh 3 d) t))
    (large : 3 ≤ i) : RowAt i t := by
  have sz : 3 ≤ t.1.length := by simpa only [mapRow,List.length_map] using u.nontrivial
  refine ⟨?_,sz,?_,?_,by simpa only [mapRow,List.length_map] using u.step⟩
  · have p : Increasing (t.1.map (sh 3 d)) := u.increasing
    exact (List.pairwise_map.mp p).imp (fun e=>(shift_mono _ _).lt_iff_lt.mp e)
  · apply (shift_mono 3 d).injective
    rw [←fromEnd_map (sh 3 d) t.1 (i:=2) (by decide) (by omega)]
    change fromEnd (mapRow (sh 3 d) t).1 2=sh 3 d i
    rw [u.own,sh,if_neg (by omega)]
  · apply (shift_mono 3 d).injective
    rw [←fromEnd_map (sh 3 d) t.1 (i:=1) (by decide) (by omega)]
    change fromEnd (mapRow (sh 3 d) t).1 1=sh 3 d (i+1)
    rw [u.next,sh,if_neg (by omega)]
    omega

theorem deflate_valid {U D : Pat} (u : Valid U) (v : Valid (inflate U D)) :
    Valid (base++D) := by
  have len := u.base_len
  have v0 : Valid base := valid_iff_syntax.mpr (by decide)
  refine ⟨List.prefix_append ..,?_⟩
  intro i fit
  by_cases old : i<base.length
  · simpa only [List.getElem_append_left old] using v0.rows i old
  have hi : 2 ≤ i := by simpa [base] using Nat.le_of_not_gt old
  have hD : i-2<D.length := by simp [base] at fit;omega
  let j := i-2
  have idx : U.length+j<(inflate U D).length := by
    simp only [inflate,Lift,List.length_append,List.length_map]
    exact Nat.add_lt_add_left hD _
  have atD := v.rows (U.length+j) idx
  simp only [inflate,Lift,List.getElem_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,List.getElem_map] at atD
  have got : RowAt (i+1) D[i-2] := by
    have eq : U.length+j+1=i+1+(U.length-2) := by dsimp [j];omega
    rw [eq] at atD
    exact row_unshift atD (by omega)
  rw [List.getElem_append_right (Nat.le_of_not_gt old)]
  exact got

theorem ap_entry_transport {t : Row×ℕ} {i : ℕ} (u : RowAt i t) (hi : High t.1) (d x : ℕ) :
    apEntry (t.1.map (sh 3 d)) t.2 (sh 3 d x)=(apEntry t.1 t.2 x).map (sh 3 d) := by
  have big := high_fromEnd hi (k:=2) (by decide) (by have := u.nontrivial;omega)
  rw [u.own] at big
  by_cases small : x<3
  · have f : sh 3 d x=x := if_pos small
    have h := keep_low u hi small
    have h' := keep_low (row_shift (d:=d) u big) (map_high hi d) small
    change apEntry (t.1.map (sh 3 d)) t.2 (sh 3 d x)=(apEntry t.1 t.2 x).map (sh 3 d)
    change apEntry (t.1.map (sh 3 d)) t.2 x=some x at h'
    rw [f,h,h']
    simp [f]
  have a : Assignment d (sh 2 d) := ⟨shift_mono _ _,fun z hz=>if_neg (not_lt.mpr hz)⟩
  have lo : 2 ≤ cutLo t := (by
    change 2 ≤ fromEnd t.1 (t.2+2)
    exact (by decide : 2 ≤ 3).trans (high_fromEnd hi (by omega) u.step_fits))
  have e := a.entry u lo x
  have ts : t.1.map (sh 2 d)=t.1.map (sh 3 d) := by
    apply List.map_congr_left
    intro y hy
    have := hi _ hy
    simp [sh,show ¬y<2 by omega,show ¬y<3 by omega]
  have xs : sh 2 d x=sh 3 d x := by simp [sh,show ¬x<2 by omega,small]
  rw [ts,xs] at e
  rw [e]
  cases h : apEntry t.1 t.2 x with
  | none => rfl
  | some y =>
    have yh := sends_high u hi (Nat.le_of_not_gt small) h
    simp [sh,show ¬y<2 by omega,show ¬y<3 by omega]

private theorem map_opt {α β α' β' : Type} (f : α→α') (g : β→β')
    (q : α→Option β) (p : α'→Option β')
    (xs : List α) (e : ∀ x∈xs,p (f x)=(q x).map g) :
    optMap p (xs.map f)=(optMap q xs).map (List.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := e x (List.mem_cons_self ..)
    have tail := ih (fun y my=>e y (List.mem_cons_of_mem _ my))
    simp only [List.map_cons,optMap,h,tail]
    cases q x <;> cases optMap q xs <;> rfl

theorem ap_transport {i : ℕ} {t : Row×ℕ} (u : RowAt i t) (hi : High t.1) (d : ℕ) (s : Row) :
    ap (s.map (sh 3 d)) (t.1.map (sh 3 d)) t.2=(ap s t.1 t.2).map (List.map (sh 3 d)) := by
  let f := sh 3 d
  have a := high_fromEnd hi (k:=t.2+2) (by omega) u.step_fits
  have b := high_fromEnd (map_high hi d) (k:=t.2+2) (by omega) (by simpa using u.step_fits)
  have sz (l : Row) (pass : t.2+2 ≤ l.length) (lo : 3 ≤ fromEnd l (t.2+2)) :
      ¬(l.length<t.2+2 ∨ fromEnd l (t.2+2)=0) := by omega
  unfold ap
  rw [if_neg (sz _ (by simpa using u.step_fits) b),if_neg (sz _ u.step_fits a)]
  exact map_opt f f _ _ s (fun x _=>ap_entry_transport u hi d x)

theorem remap_transport {i : ℕ} {t : Row×ℕ} (u : RowAt i t) (hi : High t.1) (d : ℕ)
    (s : Row×ℕ) :
    remap (mapRow (sh 3 d) t) (mapRow (sh 3 d) s)=(remap t s).map (mapRow (sh 3 d)) := by
  unfold remap
  rw [show (mapRow (sh 3 d) s).1=s.1.map (sh 3 d) from rfl,
    show (mapRow (sh 3 d) t).1=t.1.map (sh 3 d) from rfl,
    show (mapRow (sh 3 d) t).2=t.2 from rfl,ap_transport u hi d]
  cases ap s.1 t.1 t.2 <;> rfl

def copiedBody (D : Pat) (t : Row×ℕ) : Option Pat :=
  optMap (remap t) (spanRows (base++D) t)

theorem copy_at_base {D : Pat} {t : Row×ℕ} (v : Valid (base++D++[t])) (hi : High t.1) :
    copied (base++D++[t])=(copiedBody D t).map (base++D++·) :=
  copied_form v (high_head hi (by have := (rowAt_last v).nontrivial;omega))

theorem copy_at_inflation {U D : Pat} {t : Row×ℕ} (u : Valid U)
    (v : Valid (base++D++[t])) (hi : High t.1) :
    copied (inflate U D++[mapRow (sh 3 (U.length-2)) t])=
      (copiedBody D t).map (fun W=>inflate U (D++W)) := by
  let d := U.length-2
  let f := sh 3 d
  have z := rowAt_last v
  have lo : 3 ≤ cutLo t := high_fromEnd hi (by omega) z.step_fits
  have cd := (cuts z).1.le
  obtain ⟨S,eq⟩ := u.starts
  have de : S.length=d := by simp [d,←eq,base]
  have sp : spanRows (inflate U D) (mapRow f t)=(spanRows (base++D) t).map (mapRow f) := by
    simpa only [inflate,Lift,de,eq,show base.length+1=3 from rfl] using
      (span_transport (H:=base) (U:=S) (V:=D) z.step_fits lo cd)
  have mv := inflate_valid u (by simpa only [List.append_assoc] using v)
  rw [inflate_snoc] at mv
  have nz : 0<t.1.length := by have := z.nontrivial;omega
  have hh : 3 ≤ hd (mapRow f t) := by
    change 3 ≤ (t.1.map f).headD 0
    exact high_head (map_high hi d) (by simpa only [List.length_map] using nz)
  rw [copied_form mv hh,sp,map_opt (mapRow f) (mapRow f) _ _ _ (fun s _=>remap_transport z hi d s)]
  unfold copiedBody
  rw [Option.map_map]
  simp only [Function.comp_def,inflate,Lift,List.map_append,List.append_assoc,f,d]

#print axioms copy_at_inflation
end LogicUnity.CrossRepo.RawFrozenSuffixCopy
