import LogicUnity.CrossRepo.DotWilkenBridgeNativeRepeating

namespace LogicUnity.CrossRepo.DotWilkenBridgeHigherPhaseBar
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonIncompressible RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeRepeatingCriticalTransport
  (GridMark gridOK gridIndex gridIndex_lt_corridor gridIndex_order_rebase gridIndex_equal_rebase)
open DotWilkenBridgeNativeRepeating
open DotWilkenBridgeMarkedRebase (Slot)
open DotWilkenBridgeBarAssembly
open NativeMuFirstLevel (nuWidth_zero)
open RnSerialCalibration (rows2_rows1)
noncomputable section
set_option maxHeartbeats 1350000

structure Outer where
  n : O
  t : O

def phase (a η : O) : O := a*(ω:O)^η

def oval (a : O) (u : Outer) : O := a*u.n+u.t

def outerOK (a η : O) (u : Outer) : Prop := u.n<(ω:O)^η ∧ u.t<a

def cap (u : Outer) : GridMark :=
  if u.t=0 then
    if u.n=0 then ⟨0,.small 1⟩ else ⟨1,.small ((logend u.n+1)-1)⟩
  else ⟨0,.small (logend u.t+1)⟩

theorem oval_lt_phase {a η : O} (p : 0<a) {u : Outer} (U : outerOK a η u) :
    oval a u<phase a η :=
  (DotWilkenBridgeCycleTransport.cell_order (s:=0) p U.1 U.2).trans_eq (add_zero _)

theorem high_phase_encode {a η ξ : O} (p : 0<a) (H : ξ<phase a η) :
    ∃ u : Outer, outerOK a η u ∧ oval a u=ξ := by
  have B : ξ/a<(ω:O)^η := (Ordinal.lt_mul_iff_div_lt p.ne').1 H
  exact ⟨⟨ξ/a,ξ%a⟩,⟨B,Ordinal.mod_lt _ p.ne'⟩,Ordinal.div_add_mod ξ a⟩

theorem outer_val_order {a b : O} (ap : 0<a) (bp : 0<b)
    {u w : Outer} (Ua : u.t<a) (Ub : u.t<b) (Wa : w.t<a) (Wb : w.t<b) :
    oval a u<oval a w ↔ oval b u<oval b w := by
  unfold oval
  rcases lt_trichotomy u.n w.n with N|E|N
  · exact iff_of_true (DotWilkenBridgeCycleTransport.cell_order ap N Ua)
      (DotWilkenBridgeCycleTransport.cell_order bp N Ub)
  · rw [E]
    exact (add_lt_add_iff_left _).trans (add_lt_add_iff_left _).symm
  · exact iff_of_false (DotWilkenBridgeCycleTransport.cell_order ap N Wa).not_gt
      (DotWilkenBridgeCycleTransport.cell_order bp N Wb).not_gt

theorem outer_val_inj {a : O} {u w : Outer} (Ua : u.t<a) (Wa : w.t<a)
    (E : oval a u=oval a w) : u=w := by
  cases u with
  | mk n r =>
    cases w with
    | mk m s =>
      change a*n+r=a*m+s at E
      have F := RnCarlson2016Part1Sec2.div_rem_unique Ua (rfl : a*n+r=a*n+r)
      have G := RnCarlson2016Part1Sec2.div_rem_unique Wa E
      have ne : n=m := F.1.trans G.1.symm
      have re : r=s := F.2.trans G.2.symm
      subst m
      subst s
      rfl

theorem logend_lt_of_lt {x a : O} (X : x<a) (p : 0<a) : logend x<a := by
  by_cases z : x=0
  · subst x
    simpa [logend] using p
  exact ((right_le_opow _ one_lt_omega0).trans_eq (opow_logend z)).trans_lt ((tEnd_le z).trans_lt X)

theorem high_phase_cap_admitted {a η : O} (E : (ω:O)^a=a) (ηa : η<a)
    {u : Outer} (U : outerOK a η u) : gridOK a (cap u) := by
  have ap := (admissible_epsilon E).1.pos
  have lim : Order.IsSuccLimit a := E ▸ isSuccLimit_omega0_opow ap
  have N : u.n<a := U.1.trans (((opow_lt_opow_iff_right one_lt_omega0).2 ηa).trans_eq E)
  unfold cap
  split_ifs with t n
  · exact ⟨(admissible_epsilon E).1,fun h=>Slot.noConfusion h⟩
  · exact ⟨((Ordinal.sub_le_self _ _).trans_lt (lim.add_one_lt (logend_lt_of_lt N ap))),fun h=>Slot.noConfusion h⟩
  · exact ⟨lim.add_one_lt (logend_lt_of_lt U.2 ap),fun h=>Slot.noConfusion h⟩

theorem width_of_folded_power {R : Rows} (hR : presents (·≤2) false R)
    {a d : O} (aA : a<A) (E : (ω:O)^a=a) (dA : d<a*ω)
    (P : (ω:O)^d<muVal R a) :
    nuWidth R a ((ω:O)^d)=kappaVal R a*(d+1) := by
  have p := (admissible_epsilon E).1.pos
  have W := powerCap_first_cycles hR aA E dA P
  have I : powerWidthIdx R a d=d+1 := mul_left_cancel₀ p.ne' W
  rw [←powerWidthIdx_mul hR aA E P,I]

theorem cap_index_exact {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (aA : a<A) (E : (ω:O)^a=a) (ηa : η<a) (H : phase a η≤muVal R a)
    {u : Outer} (U : outerOK a η u) :
    nuVal R a (oval a u)+kappaVal R a*gridIndex a (cap u)=nuVal R a (oval a u+1) := by
  have ap := (admissible_epsilon E).1.pos
  have qA : u.n<a := U.1.trans (((opow_lt_opow_iff_right one_lt_omega0).2 ηa).trans_eq E)
  have F : oval a u<muVal R a := (oval_lt_phase ap U).trans_le H
  have I := nuWidth_endpoint hR aA E F
  have aω : a<a*ω := by simpa only [mul_one] using (mul_lt_mul_of_pos_left one_lt_omega0 ap)
  unfold cap
  by_cases t : u.t=0
  · rw [if_pos t]
    by_cases n : u.n=0
    · rw [if_pos n]
      simp only [gridIndex,Nat.cast_zero,mul_zero,zero_add,DotWilkenBridgeMarkedRebase.slot,mul_one]
      have q : oval a u=0 := by simp only [oval,t,n,mul_zero,add_zero]
      rw [q,nuWidth_zero hR aA E] at I
      simpa only [q] using I
    · rw [if_neg n]
      let d := logend u.n
      have da := logend_lt_of_lt qA ap
      let s := (lastSplit u.n).1
      have S : u.n=s+(ω:O)^d := by
        change u.n=(lastSplit u.n).1+(ω:O)^logend u.n
        rw [opow_logend n]
        exact (lastSplit_spec n).1
      have J : oval a u=a*s+(ω:O)^(a+d) := by
        rw [oval,t,add_zero,S,mul_add,opow_add,E]
      have W : a+d<a*ω := by
        have K : a+d<a+a := (add_lt_add_iff_left _).2 da
        exact K.trans_le (by
          rw [show a+a=a*(2:O) by rw [←one_add_one_eq_two,mul_add,mul_one]]
          exact mul_le_mul_right ((natCast_lt_omega0 2).le) _)
      have M : (ω:O)^(a+d)<muVal R a := (J.symm ▸ le_add_self).trans_lt F
      rw [J,nuWidth_shift hR aA E (opow_pos _ omega0_pos) (J ▸ F),width_of_folded_power hR aA E W M] at I
      have N : gridIndex a ⟨1,.small ((logend u.n+1)-1)⟩=a+d+1 := by
        simp only [gridIndex,Nat.cast_one,mul_one,DotWilkenBridgeMarkedRebase.slot,add_assoc]
        exact congrArg (a+·) (Ordinal.add_sub_cancel_of_le (le_add_self : (1:O)≤d+1))
      simpa only [J,N] using I
  · rw [if_neg t]
    let d := logend u.t
    let s := (lastSplit u.t).1
    have S : u.t=s+(ω:O)^d := by
      change u.t=(lastSplit u.t).1+(ω:O)^logend u.t
      rw [opow_logend t]
      exact (lastSplit_spec t).1
    have J : oval a u=(a*u.n+s)+(ω:O)^d := by rw [oval,S,add_assoc]
    have da := logend_lt_of_lt U.2 ap
    have M : (ω:O)^d<muVal R a := (J.symm ▸ le_add_self).trans_lt F
    rw [J,nuWidth_shift hR aA E (opow_pos _ omega0_pos) (J ▸ F),
      width_of_folded_power hR aA E (da.trans aω) M] at I
    simpa only [J,gridIndex,Nat.cast_zero,mul_zero,zero_add,DotWilkenBridgeMarkedRebase.slot] using I


structure Datum where
  u : Outer
  x : RepeatAddr

def point (R : Rows) (a : O) (d : Datum) : O :=
  nuVal R a (oval a d.u)+repeatOff R a d.x

def rawOK (R : Rows) (a η : O) (d : Datum) : Prop :=
  outerOK a η d.u ∧ repeatOK R a d.x

def inBar (R : Rows) (a : O) (d : Datum) : Prop :=
  repeatOff R a d.x<kappaVal R a*gridIndex a (cap d.u)

theorem inBar_rebase {R : Rows} (hR : presents (·≤2) false R)
    {a b η : O} (aA : a<A) (bA : b<A) (E : (ω:O)^a=a) (F : (ω:O)^b=b)
    (ηa : η<a) (ηb : η<b) {d : Datum} (Da : rawOK R a η d) (Db : rawOK R b η d) :
    inBar R a d ↔ inBar R b d := by
  let s : RepeatAddr := ⟨cap d.u,0⟩
  have sa : repeatOK R a s := ⟨high_phase_cap_admitted E ηa Da.1,(native_kappa_gt_one hR aA E).pos⟩
  have sb : repeatOK R b s := ⟨high_phase_cap_admitted F ηb Db.1,(native_kappa_gt_one hR bA F).pos⟩
  simpa only [inBar,repeatOff,s,add_zero] using repeat_off_lt hR aA bA E F Da.2 Db.2 sa sb

theorem phase_point_bar {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (aA : a<A) (E : (ω:O)^a=a) (ηa : η<a) (Ha : phase a η≤muVal R a)
    {d : Datum} (Da : rawOK R a η d) (inA : inBar R a d) :
    oval a d.u<muVal R a ∧ point R a d∈blockJBar R a (oval a d.u) := by
  have M := (oval_lt_phase (admissible_epsilon E).1.pos Da.1).trans_le Ha
  refine ⟨M,?_⟩
  unfold blockJBar
  rw [if_pos M]
  exact ⟨le_self_add,((add_lt_add_iff_left _).2 inA).trans_eq (cap_index_exact hR aA E ηa Ha Da.1)⟩

theorem phase_gate_rebase {R : Rows} (hR : presents (·≤2) false R)
    {a b η : O} (aA : a<A) (bA : b<A) (E : (ω:O)^a=a) (F : (ω:O)^b=b)
    (ηa : η<a) (ηb : η<b) (Ha : phase a η≤muVal R a) (Hb : phase b η≤muVal R b)
    {d : Datum} (Da : rawOK R a η d) (Db : rawOK R b η d) (inA : inBar R a d) :
    R 1 (point R a d) (nuVal R a (oval a d.u+1)) ↔
      R 1 (point R b d) (nuVal R b (oval b d.u+1)) := by
  have ap := (native_kappa_gt_one hR aA E).pos
  have al : gridIndex a d.x.g<gridIndex a (cap d.u) := by
    by_contra! H
    exact inA.not_ge (((Ordinal.isNormal_mul_right ap).monotone H).trans le_self_add)
  have inB := (inBar_rebase hR aA bA E F ηa ηb Da Db).1 inA
  exact repeating_gate_rebase hR aA bA E F
    (phase_point_bar hR aA E ηa Ha Da inA).1 (phase_point_bar hR bA F ηb Hb Db inB).1
    (high_phase_cap_admitted E ηa Da.1) (high_phase_cap_admitted F ηb Db.1)
    (cap_index_exact hR aA E ηa Ha Da.1) (cap_index_exact hR bA F ηb Hb Db.1) Da.2 Db.2 al

theorem phase_point_pair_rebase {R : Rows} (hR : presents (·≤2) false R)
    {a b η : O} (aA : a<A) (bA : b<A) (ea : (ω:O)^a=a) (eb : (ω:O)^b=b)
    (ηa : η<a) (ηb : η<b) (Ha : phase a η≤muVal R a) (Hb : phase b η≤muVal R b)
    {d f : Datum} (Da : rawOK R a η d) (Db : rawOK R b η d) (Fa : rawOK R a η f) (Fb : rawOK R b η f)
    (D : inBar R a d) (F : inBar R a f) (df : point R a d<point R a f) :
    point R b d<point R b f ∧
      (R 1 (point R a d) (point R a f) ↔ R 1 (point R b d) (point R b f)) ∧
      (R 2 (point R a d) (point R a f) ↔ R 2 (point R b d) (point R b f)) := by
  have Db' := (inBar_rebase hR aA bA ea eb ηa ηb Da Db).1 D
  have Fb' := (inBar_rebase hR aA bA ea eb ηa ηb Fa Fb).1 F
  have dA := phase_point_bar hR aA ea ηa Ha Da D
  have fA := phase_point_bar hR aA ea ηa Ha Fa F
  have dB := phase_point_bar hR bA eb ηb Hb Db Db'
  have fB := phase_point_bar hR bA eb ηb Hb Fb Fb'
  have ap := (admissible_epsilon ea).1.pos
  have bp := (admissible_epsilon eb).1.pos
  rcases lt_trichotomy (oval a d.u) (oval a f.u) with l|eq|l
  · exact (distinct_bar_pair_rebase hR aA bA ea eb l
      ((outer_val_order ap bp Da.1.2 Db.1.2 Fa.1.2 Fb.1.2).1 l)
      fA.1.le fB.1.le dA.2 fA.2 dB.2 fB.2
      (phase_gate_rebase hR aA bA ea eb ηa ηb Ha Hb Da Db D)).2
  · have Q := outer_val_inj Da.1.2 Fa.1.2 eq
    have js : oval b d.u=oval b f.u := congrArg (oval b) Q
    have later : repeatOff R a d.x<repeatOff R a f.x := by
      apply (add_lt_add_iff_left (nuVal R a (oval a f.u))).1
      unfold point at df
      simpa only [eq] using df
    have lb := (repeat_off_lt hR aA bA ea eb Da.2 Db.2 Fa.2 Fb.2).1 later
    simp only [point,eq,js]
    exact ⟨(add_lt_add_iff_left _).2 lb,
      native_repeating_rebase hR aA bA ea eb fA.1.le fB.1.le Da.2 Db.2 Fa.2 Fb.2 later fA.2 fB.2⟩
  · have J := distinct_bar_pair_rebase hR aA bA ea eb l
      ((outer_val_order ap bp Fa.1.2 Fb.1.2 Da.1.2 Db.1.2).1 l)
      dA.1.le dB.1.le fA.2 dA.2 fB.2 dB.2
      (phase_gate_rebase hR aA bA ea eb ηa ηb Ha Hb Fa Fb F)
    exact (df.not_gt J.1).elim

theorem phase_datum_repr {R : Rows} (hR : presents (·≤2) false R)
    {a η x : O} (aA : a<A) (ea : (ω:O)^a=a) (ηa : η<a) (Ha : phase a η≤muVal R a)
    (lower : kappaVal R a≤x) (upper : x<nuVal R a (phase a η)) :
    ∃ d : Datum, rawOK R a η d ∧ inBar R a d ∧ point R a d=x := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ea
  have mem : x∈CompI R a := ⟨lower,upper.le.trans (nuVal_mem_nuSet hR a1 aA ai Ha).1.2⟩
  obtain ⟨ξ,H,B⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 mem
  have ξa : ξ<phase a η := by
    by_contra! L
    have J := (nuVal_le_nuVal_iff hR a1 aA ai Ha H).2 L
    exact upper.not_ge (J.trans (bar_left B))
  obtain ⟨u,ua,U⟩ := high_phase_encode a1.pos ξa
  have ex : nuVal R a ξ+(x-nuVal R a ξ)=x := Ordinal.add_sub_cancel_of_le (bar_left B)
  have Y := cap_index_exact hR aA ea ηa Ha ua
  rw [U] at Y
  have J : x<nuVal R a (ξ+1) := by
    unfold blockJBar at B
    rw [if_pos (ξa.trans_le Ha)] at B
    exact B.2
  have L : x-nuVal R a ξ<kappaVal R a*gridIndex a (cap u) :=
    (add_lt_add_iff_left _).1 (ex.trans_lt (J.trans_eq Y.symm))
  have Q := gridIndex_lt_corridor ea (high_phase_cap_admitted ea ηa ua)
  have Q' := (Ordinal.isNormal_mul_right (native_kappa_gt_one hR aA ea).pos).strictMono Q
  obtain ⟨d,D,de⟩ := repeat_off_encode hR aA ea (L.trans Q')
  refine ⟨⟨u,d⟩,⟨ua,D⟩,?_,?_⟩
  · unfold inBar
    change repeatOff R a d<kappaVal R a*gridIndex a (cap u)
    rwa [de]
  · unfold point
    change nuVal R a (oval a u)+repeatOff R a d=x
    rw [U,de,ex]

theorem cofinal_higher_phase_transfer_where {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (aA : a<A) (ea : (ω:O)^a=a) (ηa : η<a) (Ha : phase a η≤muVal R a)
    (P : O→Prop) (D : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ phase b η≤muVal R b ∧ P b)
    (Y : Finset O) (Yb : ∀ y∈Y,kappaVal R a≤y ∧ y<nuVal R a (phase a η)) (z : O) (za : z<a) :
    ∃ b, z<b ∧ b<a ∧ η<b ∧ (ω:O)^b=b ∧ phase b η≤muVal R b ∧ P b ∧
      ∃ f : O→O, RnCarlsonIncompressible.IsIsoOn R Y f ∧
        (∀ y∈Y, kappaVal R b≤f y ∧ f y<nuVal R b (phase b η)) ∧
        (∀ y∈Y, R 1 y (nuVal R a (phase a η)) ↔ R 1 (f y) (nuVal R b (phase b η))) ∧
        (∀ y∈Y, ∀ u : O, nuVal R a (phase a η)≤u → ¬R 2 y u) ∧
        (∀ y∈Y, ∀ u : O, nuVal R b (phase b η)≤u → ¬R 2 (f y) u) := by
  classical
  let default : Datum := ⟨⟨0,0⟩,⟨⟨0,.small 0⟩,0⟩⟩
  have Rep (y : O) (yY : y∈Y) := phase_datum_repr hR aA ea ηa Ha (Yb y yY).1 (Yb y yY).2
  let d := fun y : O=>if P : y∈Y then (Rep y P).choose else default
  have C (y : O) (yY : y∈Y) : rawOK R a η (d y) ∧ inBar R a (d y) ∧ point R a (d y)=y := by
    simp only [d,dif_pos yY]; exact (Rep y yY).choose_spec
  let inner (y : O) : O := match (d y).x.g.j with | .small q=>q | _=>0
  let J := fun y=>max (d y).u.t (max (inner y) (kIndex (d y).x.r))
  have p := (admissible_epsilon ea).1.pos
  have JA (y : O) (yY : y∈Y) : J y<a := by
    have A := (C y yY).1
    refine max_lt A.1.2 (max_lt ?_ ((lt_kappaVal_iff_kIndex_lt hR aA).1 A.2.2))
    have G := A.2.1.1
    unfold inner
    cases e : (d y).x.g.j with
    | small q => simpa only [e,DotWilkenBridgeMarkedRebase.slotOK] using G
    | moving => exact p
    | endpoint => exact p
  let U := Y.image J
  let m := if N : U.Nonempty then U.max' N else 0
  have ma : m<a := by
    unfold m
    split_ifs with N
    · obtain ⟨y,yY,T⟩ := Finset.mem_image.1 (Finset.max'_mem U N)
      rw [←T]; exact JA y yY
    · exact p
  obtain ⟨b,L,ba,eb,Hb,Pb⟩ := D (max z (max m η)) (max_lt za (max_lt ma ηa))
  have ηb := (le_max_right m η).trans_lt ((le_max_right z _).trans_lt L)
  have bA := ba.trans aA
  have Jb (y : O) (yY : y∈Y) : J y<b := by
    have e : J y∈U := Finset.mem_image_of_mem _ yY
    have le : J y≤m := by
      unfold m
      split_ifs with N
      · exact Finset.le_max' U _ e
      · exact (N ⟨_,e⟩).elim
    exact le.trans_lt ((le_max_left m η).trans_lt ((le_max_right z _).trans_lt L))
  have B (y : O) (yY : y∈Y) : rawOK R b η (d y) := by
    have T := Jb y yY
    have P : max (inner y) (kIndex (d y).x.r)<b := (le_max_right _ _).trans_lt T
    refine ⟨⟨(C y yY).1.1.1,(le_max_left _ _).trans_lt T⟩,⟨?_,
      (lt_kappaVal_iff_kIndex_lt hR bA).2 ((le_max_right _ _).trans_lt P)⟩⟩
    refine ⟨?_,(C y yY).1.2.1.2⟩
    have Q : inner y<b := (le_max_left _ _).trans_lt P
    unfold inner at Q
    cases e : (d y).x.g.j with
    | small q => simpa only [e,DotWilkenBridgeMarkedRebase.slotOK] using Q
    | moving => trivial
    | endpoint => exact ((C y yY).1.2.1.2 e).elim
  let f := fun y=>point R b (d y)
  have bounds (y : O) (yY : y∈Y) : kappaVal R b≤f y ∧ f y<nuVal R b (phase b η) := by
    have bb := (inBar_rebase hR aA bA ea eb ηa ηb (C y yY).1 (B y yY)).1 (C y yY).2.1
    obtain ⟨M,P⟩ := phase_point_bar hR bA eb ηb Hb (B y yY) bb
    obtain ⟨b1,bi⟩ := admissible_epsilon eb
    have J := (nuVal_mem_nuSet hR b1 bA bi M.le).1.1
    have SS := (oval_lt_phase b1.pos (B y yY).1)
    have S1 : oval b (d y).u+1≤phase b η := Order.add_one_le_of_lt SS
    have next := (nuVal_le_nuVal_iff hR b1 bA bi (S1.trans Hb) Hb).2 S1
    unfold blockJBar at P
    rw [if_pos M] at P
    exact ⟨J.trans P.1,P.2.trans_le next⟩
  have pair (x : O) (xY : x∈Y) (y : O) (yY : y∈Y) (xy : x<y) :
      f x<f y ∧ (R 1 x y ↔ R 1 (f x) (f y)) ∧ (R 2 x y ↔ R 2 (f x) (f y)) := by
    have X := C x xY
    have W := C y yY
    have E : point R a (d x)<point R a (d y) := by rwa [X.2.2,W.2.2]
    simpa only [X.2.2,W.2.2] using
      phase_point_pair_rebase hR aA bA ea eb ηa ηb Ha Hb X.1 (B x xY) W.1 (B y yY) X.2.1 W.2.1 E
  have gatesA (y : O) (yY : y∈Y) :
      point R a (d y)<nuVal R a (oval a (d y).u+1) ∧
      nuVal R a (oval a (d y).u+1)≤nuVal R a (phase a η) := by
    have G := (C y yY)
    have before := oval_lt_phase p G.1.1
    obtain ⟨a1,ai⟩ := admissible_epsilon ea
    have bh := Order.add_one_le_of_lt before
    have L := ((add_lt_add_iff_left _).2 G.2.1).trans_eq (cap_index_exact hR aA ea ηa Ha G.1.1)
    exact ⟨L,(nuVal_le_nuVal_iff hR a1 aA ai (bh.trans Ha) Ha).2 bh⟩
  have gatesB (y : O) (yY : y∈Y) :
      f y<nuVal R b (oval b (d y).u+1) ∧
      nuVal R b (oval b (d y).u+1)≤nuVal R b (phase b η) := by
    have A := (C y yY)
    have B' := B y yY
    have bb := (inBar_rebase hR aA bA ea eb ηa ηb A.1 B').1 A.2.1
    obtain ⟨b1,bi⟩ := admissible_epsilon eb
    have bh := Order.add_one_le_of_lt (oval_lt_phase b1.pos B'.1)
    exact ⟨((add_lt_add_iff_left _).2 bb).trans_eq (cap_index_exact hR bA eb ηb Hb B'.1),
      (nuVal_le_nuVal_iff hR b1 bA bi (bh.trans Hb) Hb).2 bh⟩
  refine ⟨b,(le_max_left z _).trans_lt L,ba,ηb,eb,Hb,Pb,f,⟨fun x xY y yY xy=>(pair x xY y yY xy).1,?_,?_⟩,
    bounds,?_,?_,?_⟩
  · intro x xY y yY
    rcases lt_trichotomy x y with l|rfl|l
    · exact (pair x xY y yY l).2.1
    · exact iff_of_true ((laws hR).refl _) ((laws hR).refl _)
    · exact iff_of_false (fun r=>l.not_ge ((laws hR).le r))
        (fun r=>(pair y yY x xY l).1.not_ge ((laws hR).le r))
  · intro x xY y yY
    rcases lt_trichotomy x y with l|rfl|l
    · exact (pair x xY y yY l).2.2
    · exact iff_of_true (RnSerialCalibration.rows_refl hR (by decide) (by decide) _)
        (RnSerialCalibration.rows_refl hR (by decide) (by decide) _)
    · exact iff_of_false (fun r=>l.not_ge ((laws hR).le (rows2_rows1 hR r)))
        (fun r=>(pair y yY x xY l).1.not_ge ((laws hR).le (rows2_rows1 hR r)))
  · intro y yY
    have Q := C y yY
    nth_rw 1 [←Q.2.2]
    obtain ⟨ga,ga'⟩ := gatesA y yY
    obtain ⟨gb,gb'⟩ := gatesB y yY
    obtain ⟨a1,ai⟩ := admissible_epsilon ea
    obtain ⟨b1,bi⟩ := admissible_epsilon eb
    have ra := (phase_point_bar hR aA ea ηa Ha Q.1 Q.2.1).1
    have bb := (inBar_rebase hR aA bA ea eb ηa ηb Q.1 (B y yY)).1 Q.2.1
    have rb := (phase_point_bar hR bA eb ηb Hb (B y yY) bb).1
    exact (row_one_crosses_bar_iff_reaches_gate hR aA ea ra ga.le ga'
      (nuVal_mem_nuSet hR a1 aA ai Ha).1.2).trans
        ((phase_gate_rebase hR aA bA ea eb ηa ηb Ha Hb Q.1 (B y yY) Q.2.1).trans
          (row_one_crosses_bar_iff_reaches_gate hR bA eb rb gb.le gb'
            (nuVal_mem_nuSet hR b1 bA bi Hb).1.2).symm)
  · intro y yY u hu
    have Q := C y yY
    obtain ⟨ga,ga'⟩ := gatesA y yY
    have M := (phase_point_bar hR aA ea ηa Ha Q.1 Q.2.1).1
    rw [←Q.2.2]
    exact row_two_never_crosses_bar hR aA ea M ga (ga'.trans hu)
  · intro y yY u hu
    have Q := C y yY
    obtain ⟨gb,gb'⟩ := gatesB y yY
    have bb := (inBar_rebase hR aA bA ea eb ηa ηb Q.1 (B y yY)).1 Q.2.1
    exact row_two_never_crosses_bar hR bA eb (phase_point_bar hR bA eb ηb Hb (B y yY) bb).1 gb (gb'.trans hu)

#print axioms cap_index_exact
#print axioms cofinal_higher_phase_transfer_where
end
end LogicUnity.CrossRepo.DotWilkenBridgeHigherPhaseBar
