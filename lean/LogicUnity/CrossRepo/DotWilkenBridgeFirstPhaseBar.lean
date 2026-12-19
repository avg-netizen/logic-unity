import LogicUnity.CrossRepo.DotWilkenBridgeBarAssembly
import LogicUnity.CrossRepo.NativeMuFirstLevelChain

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstPhaseBar
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon rel1 native_kappa_gt_one)
open RnKappaIndex (laws)
open RnCarlsonIncompressible (kIndex lt_kappaVal_iff_kIndex_lt IsIsoOn)
open RnSerialCalibration (rows2_rows1)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open NativeMuFirstLevel
open DotWilkenBridgeMarkedRebase DotWilkenBridgeBarAssembly DotWilkenBridgeCycleTransport
noncomputable section
set_option maxHeartbeats 1050000

/-- In any closed nonterminal bar, only the zero offset or an
inner grid point can reach the right gate. For a grid point its
gate relation is the corresponding single relative row-one test. -/
theorem closed_bar_gate {R : Rows} (hR : presents (·≤2) false R)
    {a ξ w i r : O} (aA : a<A) (ea : (ω:O)^a=a) (H : ξ<muVal R a)
    (gate : nuVal R a ξ+kappaVal R a*w=nuVal R a (ξ+1))
    (iw : i<w) (rk : r<kappaVal R a) :
    R 1 ((nuVal R a ξ+kappaVal R a*i)+r) (nuVal R a (ξ+1)) ↔
      r=0 ∧ (i=0 ∨ rel1 a (a*i) (a*w)) := by
  let v := nuVal R a ξ
  let k := kappaVal R a
  let e := nuVal R a (ξ+1)
  obtain ⟨a1,ai⟩ := admissible_epsilon ea
  have ap := a1.pos
  have kp := (native_kappa_gt_one hR aA ea).pos
  have G : v+k*w=e := gate
  have XE : v+k*i+r<e := by
    rw [←G,add_assoc]
    exact (add_lt_add_iff_left _).2
      ((DotWilkenBridgeCycleTransport.cell_order (s:=0) kp iw rk).trans_eq (add_zero _))
  by_cases z : r=0
  · simp only [z,add_zero,true_and]
    rcases eq_zero_or_pos i with rfl|ip
    · simp only [mul_zero,add_zero,true_or]
      have V := nuVal_mem_nuSet hR a1 aA ai H.le
      have K := isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aA ai V.1 V.2.1 V.2.2
      have B := (nuVal_mem_nuSet hR a1 aA ai (Order.add_one_le_of_lt H)).1.2
      exact iff_of_true ((laws hR).between K.1 ((show v≤v+k*w from le_self_add).trans_eq gate) B) trivial
    · have vl : liftChart R a v (a*i)=v+k*i := by
        rw [←add_zero (a*i),lift_mul_add ap,kappaVal_zero hR,add_zero]
      have el : liftChart R a v (a*w)=e := by
        rw [←add_zero (a*w),lift_mul_add ap,kappaVal_zero hR,add_zero]
        exact gate
      have L : liftChart R a v (a*i)<e := by rw [vl,←add_zero (v+k*i),←z]; exact XE
      obtain ⟨q,Q,K,_⟩ := nonterminal_closed_boundary hR aA ea H (mul_pos ap ip) L
      have E : q=a*w := (chart_strictMono hR aA ea).injective (Q.trans el.symm)
      rw [vl,E] at K
      simpa only [ip.ne',false_or] using K.symm
  · simp only [z,false_and,iff_false]
    intro rr
    have V := nuVal_mem_nuSet hR a1 aA ai H.le
    obtain ⟨q,Q⟩ := dvd_add V.2.1 (dvd_mul_right k i)
    have l : v+k*i+k≤e := by
      rw [add_assoc,←mul_add_one,←G]
      exact (add_le_add_iff_left _).2 ((Ordinal.isNormal_mul_right kp).monotone (Order.add_one_le_of_lt iw))
    have incr : v+k*i+r≤v+k*i+k := (add_le_add_iff_left _).2 rk.le
    have Rg := (laws hR).between rr incr l
    rw [Q] at Rg
    have W := (smallInterval_recurrence hR a1 aA ai q r k (pos_iff_ne_zero.2 z) rk.le le_rfl).1.1 Rg
    exact (kappaVal_spec hR aA).1 r rk W

theorem width_of_small_power {R : Rows} (hR : presents (·≤2) false R)
    {a d : O} (aA : a<A) (ea : (ω:O)^a=a) (da : d<a) (dm : (ω:O)^d<muVal R a) :
    nuWidth R a ((ω:O)^d)=kappaVal R a*(d+1) := by
  have ap := (admissible_epsilon ea).1.pos
  have W := powerCap_below_base hR aA ea da dm
  have I : powerWidthIdx R a d=d+1 := mul_left_cancel₀ ap.ne' W
  rw [←powerWidthIdx_mul hR aA ea dm,I]

theorem width_of_moving_power {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ea : (ω:O)^a=a) (am : a<muVal R a) :
    nuWidth R a a=kappaVal R a*(a+1) := by
  have p := (admissible_epsilon ea).1.pos
  have W := powerCap_at_base hR aA ea am
  have I : powerWidthIdx R a a=a+1 := mul_left_cancel₀ p.ne' W
  have N := powerWidthIdx_mul hR aA ea (ea.trans_lt am)
  rw [ea,I] at N
  exact N.symm

theorem width_of_phase_index {R : Rows} (hR : presents (·≤2) false R)
    {a ξ : O} (aA : a<A) (ea : (ω:O)^a=a) (H : ξ<muVal R a)
    (P : ξ<a*ω) :
    ∃ w, w≤a+1 ∧ nuVal R a ξ+kappaVal R a*w=nuVal R a (ξ+1) := by
  have E := nuWidth_endpoint hR aA ea H
  rcases eq_zero_or_pos ξ with rfl|j
  · rw [nuWidth_zero hR aA ea] at E
    exact ⟨1,(admissible_epsilon ea).1.le.trans le_self_add,by simpa only [mul_one] using E⟩
  obtain ⟨d,L,W⟩ := nuWidth_last_power hR aA ea j H
  have da : d≤a := by
    by_contra! N
    have J : (ω:O)^(a+1)≤(ω:O)^d :=
      opow_le_opow_right omega0_pos (Order.add_one_le_of_lt N)
    rw [opow_add_one,ea] at J
    exact P.not_ge (J.trans L)
  refine ⟨d+1,add_le_add_left da 1,?_⟩
  rcases da.lt_or_eq with lt|eq
  · rw [W,width_of_small_power hR aA ea lt (L.trans_lt H)] at E
    exact E
  · subst d
    rw [W,ea,width_of_moving_power hR aA ea (ea.symm.trans_lt (L.trans_lt H))] at E
    exact E


structure Outer where
  n : ℕ
  t : O

def outerVal (a : O) (u : Outer) : O := a*(u.n:O)+u.t

def cap (u : Outer) : Slot :=
  if u.t=0 then
    if u.n=0 then .small 1 else .endpoint
  else .small (logend u.t+1)

theorem phase_lt_mul_omega {a : O} (p : 0<a) {u : Outer} (U : u.t<a) :
    outerVal a u<a*ω := by
  have N' : (u.n:O)<ω := natCast_lt_omega0 _
  exact (DotWilkenBridgeCycleTransport.cell_order (s:=0) p N' U).trans_eq (add_zero _)

theorem phase_index_encode {a ξ : O} (p : 0<a) (H : ξ<a*ω) :
    ∃ u : Outer, u.t<a ∧ outerVal a u=ξ := by
  have B : ξ/a<ω := (Ordinal.lt_mul_iff_div_lt p.ne').1 H
  obtain ⟨n,hn⟩ := lt_omega0.1 B
  refine ⟨⟨n,ξ%a⟩,Ordinal.mod_lt _ p.ne',?_⟩
  change a*(n:O)+ξ%a=ξ
  simpa only [hn] using Ordinal.div_add_mod ξ a

theorem phase_index_strict_rebase {a b : O} (ap : 0<a) (bp : 0<b)
    {u w : Outer} (Ua : u.t<a) (Ub : u.t<b) (Wa : w.t<a) (Wb : w.t<b) :
    outerVal a u<outerVal a w ↔ outerVal b u<outerVal b w := by
  unfold outerVal
  rcases lt_trichotomy u.n w.n with L|E|L
  · have N : (u.n:O)<(w.n:O) := by exact_mod_cast L
    exact iff_of_true (DotWilkenBridgeCycleTransport.cell_order ap N Ua)
      (DotWilkenBridgeCycleTransport.cell_order bp N Ub)
  · rw [E]
    exact (add_lt_add_iff_left _).trans (add_lt_add_iff_left _).symm
  · have N : (w.n:O)<(u.n:O) := by exact_mod_cast L
    exact iff_of_false (DotWilkenBridgeCycleTransport.cell_order ap N Wa).not_gt
      (DotWilkenBridgeCycleTransport.cell_order bp N Wb).not_gt

theorem phase_index_injective {a : O} {u w : Outer} (Ua : u.t<a) (Wa : w.t<a)
    (E : outerVal a u=outerVal a w) : u=w := by
  cases u with
  | mk n r =>
    cases w with
    | mk m s =>
      change a*(n:O)+r=a*(m:O)+s at E
      have F := RnCarlson2016Part1Sec2.div_rem_unique Ua (rfl : a*(n:O)+r=a*(n:O)+r)
      have G := RnCarlson2016Part1Sec2.div_rem_unique Wa E
      have n' : (n:O)=m := F.1.trans G.1.symm
      have ne : n=m := by exact_mod_cast n'
      have re : r=s := F.2.trans G.2.symm
      subst m
      subst s
      rfl

theorem phase_cap_admitted {a : O} (E : (ω:O)^a=a) {u : Outer} (U : u.t<a) :
    slotOK a (cap u) := by
  have ap := (admissible_epsilon E).1.pos
  have lim : Order.IsSuccLimit a := E ▸ isSuccLimit_omega0_opow ap
  unfold cap
  split_ifs with z n
  · exact (admissible_epsilon E).1
  · trivial
  · have D : logend u.t<a := ((right_le_opow _ one_lt_omega0).trans_eq
        (opow_logend z)).trans_lt ((tEnd_le z).trans_lt U)
    exact lim.add_one_lt D

theorem phase_cap_exact {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (H : a*ω≤muVal R a)
    {u : Outer} (U : u.t<a) :
    nuVal R a (outerVal a u)+kappaVal R a*DotWilkenBridgeMarkedRebase.slot a (cap u)=nuVal R a (outerVal a u+1) := by
  have ap := (admissible_epsilon E).1.pos
  have F : outerVal a u<muVal R a := (phase_lt_mul_omega ap U).trans_le H
  have I := nuWidth_endpoint hR aA E F
  unfold cap
  by_cases t : u.t=0
  · rw [if_pos t]
    rcases Nat.eq_zero_or_pos u.n with n|n
    · rw [if_pos n,DotWilkenBridgeMarkedRebase.slot,mul_one]
      have q : outerVal a u=0 := by simp only [outerVal,t,n,Nat.cast_zero,mul_zero,add_zero]
      rw [q,nuWidth_zero hR aA E] at I
      simpa only [q] using I
    · rw [if_neg n.ne',DotWilkenBridgeMarkedRebase.slot]
      obtain ⟨k,K⟩ := Nat.exists_eq_succ_of_ne_zero n.ne'
      have J : outerVal a u=a*(k:O)+a := by simp only [outerVal,t,K,Nat.cast_succ,add_zero,mul_add_one]
      have m : a<muVal R a := (show a≤outerVal a u from J.symm ▸ le_add_self).trans_lt F
      rw [J,nuWidth_shift hR aA E ap (J ▸ F),width_of_moving_power hR aA E m] at I
      simpa only [J] using I
  · rw [if_neg t,DotWilkenBridgeMarkedRebase.slot]
    let d := logend u.t
    let s := (lastSplit u.t).1
    have S : u.t=s+(ω:O)^d := by
      change u.t=(lastSplit u.t).1+(ω:O)^logend u.t
      rw [opow_logend t]
      exact (lastSplit_spec t).1
    have J : outerVal a u=(a*(u.n:O)+s)+(ω:O)^d := by rw [outerVal,S,add_assoc]
    have p : 0<(ω:O)^d := opow_pos _ omega0_pos
    have da : d<a := ((right_le_opow _ one_lt_omega0).trans_eq (opow_logend t)).trans_lt
      ((tEnd_le t).trans_lt U)
    have M : (ω:O)^d<muVal R a := (J.symm ▸ le_add_self).trans_lt F
    rw [J,nuWidth_shift hR aA E p (J ▸ F),width_of_small_power hR aA E da M] at I
    simpa only [J] using I


structure Datum where
  u : Outer
  x : Addr

def point (R : Rows) (a : O) (d : Datum) : O :=
  nuVal R a (outerVal a d.u)+off R a d.x

def rawOK (R : Rows) (a : O) (d : Datum) : Prop :=
  d.u.t<a ∧ addrOK R a d.x

def inBar (R : Rows) (a : O) (d : Datum) : Prop :=
  off R a d.x<kappaVal R a*DotWilkenBridgeMarkedRebase.slot a (cap d.u)

theorem inBar_rebase {R : Rows} (hR : presents (·≤2) false R)
    {a b : O} (aA : a<A) (bA : b<A) (ea : (ω:O)^a=a) (eb : (ω:O)^b=b)
    {d : Datum} (Da : rawOK R a d) (Db : rawOK R b d) :
    inBar R a d ↔ inBar R b d := by
  let s : Addr := ⟨cap d.u,0⟩
  have sa : addrOK R a s := ⟨phase_cap_admitted ea Da.1,(native_kappa_gt_one hR aA ea).pos,fun _=>rfl⟩
  have sb : addrOK R b s := ⟨phase_cap_admitted eb Db.1,(native_kappa_gt_one hR bA eb).pos,fun _=>rfl⟩
  simpa only [inBar,off,s,add_zero] using off_lt hR aA bA ea eb Da.2 Db.2 sa sb

theorem phase_point_bar {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ea : (ω:O)^a=a) (Ha : a*ω≤muVal R a)
    {d : Datum} (Da : rawOK R a d) (inA : inBar R a d) :
    outerVal a d.u<muVal R a ∧ point R a d∈blockJBar R a (outerVal a d.u) := by
  have M := (phase_lt_mul_omega (admissible_epsilon ea).1.pos Da.1).trans_le Ha
  refine ⟨M,?_⟩
  unfold blockJBar
  rw [if_pos M]
  exact ⟨le_self_add,((add_lt_add_iff_left _).2 inA).trans_eq (phase_cap_exact hR aA ea Ha Da.1)⟩

theorem phase_gate_rebase {R : Rows} (hR : presents (·≤2) false R)
    {a b : O} (aA : a<A) (bA : b<A) (ea : (ω:O)^a=a) (eb : (ω:O)^b=b)
    (Ha : a*ω≤muVal R a) (Hb : b*ω≤muVal R b)
    {d : Datum} (Da : rawOK R a d) (Db : rawOK R b d) (inA : inBar R a d) :
    R 1 (point R a d) (nuVal R a (outerVal a d.u+1)) ↔
      R 1 (point R b d) (nuVal R b (outerVal b d.u+1)) := by
  have inB := (inBar_rebase hR aA bA ea eb Da Db).1 inA
  have aκ := (native_kappa_gt_one hR aA ea).pos
  have bκ := (native_kappa_gt_one hR bA eb).pos
  have al : DotWilkenBridgeMarkedRebase.slot a d.x.j<DotWilkenBridgeMarkedRebase.slot a (cap d.u) := by
    by_contra! H
    exact inA.not_ge (((Ordinal.isNormal_mul_right aκ).monotone H).trans le_self_add)
  have bl : DotWilkenBridgeMarkedRebase.slot b d.x.j<DotWilkenBridgeMarkedRebase.slot b (cap d.u) := by
    by_contra! H
    exact inB.not_ge (((Ordinal.isNormal_mul_right bκ).monotone H).trans le_self_add)
  have atb := phase_cap_admitted ea Da.1
  have btb := phase_cap_admitted eb Db.1
  have ap := (admissible_epsilon ea).1.pos
  have bp := (admissible_epsilon eb).1.pos
  have X := closed_bar_gate hR aA ea (phase_point_bar hR aA ea Ha Da inA).1
    (phase_cap_exact hR aA ea Ha Da.1) al Da.2.2.1
  have Y := closed_bar_gate hR bA eb (phase_point_bar hR bA eb Hb Db inB).1
    (phase_cap_exact hR bA eb Hb Db.1) bl Db.2.2.1
  have M := row1_rebase ea eb (coordinate_ok Da.2.1 ap) (coordinate_ok Db.2.1 bp)
    (coordinate_ok atb ap) (coordinate_ok btb bp)
  repeat rw [coordinate_value (fun _=>rfl),add_zero] at M
  have J := slot_eq (j:=.small 0) Da.2.1 Db.2.1 ap bp
  simpa only [point,off,←add_assoc] using (X.trans ((and_congr_right' (or_congr J M)).trans Y.symm))

theorem phase_point_pair_rebase {R : Rows} (hR : presents (·≤2) false R)
    {a b : O} (aA : a<A) (bA : b<A) (ea : (ω:O)^a=a) (eb : (ω:O)^b=b)
    (Ha : a*ω≤muVal R a) (Hb : b*ω≤muVal R b)
    {d f : Datum} (Da : rawOK R a d) (Db : rawOK R b d) (Fa : rawOK R a f) (Fb : rawOK R b f)
    (D : inBar R a d) (F : inBar R a f) (df : point R a d<point R a f) :
    point R b d<point R b f ∧
      (R 1 (point R a d) (point R a f) ↔ R 1 (point R b d) (point R b f)) ∧
      (R 2 (point R a d) (point R a f) ↔ R 2 (point R b d) (point R b f)) := by
  have Db' := (inBar_rebase hR aA bA ea eb Da Db).1 D
  have Fb' := (inBar_rebase hR aA bA ea eb Fa Fb).1 F
  have dA := phase_point_bar hR aA ea Ha Da D
  have fA := phase_point_bar hR aA ea Ha Fa F
  have dB := phase_point_bar hR bA eb Hb Db Db'
  have fB := phase_point_bar hR bA eb Hb Fb Fb'
  have ap := (admissible_epsilon ea).1.pos
  have bp := (admissible_epsilon eb).1.pos
  rcases lt_trichotomy (outerVal a d.u) (outerVal a f.u) with l|eq|l
  · exact (distinct_bar_pair_rebase hR aA bA ea eb l
      ((phase_index_strict_rebase ap bp Da.1 Db.1 Fa.1 Fb.1).1 l)
      fA.1.le fB.1.le dA.2 fA.2 dB.2 fB.2
      (phase_gate_rebase hR aA bA ea eb Ha Hb Da Db D)).2
  · have Q := phase_index_injective Da.1 Fa.1 eq
    have js : outerVal b d.u=outerVal b f.u := congrArg (outerVal b) Q
    have later : off R a d.x<off R a f.x := by
      apply (add_lt_add_iff_left (nuVal R a (outerVal a f.u))).1
      unfold point at df
      simpa only [eq] using df
    have lb := (off_lt hR aA bA ea eb Da.2 Db.2 Fa.2 Fb.2).1 later
    change _ ∧ _ ∧ _
    simp only [point,eq,js]
    exact ⟨(add_lt_add_iff_left _).2 lb,
      marked_native_rebase hR aA bA ea eb fA.1.le fB.1.le Da.2 Db.2 Fa.2 Fb.2 later fA.2 fB.2⟩
  · have J := distinct_bar_pair_rebase hR aA bA ea eb l
      ((phase_index_strict_rebase ap bp Fa.1 Fb.1 Da.1 Db.1).1 l)
      dA.1.le dB.1.le fA.2 dA.2 fB.2 dB.2
      (phase_gate_rebase hR aA bA ea eb Ha Hb Fa Fb F)
    exact (df.not_gt J.1).elim

theorem phase_datum_repr {R : Rows} (hR : presents (·≤2) false R)
    {a x : O} (aA : a<A) (ea : (ω:O)^a=a) (Ha : a*ω≤muVal R a)
    (lower : kappaVal R a≤x) (upper : x<nuVal R a (a*ω)) :
    ∃ d : Datum, rawOK R a d ∧ inBar R a d ∧ point R a d=x := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ea
  have mem : x∈CompI R a := ⟨lower,upper.le.trans (nuVal_mem_nuSet hR a1 aA ai Ha).1.2⟩
  obtain ⟨ξ,H,B⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 mem
  have ξa : ξ<a*ω := by
    by_contra! L
    have J := (nuVal_le_nuVal_iff hR a1 aA ai Ha H).2 L
    exact upper.not_ge (J.trans (bar_left B))
  obtain ⟨u,ua,U⟩ := phase_index_encode a1.pos ξa
  have ex : nuVal R a ξ+(x-nuVal R a ξ)=x := Ordinal.add_sub_cancel_of_le (bar_left B)
  have Y := phase_cap_exact hR aA ea Ha ua
  rw [U] at Y
  have J : x<nuVal R a (ξ+1) := by
    unfold blockJBar at B
    rw [if_pos (ξa.trans_le Ha)] at B
    exact B.2
  have L : x-nuVal R a ξ<kappaVal R a*DotWilkenBridgeMarkedRebase.slot a (cap u) :=
    (add_lt_add_iff_left _).1 (ex.trans_lt (J.trans_eq Y.symm))
  let K := kappaVal R a
  have P := off_le_endpoint hR aA ea (x:=⟨cap u,0⟩)
    ⟨phase_cap_admitted ea ua,(native_kappa_gt_one hR aA ea).pos,fun _=>rfl⟩
  have L' : x-nuVal R a ξ≤K*(a+1) := L.le.trans (by simpa only [off,add_zero] using P)
  obtain ⟨d,D,de⟩ := off_representation hR aA ea L'
  refine ⟨⟨u,d⟩,⟨ua,D⟩,?_,?_⟩
  · unfold inBar
    change off R a d<kappaVal R a*DotWilkenBridgeMarkedRebase.slot a (cap u)
    rwa [de]
  · unfold point
    change nuVal R a (outerVal a u)+off R a d=x
    rw [U,de,ex]


/-- One donor works for the entire finite set, not one donor
per bar. This preserves connections across different bar indices. -/
theorem cofinal_first_phase_transfer {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ea : (ω:O)^a=a) (Ha : a*ω≤muVal R a)
    (D : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ b*ω≤muVal R b)
    (Y : Finset O) (Yb : ∀ y∈Y,kappaVal R a≤y ∧ y<nuVal R a (a*ω)) (z : O) (za : z<a) :
    ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ b*ω≤muVal R b ∧
      ∃ f : O→O, RnCarlsonIncompressible.IsIsoOn R Y f ∧
        (∀ y∈Y, kappaVal R b≤f y ∧ f y<nuVal R b (b*ω)) ∧
        (∀ y∈Y, R 1 y (nuVal R a (a*ω)) ↔ R 1 (f y) (nuVal R b (b*ω))) ∧
        (∀ y∈Y, ∀ u : O, nuVal R a (a*ω)≤u → ¬R 2 y u) ∧
        (∀ y∈Y, ∀ u : O, nuVal R b (b*ω)≤u → ¬R 2 (f y) u) := by
  classical
  let default : Datum := ⟨⟨0,0⟩,⟨.small 0,0⟩⟩
  have Rep (y : O) (yY : y∈Y) := phase_datum_repr hR aA ea Ha (Yb y yY).1 (Yb y yY).2
  let d := fun y : O=>if P : y∈Y then (Rep y P).choose else default
  have C (y : O) (yY : y∈Y) : rawOK R a (d y) ∧ inBar R a (d y) ∧ point R a (d y)=y := by
    simp only [d,dif_pos yY]; exact (Rep y yY).choose_spec
  let inner (y : O) : O := match (d y).x.j with | .small q=>q | _=>0
  let J := fun y=>max (d y).u.t (max (inner y) (kIndex (d y).x.r))
  have p := (admissible_epsilon ea).1.pos
  have JA (y : O) (yY : y∈Y) : J y<a := by
    have A := (C y yY).1
    refine max_lt A.1 (max_lt ?_ ((lt_kappaVal_iff_kIndex_lt hR aA).1 A.2.2.1))
    have G := A.2.1
    unfold inner
    cases e : (d y).x.j with
    | small q => simpa only [e,slotOK] using G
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
  obtain ⟨b,L,ba,eb,Hb⟩ := D (max z m) (max_lt za ma)
  have bA := ba.trans aA
  have Jb (y : O) (yY : y∈Y) : J y<b := by
    have e : J y∈U := Finset.mem_image_of_mem _ yY
    have le : J y≤m := by
      unfold m
      split_ifs with N
      · exact Finset.le_max' U _ e
      · exact (N ⟨_,e⟩).elim
    exact le.trans_lt ((le_max_right z m).trans_lt L)
  have B (y : O) (yY : y∈Y) : rawOK R b (d y) := by
    have T := Jb y yY
    have P : max (inner y) (kIndex (d y).x.r)<b := (le_max_right _ _).trans_lt T
    refine ⟨(le_max_left _ _).trans_lt T,?_,
      (lt_kappaVal_iff_kIndex_lt hR bA).2 ((le_max_right _ _).trans_lt P),(C y yY).1.2.2.2⟩
    have Q : inner y<b := (le_max_left _ _).trans_lt P
    unfold inner at Q
    cases e : (d y).x.j with
    | small q => simpa only [e,slotOK] using Q
    | moving => trivial
    | endpoint => trivial
  let f := fun y=>point R b (d y)
  have bounds (y : O) (yY : y∈Y) : kappaVal R b≤f y ∧ f y<nuVal R b (b*ω) := by
    have bb := (inBar_rebase hR aA bA ea eb (C y yY).1 (B y yY)).1 (C y yY).2.1
    obtain ⟨M,P⟩ := phase_point_bar hR bA eb Hb (B y yY) bb
    obtain ⟨b1,bi⟩ := admissible_epsilon eb
    have J := (nuVal_mem_nuSet hR b1 bA bi M.le).1.1
    have SS := (phase_lt_mul_omega b1.pos (B y yY).1)
    have S1 : outerVal b (d y).u+1≤b*ω := Order.add_one_le_of_lt SS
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
      phase_point_pair_rebase hR aA bA ea eb Ha Hb X.1 (B x xY) W.1 (B y yY) X.2.1 W.2.1 E
  have gatesA (y : O) (yY : y∈Y) :
      point R a (d y)<nuVal R a (outerVal a (d y).u+1) ∧
      nuVal R a (outerVal a (d y).u+1)≤nuVal R a (a*ω) := by
    have G := (C y yY)
    have before := phase_lt_mul_omega p G.1.1
    obtain ⟨a1,ai⟩ := admissible_epsilon ea
    have bh := Order.add_one_le_of_lt before
    have L := ((add_lt_add_iff_left _).2 G.2.1).trans_eq (phase_cap_exact hR aA ea Ha G.1.1)
    exact ⟨L,(nuVal_le_nuVal_iff hR a1 aA ai (bh.trans Ha) Ha).2 bh⟩
  have gatesB (y : O) (yY : y∈Y) :
      f y<nuVal R b (outerVal b (d y).u+1) ∧
      nuVal R b (outerVal b (d y).u+1)≤nuVal R b (b*ω) := by
    have A := (C y yY)
    have B' := B y yY
    have bb := (inBar_rebase hR aA bA ea eb A.1 B').1 A.2.1
    obtain ⟨b1,bi⟩ := admissible_epsilon eb
    have bh := Order.add_one_le_of_lt (phase_lt_mul_omega b1.pos B'.1)
    exact ⟨((add_lt_add_iff_left _).2 bb).trans_eq (phase_cap_exact hR bA eb Hb B'.1),
      (nuVal_le_nuVal_iff hR b1 bA bi (bh.trans Hb) Hb).2 bh⟩
  refine ⟨b,(le_max_left z m).trans_lt L,ba,eb,Hb,f,⟨fun x xY y yY xy=>(pair x xY y yY xy).1,?_,?_⟩,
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
    have ra := (phase_point_bar hR aA ea Ha Q.1 Q.2.1).1
    have bb := (inBar_rebase hR aA bA ea eb Q.1 (B y yY)).1 Q.2.1
    have rb := (phase_point_bar hR bA eb Hb (B y yY) bb).1
    exact (row_one_crosses_bar_iff_reaches_gate hR aA ea ra ga.le ga'
      (nuVal_mem_nuSet hR a1 aA ai Ha).1.2).trans
        ((phase_gate_rebase hR aA bA ea eb Ha Hb Q.1 (B y yY) Q.2.1).trans
          (row_one_crosses_bar_iff_reaches_gate hR bA eb rb gb.le gb'
            (nuVal_mem_nuSet hR b1 bA bi Hb).1.2).symm)
  · intro y yY u hu
    have Q := C y yY
    obtain ⟨ga,ga'⟩ := gatesA y yY
    have M := (phase_point_bar hR aA ea Ha Q.1 Q.2.1).1
    rw [←Q.2.2]
    exact row_two_never_crosses_bar hR aA ea M ga (ga'.trans hu)
  · intro y yY u hu
    have Q := C y yY
    obtain ⟨gb,gb'⟩ := gatesB y yY
    have bb := (inBar_rebase hR aA bA ea eb Q.1 (B y yY)).1 Q.2.1
    exact row_two_never_crosses_bar hR bA eb (phase_point_bar hR bA eb Hb (B y yY) bb).1 gb (gb'.trans hu)

#print axioms phase_cap_exact
#print axioms phase_point_pair_rebase
#print axioms phase_datum_repr
#print axioms cofinal_first_phase_transfer
end
end LogicUnity.CrossRepo.DotWilkenBridgeFirstPhaseBar
