import LogicUnity.CrossRepo.DotWilkenBridgeCycleTransport
import LogicUnity.CrossRepo.DotWilkenBridgeNativeEndpointCell

namespace LogicUnity.CrossRepo.DotWilkenBridgeMarkedRebase
open Classical Ordinal Wilken2021 OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon rel1 rel2 rel1_le rel1_refl rel2_le rel2_spec
  proper_rel1_dvd)
open DotWilkenBridgeCycleTransport DotWilkenHeight RnCarlsonRecurrence
open DotWilkenBridgeCycleTransport (cell_order)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open NativeMuFirstLevel
noncomputable section
set_option maxHeartbeats 1100000

inductive Coord
  | small (q r : O)
  | critical (r : O)
  | endpoint

def ok (a : O) : Coord → Prop
  | .small q r => q<a ∧ r<a
  | .critical r => r<a
  | .endpoint => True

def val (a : O) : Coord → O
  | .small q r => a*q+r
  | .critical r => a*a+r
  | .endpoint => a*a+a

theorem small_lt_critical {a q r : O} (ap : 0<a) (qa : q<a) (ra : r<a) :
    a*q+r<a*a := by simpa only [cell,add_zero] using (DotWilkenBridgeCycleTransport.cell_order (s:=0) ap qa ra)

theorem val_le_endpoint {a : O} (E : (ω:O)^a=a) {x : Coord} (X : ok a x) :
    val a x≤a*a+a := by
  have ap := (admissible_epsilon E).1.pos
  cases x with
  | small q r => exact (small_lt_critical ap X.1 X.2).le.trans le_self_add
  | critical r => exact (add_le_add_iff_left _).2 X.le
  | endpoint => exact le_rfl

theorem small_no_cross {a q r s : O} (E : (ω:O)^a=a) (qa : q<a) (ra : r<a) :
    ¬ rel1 a (a*q+r) (a*a+s) := by
  have ap := (admissible_epsilon E).1.pos
  intro H
  have L := (small_lt_critical ap qa ra).trans_le
    (show a*a≤a*a+s from le_self_add)
  have rz : r=0 := by
    by_contra! N
    exact no_grid_between_successive ap (lt_add_of_pos_right _ (pos_iff_ne_zero.2 N))
      ((add_lt_add_iff_left _).2 ra) (proper_rel1_dvd ap L H)
  subst r
  rw [add_zero] at H
  rcases eq_zero_or_pos q with rfl|p
  · rw [mul_zero] at H
    exact (strict_rel1_pos ap ((mul_pos ap ap).trans_le le_self_add) H).false
  · obtain ⟨d,j,D⟩ := exact_last_power p
    have da : d<a := ((right_le_opow d one_lt_omega0).trans
      (D ▸ Ordinal.le_mul_left _ (zero_le.trans_lt (lt_add_one j)))).trans_lt qa
    have LIM : Order.IsSuccLimit a := E ▸ isSuccLimit_omega0_opow ap
    have W := (relative_cell_classifier LIM (qa.trans_eq E.symm) p d j D).2.2 H
    exact ((small_lt_critical ap qa da).trans_le le_self_add).not_ge W

theorem critical_row1 {a r s : O} (E : (ω:O)^a=a) (ra : r<a) (sa : s≤a) :
    rel1 a (a*a+r) (a*a+s) ↔ r=s ∨ r=0 := by
  have ap := (admissible_epsilon E).1.pos
  refine ⟨fun H=>?_,?_⟩
  · rcases (rel1_le H).lt_or_eq with L|Q
    · right
      by_contra! N
      exact no_grid_between_successive ap (lt_add_of_pos_right _ (pos_iff_ne_zero.2 N))
        ((add_lt_add_iff_left _).2 ra) (proper_rel1_dvd ap L H)
    · exact Or.inl (add_left_cancel Q)
  · rintro (rfl|rfl)
    · exact rel1_refl _ _
    · rw [add_zero]
      exact (first_cycle_critical_reach E).2 sa

theorem order_rebase {a b : O} (ea : (ω:O)^a=a) (eb : (ω:O)^b=b) {x y : Coord}
    (Xa : ok a x) (Xb : ok b x) (Ya : ok a y) (Yb : ok b y) :
    val a x<val a y ↔ val b x<val b y := by
  have ap := (admissible_epsilon ea).1.pos
  have bp := (admissible_epsilon eb).1.pos
  cases x with
  | small q r =>
    cases y with
    | small u s =>
      change a*q+r<a*u+s ↔ b*q+r<b*u+s
      rcases lt_trichotomy q u with L|Q|L
      · exact iff_of_true (DotWilkenBridgeCycleTransport.cell_order ap L Xa.2) (DotWilkenBridgeCycleTransport.cell_order bp L Xb.2)
      · subst u
        exact (add_lt_add_iff_left _).trans (add_lt_add_iff_left _).symm
      · exact iff_of_false (DotWilkenBridgeCycleTransport.cell_order ap L Ya.2).not_gt (DotWilkenBridgeCycleTransport.cell_order bp L Yb.2).not_gt
    | critical s =>
      exact iff_of_true ((small_lt_critical ap Xa.1 Xa.2).trans_le le_self_add)
        ((small_lt_critical bp Xb.1 Xb.2).trans_le le_self_add)
    | endpoint =>
      exact iff_of_true ((small_lt_critical ap Xa.1 Xa.2).trans_le le_self_add)
        ((small_lt_critical bp Xb.1 Xb.2).trans_le le_self_add)
  | critical r =>
    cases y with
    | small u s =>
      exact iff_of_false ((small_lt_critical ap Ya.1 Ya.2).trans_le le_self_add).not_gt
        ((small_lt_critical bp Yb.1 Yb.2).trans_le le_self_add).not_gt
    | critical s =>
      exact (add_lt_add_iff_left _).trans (add_lt_add_iff_left _).symm
    | endpoint =>
      exact iff_of_true ((add_lt_add_iff_left _).2 Xa) ((add_lt_add_iff_left _).2 Xb)
  | endpoint =>
    exact iff_of_false (val_le_endpoint ea Ya).not_gt (val_le_endpoint eb Yb).not_gt

theorem row1_rebase {a b : O} (ea : (ω:O)^a=a) (eb : (ω:O)^b=b) {x y : Coord}
    (Xa : ok a x) (Xb : ok b x) (Ya : ok a y) (Yb : ok b y) :
    rel1 a (val a x) (val a y) ↔ rel1 b (val b x) (val b y) := by
  have ap := (admissible_epsilon ea).1.pos
  have bp := (admissible_epsilon eb).1.pos
  cases x with
  | small q r =>
    cases y with
    | small u s => exact first_cycle_row1_transport ea eb Xa.1 Xb.1 Xa.2 Xb.2 Ya.2 Yb.2
    | critical s => exact iff_of_false (small_no_cross ea Xa.1 Xa.2) (small_no_cross eb Xb.1 Xb.2)
    | endpoint => exact iff_of_false (small_no_cross ea Xa.1 Xa.2) (small_no_cross eb Xb.1 Xb.2)
  | critical r =>
    cases y with
    | small u s =>
      exact iff_of_false (fun f=>((small_lt_critical ap Ya.1 Ya.2).trans_le le_self_add).not_ge (rel1_le f))
        (fun f=>((small_lt_critical bp Yb.1 Yb.2).trans_le le_self_add).not_ge (rel1_le f))
    | critical s => exact (critical_row1 ea Xa Ya.le).trans (critical_row1 eb Xb Yb.le).symm
    | endpoint =>
      exact ((critical_row1 ea Xa le_rfl).trans (or_iff_right Xa.ne)).trans
        (((critical_row1 eb Xb le_rfl).trans (or_iff_right Xb.ne))).symm
  | endpoint =>
    cases y with
    | small q r =>
      exact iff_of_false (fun f=>((small_lt_critical ap Ya.1 Ya.2).trans_le le_self_add).not_ge (rel1_le f))
        (fun f=>((small_lt_critical bp Yb.1 Yb.2).trans_le le_self_add).not_ge (rel1_le f))
    | critical r =>
      exact iff_of_false (fun f=>((add_lt_add_iff_left _).2 Ya).not_ge (rel1_le f))
        (fun f=>((add_lt_add_iff_left _).2 Yb).not_ge (rel1_le f))
    | endpoint => exact iff_of_true (rel1_refl _ _) (rel1_refl _ _)

theorem first_cycle_lt_next {a : O} (E : (ω:O)^a=a) :
    a*a+a < nextEps a :=
  (principal_of_eps (nextEps_isEps a)) ((epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (lt_nextEps a))
    (lt_nextEps a)

theorem row2_eq_of_cycle {a x y : O} (E : (ω:O)^a=a) (B : y≤a*a+a) :
    rel2 a x y ↔ x=y := by
  constructor
  · intro rel
    rcases (rel2_le rel).lt_or_eq with l|e
    · have H := (firstRelativePair_eps E).first_pair x y l rel
      exact (B.trans_lt (first_cycle_lt_next E)).not_ge
        (le_self_add.trans_eq (mul_add_one (nextEps a) ω).symm |>.trans' (Ordinal.le_mul_left _ omega0_pos) |>.trans H) |>.elim
    · exact e
  · rintro rfl
    exact rel2_refl _ _

theorem row2_rebase {a b : O} (ea : (ω:O)^a=a) (eb : (ω:O)^b=b) {x y : Coord}
    (Xa : ok a x) (Xb : ok b x) (Ya : ok a y) (Yb : ok b y) :
    rel2 a (val a x) (val a y) ↔ rel2 b (val b x) (val b y) := by
  rw [row2_eq_of_cycle ea (val_le_endpoint ea Ya),row2_eq_of_cycle eb (val_le_endpoint eb Yb),
    le_antisymm_iff,le_antisymm_iff,←not_lt,←not_lt,←not_lt,←not_lt,
    order_rebase ea eb Ya Yb Xa Xb,order_rebase ea eb Xa Xb Ya Yb]


inductive Slot
  | small (q : O)
  | moving
  | endpoint

def slot (a : O) : Slot → O
  | .small q => q
  | .moving => a
  | .endpoint => a+1

def slotOK (a : O) : Slot → Prop
  | .small q => q<a
  | _ => True

def coordinate (s : Slot) (r : O) : Coord :=
  match s with
  | .small q => .small q r
  | .moving => .critical r
  | .endpoint => .endpoint

structure Addr where
  j : Slot
  r : O

open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence
open RnSerialCalibration (rows_refl rows_le)
open RnCarlson2016Part1Sec2 (div_rem_unique)
open DotAnswerCoreWall (native_kappa_gt_one)

def addrOK (R : Rows) (a : O) (x : Addr) : Prop :=
  slotOK a x.j ∧ x.r < kappaVal R a ∧ (∀ h : x.j = .endpoint, x.r=0)

def off (R : Rows) (a : O) (x : Addr) : O :=
  kappaVal R a*slot a x.j+x.r

theorem coordinate_ok {a d : O} {j : Slot} (J : slotOK a j) (D : d<a) :
    ok a (coordinate j d) := by
  cases j
  · exact ⟨J,D⟩
  · exact D
  · trivial

theorem coordinate_value {a d : O} {j : Slot} (D : ∀ h : j=.endpoint, d=0) :
    val a (coordinate j d)=a*slot a j+d := by
  cases j with
  | small _ => rfl
  | moving => rfl
  | endpoint => simp only [D rfl,add_zero,coordinate,val,slot,mul_add_one]

theorem slot_lt {a b : O} {i j : Slot}
    (IA : slotOK a i) (IB : slotOK b i) (JA : slotOK a j) (JB : slotOK b j) :
    slot a i<slot a j ↔ slot b i<slot b j := by
  cases i <;> cases j
  · rfl
  · exact iff_of_true IA IB
  · exact iff_of_true (IA.trans (lt_add_one a)) (IB.trans (lt_add_one b))
  · exact iff_of_false JA.not_gt JB.not_gt
  · simp only [slot,lt_irrefl]
  · exact iff_of_true (lt_add_one a) (lt_add_one b)
  · exact iff_of_false (JA.trans (lt_add_one a)).not_gt (JB.trans (lt_add_one b)).not_gt
  · exact iff_of_false (lt_add_one a).not_gt (lt_add_one b).not_gt
  · simp only [slot,lt_irrefl]

theorem slot_eq {a b : O} {i j : Slot}
    (IA : slotOK a i) (IB : slotOK b i) (JA : slotOK a j) (JB : slotOK b j) :
    slot a i=slot a j ↔ slot b i=slot b j := by
  exact ⟨fun h=>le_antisymm
    (not_lt.1 fun L=>h.not_gt ((slot_lt JA JB IA IB).2 L))
    (not_lt.1 fun L=>h.not_lt ((slot_lt IA IB JA JB).2 L)),
    fun h=>le_antisymm
    (not_lt.1 fun L=>h.not_gt ((slot_lt JA JB IA IB).1 L))
    (not_lt.1 fun L=>h.not_lt ((slot_lt IA IB JA JB).1 L))⟩

theorem off_lt {R : Rows} (hR : presents (·≤2) false R) {a b : O} (aA : a<A) (bA : b<A) (ea : (ω:O)^a=a) (eb : (ω:O)^b=b)
    {x y : Addr} (Xa : addrOK R a x) (Xb : addrOK R b x) (Ya : addrOK R a y) (Yb : addrOK R b y) :
    off R a x<off R a y ↔ off R b x<off R b y := by
  let i := slot a x.j
  let j := slot a y.j
  let I := slot b x.j
  let J := slot b y.j
  let k := kappaVal R a
  let K := kappaVal R b
  have kp : 0<k := (native_kappa_gt_one hR aA ea).pos
  have Kp : 0<K := (native_kappa_gt_one hR bA eb).pos
  change k*i+x.r<k*j+y.r ↔ K*I+x.r<K*J+y.r
  rcases lt_trichotomy i j with L|Q|L
  · exact iff_of_true (DotWilkenBridgeCycleTransport.cell_order kp L Xa.2.1)
      (DotWilkenBridgeCycleTransport.cell_order Kp ((slot_lt Xa.1 Xb.1 Ya.1 Yb.1).1 L) Xb.2.1)
  · have Q' : I=J := (slot_eq Xa.1 Xb.1 Ya.1 Yb.1).1 Q
    rw [Q,Q']
    exact (add_lt_add_iff_left _).trans (add_lt_add_iff_left _).symm
  · exact iff_of_false (DotWilkenBridgeCycleTransport.cell_order kp L Ya.2.1).not_gt
      (DotWilkenBridgeCycleTransport.cell_order Kp ((slot_lt Ya.1 Yb.1 Xa.1 Xb.1).1 L) Yb.2.1).not_gt


theorem off_zero {R : Rows} (hR : presents (·≤2) false R) {a : O}
    (aA : a<A) (ea : (ω:O)^a=a) {x : Addr} :
    off R a x=0 ↔ slot a x.j=0 ∧ x.r=0 := by
  have ne := (native_kappa_gt_one hR aA ea).pos.ne'
  unfold off
  simp [mul_eq_zero,ne]

theorem marked_native_rebase {R : Rows} (hR : presents (·≤2) false R) {a b ξ ζ : O}
    (aA : a<A) (bA : b<A) (ea : (ω:O)^a=a) (eb : (ω:O)^b=b)
    (ξa : ξ≤muVal R a) (ζb : ζ≤muVal R b) {x y : Addr}
    (Xa : addrOK R a x) (Xb : addrOK R b x) (Ya : addrOK R a y) (Yb : addrOK R b y)
    (xy : off R a x<off R a y)
    (aY : nuVal R a ξ+off R a y∈blockJBar R a ξ)
    (bY : nuVal R b ζ+off R b y∈blockJBar R b ζ) :
    (R 1 (nuVal R a ξ+off R a x) (nuVal R a ξ+off R a y) ↔
      R 1 (nuVal R b ζ+off R b x) (nuVal R b ζ+off R b y)) ∧
    (R 2 (nuVal R a ξ+off R a x) (nuVal R a ξ+off R a y) ↔
      R 2 (nuVal R b ζ+off R b x) (nuVal R b ζ+off R b y)) := by
  have xy' := (off_lt hR aA bA ea eb Xa Xb Ya Yb).1 xy
  have qa {j : Addr} (J : addrOK R a j) : off R a j/kappaVal R a=slot a j.j ∧
      off R a j%kappaVal R a=j.r := by
    unfold off
    exact ⟨(div_rem_unique J.2.1 rfl).1.symm,(div_rem_unique J.2.1 rfl).2.symm⟩
  have qb {j : Addr} (J : addrOK R b j) : off R b j/kappaVal R b=slot b j.j ∧
      off R b j%kappaVal R b=j.r := by
    unfold off
    exact ⟨(div_rem_unique J.2.1 rfl).1.symm,(div_rem_unique J.2.1 rfl).2.symm⟩
  have Ra := native_offset_comparison hR aA ea ξa xy aY
  have Rb := native_offset_comparison hR bA eb ζb xy' bY
  dsimp only at Ra Rb
  rw [(qa Xa).1,(qa Xa).2,(qa Ya).1,(qa Ya).2] at Ra
  rw [(qb Xb).1,(qb Xb).2,(qb Yb).1,(qb Yb).2] at Rb
  have x0 : off R a x=0 ↔ off R b x=0 := by
    rw [off_zero hR aA ea,off_zero hR bA eb]
    have S : slot a x.j=slot a (.small 0) ↔ slot b x.j=slot b (.small 0) :=
      slot_eq Xa.1 Xb.1 (admissible_epsilon ea).1.pos (admissible_epsilon eb).1.pos
    exact and_congr_left' S
  have js := slot_eq Xa.1 Xb.1 Ya.1 Yb.1
  have k0 : kIndex (0:O)=0 := by simpa using kIndex_nat 0
  have kyA := (lt_kappaVal_iff_kIndex_lt hR aA).1 Ya.2.1
  have kyB := (lt_kappaVal_iff_kIndex_lt hR bA).1 Yb.2.1
  have kY (j : y.j=.endpoint) : kIndex y.r=0 := by rw [Ya.2.2 j,k0]
  have Vr1 := row1_rebase ea eb
    (coordinate_ok Xa.1 (admissible_epsilon ea).1.pos)
    (coordinate_ok Xb.1 (admissible_epsilon eb).1.pos)
    (coordinate_ok Ya.1 kyA) (coordinate_ok Yb.1 kyB)
  rw [coordinate_value (fun _=>rfl),coordinate_value (fun _=>rfl),add_zero,
    coordinate_value kY,coordinate_value kY,add_zero] at Vr1
  have Vr2 := row2_rebase ea eb
    (coordinate_ok Xa.1 (admissible_epsilon ea).1.pos)
    (coordinate_ok Xb.1 (admissible_epsilon eb).1.pos)
    (coordinate_ok Ya.1 (admissible_epsilon ea).1.pos)
    (coordinate_ok Yb.1 (admissible_epsilon eb).1.pos)
  repeat rw [coordinate_value (fun _=>rfl),add_zero] at Vr2
  rw [Ra.1,Rb.1,Ra.2,Rb.2]
  by_cases z : off R a x=0
  · simp only [z,x0.1 z,if_pos]; exact ⟨trivial,trivial⟩
  · simp only [z,show ¬off R b x=0 from fun h=>z (x0.2 h),if_false]
    by_cases rz : x.r=0
    · simp only [rz,if_pos]
      exact ⟨Vr1,and_congr_right' Vr2⟩
    · simp only [rz,if_false]
      exact ⟨and_congr_left' js,and_congr_left' js⟩


theorem off_le_endpoint {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ea : (ω:O)^a=a) {x : Addr} (X : addrOK R a x) :
    off R a x≤kappaVal R a*(a+1) := by
  have ap := (native_kappa_gt_one hR aA ea).pos
  unfold off
  cases e : x.j with
  | small q =>
    have Q : q<a := by simpa only [e,slotOK] using X.1
    rw [slot]
    exact (DotWilkenBridgeCycleTransport.cell_order (s:=0) ap (Q.trans (lt_add_one a)) X.2.1).le.trans_eq (add_zero _)
  | moving =>
    rw [slot]
    exact (DotWilkenBridgeCycleTransport.cell_order (s:=0) ap (lt_add_one a) X.2.1).le.trans_eq (add_zero _)
  | endpoint =>
    rw [slot,X.2.2 e,add_zero]

theorem off_representation {R : Rows} (hR : presents (·≤2) false R)
    {a x : O} (aA : a<A) (ea : (ω:O)^a=a) (X : x≤kappaVal R a*(a+1)) :
    ∃ y : Addr, addrOK R a y ∧ off R a y=x := by
  let k := kappaVal R a
  let q := x/k
  let r := x%k
  have kp : 0<k := (native_kappa_gt_one hR aA ea).pos
  have rk : r<k := Ordinal.mod_lt _ kp.ne'
  have E : k*q+r=x := Ordinal.div_add_mod x k
  have Q : q≤a+1 := by
    by_contra! q'
    exact X.not_gt (((Ordinal.isNormal_mul_right kp).strictMono q').trans_le
      (show k*q≤x from le_self_add.trans_eq E))
  rcases lt_or_ge q a with qs|qs
  · let y : Addr := ⟨.small q,r⟩
    refine ⟨y,⟨qs,rk,?_⟩,E⟩
    intro H
    exact (Slot.noConfusion H)
  · rcases Q.eq_or_lt with qe|ql
    · have z : r=0 := by
        by_contra! N
        exact X.not_gt (qe ▸ ((lt_add_of_pos_right (k*q) (pos_iff_ne_zero.2 N)).trans_eq E))
      let y : Addr := ⟨.endpoint,r⟩
      refine ⟨y,⟨trivial,rk,fun _=>z⟩,?_⟩
      change k*(a+1)+r=x
      simpa only [qe] using E
    · have qe : q=a := (Order.lt_add_one_iff.1 ql).antisymm qs
      let y : Addr := ⟨.moving,r⟩
      refine ⟨y,⟨trivial,rk,?_⟩,?_⟩
      · intro H
        exact (Slot.noConfusion H)
      · change k*a+r=x
        simpa only [qe] using E

theorem finite_marked_window_transfer {R : Rows} (hR : presents (·≤2) false R)
    {a ξ : O} (aA : a<A) (ea : (ω:O)^a=a) (ξa : ξ≤muVal R a)
    (aBar : nuVal R a ξ+kappaVal R a*(a+1)∈blockJBar R a ξ)
    (D : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧
      ∃ ζ≤muVal R b, nuVal R b ζ+kappaVal R b*(b+1)∈blockJBar R b ζ)
    (Y : Finset O) (Yb : ∀ y∈Y, y≤kappaVal R a*(a+1)) (z : O) (za : z<a) :
    ∃ b ζ, z<b ∧ b<a ∧ (ω:O)^b=b ∧ ζ≤muVal R b ∧
      ∃ f : O→O, (∀ y∈Y, f y≤kappaVal R b*(b+1)) ∧
        ∀ x∈Y, ∀ y∈Y, x<y →
          f x<f y ∧
          (R 1 (nuVal R a ξ+x) (nuVal R a ξ+y) ↔ R 1 (nuVal R b ζ+f x) (nuVal R b ζ+f y)) ∧
          (R 2 (nuVal R a ξ+x) (nuVal R a ξ+y) ↔ R 2 (nuVal R b ζ+f x) (nuVal R b ζ+f y)) := by
  classical
  have Rep (x : O) (xY : x∈Y) := off_representation hR aA ea (Yb x xY)
  let c : O→Addr := fun x=>if H : x∈Y then (Rep x H).choose else ⟨.endpoint,0⟩
  have C (x : O) (xY : x∈Y) : addrOK R a (c x) ∧ off R a (c x)=x := by
    simp only [c,dif_pos xY]; exact (Rep x xY).choose_spec
  let base (x : O) : O := match (c x).j with | .small q=>q | _=>0
  let d (x : O) : O := max (base x) (kIndex (c x).r)
  have da (x : O) (xY : x∈Y) : d x<a := by
    refine max_lt ?_ ((lt_kappaVal_iff_kIndex_lt hR aA).1 (C x xY).1.2.1)
    have H := (C x xY).1.1
    unfold base
    cases e : (c x).j with
    | small q => simpa only [e,slotOK] using H
    | moving => exact (admissible_epsilon ea).1.pos
    | endpoint => exact (admissible_epsilon ea).1.pos
  let J := Y.image d
  let m := if H : J.Nonempty then J.max' H else 0
  have ma : m<a := by
    unfold m
    split_ifs with H
    · obtain ⟨x,xY,Q⟩ := Finset.mem_image.1 (Finset.max'_mem J H)
      rw [←Q]; exact da _ xY
    · exact (admissible_epsilon ea).1.pos
  have md (x : O) (xY : x∈Y) : d x≤m := by
    unfold m
    have hz : d x∈J := Finset.mem_image_of_mem _ xY
    split_ifs with H
    · exact Finset.le_max' J _ hz
    · exact (H ⟨_,hz⟩).elim
  obtain ⟨b,L,ba,eb,ζ,ζb,bBar⟩ := D (max z m) (max_lt za ma)
  have bA := ba.trans aA
  have mb := (le_max_right z m).trans_lt L
  have B (x : O) (xY : x∈Y) : addrOK R b (c x) := by
    have db := (md x xY).trans_lt mb
    refine ⟨?_,(lt_kappaVal_iff_kIndex_lt hR bA).2 ((le_max_right _ _).trans_lt db),(C x xY).1.2.2⟩
    have L : base x<b := (le_max_left _ _).trans_lt db
    unfold base at L
    cases e : (c x).j with
    | small q => simpa only [e,slotOK] using L
    | moving => simp only [e,slotOK]
    | endpoint => simp only [e,slotOK]
  let f := fun x=>off R b (c x)
  refine ⟨b,ζ,(le_max_left z m).trans_lt L,ba,eb,ζb,f,
    fun y yY=>off_le_endpoint hR bA eb (B y yY),?_⟩
  intro x xY y yY xy
  have X := C x xY
  have T := C y yY
  have o : off R a (c x)<off R a (c y) := by rwa [X.2,T.2]
  have Ayt : nuVal R a ξ+off R a (c y)∈blockJBar R a ξ :=
    bar_down aBar le_self_add ((add_le_add_iff_left _).2 (off_le_endpoint hR aA ea T.1))
  have Byt : nuVal R b ζ+off R b (c y)∈blockJBar R b ζ :=
    bar_down bBar le_self_add ((add_le_add_iff_left _).2 (off_le_endpoint hR bA eb (B y yY)))
  have K := marked_native_rebase hR aA bA ea eb ξa ζb X.1 (B x xY) T.1 (B y yY) o Ayt Byt
  rw [X.2,T.2] at K
  exact ⟨(off_lt hR aA bA ea eb X.1 (B x xY) T.1 (B y yY)).1 o,K⟩


theorem first_window_endpoint {R : Rows} (hR : presents (·≤2) false R) {a : O}
    (aA : a<A) (ea : (ω:O)^a=a) (H : a<muVal R a) :
    nuVal R a a+kappaVal R a*(a+1)=nuVal R a (a+1) := by
  have ap := (admissible_epsilon ea).1.pos
  have P := powerCap_image hR aA ea (ea.trans_lt H)
  rw [powerCap_at_base hR aA ea H,ea] at P
  rw [←add_zero (a*(a+1)),lift_mul_add ap,kappaVal_zero hR,add_zero] at P
  exact P

theorem first_window_final_edges {R : Rows} (hR : presents (·≤2) false R) {a : O}
    (aA : a<A) (ea : (ω:O)^a=a) (H : a<muVal R a) {x : Addr}
    (X : addrOK R a x) (xb : off R a x<kappaVal R a*(a+1)) :
    (R 1 (nuVal R a a+off R a x) (nuVal R a (a+1)) ↔
      off R a x=0 ∨ (slot a x.j=a ∧ x.r=0)) ∧
    ¬R 2 (nuVal R a a+off R a x) (nuVal R a (a+1)) := by
  let v := nuVal R a a
  let k := kappaVal R a
  let e := nuVal R a (a+1)
  let i := slot a x.j
  obtain ⟨a1,ai⟩ := admissible_epsilon ea
  have ap := a1.pos
  have kp := (native_kappa_gt_one hR aA ea).pos
  have ep : v+k*(a+1)=e := first_window_endpoint hR aA ea H
  have xi : i<a+1 := by
    by_contra! N
    exact xb.not_ge (((Ordinal.isNormal_mul_right kp).monotone N).trans le_self_add)
  have XE : v+off R a x<e := (add_lt_add_iff_left v).2 xb |>.trans_eq ep
  have nr2 : ¬ R 2 (v+off R a x) e := by
    have N := nuVal_mem_nuSet hR a1 aA ai (Order.add_one_le_of_lt H)
    exact N.2.2 _ XE
  refine ⟨?_,nr2⟩
  by_cases z : off R a x=0
  · have V := nuVal_mem_nuSet hR a1 aA ai H.le
    have A := isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aA ai V.1 V.2.1 V.2.2
    have eL := (nuVal_mem_nuSet hR a1 aA ai (Order.add_one_le_of_lt H)).1.2
    have rr : R 1 v e := (RnKappaIndex.laws hR).between A.1
      ((show v≤v+k*(a+1) from le_self_add).trans_eq ep) eL
    change (R 1 (v+off R a x) e) ↔ _
    rw [z,add_zero]; simp only [true_or]; exact iff_of_true rr trivial
  · by_cases s : x.r=0
    · have ihp : (0 : O) < i := by
        apply pos_iff_ne_zero.2
        intro iz
        apply z
        change k*i+x.r=0
        rw [iz,mul_zero,s,add_zero]
      have il : liftChart R a v (a*i)=v+off R a x := by
        rw [←add_zero (a*i),lift_mul_add ap,kappaVal_zero hR,add_zero]
        dsimp only [off,i,k]
        rw [s,add_zero]
      have L : liftChart R a v (a*(a+1))=e := by
        rw [←add_zero (a*(a+1)),lift_mul_add ap,kappaVal_zero hR,add_zero]
        exact ep
      obtain ⟨b,bE,B,_⟩ := nonterminal_closed_boundary hR aA ea H (mul_pos ap ihp)
        (il.trans_lt XE)
      have eq : b=a*(a+1) := (chart_strictMono hR aA ea).injective (bE.trans L.symm)
      rw [eq,il] at B
      simp only [z,false_or,s,and_true]
      rw [←B]
      constructor
      · intro rr
        by_contra! N
        have la : i<a := (Order.lt_add_one_iff.1 xi).lt_of_ne N
        exact small_no_cross ea (q:=i) (r:=0) (s:=a) la ap (by
          rw [add_zero,←mul_add_one]; exact rr)
      · intro rr
        change i=a at rr
        rw [rr,mul_add_one]
        exact (first_cycle_critical_reach ea).2 le_rfl
    · have D : k∣v+k*i := dvd_add (nuVal_mem_nuSet hR a1 aA ai H.le).2.1 (dvd_mul_right _ _)
      obtain ⟨q,Q⟩ := D
      have Lt : v+k*i+k≤e := by
        rw [add_assoc,←mul_add_one,←ep]
        exact (add_le_add_iff_left _).2 ((Ordinal.isNormal_mul_right kp).monotone (Order.add_one_le_of_lt xi))
      have Xlt : v+k*i+x.r≤v+k*i+k := (add_le_add_iff_left _).2 X.2.1.le
      have W := smallInterval_recurrence hR a1 aA ai q x.r k (pos_iff_ne_zero.2 s) X.2.1.le le_rfl
      have N : ¬R 1 (v+off R a x) e := by
        intro r
        have rr : R 1 (v+k*i+x.r) (v+k*i+k) :=
          (RnKappaIndex.laws hR).between (by simpa only [off,add_assoc,i,k] using r) Xlt Lt
        rw [Q] at rr
        exact (kappaVal_spec hR aA).1 x.r X.2.1 (W.1.1 rr)
      exact iff_of_false N (by simp only [z,s,false_or,and_false,not_false_eq_true])


theorem off_at_endpoint {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ea : (ω:O)^a=a) {x : Addr} (X : addrOK R a x) :
    off R a x=kappaVal R a*(a+1) ↔ x.j=.endpoint := by
  have kp := (native_kappa_gt_one hR aA ea).pos
  constructor
  · intro T
    by_contra! Z
    have L : slot a x.j<a+1 := by
      cases e : x.j with
      | small q =>
        have qa : q<a := by simpa only [e,slotOK] using X.1
        exact qa.trans (lt_add_one a)
      | moving => exact lt_add_one a
      | endpoint => exact (Z e).elim
    exact ((DotWilkenBridgeCycleTransport.cell_order (s:=0) kp L X.2.1).trans_eq (add_zero _)).ne T
  · intro E
    unfold off
    rw [E,slot,X.2.2 E,add_zero]

theorem marked_native_closed_rebase {R : Rows} (hR : presents (·≤2) false R)
    {a b : O} (aA : a<A) (bA : b<A) (ea : (ω:O)^a=a) (eb : (ω:O)^b=b)
    (Aμ : a<muVal R a) (Bμ : b<muVal R b) {x y : Addr}
    (Xa : addrOK R a x) (Xb : addrOK R b x) (Ya : addrOK R a y) (Yb : addrOK R b y)
    (xy : off R a x<off R a y) :
    (R 1 (nuVal R a a+off R a x) (nuVal R a a+off R a y) ↔
      R 1 (nuVal R b b+off R b x) (nuVal R b b+off R b y)) ∧
    (R 2 (nuVal R a a+off R a x) (nuVal R a a+off R a y) ↔
      R 2 (nuVal R b b+off R b x) (nuVal R b b+off R b y)) := by
  have tA := off_le_endpoint hR aA ea Ya
  have tB := off_le_endpoint hR bA eb Yb
  have xy' := (off_lt hR aA bA ea eb Xa Xb Ya Yb).1 xy
  have E := off_at_endpoint hR aA ea Ya
  have F := off_at_endpoint hR bA eb Yb
  have pA := first_window_endpoint hR aA ea Aμ
  have pB := first_window_endpoint hR bA eb Bμ
  rcases tA.eq_or_lt with r | l
  · have w := F.2 (E.1 r)
    have U := first_window_final_edges hR aA ea Aμ Xa (xy.trans_eq r)
    have V := first_window_final_edges hR bA eb Bμ Xb (xy'.trans_eq w)
    rw [r,w,pA,pB,U.1,V.1]
    have z : off R a x=0 ↔ off R b x=0 := by
      rw [off_zero hR aA ea,off_zero hR bA eb]
      exact and_congr_left' (slot_eq (j:=.small 0) Xa.1 Xb.1 ((admissible_epsilon ea).1.pos)
        ((admissible_epsilon eb).1.pos))
    have m : slot a x.j=a ↔ slot b x.j=b :=
      slot_eq (j:=.moving) Xa.1 Xb.1 trivial trivial
    exact ⟨or_congr z (and_congr_left' m),iff_of_false U.2 V.2⟩
  · have lb := tB.lt_of_ne (fun r=>l.ne (E.2 (F.1 r)))
    have aBar : nuVal R a a+off R a y∈blockJBar R a a := by
      unfold blockJBar
      rw [if_pos Aμ]
      exact ⟨le_self_add,((add_lt_add_iff_left _).2 l).trans_eq pA⟩
    have bBar : nuVal R b b+off R b y∈blockJBar R b b := by
      unfold blockJBar
      rw [if_pos Bμ]
      exact ⟨le_self_add,((add_lt_add_iff_left _).2 lb).trans_eq pB⟩
    exact marked_native_rebase hR aA bA ea eb Aμ.le Bμ.le Xa Xb Ya Yb xy aBar bBar

/-- Every finite subset of a closed first-crossing window can use
a single smaller donor. The base-sensitive markers move, while
all genuine ordinal residues are kept. -/
theorem finite_closed_first_crossing_transfer {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ea : (ω:O)^a=a) (Ha : a<muVal R a)
    (D : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ b<muVal R b)
    (Y : Finset O) (Yb : ∀ y∈Y, y≤kappaVal R a*(a+1)) (z : O) (za : z<a) :
    ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ b<muVal R b ∧
      ∃ f : O→O, (∀ y∈Y, f y≤kappaVal R b*(b+1)) ∧
        ∀ x∈Y, ∀ y∈Y, x<y →
          f x<f y ∧
          (R 1 (nuVal R a a+x) (nuVal R a a+y) ↔ R 1 (nuVal R b b+f x) (nuVal R b b+f y)) ∧
          (R 2 (nuVal R a a+x) (nuVal R a a+y) ↔ R 2 (nuVal R b b+f x) (nuVal R b b+f y)) := by
  classical
  have Rep (x : O) (xY : x∈Y) := off_representation hR aA ea (Yb x xY)
  let c : O→Addr := fun x=>if H : x∈Y then (Rep x H).choose else ⟨.endpoint,0⟩
  have C (x : O) (xY : x∈Y) : addrOK R a (c x) ∧ off R a (c x)=x := by
    simp only [c,dif_pos xY]; exact (Rep x xY).choose_spec
  let base (x : O) : O := match (c x).j with | .small q=>q | _=>0
  let d (x : O) : O := max (base x) (kIndex (c x).r)
  have da (x : O) (xY : x∈Y) : d x<a := by
    refine max_lt ?_ ((lt_kappaVal_iff_kIndex_lt hR aA).1 (C x xY).1.2.1)
    have H := (C x xY).1.1
    unfold base
    cases e : (c x).j with
    | small q => simpa only [e,slotOK] using H
    | moving => exact (admissible_epsilon ea).1.pos
    | endpoint => exact (admissible_epsilon ea).1.pos
  let J := Y.image d
  let m := if H : J.Nonempty then J.max' H else 0
  have ma : m<a := by
    unfold m
    split_ifs with H
    · obtain ⟨x,xY,Q⟩ := Finset.mem_image.1 (Finset.max'_mem J H)
      rw [←Q]; exact da _ xY
    · exact (admissible_epsilon ea).1.pos
  have md (x : O) (xY : x∈Y) : d x≤m := by
    unfold m
    have hz : d x∈J := Finset.mem_image_of_mem _ xY
    split_ifs with H
    · exact Finset.le_max' J _ hz
    · exact (H ⟨_,hz⟩).elim
  obtain ⟨b,L,ba,eb,Hb⟩ := D (max z m) (max_lt za ma)
  have bA := ba.trans aA
  have mb := (le_max_right z m).trans_lt L
  have B (x : O) (xY : x∈Y) : addrOK R b (c x) := by
    have db := (md x xY).trans_lt mb
    refine ⟨?_,(lt_kappaVal_iff_kIndex_lt hR bA).2 ((le_max_right _ _).trans_lt db),(C x xY).1.2.2⟩
    have L : base x<b := (le_max_left _ _).trans_lt db
    unfold base at L
    cases e : (c x).j with
    | small q => simpa only [e,slotOK] using L
    | moving => simp only [e,slotOK]
    | endpoint => simp only [e,slotOK]
  let f := fun x=>off R b (c x)
  refine ⟨b,(le_max_left z m).trans_lt L,ba,eb,Hb,f,
    fun y yY=>off_le_endpoint hR bA eb (B y yY),?_⟩
  intro x xY y yY xy
  have X := C x xY
  have T := C y yY
  have o : off R a (c x)<off R a (c y) := by rwa [X.2,T.2]
  have K := marked_native_closed_rebase hR aA bA ea eb Ha Hb X.1 (B x xY) T.1 (B y yY) o
  rw [X.2,T.2] at K
  exact ⟨(off_lt hR aA bA ea eb X.1 (B x xY) T.1 (B y yY)).1 o,K⟩

#print axioms marked_native_rebase
#print axioms first_window_final_edges
#print axioms finite_closed_first_crossing_transfer
end
end LogicUnity.CrossRepo.DotWilkenBridgeMarkedRebase
