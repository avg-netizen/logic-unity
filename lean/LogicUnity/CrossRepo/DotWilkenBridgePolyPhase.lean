import LogicUnity.CrossRepo.DotWilkenBridgePhaseDerivative

namespace LogicUnity.CrossRepo.DotWilkenBridgePolyPhase
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeHigherPhaseBar (width_of_folded_power logend_lt_of_lt)
open DotWilkenBridgeRepeatingCriticalTransport (GridMark gridOK gridIndex)
open DotWilkenBridgeMarkedRebase (Slot)
noncomputable section
set_option maxHeartbeats 1350000

def scale (a : O) : ℕ→O
  | 0=>1
  | n+1=>a*scale a n

def phase (a : O) (m : ℕ) (η : O) : O := scale a m*(ω:O)^η

theorem phase_succ (a : O) (m : ℕ) (η : O) : phase a (m+1) η=a*phase a m η :=
  mul_assoc a (scale a m) ((ω:O)^η)

theorem nat_one_add (m : ℕ) : (1:O)+(m:O)=(m:O)+1 := by
  rw [←Nat.cast_one,←Nat.cast_add,←Nat.cast_add,Nat.add_comm]

theorem coeff_succ (a : O) (m : ℕ) : a+a*(m:O)=a*((m+1:ℕ):O) := by
  calc
    a+a*(m:O)=a*1+a*(m:O) := by rw [mul_one]
    _ = a*(1+(m:O)) := (mul_add _ _ _).symm
    _ = a*((m+1:ℕ):O) := by rw [nat_one_add,Nat.cast_succ]

theorem phase_power {a : O} (E : (ω:O)^a=a) (m : ℕ) (η : O) :
    phase a m η=(ω:O)^(a*(m:O)+η) := by
  induction m with
  | zero => simp [phase,scale]
  | succ m IH =>
    rw [phase_succ,IH]
    calc
      a*(ω:O)^(a*(m:O)+η) = (ω:O)^a*(ω:O)^(a*(m:O)+η) := by rw [E]
      _ = (ω:O)^(a*((m+1:ℕ):O)+η) := by rw [←opow_add,←add_assoc,coeff_succ]

theorem scale_power {a : O} (E : (ω:O)^a=a) (m : ℕ) :
    scale a m=a^((m:ℕ):O) := by
  have H := phase_power E m 0
  simpa only [phase,opow_zero,mul_one,add_zero,opow_mul,E] using H

theorem exponent_lt_corridor {a η : O} (E : (ω:O)^a=a) (m : ℕ) (N : η<a) :
    a*(m:O)+η<a*ω := by
  have K : a*(m:O)+η<a*((m+1:ℕ):O) := by
    rw [Nat.cast_succ,mul_add_one]
    exact (add_lt_add_iff_left _).2 N
  exact K.trans_le (mul_le_mul_right (natCast_lt_omega0 (m+1)).le a)

inductive Poly : ℕ→Type 1
  | lead (q : O) : Poly 0
  | push {m : ℕ} (p : Poly m) (r : O) : Poly (m+1)

def val (a : O) : ∀ {m : ℕ}, Poly m → O
  | _, .lead q=>q
  | _, .push p r=>a*val a p+r

def ok (a η : O) : ∀ {m : ℕ}, Poly m→Prop
  | _, .lead q=>q<(ω:O)^η
  | _, .push p r=>ok a η p ∧ r<a

def weight : ∀ {m : ℕ}, Poly m→O
  | _, .lead _=>0
  | _, .push p r=>max (weight p) r

theorem weight_lt {a η : O} (p : 0<a) {m : ℕ} {t : Poly m} (T : ok a η t) :
    weight t<a := by
  induction t with
  | lead q => exact p
  | push t r ih => exact max_lt (ih T.1) T.2

theorem ok_of_weight {a b η : O} {m : ℕ} {t : Poly m} (A : ok a η t) (B : weight t<b) :
    ok b η t := by
  induction t with
  | lead q => exact A
  | push t r ih => exact ⟨ih A.1 ((le_max_left _ _).trans_lt B),(le_max_right _ _).trans_lt B⟩

theorem val_lt_phase {a η : O} (p : 0<a) {m : ℕ} {t : Poly m} (T : ok a η t) :
    val a t<phase a m η := by
  induction t with
  | lead q => simpa only [phase,scale,one_mul,val,ok] using T
  | @push m t r ih =>
    rw [phase_succ]
    exact (DotWilkenBridgeCycleTransport.cell_order (s:=0) p (ih T.1) T.2).trans_eq (add_zero _)

theorem poly_encode {a η x : O} (p : 0<a) (m : ℕ) (X : x<phase a m η) :
    ∃ t : Poly m, ok a η t ∧ val a t=x := by
  induction m generalizing x with
  | zero => refine ⟨.lead x,?_,rfl⟩; simpa only [phase,scale,one_mul,ok] using X
  | succ m ih =>
    rw [phase_succ] at X
    obtain ⟨t,T,V⟩ := ih ((Ordinal.lt_mul_iff_div_lt p.ne').1 X)
    refine ⟨.push t (x%a),⟨T,Ordinal.mod_lt _ p.ne'⟩,?_⟩
    change a*val a t+x%a=x
    rw [V,Ordinal.div_add_mod]

theorem val_order_rebase {a b η : O} (ap : 0<a) (bp : 0<b) {m : ℕ} :
    ∀ {x y : Poly m}, ok a η x → ok b η x → ok a η y → ok b η y →
      (val a x<val a y ↔ val b x<val b y) := by
  induction m with
  | zero =>
    intro x y _ _ _ _
    cases x
    cases y
    rfl
  | succ m ih =>
    intro x y Xa Xb Ya Yb
    cases x with
    | push x r =>
      cases y with
      | push y s =>
        change a*val a x+r<a*val a y+s ↔ b*val b x+r<b*val b y+s
        have A := ih Xa.1 Xb.1 Ya.1 Yb.1
        have B := ih Ya.1 Yb.1 Xa.1 Xb.1
        rcases lt_trichotomy (val a x) (val a y) with lt|eq|lt
        · exact iff_of_true (DotWilkenBridgeCycleTransport.cell_order ap lt Xa.2)
            (DotWilkenBridgeCycleTransport.cell_order bp (A.1 lt) Xb.2)
        · have E : val b x=val b y := le_antisymm
            (not_lt.1 (fun h=>eq.not_gt (B.2 h))) (not_lt.1 (fun h=>eq.not_lt (A.2 h)))
          rw [eq,E,add_lt_add_iff_left,add_lt_add_iff_left]
        · exact iff_of_false (DotWilkenBridgeCycleTransport.cell_order ap lt Ya.2).not_gt
            (DotWilkenBridgeCycleTransport.cell_order bp (B.1 lt) Yb.2).not_gt

theorem val_inj {a η : O} {m : ℕ} {x y : Poly m} (X : ok a η x) (Y : ok a η y)
    (E : val a x=val a y) : x=y := by
  induction m with
  | zero =>
    cases x with
    | lead p =>
      cases y with
      | lead q =>
        change p=q at E
        subst q
        rfl
  | succ m ih =>
    cases x with
    | push x r =>
      cases y with
      | push y s =>
        change a*val a x+r=a*val a y+s at E
        have P := RnCarlson2016Part1Sec2.div_rem_unique X.2 (rfl : a*val a x+r=a*val a x+r)
        have Q := RnCarlson2016Part1Sec2.div_rem_unique Y.2 E
        have e : x=y := ih X.1 Y.1 (P.1.trans Q.1.symm)
        have r' : r=s := P.2.trans Q.2.symm
        subst y
        subst s
        rfl

def last : ∀ {m : ℕ}, Poly m→Option (ℕ×O)
  | _, .lead q=>if q=0 then none else some (0,logend q)
  | _, .push p r=>if r=0 then (last p).map (fun (j,d)=>(j+1,d)) else some (0,logend r)

theorem coeff_in_corridor {a d : O} (E : (ω:O)^a=a) (m : ℕ) (P : d<a) :
    a*(m:O)+d<a*ω := exponent_lt_corridor E m P

theorem last_spec {a η : O} (E : (ω:O)^a=a) (ηa : η<a) {m : ℕ} {p : Poly m} (P : ok a η p) :
    match last p with
    | none => val a p=0
    | some (j,d) => j≤m ∧ d<a ∧ ∃ s : O,val a p=s+(ω:O)^(a*(j:O)+d) := by
  have ap := (admissible_epsilon E).1.pos
  induction p with
  | lead q =>
    by_cases z : q=0
    · simpa only [last,if_pos z,val] using z
    · simp only [last,if_neg z]
      have Q : q<a := P.trans (((opow_lt_opow_iff_right one_lt_omega0).2 ηa).trans_eq E)
      refine ⟨le_rfl,logend_lt_of_lt Q ap,(lastSplit q).1,?_⟩
      simp only [val,Nat.cast_zero,mul_zero,zero_add,opow_logend z]
      exact (lastSplit_spec z).1
  | @push m p r ih =>
    by_cases z : r=0
    · simp only [last,if_pos z]
      have X := ih P.1
      cases h : last p with
      | none =>
        simp only [h] at X
        simp only [Option.map_none,val,z,X,mul_zero,add_zero]
      | some q =>
        obtain ⟨j,d⟩ := q
        simp only [h] at X
        obtain ⟨jm,da,s,Y⟩ := X
        simp only [Option.map_some]
        refine ⟨Nat.succ_le_succ jm,da,a*s,?_⟩
        change a*val a p+r=a*s+(ω:O)^(a*((j+1:ℕ):O)+d)
        rw [z,add_zero,Y,mul_add]
        have K : a*(ω:O)^(a*(j:O)+d)=(ω:O)^(a*((j+1:ℕ):O)+d) := by
          calc
            a*(ω:O)^(a*(j:O)+d)=(ω:O)^a*(ω:O)^(a*(j:O)+d) := by rw [E]
            _ = _ := by rw [←opow_add,←add_assoc,coeff_succ]
        rw [K]
    · simp only [last,if_neg z]
      refine ⟨Nat.zero_le _,logend_lt_of_lt P.2 ap,a*val a p+(lastSplit r).1,?_⟩
      simp only [val,Nat.cast_zero,mul_zero,zero_add,opow_logend z,add_assoc]
      exact congrArg (a*val a p+·) (lastSplit_spec z).1

theorem stage_mark_ok {a η : O} (_E : (ω:O)^a=a) (N : η<a) (m : ℕ) :
    gridOK a ⟨m,.small (η-1)⟩ := ⟨(Ordinal.sub_le_self _ _).trans_lt N,fun h=>Slot.noConfusion h⟩

theorem stage_mark_value {a η : O} (E : (ω:O)^a=a) (P : 0<η) {m : ℕ}
    (M : 0<m) : gridIndex a ⟨m,.small (η-1)⟩=a*(m:O)+η := by
  have a1 := (admissible_epsilon E).1
  have h1 := (admissible_epsilon E).2.2 1 a1
  have tail (n : ℕ) : (a+1)*((n+1:ℕ):O)=a*((n+1:ℕ):O)+1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Nat.cast_succ,mul_add_one] at ih ⊢
      rw [ih,add_assoc,show (1:O)+(a+1)=a+1 by rw [←add_assoc,h1],←add_assoc]
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero M.ne'
  subst m
  change (a+1)*((n+1:ℕ):O)+(η-1)=_
  rw [tail,add_assoc,Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.2 P)]


def cap {m : ℕ} (p : Poly m) : GridMark :=
  match last p with
  | none => ⟨0,.small 1⟩
  | some (j,d) =>
    if j=0 then ⟨0,.small (d+1)⟩ else ⟨j,.small ((d+1)-1)⟩

theorem cap_admitted {a η : O} (E : (ω:O)^a=a) (N : η<a)
    {m : ℕ} {p : Poly m} (P : ok a η p) : gridOK a (cap p) := by
  have S := last_spec E N P
  unfold cap
  cases k : last p with
  | none => exact ⟨(admissible_epsilon E).1,fun h=>Slot.noConfusion h⟩
  | some x =>
    obtain ⟨j,d⟩ := x
    simp only [k] at S
    have lim := NativeMuFirstLevel.eps_limit E (admissible_epsilon E).1.pos
    change gridOK a (if j=0 then ⟨0,.small (d+1)⟩ else ⟨j,.small ((d+1)-1)⟩)
    split_ifs with z
    · exact ⟨lim.add_one_lt S.2.1,fun h=>Slot.noConfusion h⟩
    · exact stage_mark_ok E (lim.add_one_lt S.2.1) j

theorem cap_index_exact {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (aA : a<A) (E : (ω:O)^a=a) (N : η<a) {m : ℕ} (H : phase a m η≤muVal R a)
    {p : Poly m} (P : ok a η p) :
    nuVal R a (val a p)+kappaVal R a*gridIndex a (cap p)=nuVal R a (val a p+1) := by
  have ap := (admissible_epsilon E).1.pos
  have F := (val_lt_phase ap P).trans_le H
  have I := nuWidth_endpoint hR aA E F
  have K := last_spec E N P
  unfold cap
  cases e : last p with
  | none =>
    simp only [e] at K
    rw [K,NativeMuFirstLevel.nuWidth_zero hR aA E] at I
    simpa only [gridIndex,DotWilkenBridgeMarkedRebase.slot,Nat.cast_zero,mul_zero,zero_add,mul_one,K] using I
  | some x =>
    obtain ⟨j,d⟩ := x
    simp only [e] at K
    obtain ⟨_,da,s,T⟩ := K
    let t := a*(j:O)+d
    have L : (ω:O)^t<muVal R a := (T.symm ▸ le_add_self).trans_lt F
    have W := width_of_folded_power hR aA E (coeff_in_corridor E j da) L
    rw [T,nuWidth_shift hR aA E (opow_pos t omega0_pos) (T ▸ F),W] at I
    have Q : gridIndex a (if j=0 then ⟨0,.small (d+1)⟩ else ⟨j,.small ((d+1)-1)⟩)=t+1 := by
      by_cases z : j=0
      · simp only [z,if_pos,Nat.cast_zero,mul_zero,zero_add,t,gridIndex,DotWilkenBridgeMarkedRebase.slot]
      · rw [if_neg z,stage_mark_value E (lt_add_one d).pos (Nat.pos_of_ne_zero z)]
        exact (add_assoc _ _ _).symm
    rw [Q,T]
    exact I

#print axioms phase_power
#print axioms poly_encode
#print axioms val_order_rebase
#print axioms last_spec
#print axioms stage_mark_value
#print axioms cap_index_exact
end
end LogicUnity.CrossRepo.DotWilkenBridgePolyPhase
