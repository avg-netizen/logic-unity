import LogicUnity.CrossRepo.DotWilkenBridgePolyPhase

namespace LogicUnity.CrossRepo.DotWilkenBridgePolyAssembly
open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaIndex (laws)
open RnCarlsonRecurrence (CompI)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeRepeatingCriticalTransport (GridMark gridOK gridIndex gridIndex_lt_corridor)
open DotWilkenBridgeNativeRepeating DotWilkenBridgePolyPhase DotWilkenBridgeBarAssembly
open RnSerialCalibration (rows2_rows1)
noncomputable section
set_option maxHeartbeats 1450000

def zeroPoly : (m : ℕ)→Poly m
  | 0=>.lead 0
  | m+1=>.push (zeroPoly m) 0

structure Datum (m : ℕ) where
  u : Poly m
  x : RepeatAddr

variable {m : ℕ}

def point (R : Rows) (a : O) (d : Datum m) : O :=
  nuVal R a (val a d.u)+repeatOff R a d.x

def rawOK (R : Rows) (a η : O) (d : Datum m) : Prop :=
  ok a η d.u ∧ repeatOK R a d.x

def inBar (R : Rows) (a : O) (d : Datum m) : Prop :=
  repeatOff R a d.x<kappaVal R a*gridIndex a (cap d.u)

theorem inBar_rebase {R : Rows} (hR : presents (·≤2) false R)
    {a b η : O} (aA : a<A) (bA : b<A) (E : (ω:O)^a=a) (F : (ω:O)^b=b)
    (ηa : η<a) (ηb : η<b) {d : Datum m} (Da : rawOK R a η d) (Db : rawOK R b η d) :
    inBar R a d ↔ inBar R b d := by
  let s : RepeatAddr := ⟨cap d.u,0⟩
  have sa : repeatOK R a s := ⟨cap_admitted E ηa Da.1,(native_kappa_gt_one hR aA E).pos⟩
  have sb : repeatOK R b s := ⟨cap_admitted F ηb Db.1,(native_kappa_gt_one hR bA F).pos⟩
  simpa only [inBar,repeatOff,s,add_zero] using repeat_off_lt hR aA bA E F Da.2 Db.2 sa sb

theorem phase_point_bar {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (aA : a<A) (E : (ω:O)^a=a) (ηa : η<a) (Ha : phase a m η≤muVal R a)
    {d : Datum m} (Da : rawOK R a η d) (inA : inBar R a d) :
    val a d.u<muVal R a ∧ point R a d∈blockJBar R a (val a d.u) := by
  have M := (val_lt_phase (admissible_epsilon E).1.pos Da.1).trans_le Ha
  refine ⟨M,?_⟩
  unfold blockJBar
  rw [if_pos M]
  exact ⟨le_self_add,((add_lt_add_iff_left _).2 inA).trans_eq (cap_index_exact hR aA E ηa Ha Da.1)⟩

theorem phase_gate_rebase {R : Rows} (hR : presents (·≤2) false R)
    {a b η : O} (aA : a<A) (bA : b<A) (E : (ω:O)^a=a) (F : (ω:O)^b=b)
    (ηa : η<a) (ηb : η<b) (Ha : phase a m η≤muVal R a) (Hb : phase b m η≤muVal R b)
    {d : Datum m} (Da : rawOK R a η d) (Db : rawOK R b η d) (inA : inBar R a d) :
    R 1 (point R a d) (nuVal R a (val a d.u+1)) ↔
      R 1 (point R b d) (nuVal R b (val b d.u+1)) := by
  have ap := (native_kappa_gt_one hR aA E).pos
  have al : gridIndex a d.x.g<gridIndex a (cap d.u) := by
    by_contra! H
    exact inA.not_ge (((Ordinal.isNormal_mul_right ap).monotone H).trans le_self_add)
  have inB := (inBar_rebase hR aA bA E F ηa ηb Da Db).1 inA
  exact repeating_gate_rebase hR aA bA E F
    (phase_point_bar hR aA E ηa Ha Da inA).1 (phase_point_bar hR bA F ηb Hb Db inB).1
    (cap_admitted E ηa Da.1) (cap_admitted F ηb Db.1)
    (cap_index_exact hR aA E ηa Ha Da.1) (cap_index_exact hR bA F ηb Hb Db.1) Da.2 Db.2 al

theorem phase_point_pair_rebase {R : Rows} (hR : presents (·≤2) false R)
    {a b η : O} (aA : a<A) (bA : b<A) (ea : (ω:O)^a=a) (eb : (ω:O)^b=b)
    (ηa : η<a) (ηb : η<b) (Ha : phase a m η≤muVal R a) (Hb : phase b m η≤muVal R b)
    {d f : Datum m} (Da : rawOK R a η d) (Db : rawOK R b η d) (Fa : rawOK R a η f) (Fb : rawOK R b η f)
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
  rcases lt_trichotomy (val a d.u) (val a f.u) with l|eq|l
  · exact (distinct_bar_pair_rebase hR aA bA ea eb l
      ((val_order_rebase ap bp Da.1 Db.1 Fa.1 Fb.1).1 l)
      fA.1.le fB.1.le dA.2 fA.2 dB.2 fB.2
      (phase_gate_rebase hR aA bA ea eb ηa ηb Ha Hb Da Db D)).2
  · have Q := val_inj Da.1 Fa.1 eq
    have js : val b d.u=val b f.u := congrArg (val b) Q
    have later : repeatOff R a d.x<repeatOff R a f.x := by
      apply (add_lt_add_iff_left (nuVal R a (val a f.u))).1
      unfold point at df
      simpa only [eq] using df
    have lb := (repeat_off_lt hR aA bA ea eb Da.2 Db.2 Fa.2 Fb.2).1 later
    simp only [point,eq,js]
    exact ⟨(add_lt_add_iff_left _).2 lb,
      native_repeating_rebase hR aA bA ea eb fA.1.le fB.1.le Da.2 Db.2 Fa.2 Fb.2 later fA.2 fB.2⟩
  · have J := distinct_bar_pair_rebase hR aA bA ea eb l
      ((val_order_rebase ap bp Fa.1 Fb.1 Da.1 Db.1).1 l)
      dA.1.le dB.1.le fA.2 dA.2 fB.2 dB.2
      (phase_gate_rebase hR aA bA ea eb ηa ηb Ha Hb Fa Fb F)
    exact (df.not_gt J.1).elim

theorem phase_datum_repr {R : Rows} (hR : presents (·≤2) false R)
    {a η x : O} (aA : a<A) (ea : (ω:O)^a=a) (ηa : η<a) (Ha : phase a m η≤muVal R a)
    (lower : kappaVal R a≤x) (upper : x<nuVal R a (phase a m η)) :
    ∃ d : Datum m, rawOK R a η d ∧ inBar R a d ∧ point R a d=x := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ea
  have mem : x∈CompI R a := ⟨lower,upper.le.trans (nuVal_mem_nuSet hR a1 aA ai Ha).1.2⟩
  obtain ⟨ξ,H,B⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 mem
  have ξa : ξ<phase a m η := by
    by_contra! L
    have J := (nuVal_le_nuVal_iff hR a1 aA ai Ha H).2 L
    exact upper.not_ge (J.trans (bar_left B))
  obtain ⟨u,ua,U⟩ := poly_encode a1.pos m ξa
  have ex : nuVal R a ξ+(x-nuVal R a ξ)=x := Ordinal.add_sub_cancel_of_le (bar_left B)
  have Y := cap_index_exact hR aA ea ηa Ha ua
  rw [U] at Y
  have J : x<nuVal R a (ξ+1) := by
    unfold blockJBar at B
    rw [if_pos (ξa.trans_le Ha)] at B
    exact B.2
  have L : x-nuVal R a ξ<kappaVal R a*gridIndex a (cap u) :=
    (add_lt_add_iff_left _).1 (ex.trans_lt (J.trans_eq Y.symm))
  have Q := gridIndex_lt_corridor ea (cap_admitted ea ηa ua)
  have Q' := (Ordinal.isNormal_mul_right (native_kappa_gt_one hR aA ea).pos).strictMono Q
  obtain ⟨d,D,de⟩ := repeat_off_encode hR aA ea (L.trans Q')
  refine ⟨⟨u,d⟩,⟨ua,D⟩,?_,?_⟩
  · unfold inBar
    change repeatOff R a d<kappaVal R a*gridIndex a (cap u)
    rwa [de]
  · unfold point
    change nuVal R a (val a u)+repeatOff R a d=x
    rw [U,de,ex]

theorem cofinal_poly_phase_transfer_where {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (aA : a<A) (ea : (ω:O)^a=a) (ηa : η<a) (Ha : phase a m η≤muVal R a)
    (P : O→Prop) (D : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ phase b m η≤muVal R b ∧ P b)
    (Y : Finset O) (Yb : ∀ y∈Y,kappaVal R a≤y ∧ y<nuVal R a (phase a m η)) (z : O) (za : z<a) :
    ∃ b, z<b ∧ b<a ∧ η<b ∧ (ω:O)^b=b ∧ phase b m η≤muVal R b ∧ P b ∧
      ∃ f : O→O, RnCarlsonIncompressible.IsIsoOn R Y f ∧
        (∀ y∈Y, kappaVal R b≤f y ∧ f y<nuVal R b (phase b m η)) ∧
        (∀ y∈Y, R 1 y (nuVal R a (phase a m η)) ↔ R 1 (f y) (nuVal R b (phase b m η))) ∧
        (∀ y∈Y, ∀ u : O, nuVal R a (phase a m η)≤u → ¬R 2 y u) ∧
        (∀ y∈Y, ∀ u : O, nuVal R b (phase b m η)≤u → ¬R 2 (f y) u) := by
  classical
  let default : (Datum m) := ⟨zeroPoly m,⟨⟨0,.small 0⟩,0⟩⟩
  have Rep (y : O) (yY : y∈Y) := phase_datum_repr hR aA ea ηa Ha (Yb y yY).1 (Yb y yY).2
  let d := fun y : O=>if P : y∈Y then (Rep y P).choose else default
  have C (y : O) (yY : y∈Y) : rawOK R a η (d y) ∧ inBar R a (d y) ∧ point R a (d y)=y := by
    simp only [d,dif_pos yY]; exact (Rep y yY).choose_spec
  let inner (y : O) : O := match (d y).x.g.j with | .small q=>q | _=>0
  let J := fun y=>max (weight (d y).u) (max (inner y) (kIndex (d y).x.r))
  have p := (admissible_epsilon ea).1.pos
  have JA (y : O) (yY : y∈Y) : J y<a := by
    have A := (C y yY).1
    refine max_lt (weight_lt p A.1) (max_lt ?_ ((lt_kappaVal_iff_kIndex_lt hR aA).1 A.2.2))
    have G := A.2.1.1
    unfold inner
    cases e : (d y).x.g.j with
    | small q => simpa only [e,DotWilkenBridgeMarkedRebase.slotOK] using G
    | moving => exact p
    | endpoint => exact p
  let U := Y.image J
  let mx := if N : U.Nonempty then U.max' N else 0
  have ma : mx<a := by
    unfold mx
    split_ifs with N
    · obtain ⟨y,yY,T⟩ := Finset.mem_image.1 (Finset.max'_mem U N)
      rw [←T]; exact JA y yY
    · exact p
  obtain ⟨b,L,ba,eb,Hb,Pb⟩ := D (max z (max mx η)) (max_lt za (max_lt ma ηa))
  have ηb := (le_max_right mx η).trans_lt ((le_max_right z _).trans_lt L)
  have bA := ba.trans aA
  have Jb (y : O) (yY : y∈Y) : J y<b := by
    have e : J y∈U := Finset.mem_image_of_mem _ yY
    have le : J y≤mx := by
      unfold mx
      split_ifs with N
      · exact Finset.le_max' U _ e
      · exact (N ⟨_,e⟩).elim
    exact le.trans_lt ((le_max_left mx η).trans_lt ((le_max_right z _).trans_lt L))
  have B (y : O) (yY : y∈Y) : rawOK R b η (d y) := by
    have T := Jb y yY
    have P : max (inner y) (kIndex (d y).x.r)<b := (le_max_right _ _).trans_lt T
    refine ⟨ok_of_weight (C y yY).1.1 ((le_max_left _ _).trans_lt T),⟨?_,
      (lt_kappaVal_iff_kIndex_lt hR bA).2 ((le_max_right _ _).trans_lt P)⟩⟩
    refine ⟨?_,(C y yY).1.2.1.2⟩
    have Q : inner y<b := (le_max_left _ _).trans_lt P
    unfold inner at Q
    cases e : (d y).x.g.j with
    | small q => simpa only [e,DotWilkenBridgeMarkedRebase.slotOK] using Q
    | moving => trivial
    | endpoint => exact ((C y yY).1.2.1.2 e).elim
  let f := fun y=>point R b (d y)
  have bounds (y : O) (yY : y∈Y) : kappaVal R b≤f y ∧ f y<nuVal R b (phase b m η) := by
    have bb := (inBar_rebase hR aA bA ea eb ηa ηb (C y yY).1 (B y yY)).1 (C y yY).2.1
    obtain ⟨M,P⟩ := phase_point_bar hR bA eb ηb Hb (B y yY) bb
    obtain ⟨b1,bi⟩ := admissible_epsilon eb
    have J := (nuVal_mem_nuSet hR b1 bA bi M.le).1.1
    have SS := (val_lt_phase b1.pos (B y yY).1)
    have S1 : val b (d y).u+1≤phase b m η := Order.add_one_le_of_lt SS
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
      point R a (d y)<nuVal R a (val a (d y).u+1) ∧
      nuVal R a (val a (d y).u+1)≤nuVal R a (phase a m η) := by
    have G := (C y yY)
    have before := val_lt_phase p G.1.1
    obtain ⟨a1,ai⟩ := admissible_epsilon ea
    have bh := Order.add_one_le_of_lt before
    have L := ((add_lt_add_iff_left _).2 G.2.1).trans_eq (cap_index_exact hR aA ea ηa Ha G.1.1)
    exact ⟨L,(nuVal_le_nuVal_iff hR a1 aA ai (bh.trans Ha) Ha).2 bh⟩
  have gatesB (y : O) (yY : y∈Y) :
      f y<nuVal R b (val b (d y).u+1) ∧
      nuVal R b (val b (d y).u+1)≤nuVal R b (phase b m η) := by
    have A := (C y yY)
    have B' := B y yY
    have bb := (inBar_rebase hR aA bA ea eb ηa ηb A.1 B').1 A.2.1
    obtain ⟨b1,bi⟩ := admissible_epsilon eb
    have bh := Order.add_one_le_of_lt (val_lt_phase b1.pos B'.1)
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

#print axioms phase_datum_repr
#print axioms cofinal_poly_phase_transfer_where
end
end LogicUnity.CrossRepo.DotWilkenBridgePolyAssembly
