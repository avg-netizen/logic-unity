import LogicUnity.CrossRepo.DotWilkenBridgeGammaRooms

namespace LogicUnity.CrossRepo.DotWilkenBridgeRepeatingCriticalTransport
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon rel1 rel2 rel1_le rel2_le rel1_refl)
open NativeMuFirstLevel DotWilkenHeight RnCarlsonRecurrence
open DotWilkenBridgeMarkedRebase (Coord ok val order_rebase row1_rebase val_le_endpoint small_lt_critical)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
noncomputable section
set_option maxHeartbeats 1150000

def cycle (a : O) : O := a*(a+1)

structure Mark where
  n : ℕ
  x : Coord

def markOK (a : O) (m : Mark) : Prop := ok a m.x ∧ m.x≠.endpoint

def address (a : O) (m : Mark) : O := cycle a*(m.n:O)+val a m.x

theorem cycle_pos {a : O} (E : (ω:O)^a=a) : 0<cycle a :=
  mul_pos (admissible_epsilon E).1.pos (lt_add_one a).pos

theorem mark_lt_cycle {a : O} (E : (ω:O)^a=a) {m : Mark} (M : markOK a m) :
    val a m.x<cycle a := by
  have ap := (admissible_epsilon E).1.pos
  have C : cycle a=a*a+a := mul_add_one a a
  cases e : m.x with
  | small q r =>
    have h : q<a ∧ r<a := by simpa only [e,ok] using M.1
    exact (small_lt_critical ap h.1 h.2).trans_le (le_self_add.trans_eq C.symm)
  | critical r =>
    have h : r<a := by simpa only [e,ok] using M.1
    exact ((add_lt_add_iff_left _).2 h).trans_eq C.symm
  | endpoint => exact (M.2 e).elim

theorem compare_cycles {a : O} (E : (ω:O)^a=a) {m n : Mark} (M : markOK a m)
    (L : m.n<n.n) : address a m<cycle a*(n.n:O) := by
  have p := cycle_pos E
  have l : (m.n:O)+1≤(n.n:O) := by
    rw [←Nat.cast_succ]
    exact_mod_cast Nat.succ_le_of_lt L
  exact ((add_lt_add_iff_left _).2 (mark_lt_cycle E M)).trans_le
    ((mul_add_one _ _).symm.le.trans (mul_le_mul_right l _))


theorem rebase_address_order {a b : O} (E : (ω:O)^a=a) (F : (ω:O)^b=b)
    {m n : Mark} (Ma : markOK a m) (Mb : markOK b m) (Na : markOK a n) (Nb : markOK b n) :
    address a m<address a n ↔ address b m<address b n := by
  rcases lt_trichotomy m.n n.n with l|e|l
  · exact iff_of_true ((compare_cycles E Ma l).trans_le le_self_add)
      ((compare_cycles F Mb l).trans_le le_self_add)
  · unfold address
    rw [e,add_lt_add_iff_left,add_lt_add_iff_left]
    exact order_rebase E F Ma.1 Mb.1 Na.1 Nb.1
  · exact iff_of_false ((compare_cycles E Na l).trans_le le_self_add).not_gt
      ((compare_cycles F Nb l).trans_le le_self_add).not_gt

theorem address_lt_next {a : O} (E : (ω:O)^a=a) (m : Mark) (M : markOK a m) :
    address a m<nextEps a := by
  let c := nextEps a
  have cp := nextEps_isEps a
  have C : cycle a<c := by
    rw [cycle,mul_add_one]
    exact DotWilkenBridgeMarkedRebase.first_cycle_lt_next E
  have nc : (m.n:O)<c := (natCast_lt_omega0 _).trans_le (omega0_le_of_opow_self cp)
  exact (principal_of_eps cp) ((epsMult₁₉ cp).1 C nc)
    ((mark_lt_cycle E M).trans C)

theorem native_cycle_step {a : O} (E : (ω:O)^a=a) (n : ℕ) (x y : O) :
    rel1 a (cycle a*(n:O)+x) (cycle a*(n:O)+y) ↔ rel1 a x y := by
  have ap := (admissible_epsilon E).1.pos
  have d : a∣cycle a*(n:O) := dvd_mul_of_dvd_left (dvd_mul_right a (a+1)) _
  exact (relative_grid_restart ap d (relative_cycle_wall_mul_nat E n) x y).1

theorem relative_val_zero_rebase {a b : O} (E : (ω:O)^a=a) (F : (ω:O)^b=b)
    {x : Coord} (Xa : ok a x) (Xb : ok b x) : val a x=0 ↔ val b x=0 := by
  have ap := (admissible_epsilon E).1.pos
  have bp := (admissible_epsilon F).1.pos
  have M := order_rebase (x:=.small 0 0) E F ⟨ap,ap⟩ ⟨bp,bp⟩ Xa Xb
  simp only [val,mul_zero,add_zero] at M
  exact ⟨fun za=>le_antisymm (not_lt.1 (fun bpos=>(M.2 bpos).ne' za)) zero_le,
    fun zb=>le_antisymm (not_lt.1 (fun apos=>(M.1 apos).ne' zb)) zero_le⟩

theorem next_marked_boundary {a : O} (E : (ω:O)^a=a)
    {m n : Mark} (L : m.n<n.n) :
    cycle a*((m.n+1:ℕ):O)≤address a n ∧
      (address a n=cycle a*((m.n+1:ℕ):O) ↔ n.n=m.n+1 ∧ val a n.x=0) := by
  have p := cycle_pos E
  have A : ((m.n+1:ℕ):O)≤(n.n:O) := by exact_mod_cast Nat.succ_le_of_lt L
  refine ⟨(mul_le_mul_right A _).trans le_self_add,?_⟩
  constructor
  · intro eq
    have N : n.n=m.n+1 := by
      by_contra ne
      have h : m.n+1<n.n := (Nat.succ_le_of_lt L).lt_of_ne (Ne.symm ne)
      have J : ((m.n+1:ℕ):O)<(n.n:O) := by exact_mod_cast h
      exact (((Ordinal.isNormal_mul_right p).strictMono J).trans_le
        (show cycle a*(n.n:O)≤address a n from le_self_add)).ne eq.symm
    refine ⟨N,?_⟩
    unfold address at eq
    rw [N] at eq
    exact add_left_cancel (eq.trans (add_zero _).symm)
  · rintro ⟨N,Z⟩
    simp only [address,N,Z,add_zero]

theorem rebase_repeating_row_one {a b : O} (E : (ω:O)^a=a) (F : (ω:O)^b=b)
    {m n : Mark} (Ma : markOK a m) (Mb : markOK b m) (Na : markOK a n) (Nb : markOK b n) :
    rel1 a (address a m) (address a n) ↔ rel1 b (address b m) (address b n) := by
  rcases lt_trichotomy m.n n.n with l|e|l
  · have A := next_marked_boundary E l
    have B := next_marked_boundary F l
    have z := relative_val_zero_rebase E F Na.1 Nb.1
    by_cases J : n.n=m.n+1 ∧ val a n.x=0
    · have aa := A.2.2 J
      have bb := B.2.2 ⟨J.1,z.1 J.2⟩
      rw [aa,bb]
      have ea : cycle a*((m.n+1:ℕ):O)=cycle a*(m.n:O)+val a .endpoint := by
        simp only [Nat.cast_succ,mul_add_one,cycle,val]
      have eb : cycle b*((m.n+1:ℕ):O)=cycle b*(m.n:O)+val b .endpoint := by
        simp only [Nat.cast_succ,mul_add_one,cycle,val]
      rw [ea,eb]
      unfold address
      rw [native_cycle_step E,native_cycle_step F]
      exact row1_rebase E F Ma.1 Mb.1 trivial trivial
    · have al := A.1.lt_of_ne (fun h=>J (A.2.1 h.symm))
      have bl := B.1.lt_of_ne (fun h=>
        let t := B.2.1 h.symm
        J ⟨t.1,z.2 t.2⟩)
      have LB : m.n<m.n+1 := Nat.lt_succ_self m.n
      exact iff_of_false (relative_cycle_wall_mul_nat E (m.n+1) _
        (compare_cycles (n:=⟨m.n+1,.endpoint⟩) E Ma LB).le _ al)
        (relative_cycle_wall_mul_nat F (m.n+1) _
          (compare_cycles (n:=⟨m.n+1,.endpoint⟩) F Mb LB).le _ bl)
  · unfold address
    rw [e,native_cycle_step E,native_cycle_step F]
    exact row1_rebase E F Ma.1 Mb.1 Na.1 Nb.1
  · exact iff_of_false (fun p=>((compare_cycles E Na l).trans_le le_self_add).not_ge (rel1_le p))
      (fun p=>((compare_cycles F Nb l).trans_le le_self_add).not_ge (rel1_le p))

theorem rebase_repeating_row_two {a b : O} (E : (ω:O)^a=a) (F : (ω:O)^b=b)
    {m n : Mark} (Ma : markOK a m) (Mb : markOK b m) (Na : markOK a n) (Nb : markOK b n) :
    rel2 a (address a m) (address a n) ↔ rel2 b (address b m) (address b n) := by
  have W {a : O} (E : (ω:O)^a=a) {x y : O} (Y : y<nextEps a) :
      rel2 a x y ↔ x=y := by
    constructor
    · intro t
      rcases (DotAnswerCoreWall.rel2_le t).lt_or_eq with lt|eq
      · have G := (firstRelativePair_eps E).first_pair _ _ lt t
        rw [mul_add_one] at G
        exact (Y.not_ge ((Ordinal.le_mul_left _ omega0_pos).trans (le_self_add.trans G))).elim
      · exact eq
    · rintro rfl
      exact rel2_refl _ _
  rw [W E (address_lt_next E n Na),W F (address_lt_next F n Nb),le_antisymm_iff,le_antisymm_iff,
    ←not_lt,←not_lt,←not_lt,←not_lt,rebase_address_order E F Na Nb Ma Mb,
    rebase_address_order E F Ma Mb Na Nb]


theorem cycle_divisor_mul_omega {a : O} (E : (ω:O)^a=a) :
    (a+1)*ω=a*ω := by
  have a1 := (admissible_epsilon E).1
  have two : (2:O)*ω=ω := Ordinal.natCast_mul_omega0 (n:=2) (by decide)
  apply le_antisymm ?_ (mul_le_mul_left le_self_add _)
  calc
    (a+1)*ω ≤ (a*2)*ω := mul_le_mul_left (by
      rw [show (2:O)=1+1 by rw [one_add_one_eq_two],mul_add_one,mul_one]
      exact (add_le_add_iff_left _).2 a1.le) _
    _ = a*ω := by rw [mul_assoc,two]

theorem cycle_mul_omega {a : O} (E : (ω:O)^a=a) :
    cycle a*ω=a*(a*ω) := by
  rw [cycle,mul_assoc,cycle_divisor_mul_omega E]

theorem mark_encode {a x : O} (E : (ω:O)^a=a) (X : x<cycle a*ω) :
    ∃ m : Mark, markOK a m ∧ address a m=x := by
  have ap := (admissible_epsilon E).1.pos
  have d := cycle_pos E
  have L : x/cycle a<ω := (Ordinal.lt_mul_iff_div_lt d.ne').1 X
  obtain ⟨n,N⟩ := lt_omega0.1 L
  let y := x%cycle a
  have yb : y<cycle a := Ordinal.mod_lt _ d.ne'
  have B : y/a<a+1 := (Ordinal.lt_mul_iff_div_lt ap.ne').1 yb
  let q := y/a
  let r := y%a
  have C : a*q+r=y := Ordinal.div_add_mod y a
  have rb : r<a := Ordinal.mod_lt _ ap.ne'
  have Z : cycle a*(n:O)+y=x := by simpa only [N] using Ordinal.div_add_mod x (cycle a)
  rcases (Order.lt_add_one_iff.1 B).lt_or_eq with lt|eq
  · exact ⟨⟨n,.small q r⟩,⟨⟨lt,rb⟩,fun h=>Coord.noConfusion h⟩,
      (congrArg (cycle a*(n:O)+·) C).trans Z⟩
  · refine ⟨⟨n,.critical r⟩,⟨rb,fun h=>Coord.noConfusion h⟩,?_⟩
    change cycle a*(n:O)+(a*a+r)=x
    have C' : a*a+r=y := by simpa only [show q=a from eq] using C
    rw [C',Z]

structure GridMark where
  n : ℕ
  j : DotWilkenBridgeMarkedRebase.Slot

def gridOK (a : O) (m : GridMark) : Prop :=
  DotWilkenBridgeMarkedRebase.slotOK a m.j ∧ m.j≠.endpoint

def gridIndex (a : O) (m : GridMark) : O :=
  (a+1)*(m.n:O)+DotWilkenBridgeMarkedRebase.slot a m.j

def specialize (m : GridMark) (r : O) : Mark :=
  ⟨m.n,DotWilkenBridgeMarkedRebase.coordinate m.j r⟩

theorem grid_mark_ok {a r : O} {m : GridMark} (M : gridOK a m) (R : r<a) :
    markOK a (specialize m r) := by
  refine ⟨DotWilkenBridgeMarkedRebase.coordinate_ok M.1 R,?_⟩
  change DotWilkenBridgeMarkedRebase.coordinate m.j r≠.endpoint
  cases e : m.j with
  | small q => exact fun t=>Coord.noConfusion t
  | moving => exact fun t=>Coord.noConfusion t
  | endpoint => exact (M.2 e).elim

theorem marked_grid_address {a r : O} {m : GridMark} (M : gridOK a m) :
    address a (specialize m r)=a*gridIndex a m+r := by
  have v := DotWilkenBridgeMarkedRebase.coordinate_value (a:=a) (d:=r) (j:=m.j)
    (fun h=>(M.2 h).elim)
  unfold address specialize gridIndex
  dsimp only
  rw [v,cycle,mul_assoc,mul_add,add_assoc]

theorem gridIndex_lt_corridor {a : O} (E : (ω:O)^a=a) {m : GridMark} (M : gridOK a m) :
    gridIndex a m<a*ω := by
  have ap := (admissible_epsilon E).1.pos
  have small : DotWilkenBridgeMarkedRebase.slot a m.j<a+1 := by
    cases e : m.j with
    | small q =>
      have h : q<a := by simpa only [e,DotWilkenBridgeMarkedRebase.slotOK] using M.1
      exact h.trans (lt_add_one a)
    | moving => exact lt_add_one a
    | endpoint => exact (M.2 e).elim
  have P := DotWilkenBridgeCycleTransport.cell_order (s:=0) (lt_add_one a).pos
    (natCast_lt_omega0 m.n) small
  exact P.trans_eq ((add_zero _).trans (cycle_divisor_mul_omega E))

theorem gridIndex_encode {a q : O} (E : (ω:O)^a=a) (Q : q<a*ω) :
    ∃ m : GridMark, gridOK a m ∧ gridIndex a m=q := by
  have h := (lt_add_one a).pos
  have U := (Ordinal.lt_mul_iff_div_lt h.ne').1 ((cycle_divisor_mul_omega E).symm ▸ Q)
  obtain ⟨n,N⟩ := lt_omega0.1 U
  let r := q%(a+1)
  have rb : r<a+1 := Ordinal.mod_lt _ h.ne'
  have C : (a+1)*(n:O)+r=q := by simpa only [N] using Ordinal.div_add_mod q (a+1)
  rcases (Order.lt_add_one_iff.1 rb).lt_or_eq with l|e
  · exact ⟨⟨n,.small r⟩,⟨l,fun h=>DotWilkenBridgeMarkedRebase.Slot.noConfusion h⟩,C⟩
  · refine ⟨⟨n,.moving⟩,⟨trivial,fun h=>DotWilkenBridgeMarkedRebase.Slot.noConfusion h⟩,?_⟩
    change (a+1)*(n:O)+a=q
    simpa only [e] using C

theorem gridIndex_order_rebase {a b : O} (E : (ω:O)^a=a) (F : (ω:O)^b=b)
    {m n : GridMark} (Ma : gridOK a m) (Mb : gridOK b m) (Na : gridOK a n) (Nb : gridOK b n) :
    gridIndex a m<gridIndex a n ↔ gridIndex b m<gridIndex b n := by
  have ap := (admissible_epsilon E).1.pos
  have bp := (admissible_epsilon F).1.pos
  have C := rebase_address_order E F (grid_mark_ok Ma ap) (grid_mark_ok Mb bp)
    (grid_mark_ok Na ap) (grid_mark_ok Nb bp)
  simp only [marked_grid_address Ma,marked_grid_address Mb,marked_grid_address Na,
    marked_grid_address Nb,add_zero] at C
  exact ((mul_lt_mul_iff_right₀ ap).symm.trans C).trans (mul_lt_mul_iff_right₀ bp)

theorem gridIndex_equal_rebase {a b : O} (E : (ω:O)^a=a) (F : (ω:O)^b=b)
    {m n : GridMark} (Ma : gridOK a m) (Mb : gridOK b m) (Na : gridOK a n) (Nb : gridOK b n) :
    gridIndex a m=gridIndex a n ↔ gridIndex b m=gridIndex b n := by
  rw [le_antisymm_iff,le_antisymm_iff,←not_lt,←not_lt,←not_lt,←not_lt,
    gridIndex_order_rebase E F Na Nb Ma Mb,gridIndex_order_rebase E F Ma Mb Na Nb]

#print axioms rebase_repeating_row_one
#print axioms rebase_repeating_row_two
#print axioms mark_encode
#print axioms gridIndex_encode
#print axioms gridIndex_order_rebase
end
end LogicUnity.CrossRepo.DotWilkenBridgeRepeatingCriticalTransport
