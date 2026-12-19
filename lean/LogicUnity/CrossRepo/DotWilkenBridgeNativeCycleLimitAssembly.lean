import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitTerminal
import LogicUnity.CrossRepo.DotWilkenBridgePolyRooms

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitAssembly
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonIncompressible RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeCycleLimitTerminal
open DotWilkenBridgePolyPhase DotWilkenBridgePolyAssembly
open DotWilkenBridgeHighStarts (nuVal_power_exact_through_first_cycles)
open RnSerialCalibration (rows_refl rows2_rows1)
noncomputable section
set_option maxHeartbeats 1600000

theorem phase0_eq_base_power {a : O} (E : (ω:O)^a=a) (n : Nat) :
    phase a n 0=a^(n:O) := by rw [phase,opow_zero,mul_one,scale_power E]

theorem finite_prefix_admitted {R : Rows} {a : O} (E : (ω:O)^a=a) (H : idx a≤muVal R a)
    (m : ℕ) : phase a m 0≤muVal R a := by
  rw [phase0_eq_base_power E]
  have a1 := (admissible_epsilon E).1
  exact ((isNormal_opow a1).monotone (natCast_lt_omega0 m).le).trans_eq (idx_power E).symm |>.trans H

theorem nu_prefix_power {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a) (H : idx a≤muVal R a)
    {m : Nat} (mp : 0<m) :
    nuVal R a (phase a m 0)=a^((m+1:ℕ):O) := by
  have a1 := (admissible_epsilon E).1
  have M : (ω:O)^(a*(m:O))=phase a m 0 := by rw [phase_power E,add_zero]
  have G := nuVal_power_exact_through_first_cycles hR aA E
    ((Ordinal.isNormal_mul_right a1.pos).monotone (natCast_lt_omega0 m).le)
    (mul_pos a1.pos (by exact_mod_cast mp : (0:O)<(m:O)))
    (M.trans_le (finite_prefix_admitted E H m))
  rw [M,K,phase0_eq_base_power E] at G
  rw [phase0_eq_base_power E]
  refine G.trans ?_
  calc
    a*a^(m:O)=a^(1:O)*a^(m:O) := congrArg (·*a^(m:O)) (opow_one a).symm
    _ = a^(1+(m:O)) := (opow_add a _ _).symm
    _ = a^((m+1:ℕ):O) := by
      congr 1
      exact_mod_cast Nat.add_comm 1 m

theorem nu_limit_power {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a) (H : idx a≤muVal R a) :
    nuVal R a (idx a)=a^ω := by
  have a1 := (admissible_epsilon E).1
  have J := nuVal_power_exact_through_first_cycles hR aA E le_rfl (mul_pos a1.pos omega0_pos) H
  change nuVal R a (idx a)=kappaVal R a*idx a at J
  rw [J,K,idx_power E]
  calc
    a*a^ω=a^(1:O)*a^ω := congrArg (·*a^ω) (opow_one a).symm
    _ = a^((1:O)+ω) := (opow_add a _ _).symm
    _ = a^ω := by rw [one_add_omega0]

theorem finite_prefix_available {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a) (H : idx a≤muVal R a)
    (Y : Finset O) (L : ∀ y∈Y,y<nuVal R a (idx a)) :
    ∃ m : ℕ, 0<m ∧ ∀ y∈Y,y<nuVal R a (phase a m 0) := by
  classical
  have point (y : O) (Y : y<nuVal R a (idx a)) : ∃ m : ℕ, 0<m ∧ y<nuVal R a (phase a m 0) := by
    by_contra! N
    rw [nu_limit_power hR aA E K H] at Y
    have a1 := (admissible_epsilon E).1
    have Q := (isNormal_opow a1).apply_of_isSuccLimit isSuccLimit_omega0
    apply Y.not_ge
    rw [Q]
    apply Ordinal.iSup_le
    intro q
    obtain ⟨m,M⟩ := lt_omega0.1 q.2
    have b : q.1 ≤ ((m+1+1:ℕ):O) := by rw [M]; exact_mod_cast (by omega : m≤m+1+1)
    have P := nu_prefix_power hR aA E K H (m:=m+1) (Nat.succ_pos m)
    exact ((isNormal_opow a1).monotone b).trans_eq P.symm |>.trans (N _ (Nat.succ_pos m))
  let d (y : O) : Nat := if hy : y∈Y then (point y (L y hy)).choose else 0
  let m := Y.sup d+1
  refine ⟨m,Nat.succ_pos _,?_⟩
  intro y hy
  have D : d y≤m := (Finset.le_sup (f:=d) hy).trans (Nat.le_succ _)
  have P : y<nuVal R a (phase a (d y) 0) := by
    simp only [d,dif_pos hy]
    exact (point y (L y hy)).choose_spec.2
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  refine P.trans_le ((nuVal_le_nuVal_iff hR a1 aA ai (finite_prefix_admitted E H _)
    (finite_prefix_admitted E H _)).2 ?_)
  rw [phase0_eq_base_power E,phase0_eq_base_power E]
  exact (isNormal_opow a1).monotone (by exact_mod_cast D)

theorem earlier_nu_reaches_later {R : Rows} (hR : presents (·≤2) false R)
    {a x y : O} (aA : a<A) (E : (ω:O)^a=a) (xy : x≤y) (H : y≤muVal R a) :
    R 1 (nuVal R a x) (nuVal R a y) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have X := nuVal_mem_nuSet hR a1 aA ai (xy.trans H)
  have Y := nuVal_mem_nuSet hR a1 aA ai H
  have L := (nuVal_le_nuVal_iff hR a1 aA ai (xy.trans H) H).2 xy
  have W := isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aA ai X.1 X.2.1 X.2.2
  exact (laws hR).between W.1 L Y.1.2

/-- Rebase the whole native finite prefix through the first cycle
limit, including the actual open residual next to its terminal wall.
Donors can be terminal at this index or can overshoot it. -/
theorem cofinal_cycle_limit_prefix_copy {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (H : idx a≤muVal R a) (S : Room R a r)
    (Donor : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ kappaVal R b=b ∧
      idx b≤muVal R b ∧ Room R b r)
    (Y : Finset O) (Yb : ∀ y∈Y,a≤y ∧ y≤nuVal R a (idx a)+offset a r) :
    ∃ b<a, ∃ f : O→O, IsCovering R Y f ∧ ∀ y∈Y,f y<a := by
  let v := nuVal R a (idx a)
  let X := Y.filter (·<v)
  let T := Y.filter (v≤·)
  have Xb (y) (hy : y∈X) : a≤y ∧ y<v :=
    ⟨(Yb y (Finset.mem_filter.1 hy).1).1,(Finset.mem_filter.1 hy).2⟩
  have Tb (y) (hy : y∈T) : v≤y ∧ y≤v+offset a r :=
    ⟨(Finset.mem_filter.1 hy).2,(Yb y (Finset.mem_filter.1 hy).1).2⟩
  obtain ⟨m,_,P⟩ := finite_prefix_available hR aA E K H X (fun y hy=>(Xb y hy).2)
  obtain ⟨z,za,L⟩ := terminal_signed_rebase hR aA E K H S T Tb
  let D := fun b=>kappaVal R b=b ∧ idx b≤muVal R b ∧ Room R b r
  have Supply (t) (ta : t<a) : ∃ b, t<b ∧ b<a ∧ (ω:O)^b=b ∧ phase b m 0≤muVal R b ∧ D b := by
    obtain ⟨b,tb,ba,B,Kb,Hb,Sb⟩ := Donor t ta
    exact ⟨b,tb,ba,B,finite_prefix_admitted B Hb m,Kb,Hb,Sb⟩
  have X' (y) (hy : y∈X) : kappaVal R a≤y ∧ y<nuVal R a (phase a m 0) :=
    ⟨K.trans_le (Xb y hy).1,P y hy⟩
  obtain ⟨b,zb,ba,_,B,HP,⟨KB,HB,SB⟩,f,F,FB,Gate,NoA,NoB⟩ :=
    cofinal_poly_phase_transfer_where hR aA E (admissible_epsilon E).1.pos
      (finite_prefix_admitted E H m) D Supply X X' z za
  have bA := ba.trans aA
  obtain ⟨g,G,GB⟩ := L b B zb.le ba.le KB HB SB
  let w := nuVal R b (idx b)
  let j (y : O) := if y<v then f y else g y
  have jX (y) (hy : y∈X) : j y=f y := if_pos (Xb y hy).2
  have jT (y) (hy : y∈T) : j y=g y := if_neg (Tb y hy).1.not_gt
  have aI := admissible_epsilon E
  have bI := admissible_epsilon B
  have ac : phase a m 0 ≤ idx a := by
    rw [phase0_eq_base_power E,idx_power E]
    exact (isNormal_opow aI.1).monotone (natCast_lt_omega0 m).le
  have bc : phase b m 0 ≤ idx b := by
    rw [phase0_eq_base_power B,idx_power B]
    exact (isNormal_opow bI.1).monotone (natCast_lt_omega0 m).le
  have Av : nuVal R a (phase a m 0)≤v := (nuVal_le_nuVal_iff hR aI.1 aA aI.2 (ac.trans H) H).2 ac
  have Bw : nuVal R b (phase b m 0)≤w := (nuVal_le_nuVal_iff hR bI.1 bA bI.2 HP HB).2 bc
  have fW (x) (hx : x∈X) : f x<w := (FB x hx).2.trans_le Bw
  have cross (x) (hx : x∈X) (y) (hy : y∈T) (rr : R 1 x y) : R 1 (f x) (g y) := by
    have Rg := (Gate x hx).1 ((laws hR).between rr (P x hx).le (Av.trans (Tb y hy).1))
    have J := earlier_nu_reaches_later hR bA B bc HB
    have Wg := (room_point_in_bar hR bA B KB HB SB (x:=g y-w)
      ((add_le_add_iff_left _).1 ((Ordinal.add_sub_cancel_of_le (GB y hy).1).trans_le (GB y hy).2)))
    rw [Ordinal.add_sub_cancel_of_le (GB y hy).1] at Wg
    exact (laws hR).trans Rg ((laws hR).trans J (bar_rowone hR bI.1 bA bI.2 HB Wg))
  have part (y) (hy : y∈Y) : y∈X ∨ y∈T :=
    (lt_or_ge y v).imp (fun W=>Finset.mem_filter.2 ⟨hy,W⟩) (fun W=>Finset.mem_filter.2 ⟨hy,W⟩)
  have top := SB.2.trans_lt (lhVal_lt_kappaVal_of_lt hR ba aA)
  rw [K] at top
  refine ⟨b,ba,j,⟨?_,?_,?_⟩,?_⟩
  · intro x hx y hy O
    rcases part x hx with xt|xt <;> rcases part y hy with yt|yt
    · rw [jX x xt,jX y yt]; exact F.1 x xt y yt O
    · rw [jX x xt,jT y yt]; exact (fW x xt).trans_le (GB y yt).1
    · exact False.elim (O.not_gt ((Xb y yt).2.trans_le (Tb x xt).1))
    · rw [jT x xt,jT y yt]; exact G.1 x xt y yt O
  · intro x hx y hy rr
    rcases part x hx with xt|xt <;> rcases part y hy with yt|yt
    · rw [jX x xt,jX y yt]; exact (F.2.1 x xt y yt).1 rr
    · rw [jX x xt,jT y yt]; exact cross x xt y yt rr
    · exact False.elim (((Xb y yt).2.trans_le (Tb x xt).1).not_ge ((laws hR).le rr))
    · rw [jT x xt,jT y yt]; exact (G.2.1 x xt y yt).1 rr
  · intro x hx y hy rr
    rcases part x hx with xt|xt <;> rcases part y hy with yt|yt
    · rw [jX x xt,jX y yt]; exact (F.2.2 x xt y yt).1 rr
    · exact False.elim (NoA x xt y (Av.trans (Tb y yt).1) rr)
    · exact False.elim (((Xb y yt).2.trans_le (Tb x xt).1).not_ge ((laws hR).le (rows2_rows1 hR rr)))
    · rw [jT x xt,jT y yt]; exact (G.2.2 x xt y yt).1 rr
  · intro y hy
    rcases part y hy with ht|ht
    · rw [jX y ht]; exact (fW y ht).trans_le (le_self_add : w≤w+offset b r) |>.trans top
    · rw [jT y ht]; exact (GB y ht).2.trans_lt top

theorem cycle_limit_room_succ_of_cofinal {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (H : idx a≤muVal R a) (S : Room R a r)
    (Donor : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ kappaVal R b=b ∧
      idx b≤muVal R b ∧ Room R b r) :
    Room R a (r+1) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have lim : IsSuccLimit a := E ▸ isSuccLimit_omega0_opow a1.pos
  let c := nuVal R a (idx a)+offset a r
  have C : c+1<Alexander313.Carlson.coreBound :=
    HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt (S.2.trans_lt (lhVal_lt_coreBound aA))
  have base := (nuVal_mem_nuSet hR a1 aA ai H).1.1
  rw [K] at base
  have L : a≤c+1 := base.trans (le_self_add.trans le_self_add)
  have rr := DotWilkenBridgeRootedCover.cover_cut_from_unanchored hR aA E K L C
    (fun F Fz=>by
      have B (x : O) (xF : x∈F) : a≤x ∧ x≤nuVal R a (idx a)+offset a r :=
        ⟨(Fz x xF).1,Order.lt_add_one_iff.1 (Fz x xF).2⟩
      obtain ⟨b,ba,f,Hf,Fb⟩ := cofinal_cycle_limit_prefix_copy hR aA E K H S Donor F B
      exact ⟨f,Hf,Fb⟩)
  have N : R 1 (kappaVal R a) (c+1) := by rwa [K]
  refine ⟨lim.add_one_lt S.1,?_⟩
  simpa only [c,offset,add_assoc] using (kappaVal_spec hR aA).2.1.2 N

#print axioms cofinal_cycle_limit_prefix_copy
#print axioms cycle_limit_room_succ_of_cofinal
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitAssembly
