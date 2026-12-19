import LogicUnity.CrossRepo.DotWilkenBridgeLeastPureTail

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteCarrySupply
open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence
open DotWilkenHeight
open DotWilkenBridgeMarkedNativeCut DotWilkenBridgeNativeCellFold
open DotWilkenBridgeLeastPureTail
open DotWilkenBridgePureLimitTail (TailHost)

def CarryFan (R : Rows) (n : ℕ) (B : O) : Prop :=
  ∃ c : O, ∃ x y : Fin n → O,
    c<B ∧ (∀ i, c<x i ∧ x i<y i ∧ y i<B ∧ R 2 c (x i) ∧ R 2 c (y i) ∧ R 1 (x i) (y i)) ∧
      ∀ i j, i<j → y i<x j

/-- At the native limit threshold, there are arbitrarily large
finite fans of separate critical carries strictly below the root
of the host component. The native reflection only asserts
positive edges of the reflected fan. -/
theorem carry_fans_below_cycle_limit_host {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ep : (ω:O)^a=a) (μ : muVal R a=(ω:O)^(a*ω)) (n : ℕ) :
    CarryFan R n (kappaVal R a) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  let q := a*ω
  let ξ : O := ω^q
  let k := kappaVal R a
  let v := nuVal R a ξ
  let lo (i : Fin n) : O := a*((i.val+1:ℕ):O)
  let x (i : Fin n) : O := cutGrid R a ξ (lo i)
  let y (i : Fin n) : O := cutGrid R a ξ (lo i+1)
  have t : ξ=muVal R a := μ.symm
  have H := nuVal_mem_nuSet hR a1 aA ai t.le
  have C := (terminalCap_cycle_limit_exact_bounds hR aA ep t).1
  have qpos : 0<q := mul_pos ap omega0_pos
  have qL : Order.IsSuccLimit q := by
    have eq : q=(ω:O)^(a+1) := by rw [opow_add_one,ep]
    rw [eq]
    exact RnCarlsonRecurrence.isSuccLimit_omega0_opow (zero_le.trans_lt (lt_add_one _))
  let roof := cutGrid R a ξ (q+1)
  have roofL : roof≤lhVal a := by
    have W : liftChart R a v (a*(q+1)) ≤ lhVal a :=
      (chart_adjunction hR aA ep H.1.2).2 (le_self_add.trans C)
    have Z : liftChart R a v (a*(q+1))=roof := by
      rw [←add_zero (a*(q+1)),lift_mul_add ap,kappaVal_zero hR,add_zero]; rfl
    exact Z ▸ W
  have vL : v<lhVal a := (lt_add_of_pos_right _ (mul_pos kp (zero_le.trans_lt (lt_add_one q)))).trans_le roofL
  have facts (i : Fin n) :
      v<x i ∧ x i<y i ∧ y i<lhVal a ∧ R 2 v (x i) ∧ R 2 v (y i) ∧ R 1 (x i) (y i) := by
    have P : 0<lo i := mul_pos ap (by exact_mod_cast (Nat.succ_pos i.val))
    have L : lo i<q := (Ordinal.isNormal_mul_right ap).strictMono (natCast_lt_omega0 _)
    have Lt : lo i+1<q+1 := (qL.add_one_lt L).trans (lt_add_one _)
    have Y : y i<roof := (add_lt_add_iff_left _).2 ((Ordinal.isNormal_mul_right kp).strictMono Lt)
    have A : v<x i := lt_add_of_pos_right _ (mul_pos kp P)
    have B : x i<y i := (add_lt_add_iff_left _).2 ((Ordinal.isNormal_mul_right kp).strictMono (lt_add_one _))
    have ybar : y i∈blockJBar R a ξ := by
      rw [blockJBar,if_neg t.not_lt]
      exact ⟨(A.trans B).le,Y.le.trans roofL⟩
    have xbar := bar_bounds ybar A.le B.le
    have vx : R 2 v (x i) := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai t.le).2
      ⟨xbar,dvd_add H.2.1 (dvd_mul_right _ _)⟩
    have vy : R 2 v (y i) := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai t.le).2
      ⟨ybar,dvd_add H.2.1 (dvd_mul_right _ _)⟩
    have R := (native_marked_carry_at_restart hR aA ep t.le i.val ybar).1
    exact ⟨A,B,Y.trans_le roofL,vx,vy,R⟩
  have gap (i j : Fin n) (ij : i<j) : y i<x j := by
    have one : (i.val+1:ℕ)≤j.val := Nat.succ_le_of_lt ij
    have l : lo i≤a*(j.val:O) := (Ordinal.isNormal_mul_right ap).monotone (by exact_mod_cast one)
    have s : lo i+1<lo j := by
      change lo i+1<a*((j.val+1:ℕ):O)
      rw [Nat.cast_succ,mul_add_one]
      exact (add_le_add_left l 1).trans_lt ((add_lt_add_iff_left _).2 a1)
    exact (add_lt_add_iff_left _).2 ((Ordinal.isNormal_mul_right kp).strictMono s)
  let Z : Finset O := insert v ((Finset.univ.image x)∪(Finset.univ.image y))
  have vZ : v∈Z := Finset.mem_insert_self _ _
  have xZ (i) : x i∈Z := Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have yZ (i) : y i∈Z := Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have zL (w : O) (hw : w∈Z) : w<lhVal a := by
    rcases Finset.mem_insert.1 hw with rfl|hj
    · exact vL
    rcases Finset.mem_union.1 hj with hx|hy
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hx
      exact (facts i).2.1.trans (facts i).2.2.1
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hy
      exact (facts i).2.2.1
  obtain ⟨f,F,fb,_⟩ := covering_lt_of_rowOne hR (kappaVal_spec hR aA).2.1.1 zL
  refine ⟨f v,f ∘ x,f ∘ y,fb _ vZ,?_,?_⟩
  · intro i
    obtain ⟨l,m,_,U,V,W⟩ := facts i
    exact ⟨F.1 _ vZ _ (xZ i) l,F.1 _ (xZ i) _ (yZ i) m,fb _ (yZ i),
      F.2.2 _ vZ _ (xZ i) U,F.2.2 _ vZ _ (yZ i) V,F.2.1 _ (xZ i) _ (yZ i) W⟩
  · intro i j ij
    exact F.1 _ (yZ i) _ (xZ j) (gap i j ij)

theorem carry_fans_below_first_tail_host {R : Rows} (hR : presents (·≤2) false R) :
    ∃ a, IsLeast {a | TailHost R a} a ∧ ∀ n, CarryFan R n a := by
  obtain ⟨a,H,aB,μ,_⟩ := least_tail_absolute_value_at_first_host hR
  have ep := H.1.2.1
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aB.le ep
  have E : (ω:O)^(a*ω)=a^ω := (opow_mul _ _ _).trans (congrArg (·^ω) ep)
  refine ⟨a,H,?_⟩
  intro n
  exact K ▸ carry_fans_below_cycle_limit_host hR H.1.1 ep (μ.trans E.symm) n

set_option pp.fullNames true in
#print axioms carry_fans_below_cycle_limit_host
set_option pp.fullNames true in
#print axioms carry_fans_below_first_tail_host
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteCarrySupply
