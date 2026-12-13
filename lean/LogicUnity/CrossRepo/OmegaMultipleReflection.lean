import LogicUnity.CrossRepo.FiniteVeblenReflection

/-! A finite signed chart can name the infinite
multiple by an absorption edge. Shortening then sees
the actual omega level, rather than an arbitrarily
large but fixed finite multiple. -/
namespace LogicUnity.CrossRepo.OmegaMultipleReflection

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open LogicUnity.CrossRepo.FiniteVeblenReflection LogicUnity.CrossRepo.ZetaCaps
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem omega_multiple_absorbs_left (a : O) : a+a*ω=a*ω := by
  calc
    a+a*ω=a*1+a*ω := by rw [mul_one]
    _=a*ω := by rw [←mul_add,one_add_of_omega0_le le_rfl]

/-- A single positive addition atom bounds the image
of the omega multiple. No infinite set of finite
multiples has to occur in the chart. -/
theorem omega_multiple_le_of_absorbs_left {a b : O} (ha : 0<a) (h : a+b=b) :
    a*ω≤b := by
  have all (n : ℕ) : a*(n:O)≤b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show ((n+1:ℕ):O)=(1:O)+(n:O) by exact_mod_cast (Nat.add_comm n 1),
        mul_add,mul_one]
      exact ((isNormal_add_right a).monotone ih).trans_eq h
  by_contra! small
  obtain ⟨k,ko,bk⟩ := ((isNormal_mul_right ha).lt_iff_exists_lt isSuccLimit_omega0).mp small
  obtain ⟨n,rfl⟩ := lt_omega0.mp ko
  exact bk.not_ge (all n)

/-- A finite reflected chart for a point past the
omega multiple shortens the *omega* boundary itself.
The image of that boundary may overshoot the desired
multiple, which is harmless by row-one monotonicity. -/
theorem omega_multiple_shortening {R : Rows} (hR : presents (·≤1) true R)
    {a l : O} (la : l<a) (hit : R 1 a (Order.succ (a*ω+l))) :
    ∀ p<a,∃ d<a,p<d ∧ l<d ∧ R 1 d (d*ω+l) := by
  intro p pa
  let c := a*ω
  let e := c+l
  let F : Finset O := {p,l,a,c,e}
  have pos : 0<a := zero_le.trans_lt la
  have ac : a<c := by simpa only [c,mul_one] using
    (isNormal_mul_right pos).strictMono one_lt_omega0
  have ce : c≤e := le_self_add
  have bound (x : O) (mx : x∈F) : x<Order.succ e := by
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at mx
    rcases mx with rfl|rfl|rfl|rfl|rfl
    · exact pa.trans (ac.trans_le ce) |>.trans (Order.lt_succ _)
    · exact la.trans (ac.trans_le ce) |>.trans (Order.lt_succ _)
    · exact (ac.trans_le ce).trans (Order.lt_succ _)
    · exact ce.trans_lt (Order.lt_succ _)
    exact Order.lt_succ _
  obtain ⟨f,small,fix,ord,rows,add⟩ :=
    ((rowOne_iff_finiteCopy hR le_rfl _ _).mp hit).2 F bound
  have fp : f p=p := fix _ (by simp [F]) pa
  have fl : f l=l := fix _ (by simp [F]) la
  have lt {x y : O} (hx : x∈F) (hy : y∈F) (h : x<y) : f x<f y :=
    lt_of_not_ge (fun ge=>h.not_ge ((ord y hy x hx).mpr ge))
  have pd : p<f a := fp ▸ lt (by simp [F]) (by simp [F]) pa
  have ld : l<f a := fl ▸ lt (by simp [F]) (by simp [F]) la
  have ad : f a+f c=f c :=
    (add rfl a (by simp [F]) c (by simp [F]) c (by simp [F])).mp
      (omega_multiple_absorbs_left a)
  have td : f c+l=f e := by
    rw [←fl]
    exact (add rfl c (by simp [F]) l (by simp [F]) e (by simp [F])).mp rfl
  have reach : R 1 (f a) (f e) :=
    (rows 1 le_rfl a (by simp [F]) e (by simp [F])).mp
      (rowOne_between hR le_rfl (ac.le.trans ce) (Order.le_succ _) hit)
  have dp : 0<f a := zero_le.trans_lt pd
  have image : f a*ω+l≤f e :=
    (add_le_add_left (omega_multiple_le_of_absorbs_left dp ad) _).trans_eq td
  have ac' : f a≤f a*ω := by simpa only [mul_one] using mul_le_mul_right one_lt_omega0.le (f a)
  have low : f a≤f a*ω+l := ac'.trans le_self_add
  exact ⟨f a,small _ (by simp [F]),pd,ld,rowOne_between hR le_rfl low image reach⟩

private theorem omega_veblen_power (i : O) : (ω:O)^veblen ω i=veblen ω i := by
  rw [←veblen_zero_apply]
  exact veblen_veblen_of_lt omega0_pos i

/-- The necessary short-offset law at the first
transfinite Veblen level. The successor step is
cofinality of multiples of the preceding power in
the actual omega-Veblen index. -/
theorem omega_short_necessary {R : Rows} (hR : presents (·≤1) true R) :
    ∀ l : O, ∀ {a : O}, 0<a → a≤veblen PureCut 0 → l<a → R 1 a (a*ω+l) →
      ∃ i,veblen ω i=a ∧ (ω:O)^l∣i ∧ (0<l → 0 < i) := by
  intro l
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro a ha band before hit
    have normal := (isNormal_veblen (ω:O)).strictMono
    have ac : a≤a*ω := by simpa only [mul_one] using mul_le_mul_right one_lt_omega0.le a
    obtain ⟨i,image⟩ := (omega_level_coefficient_iff hR a ha band).mp
      (rowOne_between hR le_rfl ac le_self_add hit)
    rcases Ordinal.zero_or_succ_or_isSuccLimit l with rfl|⟨q,rfl⟩|limit
    · exact ⟨i,image,by simp,fun e=>(lt_irrefl _ e).elim⟩
    · have below := (Order.lt_succ q).trans before
      have reach : R 1 a (Order.succ (a*ω+q)) := by
        simpa only [Order.succ_eq_add_one,add_assoc] using hit
      have witnesses (p : O) (hp : p<a) :
          ∃ j,p<veblen ω j ∧ veblen ω j<a ∧ (ω:O)^q∣j := by
        obtain ⟨d,da,pd,qd,rel⟩ := omega_multiple_shortening hR below reach p hp
        obtain ⟨j,hj,dv,_⟩ := ih q (Order.lt_succ q) (zero_le.trans_lt pd)
          (da.le.trans band) qd rel
        exact ⟨j,hj.symm ▸ pd,hj.symm ▸ da,dv⟩
      have pos : 0 < i := by
        obtain ⟨j,_,jlt,_⟩ := witnesses 0 ha
        exact zero_le.trans_lt (normal.lt_iff_lt.mp (image.symm ▸ jlt))
      have many : CofinalMultiples ((ω:O)^q) i := by
        intro j jl
        obtain ⟨k,jk,ki,⟨d,e⟩⟩ := witnesses (veblen ω j) ((normal jl).trans_eq image)
        exact ⟨d,e ▸ normal.lt_iff_lt.mp jk,e ▸ normal.lt_iff_lt.mp (image.symm ▸ ki)⟩
      have div := (cofinalMultiples_iff (opow_pos _ omega0_pos) pos).mp many
      exact ⟨i,image,by simpa only [Order.succ_eq_add_one,opow_add,opow_one] using div,fun _=>pos⟩
    · have small (q : O) (ql : q<l) : (ω:O)^q∣i ∧ (0<q→0 < i) := by
        have r := rowOne_between hR le_rfl (ac.trans le_self_add)
          ((isNormal_add_right (a*ω)).monotone ql.le) hit
        obtain ⟨j,eq,dv,h⟩ := ih q ql ha band (ql.trans before) r
        exact normal.injective (eq.trans image.symm) ▸ ⟨dv,h⟩
      exact ⟨i,image,(limit_power_dvd limit).mpr (fun q ql _=>(small q ql).1),
        fun _=>(small 1 (Ordinal.one_lt_of_isSuccLimit limit)).2 zero_lt_one⟩

/-- At index zero the omega multiple is the global
cap. The extra unit is already excluded. -/
theorem first_omega_level_exact_cap {R : Rows} (hR : presents (·≤1) true R)
    (band : veblen (ω:O) 0≤veblen PureCut 0) (y : O) :
    R 1 (veblen (ω:O) 0) y ↔ veblen (ω:O) 0≤y ∧ y≤veblen (ω:O) 0*ω := by
  let a : O := veblen ω 0
  have pos : 0<a := veblen_pos
  have level := (omega_level_coefficient_iff hR a pos band).mpr ⟨0,rfl⟩
  constructor
  · intro hit
    refine ⟨presented_row_le hR le_rfl hit,?_⟩
    by_contra! beyond
    have reach := rowOne_between hR le_rfl (presented_row_le hR le_rfl level |>.trans
      (Order.le_succ _)) (Order.succ_le_iff.mpr beyond) hit
    have forbid := omega_multiple_shortening hR pos (by simpa only [add_zero] using reach)
    obtain ⟨d,da,pd,_,rel⟩ := forbid 0 pos
    have old := (omega_level_coefficient_iff hR d pd (da.le.trans band)).mp
      (by simpa only [add_zero] using rel)
    obtain ⟨j,rfl⟩ := old
    exact da.not_ge ((isNormal_veblen (ω:O)).monotone zero_le)
  rintro ⟨lo,hi⟩
  exact rowOne_between hR le_rfl lo hi level

/-- A successor index has no cofinal sequence of
omega-level roots below it, so it too stops exactly
at its full omega multiple. This covers arbitrary
ordinal successor indices in the calibrated band. -/
theorem successor_omega_level_exact_cap {R : Rows} (hR : presents (·≤1) true R)
    (j : O) (band : veblen (ω:O) (Order.succ j)≤veblen PureCut 0) (y : O) :
    let a := veblen (ω:O) (Order.succ j)
    R 1 a y ↔ a≤y ∧ y≤a*ω := by
  intro a
  have pos : 0<a := veblen_pos
  have level := (omega_level_coefficient_iff hR a pos band).mpr ⟨_,rfl⟩
  constructor
  · intro hit
    refine ⟨presented_row_le hR le_rfl hit,?_⟩
    by_contra! beyond
    have reach := rowOne_between hR le_rfl (presented_row_le hR le_rfl level |>.trans
      (Order.le_succ _)) (Order.succ_le_iff.mpr beyond) hit
    have prev : veblen (ω:O) j<a := (isNormal_veblen (ω:O)).strictMono (Order.lt_succ j)
    obtain ⟨d,da,pd,_,rel⟩ := omega_multiple_shortening hR pos
      (by simpa only [add_zero] using reach) _ prev
    have dp := veblen_pos.trans pd
    obtain ⟨k,rfl⟩ := (omega_level_coefficient_iff hR d dp (da.le.trans band)).mp
      (by simpa only [add_zero] using rel)
    have normal := (isNormal_veblen (ω:O)).strictMono
    have jlt := normal.lt_iff_lt.mp pd
    have cap : k<Order.succ j := normal.lt_iff_lt.mp da
    exact cap.not_ge (Order.succ_le_iff.mpr jlt)
  rintro ⟨lo,hi⟩
  exact rowOne_between hR le_rfl lo hi level

#print axioms omega_multiple_shortening
#print axioms omega_short_necessary
#print axioms first_omega_level_exact_cap
#print axioms successor_omega_level_exact_cap

end LogicUnity.CrossRepo.OmegaMultipleReflection
