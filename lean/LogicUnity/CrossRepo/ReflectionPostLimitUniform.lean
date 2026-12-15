import LogicUnity.CrossRepo.ReflectionUnboundedScaleBands

/-! Exact finite-height native rows in the first complete open strip
after the first infinite-scale cutoff. This does not classify the
right-hand limit or supply an infinite-scale cap map. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PostLimitUniform

open Ordinal Order IteratedRoofScales FiniteScaleGeometry FiniteScaleGrid
open AllFiniteScales UnboundedScaleCore UnboundedScaleBands
open TransfiniteWaveInduction (rho)
open UniformScaleCore (index_aligned)
open UniformScaleExact (finite_cut_formula)
abbrev O := Ordinal.{0}

theorem limit_isLimit : IsSuccLimit limit := isSuccLimit_opow rho_gt_one isSuccLimit_omega0

theorem width_mul_limit (h : ℕ) : width h*limit=limit := by
  unfold width limit
  rw [←opow_add]
  have hh : ((h+1:ℕ):O) < (ω:O) := natCast_lt_omega0 _
  have ea : ((h+1:ℕ):O)+ω=ω := by
    have t : ((h+1:ℕ):O)+ω^(1:O)=ω^(1:O) := add_omega0_opow (by simpa only [opow_one] using hh)
    simpa only [opow_one] using t
  rw [ea]

theorem grid_limit (h : ℕ) : grid h limit=limit := by
  have absorb : (2:O)*limit=limit := Ordinal.mul_omega0_dvd
    (by exact_mod_cast (show (0:ℕ) < 2 by decide))
    (by exact_mod_cast (natCast_lt_omega0 2))
    (isSuccPrelimit_iff_omega0_dvd.mp limit_isLimit.isSuccPrelimit)
  rw [grid,absorb,width_mul_limit]

theorem grid_add_limit (h : ℕ) (r : O) : grid h (limit+r)=limit+grid h r := by
  have base := grid_limit h
  unfold grid at base ⊢
  rw [mul_add (2:O),mul_add,base]

theorem limit_index_aligned (k : ℕ) : OrdinalSplitGame.unit k∣limit :=
  width_mul_limit 0 ▸ (show OrdinalSplitGame.unit k∣width 0*limit from
    by rw [UniformScaleBands.width_zero]; exact index_aligned limit k)

theorem first_high_after {h : ℕ} {i : O} (above : limit ≤ high h i) :
    limit+width h*2 ≤ high h i := by
  have il : limit ≤ i := by
    by_contra! small
    have step : i+1 < limit := by
      rw [←succ_eq_add_one]
      exact limit_isLimit.isSuccPrelimit.succ_lt small
    have bad := (grid_normal h).strictMono step
    rw [successor,grid_limit] at bad
    exact (not_lt_of_ge above) bad
  have step : limit+1 ≤ i+1 := by
    rw [←succ_eq_add_one,←succ_eq_add_one]
    exact succ_le_succ_iff.mpr il
  have bound := (grid_normal h).strictMono.monotone step
  rw [grid_add_limit,successor] at bound
  simpa only [grid,mul_one] using bound

theorem excluded_high {n h : ℕ} {i c : O} (nh : n+1 ≤ h)
    (above : limit ≤ high h i) (below : high h i ≤ c) (hc : c ≤ limit+grid n rho) : False := by
  have hh : width (n+1) ≤ width h := width_mono nh
  have lt : width h < width h*2 := by
    simpa only [mul_one] using (isNormal_mul_right (width_pos h)).strictMono
      (show (1:O)<2 by exact_mod_cast (show (1:ℕ)<2 by decide))
  rw [finite_cut_formula] at hc
  exact (not_lt_of_ge (below.trans hc))
    (((isNormal_add_right limit).strictMono (hh.trans_lt lt)).trans_le (first_high_after above))

theorem anchored {n : ℕ} {e c : O} {high : Bool} (lc : limit < c)
    (hc : c ≤ limit+grid n rho) (old : ∀ z < c, Exact z)
    (g : Map Fact e c high) (cap : (g.fn ⟨e,(show e≤e from le_rfl)⟩).val=c) :
    ∃ le : limit < e, (g.fn ⟨limit,le.le⟩).val=limit := by
  have gap : ∀ z < c, limit ≤ z → ¬ AtScale (n+1) z := by
    intro z zc lz p
    obtain ⟨h,nh,i,rfl⟩ := (scales_exact old _ zc).mp p
    exact excluded_high nh lz zc.le hc
  have cofgap : ¬ cofinal (AtScale (n+1)) c := by
    intro co
    obtain ⟨z,lz,zc,p⟩ := co limit lc
    exact gap z zc lz.le p
  exact ⟨LimitSource.source_strictly_beyond_limit lc.le g cap cofgap,
    LimitSource.fixes_limit_of_gap lc.le g gap⟩

theorem old_at_limit : Exact limit := by
  intro xs l last
  refine iff_of_false (no_fact_at_limit last) ?_
  rintro ⟨_,_,_,_,_,h,i,_,eq⟩
  have p := first_high_after (show limit ≤ high h i from eq.le)
  have two : (0:O) < 2 := by exact_mod_cast (show (0:ℕ)<2 by decide)
  have lt := lt_add_of_pos_right limit (mul_pos (width_pos h) two)
  exact (not_lt_of_ge (p.trans_eq eq.symm)) lt

theorem macro_limit {n : ℕ} {r : O} (rr : r ≤ rho) (rl : IsSuccLimit r)
    (old : ∀ z < grid n (limit+r), Exact z) : Exact (grid n (limit+r)) := by
  have lr : limit < grid n (limit+r) := (grid_limit n).symm.trans_lt
    ((grid_normal n).strictMono (lt_add_of_pos_right limit rl.pos))
  have small : grid n (limit+r) ≤ limit+grid n rho := by
    rw [grid_add_limit]
    exact (isNormal_add_right _).strictMono.monotone ((grid_normal n).strictMono.monotone rr)
  intro xs l last
  constructor
  · intro f
    obtain ⟨_,_,_,e,_,_,ec,g,pins⟩ := (fact_iff_candidate last).mp f
    change Map Fact e (grid n (limit+r)) (l != 1) at g
    obtain ⟨le,lf⟩ := anchored lr small old g pins.cap
    have fullLim : IsSuccLimit (limit+r) := isSuccLimit_add _ rl
    obtain ⟨j,jr,ej⟩ := ((grid_normal n).lt_iff_exists_lt fullLim).mp ec
    have lj : limit ≤ j := ((grid_normal n).strictMono.lt_iff_lt.mp
      ((grid_limit n).trans_lt (le.trans ej))).le
    let q := j-limit
    have sum : limit+q=j := Ordinal.add_sub_cancel_of_le lj
    have qr : q < rho := ((isNormal_add_right limit).strictMono.lt_iff_lt.mp
      (sum.symm ▸ jr)).trans_le rr
    have jc := (grid_normal n).strictMono jr
    have bound := name_from_fixed old qr (sum.symm ▸ jc) limit_index_aligned g pins.cap
      ⟨(grid_limit n).trans_le le.le,by simpa only [grid_limit] using lf⟩
    rw [sum] at bound
    exact ((not_lt_of_ge bound.le) ej).elim
  · rintro ⟨_,_,_,_,_,h,i,_,hz⟩
    by_cases hn : h ≤ n
    · exact ((UniformScaleBands.no_roof_at_lower_limit hn (isSuccLimit_add _ rl)) hz.symm).elim
    · exact (excluded_high (by omega) (hz.symm ▸ lr.le) hz.symm.le small).elim

/-- A localized strip can use arbitrarily high older finite scales below C.
The only maximum used here is for the local cell descent above C. -/
theorem exact_to_local_cut (n : ℕ) (c : O) (upper : c ≤ limit+grid n rho) : Exact c := by
  induction c using (wellFounded_lt (α:=O)).induction with
  | h c ih =>
    rcases lt_trichotomy c limit with lt|rfl|gt
    · exact fun _ _ last => exact_below_limit lt last
    · exact old_at_limit
    have old : ∀ z < c, Exact z := fun z zc => ih z zc (zc.le.trans upper)
    let d := c-limit
    have sum : limit+d=c := Ordinal.add_sub_cancel_of_le gt.le
    have pos : 0 < d := (isNormal_add_right limit).strictMono.lt_iff_lt.mp
      (by rwa [add_zero,sum])
    have up : d ≤ grid n rho := (isNormal_add_right limit).strictMono.le_iff_le.mp
      (by rwa [sum])
    rcases IndexedRoofGrid.locate (grid_zero n) (grid_normal n) pos up with
      ⟨j,jr,jd,dj⟩|⟨r,rr,rl,dr⟩
    · have low : grid n (limit+j) < c := by
        rw [grid_add_limit,←sum]
        exact (isNormal_add_right _).strictMono jd
      have high : c ≤ grid n ((limit+j)+1) := by
        rw [add_assoc,grid_add_limit,←sum]
        exact (isNormal_add_right _).strictMono.monotone dj
      apply inside_cell n low high old
      intro e ec g cap _
      obtain ⟨le,fix⟩ := anchored gt upper old g cap
      exact name_from_fixed old jr low limit_index_aligned g cap
        ⟨(grid_limit n).trans_le le.le,by simpa only [grid_limit] using fix⟩
    · have eq : c=grid n (limit+r) := by rw [grid_add_limit,←dr,sum]
      have prior : ∀ z < grid n (limit+r), Exact z := eq ▸ old
      exact eq.symm ▸ macro_limit rr rl prior

theorem exact_below_double {c : O} (top : c < limit+limit) : Exact c := by
  rcases le_or_gt c limit with cle|clt
  · exact exact_to_local_cut 0 c (cle.trans le_self_add)
  · let d := c-limit
    have sum : limit+d=c := Ordinal.add_sub_cancel_of_le clt.le
    have dl : d < limit := (isNormal_add_right limit).strictMono.lt_iff_lt.mp (by rwa [sum])
    obtain ⟨n,dn⟩ := AllFiniteScales.cut_cofinal dl
    exact exact_to_local_cut n c (sum ▸ (isNormal_add_right _).strictMono.monotone dn.le)

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PostLimitUniform

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PostLimitUniform.exact_below_double
