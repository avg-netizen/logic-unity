
import LogicUnity.CrossRepo.ReflectionExceptionalScaleBands

/-! Exact native classification through the entire open strip after
the first infinite-scale roof. The only extra rows below the next
limit cap are the terminal rows of that first C-wave. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PostInfiniteUniform

open Ordinal Order IteratedRoofScales FiniteScaleGeometry FiniteScaleGrid
open AllFiniteScales ExceptionalScaleCore ExceptionalScaleBands
open TransfiniteWaveInduction (rho)
open UniformScaleCore (index_aligned)
open UniformScaleExact (finite_cut_formula)
open FirstDoubleLimit (target source_lt)
abbrev O := Ordinal.{0}

theorem target_index_aligned (k : ℕ) : OrdinalSplitGame.unit k∣target := by
  have eq : rho*target=target := by
    unfold target
    rw [mul_add,←UniformScaleBands.width_zero,PostLimitUniform.width_mul_limit]
  exact eq ▸ index_aligned target k

theorem exact_through_target {c : O} (ct : c≤target) : Exact c := by
  intro xs l last
  rcases lt_or_eq_of_le ct with lt|rfl
  · rw [PostLimitUniform.exact_below_double lt _ _ last]
    constructor
    · rintro ⟨inc,len,step,a,ha,hac⟩
      exact ⟨inc,len,step,a,ha,Or.inl hac⟩
    · rintro ⟨inc,len,step,a,ha,hac|⟨_,rfl⟩⟩
      · exact ⟨inc,len,step,a,ha,hac⟩
      · exact ((lt_irrefl _) lt).elim
  · rw [AdjoinNativeCap.exact_first_double_limit last]
    constructor
    · rintro ⟨inc,len,step,ha⟩
      exact ⟨inc,len,step,limit,ha,Or.inr ⟨rfl,rfl⟩⟩
    · rintro ⟨inc,len,step,a,ha,⟨h,i,_,e⟩|⟨rfl,_⟩⟩
      · exact (no_finite_roof_target h i e.symm).elim
      · exact ⟨inc,len,step,ha⟩

theorem first_high_after {h : ℕ} {i : O} (above : target ≤ high h i) :
    target+width h*2 ≤ high h i := by
  have il : target ≤ i := by
    by_contra! small
    have step : i+1 < target := by
      rw [←succ_eq_add_one]
      exact target_limit.isSuccPrelimit.succ_lt small
    have bad := (grid_normal h).strictMono step
    rw [successor,grid_target] at bad
    exact (not_lt_of_ge above) bad
  have step : target+1 ≤ i+1 := by
    rw [←succ_eq_add_one,←succ_eq_add_one]
    exact succ_le_succ_iff.mpr il
  have bound := (grid_normal h).strictMono.monotone step
  rw [grid_add_target,successor] at bound
  simpa only [grid,mul_one] using bound

theorem excluded_high {n h : ℕ} {i c : O} (nh : n+1 ≤ h)
    (above : target ≤ high h i) (below : high h i ≤ c) (hc : c ≤ target+grid n rho) : False := by
  have hh : width (n+1) ≤ width h := width_mono nh
  have lt : width h < width h*2 := by
    simpa only [mul_one] using (isNormal_mul_right (width_pos h)).strictMono
      (show (1:O)<2 by exact_mod_cast (show (1:ℕ)<2 by decide))
  rw [finite_cut_formula] at hc
  exact (not_lt_of_ge (below.trans hc))
    (((isNormal_add_right target).strictMono (hh.trans_lt lt)).trans_le (first_high_after above))


theorem anchored {n : ℕ} {e c : O} (lc : target<c) (hc : c≤target+grid n rho)
    (old : ∀ z<c, Exact z) (g : Map Fact e c true)
    (cap : (g.fn ⟨e,(show e≤e from le_rfl)⟩).val=c)
    (fix : ∀ x : Point e, x.val<e → (g.fn x).val=x.val) : target<e := by
  have cofgap : ¬ cofinal (AtScale (n+1)) c := by
    intro co
    obtain ⟨z,lz,zc,p⟩ := co target lc
    rcases (scales_exact old _ zc).mp p with ⟨h,nh,i,rfl⟩|rfl
    · exact excluded_high nh lz.le zc.le hc
    · exact (lt_irrefl _) lz
  have le := LimitSource.source_strictly_beyond_limit (source_lt.trans lc).le g cap cofgap
  exact AfterInfiniteWave.named_head_source lc le.le g (fix ⟨limit,le.le⟩ le)

theorem macro_limit {n : ℕ} {r : O} (rr : r ≤ rho) (rl : IsSuccLimit r)
    (old : ∀ z < grid n (target+r), Exact z) : Exact (grid n (target+r)) := by
  have lr : target < grid n (target+r) := (grid_target n).symm.trans_lt
    ((grid_normal n).strictMono (lt_add_of_pos_right target rl.pos))
  have small : grid n (target+r) ≤ target+grid n rho := by
    rw [grid_add_target]
    exact (isNormal_add_right _).strictMono.monotone ((grid_normal n).strictMono.monotone rr)
  intro xs l last
  constructor
  · intro f
    obtain ⟨e,_,_,_,ec,g,cap,fix⟩ :=
      FirstLongExact.terminal_cap_of_length (terminal old last f) last f
    have le := anchored lr small old g cap fix
    have lf := fix ⟨target,le.le⟩ le
    have fullLim : IsSuccLimit (target+r) := isSuccLimit_add _ rl
    obtain ⟨j,jr,ej⟩ := ((grid_normal n).lt_iff_exists_lt fullLim).mp ec
    have lj : target ≤ j := ((grid_normal n).strictMono.lt_iff_lt.mp
      ((grid_target n).trans_lt (le.trans ej))).le
    let q := j-target
    have sum : target+q=j := Ordinal.add_sub_cancel_of_le lj
    have qr : q < rho := ((isNormal_add_right target).strictMono.lt_iff_lt.mp
      (sum.symm ▸ jr)).trans_le rr
    have jc := (grid_normal n).strictMono jr
    have bound := name_from_fixed old qr (sum.symm ▸ jc) target_index_aligned g cap
      ⟨(grid_target n).trans_le le.le,by simpa only [grid_target] using lf⟩
    rw [sum] at bound
    exact ((not_lt_of_ge bound.le) ej).elim
  · rintro ⟨_,_,_,_,_,⟨h,i,_,hz⟩|⟨_,eq⟩⟩
    · by_cases hn : h ≤ n
      · exact ((UniformScaleBands.no_roof_at_lower_limit hn (isSuccLimit_add _ rl)) hz.symm).elim
      · exact (excluded_high (by omega) (hz.symm ▸ lr.le) hz.symm.le small).elim
    · exact ((ne_of_gt lr) eq).elim

/-- A localized strip can use arbitrarily high older finite scales below 2C.
The only maximum used here is for the local cell descent above 2C. -/
theorem exact_to_local_cut (n : ℕ) (c : O) (upper : c ≤ target+grid n rho) : Exact c := by
  induction c using (wellFounded_lt (α:=O)).induction with
  | h c ih =>
    rcases le_or_gt c target with le|gt
    · exact exact_through_target le
    have old : ∀ z < c, Exact z := fun z zc => ih z zc (zc.le.trans upper)
    let d := c-target
    have sum : target+d=c := Ordinal.add_sub_cancel_of_le gt.le
    have pos : 0 < d := (isNormal_add_right target).strictMono.lt_iff_lt.mp
      (by rwa [add_zero,sum])
    have up : d ≤ grid n rho := (isNormal_add_right target).strictMono.le_iff_le.mp
      (by rwa [sum])
    rcases IndexedRoofGrid.locate (grid_zero n) (grid_normal n) pos up with
      ⟨j,jr,jd,dj⟩|⟨r,rr,rl,dr⟩
    · have low : grid n (target+j) < c := by
        rw [grid_add_target,←sum]
        exact (isNormal_add_right _).strictMono jd
      have high : c ≤ grid n ((target+j)+1) := by
        rw [add_assoc,grid_add_target,←sum]
        exact (isNormal_add_right _).strictMono.monotone dj
      have bt : target≤grid n (target+j) := by rw [grid_add_target]; exact le_self_add
      apply inside_cell n bt low high old
      intro e ec g cap fixed
      have le := anchored gt upper old g cap fixed
      have fix := fixed ⟨target,le.le⟩ le
      exact name_from_fixed old jr low target_index_aligned g cap
        ⟨(grid_target n).trans_le le.le,by simpa only [grid_target] using fix⟩
    · have eq : c=grid n (target+r) := by rw [grid_add_target,←dr,sum]
      have prior : ∀ z < grid n (target+r), Exact z := eq ▸ old
      exact eq.symm ▸ macro_limit rr rl prior

theorem exact_below_triple {c : O} (top : c < target+limit) : Exact c := by
  rcases le_or_gt c target with cle|clt
  · exact exact_to_local_cut 0 c (cle.trans le_self_add)
  · let d := c-target
    have sum : target+d=c := Ordinal.add_sub_cancel_of_le clt.le
    have dl : d < limit := (isNormal_add_right target).strictMono.lt_iff_lt.mp (by rwa [sum])
    obtain ⟨n,dn⟩ := AllFiniteScales.cut_cofinal dl
    exact exact_to_local_cut n c (sum ▸ (isNormal_add_right _).strictMono.monotone dn.le)

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PostInfiniteUniform

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PostInfiniteUniform.exact_below_triple
