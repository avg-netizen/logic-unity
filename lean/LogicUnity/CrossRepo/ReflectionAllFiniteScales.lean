import LogicUnity.CrossRepo.ReflectionUniformScaleExact

/-! The limit of the complete finite-scale native classifications.
This is not a claim about the native diagram above the limit. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AllFiniteScales

open Ordinal Order WaveBoundary IteratedRoofScales FiniteScaleGeometry FiniteScaleGrid FiniteScaleDerivatives
open ScaledCellChart UniformScaleCore UniformScaleExact
open TransfiniteWaveInduction (rho cutoff)
abbrev O := Ordinal.{0}

noncomputable def limit : O := rho^(ω:O)

theorem limit_formula : limit=ω^(ω^(2:O)) := by
  change (ω^(ω:O))^(ω:O)=_
  rw [←opow_mul,show (2:O)=1+1 by norm_num,opow_add_one,opow_one]

theorem rho_gt_one : 1 < rho :=
  one_lt_omega0.trans_le (Ordinal.right_le_opow ω one_lt_omega0)

theorem width_lt_limit (n : ℕ) : width n < limit :=
  (opow_lt_opow_iff_right rho_gt_one).mpr (natCast_lt_omega0 (n+1))

theorem width_mono : Monotone width := by
  intro n m nm
  exact opow_le_opow_right WaveGeometry.rho_pos (by exact_mod_cast (show n+1 ≤ m+1 by omega))

theorem cut_cofinal {z : O} (zL : z < limit) : ∃ n : ℕ, z < grid n rho := by
  letI : Nonempty (Set.Iio (ω:O)) := ⟨⟨0,omega0_pos⟩⟩
  change z < WaveGeometry.ρ^(ω:O) at zL
  rw [opow_limit WaveGeometry.rho_pos.ne' isSuccLimit_omega0,Ordinal.lt_iSup_iff] at zL
  obtain ⟨q,hq⟩ := zL
  obtain ⟨k,eq⟩ := lt_omega0.mp q.prop
  have lt : z < WaveGeometry.ρ^(k:O) := by simpa only [eq] using hq
  change z < rho^(k:O) at lt
  refine ⟨k,lt.trans_le ?_⟩
  rw [finite_cut_formula,width]
  exact opow_le_opow_right WaveGeometry.rho_pos (by exact_mod_cast (show k ≤ k+1+1 by omega))

def PairAtSomeScale (a c : O) : Prop := ∃ h i, a=low h i ∧ c=high h i

def ShapeAtSomeScale (c : O) (xs : List O) (l : ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2 ≤ l ∧
    ∃ a, xs.head?=some a ∧ PairAtSomeScale a c

theorem exact_below_limit {c : O} (cut : c < limit) {xs : List O} {l : ℕ}
    (last : xs.getLast?=some c) : Fact xs l ↔ ShapeAtSomeScale c xs l := by
  obtain ⟨n,nc⟩ := cut_cofinal cut
  constructor
  · intro f
    obtain ⟨inc,len,l2,a,head,k,_,i,ha,hc⟩ := (exact_finite_scales n c nc.le _ _ last).mp f
    exact ⟨inc,len,l2,a,head,k,i,ha,hc⟩
  · rintro ⟨inc,len,l2,a,head,k,i,ha,hc⟩
    let m := max n k
    have cm : c ≤ grid m rho := nc.le.trans (by
      rw [finite_cut_formula,finite_cut_formula]
      exact width_mono (Nat.succ_le_succ (le_max_left _ _)))
    exact (exact_finite_scales m c cm _ _ last).mpr ⟨inc,len,l2,a,head,k,le_max_right _ _,i,ha,hc⟩

def Suffix (k : ℕ) (z : O) : Prop := ∃ h≥k, ∃ i, z=high h i

theorem roof_below_limit {z : O} (cut : z < limit) : Roof z ↔ Suffix 0 z := by
  constructor
  · rintro ⟨x,y,f⟩
    obtain ⟨_,_,_,_,_,h,i,_,hz⟩ := (exact_below_limit cut rfl).mp f
    exact ⟨h,Nat.zero_le _,i,hz⟩
  · rintro ⟨h,_,i,rfl⟩
    have ab : low h i < low h i+1 := lt_add_one _
    have bc := pair_head_gap h i
    exact ⟨low h i,low h i+1,(exact_below_limit cut rfl).mpr
      ⟨by simp [ab,bc,ab.trans bc],rfl,by decide,low h i,rfl,h,i,rfl,rfl⟩⟩

theorem suffix_derivative (m : ℕ) (z : O) :
    Suffix m z ∧ cofinal (Suffix m) z ↔ Suffix (m+1) z := by
  constructor
  · rintro ⟨⟨h,mh,i,rfl⟩,cof⟩
    have strict : m < h := by
      rcases lt_or_eq_of_le mh with lt|rfl
      · exact lt
      · obtain ⟨y,lo,hi,k,mk,j,eq⟩ := cof _ (low_lt_high m i)
        have q : Geometric m k y := ⟨k,mk,le_rfl,j,eq⟩
        obtain ⟨b,rfl⟩ := same_or_larger_on_grid q
        have normal := (isNormal_mul_right (width_pos m)).strictMono
        have bl : 2*i+1 < b := normal.lt_iff_lt.mp lo
        have bh : b < 2*i+2 := normal.lt_iff_lt.mp hi
        have bad : 2*i+1+1 ≤ b := add_one_le_iff.mpr bl
        rw [add_assoc,show (1:O)+1=2 by norm_num] at bad
        exact ((not_lt_of_ge bad) bh).elim
    exact ⟨h,strict,i,rfl⟩
  · rintro ⟨h,mh,i,rfl⟩
    have a := cofinal_at_larger_scale (show m < h from mh) (show h ≤ h from le_rfl) i
    refine ⟨⟨h,(Nat.le_succ _).trans mh,i,rfl⟩,?_⟩
    intro q qi
    obtain ⟨y,lo,hi,k,mk,_,j,e⟩ := a q qi
    exact ⟨y,lo,hi,k,mk,j,e⟩

theorem levels_below_limit (k : ℕ) {z : O} (cut : z < limit) : AtScale k z ↔ Suffix k z := by
  induction k generalizing z with
  | zero => exact roof_below_limit cut
  | succ k ih =>
    change (AtScale k z ∧ cofinal (AtScale k) z) ↔ _
    rw [←suffix_derivative]
    apply and_congr (ih cut)
    unfold cofinal
    apply forall_congr'
    intro q
    apply imp_congr Iff.rfl
    apply exists_congr
    intro y
    exact and_congr Iff.rfl (and_congr_right (fun yz => ih (yz.trans cut)))

theorem all_cofinal_at_limit (k : ℕ) : cofinal (AtScale k) limit := by
  intro q ql
  obtain ⟨n,nq⟩ := cut_cofinal ql
  let h := max (n+1) k
  have below : high h 0 < limit := by
    have h' : high h 0 < grid h rho := by
      rw [high,grid,mul_zero,zero_add]
      apply (isNormal_mul_right (width_pos h)).strictMono
      rw [show 2*rho=rho from WaveGeometry.two_mul_rho]
      exact (natCast_lt_omega0 2).trans_le (Ordinal.right_le_opow ω one_lt_omega0)
    exact h'.trans (finite_cut_formula h ▸ width_lt_limit (h+1))
  have top : width h < high h 0 := by
    unfold high
    rw [mul_zero,zero_add]
    simpa only [mul_one] using (isNormal_mul_right (width_pos h)).strictMono (show (1:O) < 2 by exact_mod_cast (show (1:ℕ) < 2 by decide))
  have qh : q < width h := nq.trans_le (finite_cut_formula n ▸ width_mono (le_max_left _ _))
  exact ⟨high h 0,qh.trans top,below,
    (levels_below_limit k below).mpr ⟨h,le_max_right _ _,0,rfl⟩⟩

theorem earlier_misses_scale (e : O) (_ : 0 < e) (el : e < limit) :
    ∃ k, ∀ z < e, ¬ AtScale k z := by
  obtain ⟨n,nc⟩ := cut_cofinal el
  refine ⟨n+1,?_⟩
  intro z ze seen
  obtain ⟨j,nj,i,zj⟩ := (levels_below_limit (n+1) (ze.trans el)).mp seen
  have zbig : width j ≤ z := by
    rw [zj,high]
    simpa only [mul_one] using (isNormal_mul_right (width_pos j)).strictMono.monotone
      (show (1:O) ≤ 2*i+2 from le_add_self.trans' (by exact_mod_cast (show (1:ℕ) ≤ 2 by decide)))
  have zsmall : z < width (n+1) := finite_cut_formula n ▸ ze.trans nc
  exact (not_lt_of_ge ((width_mono nj).trans zbig)) zsmall

/-- The accumulation of all the finite scale roofs does not itself
support any literal native row. -/
theorem no_fact_at_limit {xs : List O} {l : ℕ} (last : xs.getLast?=some limit) : ¬ Fact xs l :=
  no_fact_at_scale_limit all_cofinal_at_limit earlier_misses_scale last

theorem no_nonterminal_through_limit {c : O} {xs : List O} {l : ℕ}
    (f : Fact xs l) (last : xs.getLast?=some c) (wide : l+1 < xs.length) :
    limit+cutoff+cutoff < c := by
  have unique {a x y u v : O} (le : a ≤ limit) (p : Fact [x,y,a] 2) (q : Fact [u,v,a] 2) : x=u := by
    rcases lt_or_eq_of_le le with lt|rfl
    · obtain ⟨n,nc⟩ := cut_cofinal lt
      exact unique_at (exact_finite_scales n a nc.le) p q
    · exact ((no_fact_at_limit rfl) p).elim
  have h := nonterminal_beyond_unique_cut (D:=limit) f last wide unique
  simpa only [←TransfiniteWaveInduction.cutoff_formula] using h

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AllFiniteScales

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AllFiniteScales.exact_below_limit
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AllFiniteScales.no_fact_at_limit
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.AllFiniteScales.no_nonterminal_through_limit
