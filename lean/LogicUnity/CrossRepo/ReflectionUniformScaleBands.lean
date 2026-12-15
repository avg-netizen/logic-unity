import LogicUnity.CrossRepo.ReflectionUniformScaleCore
import LogicUnity.CrossRepo.ReflectionPostLongBand

/-! Uniform ordinal alignment, protection, and local restriction
lemmas for the next-scale induction. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.UniformScaleBands

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open WaveBoundary IteratedRoofScales FiniteScaleGeometry FiniteScaleDerivatives FiniteScaleGrid
open FiniteScaleTests IndexedRoofGrid TransfiniteNames ScaledCellChart UniformScaleCore
open TransfiniteWaveInduction (rho cutoff)
open FirstLongExact (terminal_cap_of_length rho_twice)
open SecondLong (missing_level)
abbrev O := Ordinal.{0}

noncomputable def baseIdx (b : O) : O := rho*(2*b)
noncomputable def midIdx (b : O) : O := baseIdx b+rho
noncomputable def endIdx (b : O) : O := baseIdx b+rho*2

theorem width_zero : width 0=rho := by simp [width]
theorem width_step (m : ℕ) : width (m+1)=width m*rho := by
  simpa [width_zero] using width_product m 0

theorem base_grid (m : ℕ) (b : O) : grid (m+1) b=grid m (baseIdx b) := by
  rw [grid,grid,width_step,baseIdx,mul_assoc,←mul_assoc (2:O) rho,
    show 2*rho=rho from WaveGeometry.two_mul_rho]

theorem mid_grid (m : ℕ) (b : O) : low (m+1) b=grid m (midIdx b) := by
  rw [low,grid,width_step,midIdx,baseIdx,mul_add (2:O),
    ←mul_assoc (2:O) rho,show 2*rho=rho from WaveGeometry.two_mul_rho,
    mul_add (width m),mul_assoc,mul_add (rho),mul_one]
  rw [mul_add]

theorem end_index (b : O) : baseIdx (b+1)=endIdx b := by
  rw [baseIdx,endIdx,baseIdx,mul_add 2,mul_one,mul_add rho]

theorem end_grid (m : ℕ) (b : O) : grid (m+1) (b+1)=grid m (endIdx b) := by
  rw [base_grid,end_index]

theorem mid_end (b : O) : midIdx b+rho=endIdx b := by rw [midIdx,endIdx,add_assoc,←rho_twice]

theorem mid_limit (b : O) : IsSuccLimit (midIdx b) := isSuccLimit_add _ WaveGeometry.rho_limit

theorem mid_lt_end (b : O) : midIdx b < endIdx b := by
  rw [←mid_end]
  exact lt_add_of_pos_right _ WaveGeometry.rho_pos

theorem aligned_base (b : O) (k : ℕ) : OrdinalSplitGame.unit k∣baseIdx b := index_aligned _ k

theorem aligned_mid (b : O) (k : ℕ) : OrdinalSplitGame.unit k∣midIdx b := by
  rw [midIdx,baseIdx,←show rho*(2*b+1)=rho*(2*b)+rho from (by rw [mul_add,mul_one])]
  exact index_aligned _ k

theorem cap_cofinal {e c : O} {high : Bool} (g : Map Fact e c high)
    (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=c) (m : ℕ) :
    cofinal (AtScale m) c ↔ cofinal (AtScale m) e := by
  have eq : g.fn ⟨e,(show e ≤ e from le_rfl)⟩ =
      (⟨c,(show c ≤ c from le_rfl)⟩ : Point c) := Subtype.ext cap
  have pull := map_test g (cofinalBelow Symbol.lt (scaleTest m)) ⟨e,(show e ≤ e from le_rfl)⟩
  rw [eq,cofinal_scale_view,cofinal_scale_view] at pull
  exact pull

theorem cap_levels {e c : O} {high : Bool} (g : Map Fact e c high)
    (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=c) {m : ℕ}
    (cofC : cofinal (AtScale m) c) (cofE : cofinal (AtScale m) e) (k : ℕ) :
    IndexLevel (Closure (AtScale m)) k c ↔ IndexLevel (Closure (AtScale m)) k e := by
  have eq : g.fn ⟨e,(show e ≤ e from le_rfl)⟩ =
      (⟨c,(show c ≤ c from le_rfl)⟩ : Point c) := Subtype.ext cap
  have pull := map_test g (levelTest m k) ⟨e,(show e ≤ e from le_rfl)⟩
  rw [eq] at pull
  exact (scale_level_visible le_rfl high m k (Or.inr cofC)).symm.trans
    (pull.trans (scale_level_visible le_rfl high m k (Or.inr cofE)))

theorem fixed_after {n m : ℕ} {a j e c : O} (mn : m ≤ n)
    (old : ∀ z < c, ExactAt n z) (aj : a ≤ j) (jr : j < a+rho) (jc : grid m j < c)
    (aligned : ∀ k, OrdinalSplitGame.unit k∣a) (ae : grid m a < e)
    (g : Map Fact e c true) (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=c)
    (fix : ∀ x : Point e, x.val < e → (g.fn x).val=x.val) : grid m j < e := by
  let r := j-a
  have sum : a+r=j := Ordinal.add_sub_cancel_of_le aj
  have short : r < rho := (isNormal_add_right a).strictMono.lt_iff_lt.mp (by rwa [sum])
  have jc' : grid m (a+r) < c := sum.symm ▸ jc
  have bound := name_from_fixed mn old short jc' aligned g cap ⟨ae.le,fix _ ae⟩
  rwa [sum] at bound

theorem not_cofinal_in_cell {n m : ℕ} {b c : O} (old : ∀ z < c, ExactAt n z)
    (lo : grid m b < c) (hi : c ≤ grid m (b+1)) : ¬ cofinal (AtScale m) c := by
  intro h
  obtain ⟨z,bz,zc,r⟩ := h _ lo
  obtain ⟨k,eq⟩ := geometric_on_grid ((scales_exact old _ zc).mp r)
  have less : k < b+1 := (grid_normal m).strictMono.lt_iff_lt.mp (eq.symm ▸ zc.trans_le hi)
  exact not_lt_of_ge (eq ▸ (grid_normal m).strictMono.monotone (lt_add_one_iff.mp less)) bz

theorem ends_high {m k : ℕ} {b i : O} (mk : m ≤ k)
    (lo : grid m b < high k i) (hi : high k i ≤ grid m (b+1)) : k=m ∧ i=b := by
  obtain ⟨j,e⟩ := geometric_on_grid (n:=k) ⟨k,mk,le_rfl,i,rfl⟩
  have bj := (grid_normal m).strictMono.lt_iff_lt.mp (e.symm ▸ lo)
  have jb := (grid_normal m).strictMono.le_iff_le.mp (e.symm ▸ hi)
  have eq : j=b+1 := le_antisymm jb (add_one_le_iff.mpr bj)
  have hp : high k i=high m b := e.symm.trans (congrArg (grid m) eq |>.trans (successor m b))
  rcases lt_or_eq_of_le mk with lt|rfl
  · rcases cross_scale lt b i with left|right|nest
    · exact ((ne_of_gt (left.trans (low_lt_high k i))) hp).elim
    · exact ((ne_of_lt (right.trans (low_lt_high m b))) hp).elim
    · exact ((ne_of_gt nest.2) hp).elim
  · have h := (grid_normal m).strictMono.injective ((successor m i).trans (hp.trans (successor m b).symm))
    rw [←succ_eq_add_one,←succ_eq_add_one] at h
    exact ⟨rfl,le_antisymm (succ_le_succ_iff.mp h.le) (succ_le_succ_iff.mp h.ge)⟩

theorem no_roof_at_lower_limit {k m : ℕ} (km : k ≤ m) {i j : O} (lim : IsSuccLimit i) :
    high k j≠grid m i := by
  intro eq
  rcases lt_or_eq_of_le km with lt|rfl
  · obtain ⟨q,ql,he⟩ := limit_cut_coordinates lt.le lim
    have jnext : 2*j+2=q := (isNormal_mul_right (width_pos k)).strictMono.injective
      (show width k*(2*j+2)=width k*q from eq.trans he)
    have first : 2*j+1 < q := by
      rw [←jnext,show (2:O)=1+1 by norm_num,←add_assoc]
      exact lt_add_one _
    have h := ql.isSuccPrelimit.succ_lt first
    rw [succ_eq_add_one,add_assoc,show (1:O)+1=2 by norm_num,jnext] at h
    exact (lt_irrefl _) h
  · have ji := (grid_normal k).strictMono.injective ((successor k j).trans eq)
    have before : j < i := ji ▸ lt_add_one j
    have h := lim.isSuccPrelimit.succ_lt before
    rw [succ_eq_add_one,ji] at h
    exact (lt_irrefl _) h

theorem restrict_strip {n m : ℕ} {b z : O} (mn : m < n) (lo : grid (m+1) b < z)
    (hi : z < grid (m+1) (b+1)) (exact : ExactAt n z) : ExactAt m z := by
  intro ys l last
  rw [exact _ _ last]
  constructor
  · rintro ⟨inc,len,step,a,head,k,kn,i,ha,hz⟩
    have km : k ≤ m := by
      by_contra! gt
      have mk : m+1 ≤ k := gt
      have yes := ends_high mk (hz ▸ lo) (hz ▸ hi.le)
      rcases yes with ⟨rfl,rfl⟩
      exact (ne_of_lt hi) (hz.trans (successor _ _).symm)
    exact ⟨inc,len,step,a,head,k,km,i,ha,hz⟩
  · rintro ⟨inc,len,step,a,head,k,km,i,ha,hz⟩
    exact ⟨inc,len,step,a,head,k,km.trans mn.le,i,ha,hz⟩

theorem protect_lower_successor {n m : ℕ} {b j e c : O} (mn : m ≤ n)
    (old : ∀ z < c, ExactAt n z) (lo : grid m j < c) (hi : c ≤ grid m (j+1))
    (bt : c ≤ grid (m+1) (b+1)) (be : grid (m+1) b < e) (ec : e < c)
    (g : Map Fact e c true) (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=c)
    (fix : ∀ x : Point e, x.val < e → (g.fn x).val=x.val) : grid m j < e := by
  have eBase : grid m (baseIdx b) < e := (base_grid m b) ▸ be
  have jBase : baseIdx b ≤ j := by
    by_contra! small
    have cc := (grid_normal m).strictMono.monotone (add_one_le_iff.mpr small)
    exact (not_lt_of_ge (hi.trans cc)) (eBase.trans ec)
  have jEnd : j < endIdx b := (grid_normal m).strictMono.lt_iff_lt.mp ((end_grid m b) ▸ lo.trans_le bt)
  by_cases first : j < midIdx b
  · exact fixed_after mn old jBase first lo (aligned_base b) eBase g cap fix
  · have midJ := le_of_not_gt first
    have midC : grid m (midIdx b) < c := ((grid_normal m).strictMono.monotone midJ).trans_lt lo
    rcases lt_trichotomy e (grid m (midIdx b)) with lt|eq|gt
    · obtain ⟨i,ic,ei⟩ := ((grid_normal m).lt_iff_exists_lt (mid_limit b)).mp lt
      have a : baseIdx b ≤ i := ((grid_normal m).strictMono.lt_iff_lt.mp (eBase.trans ei)).le
      have fc := fixed_after mn old a ic ((grid_normal m).strictMono ic |>.trans midC)
        (aligned_base b) eBase g cap fix
      exact ((not_lt_of_ge fc.le) ei).elim
    · have marked := grid_limit_roofs mn old midC.le (mid_limit b)
      have there := (cap_cofinal g cap m).mpr (eq.symm ▸ marked)
      exact (not_cofinal_in_cell old lo hi there).elim
    · exact fixed_after mn old midJ ((mid_end b).symm ▸ jEnd) lo (aligned_mid b) gt g cap fix

theorem force_lower_limit {n m : ℕ} {b i e : O} (mn : m ≤ n)
    (lim : IsSuccLimit i) (old : ∀ z < grid m i, ExactAt n z) (it : i ≤ endIdx b)
    (be : grid (m+1) b < e) (ec : e < grid m i)
    (g : Map Fact e (grid m i) true) (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=grid m i)
    (fix : ∀ x : Point e, x.val < e → (g.fn x).val=x.val) :
    e=grid m (midIdx b) ∧ i=endIdx b := by
  have eBase : grid m (baseIdx b) < e := (base_grid m b) ▸ be
  by_cases first : i ≤ midIdx b
  · obtain ⟨j,ji,ej⟩ := ((grid_normal m).lt_iff_exists_lt lim).mp ec
    have bj : baseIdx b ≤ j := ((grid_normal m).strictMono.lt_iff_lt.mp (eBase.trans ej)).le
    have h := fixed_after mn old bj (ji.trans_le first) ((grid_normal m).strictMono ji)
      (aligned_base b) eBase g cap fix
    exact ((not_lt_of_ge h.le) ej).elim
  · have ci := lt_of_not_ge first
    have eMid : e=grid m (midIdx b) := by
      rcases lt_trichotomy e (grid m (midIdx b)) with lt|eq|gt
      · obtain ⟨j,jm,ej⟩ := ((grid_normal m).lt_iff_exists_lt (mid_limit b)).mp lt
        have bj : baseIdx b ≤ j := ((grid_normal m).strictMono.lt_iff_lt.mp (eBase.trans ej)).le
        have h := fixed_after mn old bj jm ((grid_normal m).strictMono (jm.trans ci))
          (aligned_base b) eBase g cap fix
        exact ((not_lt_of_ge h.le) ej).elim
      · exact eq
      · obtain ⟨j,ji,ej⟩ := ((grid_normal m).lt_iff_exists_lt lim).mp ec
        have mj : midIdx b ≤ j := ((grid_normal m).strictMono.lt_iff_lt.mp (gt.trans ej)).le
        have h := fixed_after mn old mj ((mid_end b).symm ▸ ji.trans_le it)
          ((grid_normal m).strictMono ji) (aligned_mid b) gt g cap fix
        exact ((not_lt_of_ge h.le) ej).elim
    refine ⟨eMid,?_⟩
    by_contra! ne
    obtain ⟨k,fail⟩ := missing_level (aligned_mid b) ci ((mid_end b).symm ▸ lt_of_le_of_ne it ne)
    subst e
    have atMid := grid_limit_roofs mn old ((grid_normal m).strictMono ci).le (mid_limit b)
    have atI := grid_limit_roofs mn old le_rfl lim
    have em := enumerate_limit mn old ((grid_normal m).strictMono ci).le (mid_limit b)
    have et := enumerate_limit mn old le_rfl lim
    have mark := (level_on_index_for (grid_normal m).strictMono em le_rfl k).mpr (aligned_mid b k)
    exact fail ((level_on_index_for (grid_normal m).strictMono et le_rfl k).mp
      ((cap_levels g cap atI atMid k).mpr mark))

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.UniformScaleBands

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.UniformScaleBands.protect_lower_successor
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.UniformScaleBands.force_lower_limit
