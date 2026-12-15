import LogicUnity.CrossRepo.ReflectionExceptionalScaleCore

/-! Exact successor cells above the completed infinite-scale roof. Its
exceptional roof lies on every finite boundary grid, and is not
a member of any new local cell. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ExceptionalScaleBands

open Ordinal Order WaveBoundary IteratedRoofScales FiniteScaleGeometry FiniteScaleGrid
open IndexedRoofGrid TransfiniteNames ScaledCellChart AllFiniteScales ExceptionalScaleCore
open FirstDoubleLimit (target)
open UniformScaleBands (baseIdx midIdx endIdx width_zero base_grid mid_grid end_grid
  mid_end mid_limit aligned_base aligned_mid cap_cofinal cap_levels ends_high no_roof_at_lower_limit)
open TransfiniteWaveInduction (rho cutoff)
open FirstLongExact (terminal_cap_of_length)
open SecondLong (missing_level)
abbrev O := Ordinal.{0}

theorem fixed_after {m : ℕ} {a j e c : O} (old : ∀ z < c, Exact z) (aj : a ≤ j) (jr : j < a+rho) (jc : grid m j < c)
    (aligned : ∀ k, OrdinalSplitGame.unit k∣a) (ae : grid m a < e)
    (g : Map Fact e c true) (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=c)
    (fix : ∀ x : Point e, x.val < e → (g.fn x).val=x.val) : grid m j < e := by
  let r := j-a
  have sum : a+r=j := Ordinal.add_sub_cancel_of_le aj
  have short : r < rho := (isNormal_add_right a).strictMono.lt_iff_lt.mp (by rwa [sum])
  have jc' : grid m (a+r) < c := sum.symm ▸ jc
  have bound := name_from_fixed old short jc' aligned g cap ⟨ae.le,fix _ ae⟩
  rwa [sum] at bound

theorem not_cofinal_in_cell {m : ℕ} {b c : O} (old : ∀ z < c, Exact z)
    (lo : grid m b < c) (hi : c ≤ grid m (b+1)) : ¬ cofinal (AtScale m) c := by
  intro h
  obtain ⟨z,bz,zc,r⟩ := h _ lo
  obtain ⟨k,eq⟩ := aug_on_grid ((scales_exact old _ zc).mp r)
  have less : k < b+1 := (grid_normal m).strictMono.lt_iff_lt.mp (eq.symm ▸ zc.trans_le hi)
  exact not_lt_of_ge (eq ▸ (grid_normal m).strictMono.monotone (lt_add_one_iff.mp less)) bz

theorem restrict_strip {m : ℕ} {b z : O} (bt : target≤grid (m+1) b) (lo : grid (m+1) b < z)
    (hi : z < grid (m+1) (b+1)) (ex : Exact z) : ExactAt m z := by
  intro ys l last
  rw [ex _ _ last]
  constructor
  · rintro ⟨inc,len,step,a,head,⟨k,i,ha,hz⟩|⟨_,rfl⟩⟩
    · have km : k ≤ m := by
        by_contra! gt
        have mk : m+1 ≤ k := gt
        have yes := ends_high mk (hz ▸ lo) (hz ▸ hi.le)
        rcases yes with ⟨rfl,rfl⟩
        exact (ne_of_lt hi) (hz.trans (successor _ _).symm)
      exact ⟨inc,len,step,a,head,k,km,i,ha,hz⟩
    · exact ((not_lt_of_ge bt) lo).elim
  · rintro ⟨inc,len,step,a,head,k,_,i,ha,hz⟩
    exact ⟨inc,len,step,a,head,Or.inl ⟨k,i,ha,hz⟩⟩

theorem protect_lower_successor {m : ℕ} {b j e c : O} (old : ∀ z < c, Exact z) (lo : grid m j < c) (hi : c ≤ grid m (j+1))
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
  · exact fixed_after old jBase first lo (aligned_base b) eBase g cap fix
  · have midJ := le_of_not_gt first
    have midC : grid m (midIdx b) < c := ((grid_normal m).strictMono.monotone midJ).trans_lt lo
    rcases lt_trichotomy e (grid m (midIdx b)) with lt|eq|gt
    · obtain ⟨i,ic,ei⟩ := ((grid_normal m).lt_iff_exists_lt (mid_limit b)).mp lt
      have a : baseIdx b ≤ i := ((grid_normal m).strictMono.lt_iff_lt.mp (eBase.trans ei)).le
      have fc := fixed_after old a ic ((grid_normal m).strictMono ic |>.trans midC)
        (aligned_base b) eBase g cap fix
      exact ((not_lt_of_ge fc.le) ei).elim
    · have marked := grid_limit_roofs old midC.le (mid_limit b)
      have there := (cap_cofinal g cap m).mpr (eq.symm ▸ marked)
      exact (not_cofinal_in_cell old lo hi there).elim
    · exact fixed_after old midJ ((mid_end b).symm ▸ jEnd) lo (aligned_mid b) gt g cap fix

theorem force_lower_limit {m : ℕ} {b i e : O} (lim : IsSuccLimit i) (old : ∀ z < grid m i, Exact z) (it : i ≤ endIdx b)
    (be : grid (m+1) b < e) (ec : e < grid m i)
    (g : Map Fact e (grid m i) true) (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=grid m i)
    (fix : ∀ x : Point e, x.val < e → (g.fn x).val=x.val) :
    e=grid m (midIdx b) ∧ i=endIdx b := by
  have eBase : grid m (baseIdx b) < e := (base_grid m b) ▸ be
  by_cases first : i ≤ midIdx b
  · obtain ⟨j,ji,ej⟩ := ((grid_normal m).lt_iff_exists_lt lim).mp ec
    have bj : baseIdx b ≤ j := ((grid_normal m).strictMono.lt_iff_lt.mp (eBase.trans ej)).le
    have h := fixed_after old bj (ji.trans_le first) ((grid_normal m).strictMono ji)
      (aligned_base b) eBase g cap fix
    exact ((not_lt_of_ge h.le) ej).elim
  · have ci := lt_of_not_ge first
    have eMid : e=grid m (midIdx b) := by
      rcases lt_trichotomy e (grid m (midIdx b)) with lt|eq|gt
      · obtain ⟨j,jm,ej⟩ := ((grid_normal m).lt_iff_exists_lt (mid_limit b)).mp lt
        have bj : baseIdx b ≤ j := ((grid_normal m).strictMono.lt_iff_lt.mp (eBase.trans ej)).le
        have h := fixed_after old bj jm ((grid_normal m).strictMono (jm.trans ci))
          (aligned_base b) eBase g cap fix
        exact ((not_lt_of_ge h.le) ej).elim
      · exact eq
      · obtain ⟨j,ji,ej⟩ := ((grid_normal m).lt_iff_exists_lt lim).mp ec
        have mj : midIdx b ≤ j := ((grid_normal m).strictMono.lt_iff_lt.mp (gt.trans ej)).le
        have h := fixed_after old mj ((mid_end b).symm ▸ ji.trans_le it)
          ((grid_normal m).strictMono ji) (aligned_mid b) gt g cap fix
        exact ((not_lt_of_ge h.le) ej).elim
    refine ⟨eMid,?_⟩
    by_contra! ne
    obtain ⟨k,fail⟩ := missing_level (aligned_mid b) ci ((mid_end b).symm ▸ lt_of_le_of_ne it ne)
    subst e
    have atMid := grid_limit_roofs old ((grid_normal m).strictMono ci).le (mid_limit b)
    have atI := grid_limit_roofs old le_rfl lim
    have em := enumerate_limit old ((grid_normal m).strictMono ci).le (mid_limit b)
    have et := enumerate_limit old le_rfl lim
    have mark := (level_on_index_for (grid_normal m).strictMono em le_rfl k).mpr (aligned_mid b k)
    exact fail ((level_on_index_for (grid_normal m).strictMono et le_rfl k).mp
      ((cap_levels g cap atI atMid k).mpr mark))

theorem base_cell {b c : O}
    (bt : target≤grid 0 b) (lo : grid 0 b < c) (hi : c ≤ grid 0 (b+1)) (old : ∀ z < c, Exact z) : Exact c := by
  have e : grid 0 (b+1)=grid 0 b+rho+rho := by
    rw [successor,high,grid,width_zero,show (2:O)=1+1 by norm_num]
    simp only [←add_assoc,mul_add,mul_one]
  have hl : low 0 b=grid 0 b+rho := by rw [low,grid,width_zero,mul_add,mul_one]
  have bd := (enumerate old lo _ le_rfl).mpr ⟨b,le_rfl,rfl⟩
  intro xs l last
  have step := PostLongBand.band_of_protected_roofs_terminal lo bd (e ▸ hi)
    (fun _ _ endp f => terminal old endp f)
    (fun ys l z fact endp zc => by
      have form := (old z zc ys l endp).mp fact
      have suffix : AugSuffix 0 z := form.2.2.2.choose_spec.2.elim
        (fun ⟨k,i,_,zh⟩ => Or.inl ⟨k,Nat.zero_le _,i,zh⟩) (fun ⟨_,eq⟩ => Or.inr eq)
      obtain ⟨j,eq⟩ := aug_on_grid suffix
      exact eq ▸ (grid_normal 0).strictMono.monotone
        (lt_add_one_iff.mp ((grid_normal 0).strictMono.lt_iff_lt.mp (eq.symm ▸ zc.trans_le hi))))
    (l:=l) last
  rw [step,←e,←hl]
  constructor
  · rintro ⟨inc,len,l2,r,head⟩
    exact ⟨inc,len,l2,low 0 b,head,Or.inl ⟨0,b,rfl,r.trans (successor _ _)⟩⟩
  · rintro ⟨inc,len,l2,a,head,⟨k,i,ha,hc⟩|⟨_,rfl⟩⟩
    · obtain ⟨rfl,rfl⟩ := ends_high (Nat.zero_le k) (hc ▸ lo) (hc ▸ hi)
      exact ⟨inc,len,l2,hc.trans (successor _ _).symm,head.trans (congrArg some ha)⟩
    · exact ((not_lt_of_ge bt) lo).elim

theorem inside_cell (m : ℕ) {b c : O}
    (bt : target≤grid m b) (lo : grid m b < c) (hi : c ≤ grid m (b+1)) (old : ∀ z < c, Exact z)
    (protect : UniformScaleExact.Protected (grid m b) c) : Exact c := by
  induction m generalizing b with
  | zero => exact base_cell bt lo hi old
  | succ m ih =>
    have top : c ≤ grid m (endIdx b) := end_grid m b ▸ hi
    have c0 : 0 < c := zero_le.trans_lt lo
    rcases IndexedRoofGrid.locate (grid_zero m) (grid_normal m) c0 top with
      ⟨j,_,jl,jt⟩|⟨i,it,lim,eq⟩
    · have baseJ : target≤grid m j := by
        by_contra! small
        have js : j<target := (grid_normal m).strictMono.lt_iff_lt.mp ((grid_target m).symm ▸ small)
        have jtgt := (grid_normal m).strictMono.monotone (add_one_le_iff.mpr js)
        exact (not_lt_of_ge (jt.trans (jtgt.trans (grid_target m).le))) (bt.trans_lt lo)
      exact ih baseJ jl jt (fun ec g cap fix =>
        protect_lower_successor old jl jt hi (protect ec g cap fix) ec g cap fix)
    · subst c
      intro xs l last
      constructor
      · intro f
        have len := terminal old last f
        obtain ⟨e,head,_,step,ec,g,cap,fix⟩ := terminal_cap_of_length len last f
        obtain ⟨eh,ie⟩ := force_lower_limit lim old it (protect ec g cap fix) ec g cap fix
        have ha : e=low (m+1) b := eh.trans (mid_grid _ _).symm
        have hc : grid m i=high (m+1) b :=
          (congrArg (grid m) ie).trans ((end_grid m b).symm.trans (successor _ _))
        exact ⟨(fact_shape f).1.1,len,step,e,head,Or.inl ⟨m+1,b,ha,hc⟩⟩
      · rintro ⟨inc,len,l2,a,head,⟨h,j,ha,hc⟩|⟨_,exc⟩⟩
        swap
        · exact ((not_lt_of_ge bt) (exc ▸ lo)).elim
        have mh : m+1 ≤ h := by
          by_contra! small
          exact no_roof_at_lower_limit (show h ≤ m by omega) lim hc.symm
        obtain ⟨hh,jb⟩ := ends_high mh (hc ▸ lo) (hc ▸ hi)
        subst h j
        have ci : grid m i=grid (m+1) (b+1) := hc.trans (successor _ _).symm
        have source : RelocatedScaled.src m (baseIdx b)=low (m+1) b := (mid_grid _ _).symm
        have target : RelocatedScaled.dst m (baseIdx b)=grid m i := (end_grid _ _).symm.trans ci.symm
        have st : RelocatedScaled.src m (baseIdx b) < grid m i :=
          (RelocatedScaled.src_lt_dst _ _).trans_eq target
        have reg : ∀ z, grid m (baseIdx b) < z → z < RelocatedScaled.dst m (baseIdx b) → ExactAt m z := by
          intro z d t
          rw [←base_grid] at d
          rw [target,ci] at t
          exact restrict_strip bt d t (old z (ci.symm ▸ t))
        have skipS (ys : List O) (last : ys.getLast?=some (RelocatedScaled.src m (baseIdx b))) :
            ¬ Fact ys 1 := no_one (fun z lt => old z (lt.trans st)) ys last
        have skipT (ys : List O) (last : ys.getLast?=some (RelocatedScaled.dst m (baseIdx b))) :
            ¬ Fact ys 1 := no_one old ys (target ▸ last)
        exact RelocatedScaled.relocated_fact reg skipS skipT
          ((source.symm ▸ head.trans (congrArg some ha))) (target.symm ▸ last) inc len l2

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ExceptionalScaleBands

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ExceptionalScaleBands.inside_cell
