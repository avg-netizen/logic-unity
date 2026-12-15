import LogicUnity.CrossRepo.ReflectionUniformScaleBands

/-! Exact native canonical rows at every finite scale.
The main induction descends through the scale of the current cell
and uses strong induction on the target cap for its older diagram. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.UniformScaleExact

open Ordinal Order WaveBoundary IteratedRoofScales FiniteScaleGeometry FiniteScaleDerivatives
open FiniteScaleGrid ScaledCellChart UniformScaleCore UniformScaleBands
open TransfiniteWaveInduction (rho cutoff)
open FirstLongExact (terminal_cap_of_length)
abbrev O := Ordinal.{0}

def Protected (d c : O) : Prop :=
  ∀ {e}, e < c → ∀ g : Map Fact e c true,
    (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=c →
    (∀ x : Point e, x.val < e → (g.fn x).val=x.val) → d < e

theorem width_zero : width 0=rho := by simp [width]

theorem base_cell {n : ℕ} {b c : O}
    (lo : grid 0 b < c) (hi : c ≤ grid 0 (b+1)) (old : ∀ z < c, ExactAt n z) : ExactAt n c := by
  have e : grid 0 (b+1)=grid 0 b+rho+rho := by
    rw [successor,high,grid,width_zero,show (2:O)=1+1 by norm_num]
    simp only [←add_assoc,mul_add,mul_one]
  have hl : low 0 b=grid 0 b+rho := by rw [low,grid,width_zero,mul_add,mul_one]
  have bd := (enumerate (Nat.zero_le n) old lo _ le_rfl).mpr ⟨b,le_rfl,rfl⟩
  intro xs l last
  have step := PostLongBand.band_of_protected_roofs_terminal lo bd (e ▸ hi)
    (fun _ _ endp f => terminal old endp f)
    (fun ys l z fact endp zc => by
      obtain ⟨_,_,_,a,head,k,kn,i,_,zh⟩ := (old z zc ys l endp).mp fact
      obtain ⟨j,eq⟩ := geometric_on_grid (n:=n) ⟨k,Nat.zero_le _,kn,i,zh⟩
      exact eq ▸ (grid_normal 0).strictMono.monotone
        (lt_add_one_iff.mp ((grid_normal 0).strictMono.lt_iff_lt.mp (eq.symm ▸ zc.trans_le hi))))
    (l:=l) last
  rw [step,←e,←hl]
  constructor
  · rintro ⟨inc,len,l2,r,head⟩
    exact ⟨inc,len,l2,low 0 b,head,0,Nat.zero_le _,b,rfl,r.trans (successor _ _)⟩
  · rintro ⟨inc,len,l2,a,head,k,kn,i,ha,hc⟩
    obtain ⟨rfl,rfl⟩ := ends_high (Nat.zero_le k) (hc ▸ lo) (hc ▸ hi)
    exact ⟨inc,len,l2,hc.trans (successor _ _).symm,head.trans (congrArg some ha)⟩

theorem inside_cell {n : ℕ} (m : ℕ) (mn : m ≤ n) {b c : O}
    (lo : grid m b < c) (hi : c ≤ grid m (b+1)) (old : ∀ z < c, ExactAt n z)
    (protect : Protected (grid m b) c) : ExactAt n c := by
  induction m generalizing b with
  | zero => exact base_cell lo hi old
  | succ m ih =>
    have ml : m < n := mn
    have top : c ≤ grid m (endIdx b) := end_grid m b ▸ hi
    have c0 : 0 < c := zero_le.trans_lt lo
    rcases IndexedRoofGrid.locate (grid_zero m) (grid_normal m) c0 top with
      ⟨j,_,jl,jt⟩|⟨i,it,lim,eq⟩
    · exact ih ml.le jl jt (fun ec g cap fix =>
        protect_lower_successor ml.le old jl jt hi (protect ec g cap fix) ec g cap fix)
    · subst c
      intro xs l last
      constructor
      · intro f
        have len := terminal old last f
        obtain ⟨e,head,_,step,ec,g,cap,fix⟩ := terminal_cap_of_length len last f
        obtain ⟨eh,ie⟩ := force_lower_limit ml.le lim old it (protect ec g cap fix) ec g cap fix
        have ha : e=low (m+1) b := eh.trans (mid_grid _ _).symm
        have hc : grid m i=high (m+1) b :=
          (congrArg (grid m) ie).trans ((end_grid m b).symm.trans (successor _ _))
        exact ⟨(fact_shape f).1.1,len,step,e,head,m+1,mn,b,ha,hc⟩
      · rintro ⟨inc,len,l2,a,head,h,hn,j,ha,hc⟩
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
          exact restrict_strip ml d t (old z (ci.symm ▸ t))
        have skipS (ys : List O) (last : ys.getLast?=some (RelocatedScaled.src m (baseIdx b))) :
            ¬ Fact ys 1 := no_one (fun z lt => old z (lt.trans st)) ys last
        have skipT (ys : List O) (last : ys.getLast?=some (RelocatedScaled.dst m (baseIdx b))) :
            ¬ Fact ys 1 := no_one old ys (target ▸ last)
        exact RelocatedScaled.relocated_fact reg skipS skipT
          ((source.symm ▸ head.trans (congrArg some ha))) (target.symm ▸ last) inc len l2

theorem macro_limit {n : ℕ} {i : O} (ir : i ≤ rho) (lim : IsSuccLimit i)
    (old : ∀ z < grid n i, ExactAt n z) : ExactAt n (grid n i) := by
  intro xs l last
  constructor
  · intro f
    obtain ⟨_,_,_,e,_,_,ec,g,pins⟩ := (fact_iff_candidate last).mp f
    change Map Fact e (grid n i) (l != 1) at g
    obtain ⟨j,ji,ej⟩ := ((grid_normal n).lt_iff_exists_lt lim).mp ec
    have jc := (grid_normal n).strictMono ji
    have z0 : ∃ e0 : grid n 0 ≤ e, (g.fn ⟨grid n 0,e0⟩).val=grid n 0 := by
      rw [grid_zero]
      exact ⟨zero_le,zero_fixed g⟩
    have fixed := name_from_fixed le_rfl old (r:=j) (ji.trans_le ir)
      (by simpa only [zero_add] using jc)
      (fun _ => dvd_zero _) g pins.cap z0
    rw [zero_add] at fixed
    exact ((not_lt_of_ge fixed.le) ej).elim
  · rintro ⟨_,_,_,a,head,k,kn,j,ha,hc⟩
    exact (no_roof_at_lower_limit kn lim hc.symm).elim

theorem at_zero (n : ℕ) : ExactAt n 0 := by
  intro xs l last
  constructor
  · intro f
    obtain ⟨_,_,_,e,_,_,ec,_,_⟩ := (fact_iff_candidate last).mp f
    exact ((not_lt_of_ge (zero_le : 0 ≤ e)) ec).elim
  · rintro ⟨_,_,_,a,head,k,kn,j,ha,hc⟩
    exact (not_lt_of_ge (hc ▸ (zero_le : 0 ≤ low k j)) (low_lt_high k j)).elim

/-- Every finite number of native scales is exact through its
transfinite macro cutoff. No earlier terminal cutoff or higher
map is assumed. -/
theorem exact_finite_scales (n : ℕ) (c : O) (upper : c ≤ grid n rho) : ExactAt n c := by
  induction c using (wellFounded_lt (α:=O)).induction with
  | h c ih =>
    by_cases zero : c=0
    · rw [zero]; exact at_zero n
    · have old : ∀ z < c, ExactAt n z := fun z zc => ih z zc (zc.le.trans upper)
      rcases IndexedRoofGrid.locate (grid_zero n) (grid_normal n)
        (lt_of_le_of_ne zero_le (Ne.symm zero)) upper with
        ⟨j,jr,lo,hi⟩|⟨i,ir,lim,e⟩
      · apply inside_cell n le_rfl lo hi old
        intro e ec g cap fix
        have z0 : ∃ e0 : grid n 0 ≤ e, (g.fn ⟨grid n 0,e0⟩).val=grid n 0 := by
          rw [grid_zero]
          exact ⟨zero_le,zero_fixed g⟩
        have fixed := name_from_fixed le_rfl old (r:=j) jr (by simpa only [zero_add] using lo)
          (fun _ => dvd_zero _) g cap z0
        rwa [zero_add] at fixed
      · subst c
        exact macro_limit ir lim old

/-- The n-th finite-scale cutoff is ρ^(n+2). -/
theorem finite_cut_formula (n : ℕ) : grid n rho=width (n+1) := by
  rw [grid,show 2*rho=rho from WaveGeometry.two_mul_rho,width_step]

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.UniformScaleExact

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.UniformScaleExact.inside_cell
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.UniformScaleExact.exact_finite_scales
