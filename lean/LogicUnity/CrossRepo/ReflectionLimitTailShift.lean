import LogicUnity.CrossRepo.ReflectionAllFiniteScales

/-! Native signed translation of tails ending at the first
infinite-scale cutoff. This constructs a row isomorphism on two
open interval models, not an elementary cap map. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LimitTailShift

open Ordinal Order TaggedSumGame FiniteScaleGeometry FiniteScaleGrid FiniteScaleTranslation
open ScaledCellChart UniformScaleBands UniformScaleExact UniformScaleCore AllFiniteScales
open TransfiniteWaveInduction (rho)
abbrev O := Ordinal.{0}

noncomputable def cut (h : ℕ) : O := width h*ω

theorem cut_before_next (h : ℕ) : cut h < width (h+1) := by
  rw [cut,width_step]
  apply (isNormal_mul_right (width_pos h)).strictMono
  change ω < ω^(ω:O)
  calc
    ω=ω^(1:O) := (opow_one _).symm
    _ < ω^(ω:O) := (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0

theorem cut_lt (h : ℕ) : cut h < limit := (cut_before_next h).trans (width_lt_limit (h+1))

theorem cut_cofinal {z : O} (zL : z < limit) : ∃ h, z < cut h := by
  obtain ⟨n,hn⟩ := AllFiniteScales.cut_cofinal zL
  rw [finite_cut_formula] at hn
  refine ⟨n+1,hn.trans_le ?_⟩
  unfold cut
  have q := (isNormal_mul_right (width_pos (n+1))).strictMono
    (show (1:O) < ω from one_lt_omega0)
  simpa only [mul_one] using q.le

theorem cut_alignment {k h : ℕ} (kh : k ≤ h) :
    ∃ j, IsSuccLimit j ∧ cut h=width k*j := by
  rcases lt_or_eq_of_le kh with lt|rfl
  · obtain ⟨d,dw⟩ := width_factor lt
    exact ⟨width d*ω,isSuccLimit_mul_right (width_pos d) isSuccLimit_omega0,
      by rw [cut,dw,mul_assoc]⟩
  · exact ⟨ω,isSuccLimit_omega0,rfl⟩

theorem cut_on_grid {k h : ℕ} (kh : k ≤ h) : ∃ j, cut h=grid k j := by
  obtain ⟨j,jl,eq⟩ := cut_alignment kh
  have dvd : (ω:O)∣j := isSuccPrelimit_iff_omega0_dvd.mp jl.isSuccPrelimit
  have tw : 2*j=j := Ordinal.mul_omega0_dvd
    (by exact_mod_cast (show (0:ℕ) < 2 by decide))
    (by exact_mod_cast (natCast_lt_omega0 2)) dvd
  exact ⟨j,by rw [grid,tw,←eq]⟩

theorem width_absorb {k : ℕ} {d q : O} (small : d < width k) (pos : 0 < q) :
    d+width k*q=width k*q := by
  have pow : width k=ω^(ω*((k+1:ℕ):O)) := by
    unfold width
    change (ω^(ω:O))^((k+1:ℕ):O)=_
    rw [←opow_mul]
  have absorb : d+width k=width k := by
    rw [pow] at small ⊢
    exact add_omega0_opow small
  obtain ⟨r,eq⟩ := exists_add_of_le (one_le_iff_pos.mpr pos)
  rw [eq,mul_add,mul_one,←add_assoc,absorb]

theorem high_absorb {h k : ℕ} (hk : h < k) (i : O) : cut h+high k i=high k i := by
  apply width_absorb ((cut_before_next h).trans_le (width_mono hk))
  exact zero_le.trans_lt (lt_add_of_pos_right _ (by exact_mod_cast (show (0:ℕ) < 2 by decide)))

theorem low_absorb {h k : ℕ} (hk : h < k) (i : O) : cut h+low k i=low k i :=
  width_absorb ((cut_before_next h).trans_le (width_mono hk)) (zero_le.trans_lt (lt_add_one _))

theorem pair_shift (h : ℕ) (a c : O) :
    PairAtSomeScale (cut h+a) (cut h+c) ↔ PairAtSomeScale a c := by
  constructor
  · rintro ⟨k,i,ha,hc⟩
    rcases lt_or_ge h k with big|small
    · exact ⟨k,i,(isNormal_add_right (cut h)).strictMono.injective
        (ha.trans (low_absorb big i).symm),
        (isNormal_add_right (cut h)).strictMono.injective (hc.trans (high_absorb big i).symm)⟩
    · obtain ⟨j,eq⟩ := cut_on_grid small
      rw [eq] at ha hc
      obtain ⟨r,lo,hi⟩ := (translated_pair_iff le_rfl j (le_self_add : grid k j ≤ grid k j+a)).mp
        ⟨i,ha,hc⟩
      exact ⟨k,r,(isNormal_add_right _).strictMono.injective lo,
        (isNormal_add_right _).strictMono.injective hi⟩
  · rintro ⟨k,i,rfl,rfl⟩
    rcases lt_or_ge h k with big|small
    · exact ⟨k,i,low_absorb big i,high_absorb big i⟩
    · obtain ⟨j,eq⟩ := cut_on_grid small
      rw [eq]
      exact ⟨k,j+i,low_translate _ _ _,high_translate _ _ _⟩

theorem no_cross_cut {h : ℕ} {a c : O} (left : a < cut h) (endp : PairAtSomeScale a c) : c < cut h := by
  obtain ⟨k,i,rfl,rfl⟩ := endp
  have kh : k ≤ h := by
    by_contra! big
    have one : (1:O) ≤ 2*i+1 := le_add_self
    have h1 : width k ≤ low k i := by
      simpa only [low,mul_one] using (isNormal_mul_right (width_pos k)).strictMono.monotone one
    exact (not_lt_of_ge ((cut_before_next h).le.trans ((width_mono big).trans h1))) left
  obtain ⟨q,ql,eq⟩ := cut_alignment kh
  rw [low,eq] at left
  have lt := (isNormal_mul_right (width_pos k)).strictMono.lt_iff_lt.mp left
  have s := ql.isSuccPrelimit.succ_lt lt
  rw [succ_eq_add_one,add_assoc,show (1:O)+1=2 by norm_num] at s
  rw [high,eq]
  exact (isNormal_mul_right (width_pos k)).strictMono s

theorem add_limit (h : ℕ) : cut h+limit=limit := by
  rw [limit_formula]
  exact add_omega0_opow (limit_formula ▸ cut_lt h)

/-- True ordinal translation after a safely aligned earlier cut. -/
noncomputable def tailEquiv (h : ℕ) : Set.Iio limit ≃ Set.Ico (cut h) limit :=
  Equiv.ofBijective
    (fun x => ⟨cut h+x.val,le_self_add,by
      calc
        cut h+x.val < cut h+limit := (isNormal_add_right _).strictMono x.prop
        _ = limit := add_limit h⟩)
    ⟨by
      intro a b g
      apply Subtype.ext
      exact (isNormal_add_right _).strictMono.injective (congrArg Subtype.val g),
    by
      intro z
      have sub : cut h+(z.val-cut h)=z.val := Ordinal.add_sub_cancel_of_le z.prop.1
      have lt : z.val-cut h < limit := (isNormal_add_right (cut h)).strictMono.lt_iff_lt.mp
        (by rw [sub,add_limit]; exact z.prop.2)
      exact ⟨⟨z.val-cut h,lt⟩,Subtype.ext sub⟩⟩


theorem fact_shift (h : ℕ) (ys : List O) (l : ℕ)
    (bound : ∀ y ∈ ys, y < limit) :
    Fact ys l ↔ Fact (ys.map (cut h+·)) l := by
  cases ys with
  | nil => simp [Fact]
  | cons a xs =>
    let ys := a::xs
    have ne : ys ≠ [] := by simp [ys]
    let c := ys.getLast ne
    have lc : ys.getLast?=some c := List.getLast?_eq_some_getLast ne
    have cb : c < limit := bound c (List.getLast_mem ne)
    have cb' : cut h+c < limit := by
      calc
        cut h+c < cut h+limit := (isNormal_add_right _).strictMono cb
        _ = limit := add_limit h
    have lc' : (ys.map (cut h+·)).getLast?=some (cut h+c) := by simp [List.getLast?_map,lc]
    change Fact ys l ↔ Fact (ys.map (cut h+·)) l
    rw [exact_below_limit cb lc,exact_below_limit cb' lc']
    have inc : (ys.map (cut h+·)).Pairwise (· < ·) ↔ ys.Pairwise (· < ·) := by
      rw [List.pairwise_map]
      apply List.Pairwise.iff
      intro x y
      exact (isNormal_add_right _).strictMono.lt_iff_lt
    simp only [ShapeAtSomeScale,List.length_map,inc,List.head?_map,List.head?_cons,ys,
      Option.map_some,Option.some.injEq,exists_eq_left']
    rw [pair_shift]

/-- The literal signed row structure on the open cutoff is isomorphic
to a cofinal tail after any aligned cut. This is not an elementary cap map. -/
noncomputable def tailIso (h : ℕ) :
    RowIso (X:=Set.Iio limit) (fun xs l => Fact (xs.map Subtype.val) l)
      (fun (xs : List (Set.Ico (cut h) limit)) l => Fact (xs.map Subtype.val) l) where
  equiv := tailEquiv h
  order a b := (isNormal_add_right (cut h)).strictMono.lt_iff_lt.symm
  rows xs l := by
    rw [List.map_map]
    change Fact (xs.map Subtype.val) l ↔ Fact (xs.map (fun x => cut h+x.val)) l
    simpa only [List.map_map,Function.comp_def] using
      fact_shift h (xs.map Subtype.val) l (by
        intro z hz
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
        exact x.prop)

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LimitTailShift

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LimitTailShift.pair_shift
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LimitTailShift.tailEquiv

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LimitTailShift.tailIso
