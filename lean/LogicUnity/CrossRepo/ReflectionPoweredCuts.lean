import LogicUnity.CrossRepo.ReflectionTripleGameTypes

/-! The powered cuts used in finite-type pumping are aligned at
all earlier finite scales, while their cell indices can dominate
any prescribed finite quantifier rank. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PoweredCuts

open Ordinal Order TaggedSumGame FiniteScaleGeometry FiniteScaleGrid FiniteScaleTranslation
open ScaledCellChart AllFiniteScales
open TransfiniteWaveInduction (rho)
open OrdinalSplitGame (unit unit_pos unit_succ unit_succ_limit CutEq cut_game)
open UniformScaleExact (finite_cut_formula exact_finite_scales)
abbrev O := Ordinal.{0}

noncomputable def powered (h m : ℕ) : O := width h*unit (m+1)

theorem power_lt_rho (m : ℕ) : unit m<rho :=
  (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 m)

theorem powered_before_next (h m : ℕ) : powered h m < width (h+1) := by
  rw [powered,UniformScaleBands.width_step]
  exact (isNormal_mul_right (width_pos h)).strictMono (power_lt_rho _)

theorem powered_lt_limit (h m : ℕ) : powered h m < limit :=
  (powered_before_next h m).trans (width_lt_limit (h+1))

theorem powered_ge_width (h m : ℕ) : width h ≤ powered h m := by
  unfold powered
  have a : (1:O) ≤ unit (m+1) := one_le_iff_pos.mpr (unit_pos _)
  simpa only [mul_one] using (isNormal_mul_right (width_pos h)).strictMono.monotone a

theorem powered_lt {h k m : ℕ} (lt : h<k) : powered h m < powered k m :=
  (powered_before_next h m).trans_le ((width_mono lt).trans (powered_ge_width k m))

theorem powered_eq_exp (h m : ℕ) : powered h m=ω^(ω*((h+1:ℕ):O)+((m+1:ℕ):O)) := by
  unfold powered width unit
  change (ω^(ω:O))^((h+1:ℕ):O)*ω^((m+1:ℕ):O)=_
  rw [←opow_mul,←opow_add]

theorem powered_add {h k m : ℕ} (hk : h<k) : powered h m+powered k m=powered k m := by
  have lt := powered_lt (m:=m) hk
  rw [powered_eq_exp k m] at lt ⊢
  exact add_omega0_opow lt

theorem powered_add_limit (h m : ℕ) : powered h m+limit=limit := by
  rw [limit_formula]
  exact add_omega0_opow (limit_formula ▸ powered_lt_limit _ _)

theorem powered_alignment {k h : ℕ} (kh : k≤h) (m : ℕ) :
    ∃ j, IsSuccLimit j ∧ powered h m=width k*j := by
  rcases lt_or_eq_of_le kh with lt|rfl
  · obtain ⟨d,dw⟩ := width_factor lt
    exact ⟨width d*unit (m+1),isSuccLimit_mul_right (width_pos d) (unit_succ_limit m),
      by rw [powered,dw,mul_assoc]⟩
  · exact ⟨unit (m+1),unit_succ_limit m,rfl⟩

theorem two_absorb {j : O} (jl : IsSuccLimit j) : 2*j=j := Ordinal.mul_omega0_dvd
  (by exact_mod_cast (show (0:ℕ)<2 by decide))
  (by exact_mod_cast (natCast_lt_omega0 2))
  (isSuccPrelimit_iff_omega0_dvd.mp jl.isSuccPrelimit)

theorem powered_on_grid {k h : ℕ} (kh : k≤h) (m : ℕ) : ∃ j, powered h m=grid k j := by
  obtain ⟨j,jl,eq⟩ := powered_alignment kh m
  exact ⟨j,by rw [grid,two_absorb jl,←eq]⟩

theorem powered_no_cross {h m : ℕ} {a c : O} (small : a<powered h m)
    (pair : PairAtSomeScale a c) : c<powered h m := by
  obtain ⟨k,i,rfl,rfl⟩ := pair
  have kh : k≤h := by
    by_contra! big
    have top : width k≤low k i := by
      simpa only [low,mul_one] using (isNormal_mul_right (width_pos k)).strictMono.monotone
        (show (1:O)≤2*i+1 from le_add_self)
    exact (not_lt_of_ge ((powered_before_next h m).le.trans ((width_mono big).trans top))) small
  obtain ⟨j,jl,eq⟩ := powered_alignment kh m
  rw [eq,low] at small
  have lt := (isNormal_mul_right (width_pos k)).strictMono.lt_iff_lt.mp small
  have q := jl.isSuccPrelimit.succ_lt lt
  rw [succ_eq_add_one,add_assoc,show (1:O)+1=2 by norm_num] at q
  rw [high,eq]
  exact (isNormal_mul_right (width_pos k)).strictMono q

theorem powered_pair (h m : ℕ) (a c : O) :
    PairAtSomeScale (powered h m+a) (powered h m+c) ↔ PairAtSomeScale a c := by
  let d := powered h m
  have ha {k : ℕ} {q : O} (kh : h<k) (qp : 0<q) : d+width k*q=width k*q :=
    LimitTailShift.width_absorb ((powered_before_next h m).trans_le (width_mono kh)) qp
  constructor
  · rintro ⟨k,i,hx,hz⟩
    rcases lt_or_ge h k with big|small
    · have lo : d+low k i=low k i := ha big (zero_le.trans_lt (lt_add_one _))
      have hi : d+high k i=high k i := ha big
        (zero_le.trans_lt (lt_add_of_pos_right _ (by exact_mod_cast (show (0:ℕ)<2 by decide))))
      exact ⟨k,i,(isNormal_add_right d).strictMono.injective (hx.trans lo.symm),
        (isNormal_add_right d).strictMono.injective (hz.trans hi.symm)⟩
    · obtain ⟨j,eq⟩ := powered_on_grid small m
      rw [eq] at hx hz
      obtain ⟨r,lo,hi⟩ := (translated_pair_iff le_rfl j (le_self_add : grid k j ≤ grid k j+a)).mp
        ⟨i,hx,hz⟩
      exact ⟨k,r,(isNormal_add_right _).strictMono.injective lo,
        (isNormal_add_right _).strictMono.injective hi⟩
  · rintro ⟨k,i,rfl,rfl⟩
    rcases lt_or_ge h k with big|small
    · exact ⟨k,i,ha big (zero_le.trans_lt (lt_add_one _)),
        ha big (zero_le.trans_lt (lt_add_of_pos_right _ (by exact_mod_cast (show (0:ℕ)<2 by decide))))⟩
    · obtain ⟨j,eq⟩ := powered_on_grid small m
      rw [eq]
      exact ⟨k,j+i,low_translate _ _ _,high_translate _ _ _⟩

def OpenRows (c : O) (xs : List (Set.Iio c)) (l : ℕ) : Prop := Fact (xs.map Subtype.val) l

theorem zero_cell (h : ℕ) {a : O} (lim : IsSuccLimit a) :
    grid h 0+cellWidth h*a=width h*a := by
  rw [grid_zero,zero_add,cellWidth,mul_assoc,two_absorb lim]

noncomputable def zeroChart (h : ℕ) {a : O} (lim : IsSuccLimit a) (ar : a≤rho) :
    RowIso (X:=RightClosedCells.Blocks (cellWidth h) a) (sumRows (LocalRows h)) (OpenRows (width h*a)) := by
  have old : ∀ z, grid h 0≤z → z<grid h 0+cellWidth h*a → ExactAt h z := by
    intro z _ zz
    apply exact_finite_scales
    rw [zero_cell h lim] at zz
    have e : width h*rho=grid h rho := by
      rw [grid,two_absorb (show IsSuccLimit rho from WaveGeometry.rho_limit)]
    exact e ▸ zz.le.trans ((isNormal_mul_right (width_pos h)).strictMono.monotone ar)
  let iso := scaledTailIso lim old
  have ez := zero_cell h lim
  let e : Set.Ico (grid h 0) (grid h 0+cellWidth h*a) ≃ Set.Iio (width h*a) :=
    ⟨fun x => ⟨x.val,ez ▸ x.prop.2⟩,fun x => ⟨x.val,by rw [grid_zero]; exact zero_le,ez.symm ▸ x.prop⟩,
      fun _ => rfl,fun _ => rfl⟩
  refine ⟨iso.equiv.trans e,iso.order,?_⟩
  intro xs l
  have q := iso.rows xs l
  unfold Native at q
  rw [List.map_map] at q
  unfold OpenRows
  rw [List.map_map]
  exact q

noncomputable def symmIso {X Y : Type*} [LT X] [LT Y]
    {R : List X → ℕ → Prop} {S : List Y → ℕ → Prop} (e : RowIso R S) : RowIso S R where
  equiv := e.equiv.symm
  order a b := by
    have g := e.order (e.equiv.symm a) (e.equiv.symm b)
    simpa only [Equiv.apply_symm_apply] using g.symm
  rows xs l := by
    have g := e.rows (xs.map e.equiv.symm) l
    have eq : e.equiv ∘ e.equiv.symm = id := by funext x; simp
    rw [List.map_map,eq,List.map_id] at g
    exact g.symm

theorem power_index_game (d : ℕ) {r : O} (rp : 0<r) :
    Game (emptyRows (Set.Iio (unit (d+3)))) (emptyRows (Set.Iio (unit (d+3)*r)))
      (d+2) Fin.elim0 Fin.elim0 := by
  apply cut_game
  refine Or.inr ⟨ω,ω*r,0,omega0_pos,mul_pos omega0_pos rp,unit_pos _,?_,?_⟩
  · rw [add_zero]
    exact unit_succ (d+2)
  · rw [add_zero,unit_succ (d+2),mul_assoc]

/-- The concrete powered models compare at every requested finite
depth to their double and to their omega power. -/
theorem powered_game (h d : ℕ) {r : O} (rp : 0<r)
    (rl : IsSuccLimit (unit (d+3)*r)) (rr : unit (d+3)*r≤rho) :
    Game (OpenRows (width h*unit (d+3))) (OpenRows (width h*(unit (d+3)*r)))
      d Fin.elim0 Fin.elim0 := by
  let lhs := zeroChart h (unit_succ_limit (d+2)) (power_lt_rho _).le
  let rhs := zeroChart h rl rr
  have tag := tagged_of_pure (power_index_game d rp)
  have g : Game (X:=RightClosedCells.Blocks (cellWidth h) (unit (d+3)))
      (Y:=RightClosedCells.Blocks (cellWidth h) (unit (d+3)*r))
      (sumRows (LocalRows h)) (sumRows (LocalRows h)) d Fin.elim0 Fin.elim0 := by
    apply sum_game (LocalRows h)
    · have a : Cell.idx ∘ (Fin.elim0 : Fin 0 → RightClosedCells.Blocks (cellWidth h) (unit (d+3))) =
          Fin.elim0 := by funext i; exact Fin.elim0 i
      have b : Cell.idx ∘ (Fin.elim0 : Fin 0 → RightClosedCells.Blocks (cellWidth h) (unit (d+3)*r)) =
          Fin.elim0 := by funext i; exact Fin.elim0 i
      rwa [a,b]
    · exact fun i => Fin.elim0 i

  apply game_pullback (symmIso lhs) (symmIso rhs)
  have e₁ : (symmIso lhs).equiv ∘ (Fin.elim0 : Fin 0 → Set.Iio (width h*unit (d+3))) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  have e₂ : (symmIso rhs).equiv ∘ (Fin.elim0 : Fin 0 → Set.Iio (width h*(unit (d+3)*r))) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  rw [e₁,e₂]; exact g

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PoweredCuts

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PoweredCuts.powered_game
