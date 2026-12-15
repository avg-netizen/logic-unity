import LogicUnity.CrossRepo.ReflectionRelocatedScaled
import LogicUnity.CrossRepo.ReflectionFiniteScaleTests

/-! The largest-scale parameter is no longer hardcoded in the
native induction's boundary and terminality machinery. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.UniformScaleCore

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open WaveBoundary IteratedRoofScales FiniteScaleGeometry FiniteScaleDerivatives FiniteScaleGrid
open FiniteScaleTests IndexedRoofGrid TransfiniteNames ScaledCellChart
open TransfiniteWaveInduction (rho cutoff)
open FirstLongExact (terminal_cap_of_length rho_aligned)
abbrev O := Ordinal.{0}

theorem width_gt_one (m : ℕ) : 1 < width m := by
  have r : 1 < rho := one_lt_omega0.trans_le (Ordinal.right_le_opow ω one_lt_omega0)
  have h : rho^(1:O) ≤ width m := opow_le_opow_right WaveGeometry.rho_pos
    (by exact_mod_cast (show 1 ≤ m+1 by omega))
  rw [opow_one] at h
  exact r.trans_le h

theorem high_succ (m : ℕ) (i : O) : high m i=low m i+width m := by
  rw [high,low,show (2:O)=1+1 by norm_num,←add_assoc,mul_add,mul_one]

theorem pair_head_gap (m : ℕ) (i : O) : low m i+1 < high m i := by
  rw [high_succ]
  exact (isNormal_add_right _).strictMono (width_gt_one m)

theorem exact_one_head {n : ℕ} {a b c : O} (ea : PairUpTo n a c) (eb : PairUpTo n b c) :
    a=b := by
  obtain ⟨h,_,i,ha,ca⟩ := ea
  obtain ⟨k,_,j,hb,cb⟩ := eb
  have eq : high h i=high k j := ca.symm.trans cb
  rcases lt_trichotomy h k with lt|rfl|gt
  · rcases cross_scale lt i j with l|r|p
    · exact ((ne_of_lt (l.trans (low_lt_high k j))) eq).elim
    · exact ((ne_of_gt (r.trans (low_lt_high h i))) eq).elim
    · exact ((ne_of_lt p.2) eq).elim
  · rw [←successor,←successor] at eq
    have ij := (grid_normal h).strictMono.injective eq
    rw [←succ_eq_add_one,←succ_eq_add_one] at ij
    have e := le_antisymm (succ_le_succ_iff.mp ij.le) (succ_le_succ_iff.mp ij.ge)
    subst j
    exact ha.trans hb.symm
  · rcases cross_scale gt j i with l|r|p
    · exact ((ne_of_gt (l.trans (low_lt_high h i))) eq).elim
    · exact ((ne_of_lt (r.trans (low_lt_high k j))) eq).elim
    · exact ((ne_of_gt p.2) eq).elim

theorem unique_at {n : ℕ} {c x y u v : O} (exact : ExactAt n c)
    (f : Fact [x,y,c] 2) (g : Fact [u,v,c] 2) : x=u := by
  obtain ⟨_,_,_,a,ha,ea⟩ := (exact _ _ rfl).mp f
  obtain ⟨_,_,_,b,hb,eb⟩ := (exact _ _ rfl).mp g
  exact (Option.some.inj ha).trans ((exact_one_head ea eb).trans (Option.some.inj hb).symm)

theorem terminal {n : ℕ} {c : O} (old : ∀ z < c, ExactAt n z) {xs : List O} {l : ℕ}
    (last : xs.getLast?=some c) (f : Fact xs l) : xs.length=l+1 :=
  not_nonterminal_of_unique_earlier_heads f last (fun lt => unique_at (old _ lt))

theorem no_one {n : ℕ} {c : O} (old : ∀ z < c, ExactAt n z) (xs : List O)
    (last : xs.getLast?=some c) : ¬ Fact xs 1 := by
  intro f
  obtain ⟨_,_,_,step,_,_,_,_⟩ := terminal_cap_of_length (terminal old last f) last f
  omega

theorem roofs_exact {n : ℕ} {c : O} (exact : ExactAt n c) :
    Roof c ↔ Geometric 0 n c := by
  constructor
  · rintro ⟨x,y,f⟩
    obtain ⟨_,_,_,a,_,k,kn,i,_,hc⟩ := (exact _ _ rfl).mp f
    exact ⟨k,zero_le,kn,i,hc⟩
  · rintro ⟨k,_,kn,i,rfl⟩
    have ab : low k i < low k i+1 := lt_add_one _
    have bc := pair_head_gap k i
    exact ⟨low k i,low k i+1,(exact _ _ rfl).mpr
      ⟨by simp [ab,bc,ab.trans bc],rfl,by decide,low k i,rfl,k,kn,i,rfl,rfl⟩⟩

theorem scales_exact {n : ℕ} {c z : O} (old : ∀ y < c, ExactAt n y) (m : ℕ) (zc : z < c) :
    AtScale m z ↔ Geometric m n z :=
  native_levels (fun z zc => roofs_exact (old z zc)) m zc

theorem closed_exact {n : ℕ} {c z : O} (old : ∀ y < c, ExactAt n y) (m : ℕ) (zc : z < c) :
    Closure (AtScale m) z ↔ Closure (Geometric m n) z := by
  unfold Closure Cof
  apply or_congr (scales_exact old _ zc)
  apply forall_congr'
  intro q
  apply imp_congr Iff.rfl
  apply exists_congr
  intro y
  exact and_congr Iff.rfl (and_congr_right (fun h => scales_exact old _ (h.trans zc)))

theorem grid_limit_roofs {n m : ℕ} {i c : O} (mn : m ≤ n) (old : ∀ z < c, ExactAt n z)
    (ic : grid m i ≤ c) (lim : IsSuccLimit i) : cofinal (AtScale m) (grid m i) :=
  IndexedRoofGrid.cofinal_at_limit (grid_normal m) lim
    (fun j ji => (scales_exact old m (ji.trans_le ic)).mpr ⟨m,le_rfl,mn,j,successor _ _⟩)

theorem enumerate {n m : ℕ} {i c : O} (mn : m ≤ n) (old : ∀ z < c, ExactAt n z)
    (ic : grid m i < c) : ∀ z ≤ grid m i, Closure (AtScale m) z ↔ ∃ j ≤ i, grid m j=z :=
  fun z zi => (closed_exact old m (zi.trans_lt ic)).trans (geogrid_enum m n mn i z zi)

theorem enumerate_limit {n m : ℕ} {i c : O} (mn : m ≤ n) (old : ∀ z < c, ExactAt n z)
    (ic : grid m i ≤ c) (lim : IsSuccLimit i) :
    ∀ z ≤ grid m i, Closure (AtScale m) z ↔ ∃ j ≤ i, grid m j=z := by
  intro z zi
  rcases lt_or_eq_of_le zi with lt|rfl
  · exact (closed_exact old m (lt.trans_le ic)).trans (geogrid_enum m n mn i z zi)
  · exact iff_of_true (Or.inr (grid_limit_roofs mn old ic lim)) ⟨i,le_rfl,rfl⟩

theorem name_from_fixed {n m : ℕ} {e c a r : O} {high : Bool}
    (mn : m ≤ n) (old : ∀ z < c, ExactAt n z)
    (frac : r < rho) (below : grid m (a+r) < c)
    (aligned : ∀ k, OrdinalSplitGame.unit k∣a)
    (g : Map Fact e c high) (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=c)
    (start : ∃ ae : grid m a ≤ e, (g.fn ⟨grid m a,ae⟩).val=grid m a) :
    grid m (a+r) < e := by
  let P : O → Prop := fun z => ∃ ze : z ≤ e, (g.fn ⟨z,ze⟩).val=z
  have step : ∀ (k : ℕ) {x y}, P x → x < y → y < c → IndexLevel (Closure (AtScale m)) k y →
      (∀ z, x < z → z < y → ¬ IndexLevel (Closure (AtScale m)) k z) → P y := by
    intro k x y p xy yc mark least
    obtain ⟨xe,xf⟩ := p
    obtain ⟨ye,yf⟩ := next_scale_marker_fixed g cap xe xf xy yc mark least
    exact ⟨ye.le,yf⟩
  have out : P (grid m (a+r)) := relative_index_run_for (grid_normal m).strictMono
    (enumerate mn old below) below step aligned frac le_rfl start
  obtain ⟨le,fix⟩ := out
  rcases lt_or_eq_of_le le with lt|eq
  · exact lt
  · subst e
    exact ((ne_of_lt below) (fix.symm.trans cap)).elim

theorem index_aligned (i : O) (k : ℕ) : OrdinalSplitGame.unit k∣rho*i := by
  obtain ⟨r,e⟩ := rho_aligned k
  exact ⟨r*i,by rw [e,mul_assoc]⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.UniformScaleCore

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.UniformScaleCore.name_from_fixed
