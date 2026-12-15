import LogicUnity.CrossRepo.ReflectionRelocatedScaled
import LogicUnity.CrossRepo.ReflectionTwoScaleDerivativeAudit
import LogicUnity.CrossRepo.ReflectionFiniteScaleTests

/-! The first native third-scale wave. The earlier two-scale strip
is extended by an induction using macro markers relative to its
first transfinite boundary, not by assuming a new native map. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstThirdScale

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open WaveBoundary TwoScaleCore TwoScaleExact TransfiniteNames IteratedRoofScales
open TransfiniteWaveInduction (rho cutoff D D_mono)
open FirstLongExact (rho_aligned nonaligned rho_twice terminal_cap_of_length)
open FiniteScaleTests
abbrev O := Ordinal.{0}

noncomputable def origin : O := G rho
noncomputable def peak : O := G (rho*2)

theorem origin_lt_peak : origin < peak := G_mono (by rw [rho_twice]; exact lt_add_of_pos_right _ WaveGeometry.rho_pos)

theorem origin_formula : origin=ω^(((ω:O)+ω)+ω) := scale_bound

theorem peak_formula : peak=origin+origin := by
  rw [peak,origin,LeastSelectors.macro_grid,LeastSelectors.macro_grid,←mul_assoc (2:O) rho 2,
    show 2*rho=rho from WaveGeometry.two_mul_rho,rho_twice,mul_add]

theorem macro_bound {b c z : O} (top : c ≤ G (b+1)) (old : ∀ q < c, Correct q)
    (zc : z < c) (r : MacroRoof z) : z ≤ G b := by
  obtain ⟨j,eq⟩ := (macro_iff_long old zc).mp r
  have lt : j+1 < b+1 := G_mono.lt_iff_lt.mp (eq.symm ▸ zc.trans_le top)
  exact eq ▸ G_mono.monotone (lt_add_one_iff.mp lt)

theorem no_macro_accum_in_cell {b c : O} (lo : G b < c) (hi : c ≤ G (b+1))
    (old : ∀ q < c, Correct q) : ¬ LimitMacro c := by
  intro h
  obtain ⟨z,lo,zc,r⟩ := h _ lo
  exact (not_lt_of_ge (macro_bound hi old zc r)) lo

theorem accum_at_limit {c i : O} (ic : G i ≤ c) (lim : IsSuccLimit i)
    (old : ∀ z < c, Correct z) : LimitMacro (G i) :=
  IndexedRoofGrid.cofinal_at_limit G_normal lim
    (fun j t => (macro_iff_long old (t.trans_le ic)).mpr ⟨j,rfl⟩)

theorem enum_macro_limit {c i : O} (ic : G i ≤ c) (lim : IsSuccLimit i)
    (old : ∀ z < c, Correct z) : ∀ z ≤ G i, MacroClosed z ↔ ∃ k ≤ i, G k=z :=
  IndexedRoofGrid.enum_at_limit G_zero G_normal lim (P:=MacroRoof)
    (fun j t => (macro_iff_long old (t.trans_le ic)).mpr ⟨j,rfl⟩)
    (fun z h r => by obtain ⟨j,eq⟩ := (macro_iff_long old (h.trans_le ic)).mp r; exact ⟨j+1,eq⟩)

theorem macro_accum_at_caps {e c : O} {high : Bool} (g : Map Fact e c high)
    (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=c) :
    LimitMacro c ↔ LimitMacro e := by
  have eq : g.fn ⟨e,(show e ≤ e from le_rfl)⟩ =
      (⟨c,(show c ≤ c from le_rfl)⟩ : Point c) := Subtype.ext cap
  have pull := map_test g (cofinalBelow Symbol.lt (scaleTest 1)) ⟨e,(show e ≤ e from le_rfl)⟩
  rw [eq,cofinal_scale_view,cofinal_scale_view] at pull
  exact pull

/-- Once a cap is above the first macro limit, no source strictly
below that limit can reach it. This is independent of terminality. -/
theorem source_ge_origin {e c : O} {high : Bool} (oc : origin < c)
    (old : ∀ z < c, Correct z) (ec : e < c) (g : Map Fact e c high)
    (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=c) : origin ≤ e := by
  by_contra! eo
  obtain ⟨j,jr,ej⟩ := (G_normal.lt_iff_exists_lt WaveGeometry.rho_limit).mp eo
  have jc := (G_mono jr).trans oc
  exact (not_lt_of_ge (macro_protects old jc jr ec g cap).le) ej

/-- A fixed first macro limit supplies relative names for every
boundary of the following ordinary-size macro strip. -/
theorem macro_fixed_after_origin {e c b : O} (lo : rho ≤ b) (hi : b < rho*2)
    (bc : G b < c) (old : ∀ z < c, Correct z) (oe : origin < e)
    (g : Map Fact e c true) (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=c)
    (fix : ∀ x : Point e, x.val < e → (g.fn x).val=x.val) : G b < e := by
  let r := b-rho
  have sum : rho+r=b := Ordinal.add_sub_cancel_of_le lo
  have short : r < rho := (isNormal_add_right rho).strictMono.lt_iff_lt.mp (by rwa [sum,←rho_twice])
  let P : O → Prop := fun z => ∃ ze : z ≤ e,(g.fn ⟨z,ze⟩).val=z
  have start : P (G rho) := ⟨oe.le,fix _ oe⟩
  have hop : ∀ (k : ℕ) {x y}, P x → x < y → y < c → MacroIndexLevel k y →
      (∀ z, x < z → z < y → ¬ MacroIndexLevel k z) → P y := by
    intro k x y p xy yc mark least
    obtain ⟨xe,xf⟩ := p
    obtain ⟨ye,yf⟩ := next_local_fixed g cap xe xf (macroLevel k) (MacroIndexLevel k)
      (fun h => macroLevel_local true h k) xy yc mark least
    exact ⟨ye.le,yf⟩
  have atB : P (G (rho+r)) :=
    macro_relative_index_run G_mono (enum_macro old bc) bc hop rho_aligned short (by rw [sum]) start
  rw [sum] at atB
  obtain ⟨le,eq⟩ := atB
  rcases lt_or_eq_of_le le with lt|same
  · exact lt
  · subst e
    exact ((ne_of_lt bc) (eq.symm.trans cap)).elim

theorem anchor_in_cell {e c b : O} (bh : b < rho*2) (bc : G b < c) (top : c ≤ G (b+1))
    (old : ∀ z < c, Correct z) (ec : e < c)
    (g : Map Fact e c true) (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=c)
    (fix : ∀ x : Point e, x.val < e → (g.fn x).val=x.val) : G b < e := by
  by_cases bl : b < rho
  · exact macro_protects old bc bl ec g cap
  · have lo : rho ≤ b := le_of_not_gt bl
    have oc : origin < c := (G_mono.monotone lo).trans_lt bc
    have oe := source_ge_origin oc old ec g cap
    rcases lt_or_eq_of_le oe with lt|eq
    · exact macro_fixed_after_origin lo bh bc old lt g cap fix
    · have seen := accum_at_limit oc.le WaveGeometry.rho_limit old
      have impossible := (macro_accum_at_caps g cap).mpr (eq ▸ seen)
      exact (no_macro_accum_in_cell bc top old impossible).elim

theorem source_at_late_macro_limit {e i : O} (lo : rho < i) (hi : i ≤ rho*2) (lim : IsSuccLimit i)
    (old : ∀ z < G i, Correct z) (ec : e < G i) (g : Map Fact e (G i) true)
    (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=G i)
    (fix : ∀ x : Point e, x.val < e → (g.fn x).val=x.val) : e=origin := by
  have oe := source_ge_origin (G_mono lo) old ec g cap
  rcases lt_or_eq_of_le oe with lt|eq
  · obtain ⟨j,ji,ej⟩ := (G_normal.lt_iff_exists_lt lim).mp ec
    have jlo : rho ≤ j := G_mono.le_iff_le.mp (lt.trans ej).le
    have fixed := macro_fixed_after_origin jlo (ji.trans_le hi) (G_mono ji) old lt g cap fix
    exact ((not_lt_of_ge fixed.le) ej).elim
  · exact eq.symm

theorem macro_level_at_cap {e c : O} {high : Bool} (g : Map Fact e c high)
    (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=c)
    (lc : LimitMacro c) (le : LimitMacro e) (k : ℕ) :
    IndexLevel MacroClosed k c ↔ IndexLevel MacroClosed k e := by
  have ep : g.fn ⟨e,(show e ≤ e from le_rfl)⟩ =
      (⟨c,(show c ≤ c from le_rfl)⟩ : Point c) := Subtype.ext cap
  have q := map_test g (levelTest 1 k) ⟨e,(show e ≤ e from le_rfl)⟩
  rw [ep] at q
  have right := scale_level_visible (show c ≤ c from le_rfl) high 1 k
    (Or.inr (show cofinal (AtScale 1) c from lc))
  have left := scale_level_visible (show e ≤ e from le_rfl) high 1 k
    (Or.inr (show cofinal (AtScale 1) e from le))
  exact right.symm.trans (q.trans left)

theorem no_fact_at_intermediate_macro_limit {i : O}
    (lo : rho < i) (hi : i < rho*2) (lim : IsSuccLimit i)
    (old : ∀ z < G i, Correct z) {xs : List O} {l : ℕ}
    (last : xs.getLast?=some (G i)) : ¬ Fact xs l := by
  intro f
  have len := terminal_of_older old last f
  obtain ⟨e,_,_,_,ec,g,cap,fix⟩ := terminal_cap_of_length len last f
  have eq := source_at_late_macro_limit lo hi.le lim old ec g cap fix
  subst e
  obtain ⟨k,fail⟩ := nonaligned lo hi
  have lc := accum_at_limit (c:=G i) le_rfl lim old
  have le := accum_at_limit (c:=G i) (G_mono lo).le WaveGeometry.rho_limit old
  have enC := enum_macro_limit (c:=G i) le_rfl lim old
  have enE := enum_macro_limit (c:=G i) (G_mono lo).le WaveGeometry.rho_limit old
  have mark := (level_on_index_for G_mono enE le_rfl k).mpr (rho_aligned k)
  exact fail ((level_on_index_for G_mono enC le_rfl k).mp ((macro_level_at_cap g cap lc le k).mpr mark))

theorem no_ends_at_macro_limit {i a : O} (lim : IsSuccLimit i) : ¬ Ends a (G i) := by
  rintro (⟨j,eq,_⟩|⟨j,eq,_⟩)
  · have dj : D i=j+1 := D_mono.injective eq
    have dl := (D_limit lim).isSuccPrelimit.succ_lt (dj.symm ▸ lt_add_one j)
    rw [succ_eq_add_one,←dj] at dl
    exact (lt_irrefl _) dl
  · have ij : i=j+1 := G_mono.injective eq
    have dl := lim.isSuccPrelimit.succ_lt (ij.symm ▸ lt_add_one j)
    rw [succ_eq_add_one,←ij] at dl
    exact (lt_irrefl _) dl

theorem exact_before_peak (c : O) (hi : c < peak) : Correct c := by
  induction c using (wellFounded_lt (α:=O)).induction with
  | h c ih =>
    by_cases base : c ≤ origin
    · exact exact_two_scale c base
    · have old : ∀ z < c, Correct z := fun z zc => ih z zc (zc.trans hi)
      have pos : 0 < c := zero_le.trans_lt (lt_of_not_ge base)
      rcases IndexedRoofGrid.locate G_zero G_normal pos (show c ≤ G (rho*2) from hi.le) with
        ⟨b,bh,lo,top⟩|⟨i,_,lim,eq⟩
      · exact inside_macro_from_anchor lo top old
          (fun ec g cap fix => anchor_in_cell bh lo top old ec g cap fix)
      · subst c
        have ir : rho < i := G_mono.lt_iff_lt.mp (lt_of_not_ge base)
        have it : i < rho*2 := G_mono.lt_iff_lt.mp hi
        intro xs l last
        constructor
        · exact fun f => (no_fact_at_intermediate_macro_limit ir it lim old last f).elim
        · rintro ⟨_,_,_,_,_,endp⟩
          exact (no_ends_at_macro_limit lim endp).elim

theorem grid_one (j : O) : FiniteScaleGrid.grid 1 j=G j := by
  rw [FiniteScaleGrid.grid,TwoScaleDerivativeAudit.width_one,LeastSelectors.macro_grid]

theorem scaled_layout {a c : O} : ScaledCellChart.PairUpTo 1 a c ↔ Ends a c := by
  constructor
  · rintro ⟨h,lo,i,ha,hc⟩
    have h' : h=0 ∨ h=1 := by omega
    rcases h' with rfl|rfl
    · rw [FiniteScaleGeometry.low,TwoScaleDerivativeAudit.width_zero,←LeastSelectors.ordinary_head] at ha
      rw [FiniteScaleGeometry.high,TwoScaleDerivativeAudit.width_zero,←LeastSelectors.ordinary_roof] at hc
      exact Or.inl ⟨i,hc,ha⟩
    · rw [FiniteScaleGeometry.low,TwoScaleDerivativeAudit.width_one,←LeastSelectors.long_head] at ha
      rw [FiniteScaleGeometry.high,TwoScaleDerivativeAudit.width_one,←LeastSelectors.long_roof] at hc
      exact Or.inr ⟨i,hc,ha⟩
  · rintro (⟨i,hc,ha⟩|⟨i,hc,ha⟩)
    · exact ⟨0,by decide,i,
        ha.trans (by rw [FiniteScaleGeometry.low,TwoScaleDerivativeAudit.width_zero,←LeastSelectors.ordinary_head]),
        hc.trans (by rw [FiniteScaleGeometry.high,TwoScaleDerivativeAudit.width_zero,←LeastSelectors.ordinary_roof])⟩
    · exact ⟨1,le_rfl,i,
        ha.trans (by rw [FiniteScaleGeometry.low,TwoScaleDerivativeAudit.width_one,←LeastSelectors.long_head]),
        hc.trans (by rw [FiniteScaleGeometry.high,TwoScaleDerivativeAudit.width_one,←LeastSelectors.long_roof])⟩

theorem exact_before_scaled_peak {z : O} (hi : z < peak) : ScaledCellChart.ExactAt 1 z := by
  intro ys l last
  rw [exact_before_peak z hi ys l last]
  unfold Layout ScaledCellChart.RowForm
  simp only [scaled_layout]

theorem src_scaled : RelocatedScaled.src 1 0=origin := by
  rw [RelocatedScaled.src,zero_add,grid_one]
  rfl

theorem dst_scaled : RelocatedScaled.dst 1 0=peak := by
  rw [RelocatedScaled.dst,zero_add,grid_one]
  rfl

/-- Exact first native third-scale roof. -/
theorem exact_first_third {xs : List O} {l : ℕ} (last : xs.getLast?=some peak) :
    Fact xs l ↔ xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2 ≤ l ∧ xs.head?=some origin := by
  constructor
  · intro f
    have len := terminal_of_older exact_before_peak last f
    obtain ⟨e,head,_,step,ec,g,cap,fix⟩ := terminal_cap_of_length len last f
    have lim := WaveGeometry.rho_mul_two_limit
    have lo : rho < rho*2 := by rw [rho_twice]; exact lt_add_of_pos_right _ WaveGeometry.rho_pos
    have eq := source_at_late_macro_limit lo le_rfl lim exact_before_peak ec g cap fix
    exact ⟨(fact_shape f).1.1,len,step,head.trans (congrArg some eq)⟩
  · rintro ⟨inc,len,step,head⟩
    have skipS : ∀ ys, ys.getLast?=some (RelocatedScaled.src 1 0) → ¬ Fact ys 1 := by
      rw [src_scaled]
      exact skip_one (fun z h => exact_two_scale z h.le)
    have skipT : ∀ ys, ys.getLast?=some (RelocatedScaled.dst 1 0) → ¬ Fact ys 1 := by
      rw [dst_scaled]
      exact skip_one exact_before_peak
    exact RelocatedScaled.relocated_fact
      (fun z _ h => exact_before_scaled_peak (dst_scaled ▸ h)) skipS skipT
      (src_scaled.symm ▸ head) (dst_scaled.symm ▸ last) inc len step

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstThirdScale

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstThirdScale.exact_before_peak
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstThirdScale.exact_first_third
