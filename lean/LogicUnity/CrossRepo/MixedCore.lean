import LogicUnity.CrossRepo.PowerTargets
import LogicUnity.CrossRepo.MixedOperation
import LogicUnity.Lanes.OpusA.BridgeShape
import Proofs.N61.OmegaScaleCore

/-! A single translation for nonempty open marker lists, including the
one-marker boundary and a successor immediately after a limit. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
variable {R : Rows} {n d : ℕ}

/-- A limit coefficient reaches the entire block. At a successor
the last block contributes only its lower-power omega limit. -/
noncomputable def mixedTarget (d : ℕ) (c a : O) : O :=
  if IsSuccLimit c then nestedPower a d * c
  else nestedPower a d * Ordinal.pred c + a^((d+1:ℕ):O)*ω

theorem mixedTarget_succ (d : ℕ) (c a : O) :
    mixedTarget d (c+1) a = nestedPower a d*c + a^((d+1:ℕ):O)*ω := by
  have h : ¬IsSuccLimit (Order.succ c) :=
    fun l => (lt_irrefl _) (l.isSuccPrelimit.succ_lt (Order.lt_succ c))
  rw [mixedTarget, if_neg (show ¬ IsSuccLimit (c+1) from h), Ordinal.pred_add_one]

/-- The minimum and its endpoint occur on one finite forcing sample. -/
def ForcedMinimum (R : Rows) (n : ℕ) (f : O → O) (b : O) : Prop :=
  IsLeast (PowerTarget.sources R f) b ∧ ∃ T : Finset O, b ∈ T ∧ f b ∈ T ∧ Forces R n T

theorem ForcedMinimum.core {b : O} {f : O → O}
    (h : ForcedMinimum (canon (· ≤ n) true) n f b) :
    b ∈ canonicalCore n true ∧ f b ∈ canonicalCore n true := by
  obtain ⟨_,T,hb,ht,F⟩ := h
  exact ⟨anchor_mem_signed_core ⟨T,hb,F⟩,anchor_mem_signed_core ⟨T,ht,F⟩⟩

theorem PowerTarget.forcedMinimum {f : O → O} {b : O} (gen : PowerTarget d f)
    (wide : PowerTarget.Wide d f) (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (least : IsLeast (PowerTarget.sources Q f) b) : ForcedMinimum R n f b := by
  obtain ⟨T,ma,_,mt,F⟩ := gen.certificate wide hQ hR hn least
  exact ⟨gen.transfer wide hQ hR hn least,T,ma,mt,F⟩

private theorem wide_limit {c : O} (hl : IsSuccLimit c) :
    PowerTarget.Wide d (fun a => nestedPower a d * c) := by
  intro a ea
  have h := mul_le_mul_right ((natCast_lt_omega0 2).le.trans (omega0_le_of_isSuccLimit hl))
    (nestedPower a d)
  rw [show ((2:ℕ):O)=1+1 by norm_num,mul_add,mul_one] at h
  exact (add_le_add le_rfl (epsilon_lt_nestedPower ea d).le).trans h

private theorem first_block (hR : presents (· ≤ n) true R) (hn : 1≤n) (d : ℕ) :
    ForcedMinimum R n (mixedTarget d 1) (mixedOpenValue d 1) := by
  have eq : mixedTarget d 1 = fun a => a^((d+1:ℕ):O)*ω := by
    funext a
    simpa only [zero_add,mul_zero] using mixedTarget_succ d 0 a
  rw [eq,mixedOpenValue,iter_one]
  cases d with
  | zero =>
    simp only [Nat.zero_add,Nat.cast_one,opow_one,one_eq,push_zero (calibrates 0)]
    change ForcedMinimum R n (fun a=>a*ω) VeblenOmegaZero
    have min : IsLeast (PowerTarget.sources R (fun a=>a*ω)) VeblenOmegaZero := by
      refine ⟨⟨veblenOmega_epsilon,?_⟩,fun a h=>omega_scale_source_lower hR hn (epsilon_pos h.1) h.2⟩
      exact (additive_omegaScale_conservative hR (Nat.zero_le _) hn (Order.le_succ _)).mpr
        (veblen_reaches_omega_scale hQ ⟨0,rfl⟩ veblenOmega_lt_first_band.le)
    have A := omega_scale_zero_anchor hR hn
    have B := PowerTarget.anchor_limit A
    obtain ⟨S,sa,fs⟩ := A
    obtain ⟨T,tb,ft⟩ := B
    exact ⟨min,S∪T,Finset.mem_union_left _ sa,Finset.mem_union_right _ tb,forces_union fs ft⟩
  | succ j =>
    exact PowerTarget.forcedMinimum (PowerTarget.power (le_refl j)).limit (wide_limit isSuccLimit_omega0)
      hR hn (original_omega_coefficient_minimum hQ j)

private theorem successor_block (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (d : ℕ) {c : O} (cp : 0<c) (cs : c<ω^ω) :
    ForcedMinimum R n (mixedTarget d (c+1)) (mixedOpenValue d (c+1)) := by
  have eq : mixedTarget d (c+1) = fun a => nestedPower a d*c + a^((d+1:ℕ):O)*ω :=
    funext (mixedTarget_succ d c)
  rw [eq]
  have lower : PowerTarget d (fun a => a^((d+1:ℕ):O)) := by
    cases d with
    | zero => simp only [Nat.zero_add,Nat.cast_one,opow_one]; exact .base
    | succ j => exact .power (Nat.le_succ j)
  obtain ⟨es,h⟩ := LogicUnity.Lanes.OpusA.exists_shape c cs
  have high := (PowerTarget.power (le_refl d)).shape es
  rw [h] at high
  apply PowerTarget.forcedMinimum (high.add lower.limit) _ hR hn
  · rcases (Order.one_le_iff_pos.mpr cp).eq_or_lt with h|h
    · rw [← h]
      have E := original_open_marker_minimum hQ d (k:=1) le_rfl
      simp only [Nat.cast_one] at E
      rw [mixedOpenValue,iter_succ,iter_one]
      exact E
    · apply original_mixed_successor_minimum hQ d h
      intro a ea
      exact cs.trans (((isNormal_opow one_lt_omega0).strictMono (omega_lt_of_epsilon ea)).trans_eq ea)
  · intro a ea
    have hi := mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (nestedPower a d)
    rw [mul_one] at hi
    have lo : a ≤ a^((d+1:ℕ):O) := by
      simpa only [opow_one] using opow_le_opow_right (epsilon_pos ea)
        (show (1:O)≤((d+1:ℕ):O) by exact_mod_cast (show 1≤d+1 by omega))
    exact add_le_add hi (lo.trans (Ordinal.le_mul_left _ omega0_pos))

/-- All nonempty finite lists, with no sorting requirement on the
exponents. The endpoint occurs on the same support as the raw rank. -/
theorem mixed_open_forced (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (d : ℕ) (es : List ℕ) (he : es ≠ []) :
    let c := shapeOrd es
    HasRankRaw (openRowsD d es) (mixedOpenValue d c) ∧
      ForcedMinimum R n (mixedTarget d c) (mixedOpenValue d c) := by
  dsimp only
  rcases Ordinal.zero_or_succ_or_isSuccLimit (shapeOrd es) with zero|⟨c,h⟩|hl
  · exact False.elim ((LogicUnity.Lanes.OpusA.shapeOrd_pos es he).ne' zero)
  · rw [Order.succ_eq_add_one] at h
    rw [← h]
    refine ⟨mixed_successor_rank d es c h.symm,?_⟩
    rcases (zero_le (a:=c)).eq_or_lt with z|cp
    · subst c
      rw [zero_add]
      exact first_block hR hn d
    · exact successor_block hR hn d cp
        ((lt_add_one c).trans (h.symm ▸ LogicUnity.Lanes.OpusA.shapeOrd_lt es))
  · obtain ⟨rank,least⟩ := original_mixed_limit_minimum hQ d es hl
    have value : mixedOpenValue d (shapeOrd es) = Lv (Sd d) (scale 0) (shapeOrd es) 0 := by
      have C := calibrationG (good_all d) (calibrates 0) (shapeOrd es)
      apply (C.2.1 hl 0).unique
      refine ⟨⟨C.1.positive, ⟨0, rfl⟩⟩, ?_⟩
      rintro z ⟨_, ⟨b, rfl⟩⟩
      exact C.1.normal.monotone zero_le
    have eq : mixedTarget d (shapeOrd es) = fun a => nestedPower a d * shapeOrd es :=
      funext (fun _ => if_pos hl)
    rw [value,eq]
    exact ⟨rank,PowerTarget.forcedMinimum ((PowerTarget.power (le_refl d)).shape es) (wide_limit hl) hR hn least⟩


/-- The mixed ranks lie strictly below SVO. Appending a positive
marker gives a strictly larger limit rank, still bounded by the
source for the omega power. -/
theorem mixedOpenValue_lt_smallVeblen (d : ℕ) (es : List ℕ) :
    mixedOpenValue d (shapeOrd es) < smallVeblenOrdinal := by
  have eq : ∀ l : List ℕ, shapeOrd (l ++ [1]) = shapeOrd l + ω := by
    intro l
    induction l with
    | nil => simp [shapeOrd]
    | cons i l ih => simp only [List.cons_append,shapeOrd,ih,add_assoc]
  let c := shapeOrd (es ++ [1])
  have hl : IsSuccLimit c := by
    unfold c
    rw [eq]
    exact isSuccLimit_add _ isSuccLimit_omega0
  have inc : shapeOrd es < c := by rw [show c = _ from eq es]; exact lt_add_of_pos_right _ omega0_pos
  have v : mixedOpenValue d (shapeOrd es) < mixedOpenValue d c :=
    it_strict (raises_B _) (calibrates 0).expansive 0 inc
  have least := (mixed_open_forced hQ le_rfl d (es ++ [1]) (by simp)).2.1
  apply v.trans_le
  apply least.2
  obtain ⟨ea,hit⟩ := (smallVeblen_least_original_omega_power hQ).1
  refine ⟨ea,?_⟩
  change Q 1 smallVeblenOrdinal (mixedTarget d c smallVeblenOrdinal)
  rw [mixedTarget,if_pos hl]
  have cs : c < smallVeblenOrdinal := (LogicUnity.Lanes.OpusA.shapeOrd_lt _).trans
    (((isNormal_opow one_lt_omega0).strictMono (omega_lt_of_epsilon ea)).trans_eq ea)
  apply rowOne_between hQ le_rfl (le_add_self.trans (wide_limit hl _ ea)) _ hit
  refine (mul_le_mul_right cs.le _).trans ?_
  rw [nestedPower,←opow_add_one]
  exact opow_le_opow_right (epsilon_pos ea)
    (by simpa only [Nat.cast_succ] using (natCast_lt_omega0 (d+2+1)).le)

/-- The coefficient map is normal. Every coefficient strictly between
zero and ω^ω is represented and its image admits a finite forcing
sample together with its reflection target. -/
theorem mixed_coefficient_interval (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (d : ℕ) :
    Order.IsNormal (mixedOpenValue d) ∧
    ∀ c : O, 0 < c → c < ω^ω →
      mixedOpenValue d c < smallVeblenOrdinal ∧
      ForcedMinimum R n (mixedTarget d c) (mixedOpenValue d c) ∧
      ∃ es, shapeOrd es = c ∧ HasRankRaw (openRowsD d es) (mixedOpenValue d c) := by
  refine ⟨iter_normal (raises_B _) (calibrates 0).expansive 0,?_⟩
  intro c cp cs
  obtain ⟨es,rfl⟩ := LogicUnity.Lanes.OpusA.exists_shape c cs
  have ne : es ≠ [] := by rintro rfl; exact (lt_irrefl _) cp
  obtain ⟨rank,F⟩ := mixed_open_forced hR hn d es ne
  exact ⟨mixedOpenValue_lt_smallVeblen d es,F,es,rfl,rank⟩

/-- Both endpoints of the translated edge are actual signed II-6 coordinates. -/
theorem ii6_mixed_open (d : ℕ) (es : List ℕ) (he : es ≠ []) :
    let c := shapeOrd es
    let b := mixedOpenValue d c
    HasRankRaw (openRowsD d es) b ∧ b < smallVeblenOrdinal ∧
      b ∈ canonicalCore 2 true ∧ mixedTarget d c b ∈ canonicalCore 2 true := by
  obtain ⟨hr,hf⟩ := mixed_open_forced (presents_canon (· ≤ 2) true) (by decide) d es he
  exact ⟨hr,mixedOpenValue_lt_smallVeblen d es,hf.core⟩

/-- Every raw open list, including the empty forest, has a rank in
the signed additive core at every finite order at least one. -/
theorem all_open_core (hn : 1 ≤ n) (d : ℕ) (es : List ℕ) :
    ∃ b ∈ canonicalCore n true, HasRankRaw (openRowsD d es) b := by
  by_cases empty : es = []
  · subst es
    have hr := (atUnit .nil .nil .nil).rank
    rw [atUnit_val] at hr
    change HasRankRaw (openRowsD d []) ((0:O)+ω^ω^(action 0 0)) at hr
    simp only [action,opow_zero,zero_add,opow_one] at hr
    have small := ((isNormal_opow one_lt_omega0).strictMono
      (omega_lt_of_epsilon veblenOmega_epsilon)).trans_eq veblenOmega_epsilon
    exact ⟨_,anchor_mem_signed_core
      (additive_anchors_below_omegaScale (presents_canon _ _) hn _ small),hr⟩
  obtain ⟨hr,hf⟩ := mixed_open_forced (presents_canon _ _) hn d es empty
  exact ⟨_,hf.core.1,hr⟩

/-- The exact raw operation, translated endpoints and positive-index
supremum for an arbitrary prefix and any positive final height. -/
theorem mixed_fundamental_core (d : ℕ) (es : List ℕ) (e : ℕ) :
    let p := openRowsD d (es ++ [e+1])
    let child := fun m : ℕ => es ++ List.replicate (2^m) e
    let rank := fun l => mixedOpenValue d (shapeOrd l)
    (∀ m, Raw.E p m = some (openRowsD d (child m)) ∧
      HasRankRaw (openRowsD d (child m)) (rank (child m)) ∧
      rank (child m) ∈ canonicalCore 2 true ∧
      mixedTarget d (shapeOrd (child m)) (rank (child m)) ∈ canonicalCore 2 true) ∧
    (⨆ m : ℕ, rank (child (m+1))) = rank (es ++ [e+1]) := by
  dsimp only
  obtain ⟨lim,step⟩ := mixed_fundamental_rows d es e
  have H (m : ℕ) := ii6_mixed_open d (es ++ List.replicate (2^m) e)
    (by simp)
  refine ⟨fun m=>⟨step m,(H m).1,(H m).2.2⟩,?_⟩
  exact hasRankRaw_unique (.lim _ _ lim (fun m=>step (m+1)) (fun m=>(H (m+1)).1))
    (ii6_mixed_open d (es ++ [e+1]) (by simp)).1

/-- Normalizing a terminal bare marker replaces its final copy by one
leaf, retaining the entire earlier forest. The reflection minimum and
its finite certificate apply to both sides of the literal M move. -/
theorem mixed_transient_forced (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (d : ℕ) (es : List ℕ) :
    let l := highMarkersD d es .nil
    let p := openRowsD d (es ++ [0])
    let q := (atUnit .nil .nil (.mark l (.node (bare d) .nil))).rows
    let c := shapeOrd es + 1
    Raw.case p = .M ∧ Raw.M p = some q ∧ Raw.case q = .limit ∧
    (∀ m, Raw.E q m = some (atUnit .nil .nil (markerSeq d (2^m) l)).rows) ∧
    HasRankRaw p (mixedOpenValue d c) ∧ HasRankRaw q (mixedOpenValue d c) ∧
    ForcedMinimum R n (mixedTarget d c) (mixedOpenValue d c) := by
  dsimp only
  have shape : shapeOrd (es ++ [0]) = shapeOrd es + 1 := by
    induction es with
    | nil => simp [shapeOrd]
    | cons i l ih => simp only [List.cons_append,shapeOrd,ih,add_assoc]
  have forest (l : Forest) (s : List ℕ) :
      highMarkersD d (s ++ [0]) l = .mark (highMarkersD d s l) (bare (d+1)) := by
    induction s generalizing l with
    | nil => rfl
    | cons i l ih => exact ih _
  obtain ⟨rank,force⟩ := mixed_open_forced hR hn d (es ++ [0]) (by simp)
  rw [shape] at rank force
  unfold openRowsD at rank ⊢
  rw [forest] at rank ⊢
  obtain ⟨c,m,h⟩ := flat_to_markerSeq .nil (highMarkersD d es .nil) d
  refine ⟨c,m,h.1,h.2,rank,?_,force⟩
  have hq := (atUnit .nil .nil (.mark (highMarkersD d es .nil) (.node (bare d) .nil))).rank
  exact (hasRankRaw_unique (.trans c m hq) rank) ▸ hq

end LogicUnity.CrossRepo
