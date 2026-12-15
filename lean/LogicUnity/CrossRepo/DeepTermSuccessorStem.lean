import LogicUnity.CrossRepo.DeepTermCompare7Stem
import LogicUnity.CrossRepo.VeblenLinkBlocks

/-! # Transfinite copy blocks, including successor stems

The base state used by the finite copy-block evaluator also works at every positive
transfinite literal depth.  A successor stage is calibrated over a normal function whose
derivative is the advertised section; a limit stage already steps in its range.
The distinction between non-limit and limit depth is retained explicitly.
-/
namespace LogicUnity.CrossRepo.DeepTermSuccessorStem

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA hiding O
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA5
open LogicUnity.Lanes.AstraA6 (EpsilonBase)
open LogicUnity.Lanes.OpusA4 hiding Good
open LogicUnity.CrossRepo.DepthHierarchy (D E good_depth)
open LogicUnity.CrossRepo.DeepCalibration (lit lit_E lit_delta lit_raises iter_agree agree_goodIn
  goodIn_iter_good)
open LogicUnity.CrossRepo.TransfiniteVeblenCodeSem (Sec sec_zero_coef sec_normal sec_pos sec_fix)
open LogicUnity.CrossRepo.DeepTermCompare7 (eq_of_range fix_D_iff fixAll_iff_range
  Lv_D_eq_sec Lv_D_limit sec_succ_eq sec_deriv nonlimit_one_add it_lit_limit it_lit_lim_all)
open LogicUnity.CrossRepo.VeblenLink (Base epsilonBase_of_cal)

abbrev O := Ordinal.{0}

variable {h g f Φ : O → O}

/-- Every transfinite section preserves epsilon bases. -/
theorem epsilonBase_sec (hf : EpsilonBase f) (p a : O) : EpsilonBase (Sec p f a) := by
  refine ⟨sec_normal p hf.normal hf.positive a, sec_pos p hf.normal hf.positive a, ?_⟩
  intro z hz
  rcases eq_or_ne a 0 with rfl | ha
  · rw [sec_zero_coef] at hz
    exact hf.epsilon z hz
  · have e := (sec_fix p hf.normal hf.positive (pos_iff_ne_zero.2 ha) ⟨z, hz⟩).1
    rw [sec_zero_coef] at e
    exact hf.epsilon z e

/-- Positive positions and coefficients absorb one derivative of the base. -/
theorem sec_base (hf : EpsilonBase f) (e : f = Φ ∨ deriv f = Φ)
    {p a : O} (hp : 1 ≤ p) (ha : a ≠ 0) : Sec p f a = Sec p Φ a := by
  rcases e with rfl | rfl
  · rfl
  · exact (sec_deriv p hp hf.normal hf.positive a ha).symm

/-- At a non-limit depth, its derivative is the first section at position `1+β`. -/
theorem deriv_D_nonlimit {β : O} (nl : ¬ IsSuccLimit β) (c : Calibrates h g) :
    deriv (D β h) = Sec (1+β) h 1 := by
  apply eq_of_range (isNormal_deriv _) (sec_normal _ c.normal c.positive _)
  intro z
  rw [mem_range_deriv ((good_depth β).cal c).normal, fix_D_iff nl c,
    fixAll_iff_range c.normal c.positive]

/-- The invariant needed at successors: exact section, or a function with that derivative. -/
theorem Lv_D_base {β : O} (nl : ¬ IsSuccLimit β) (c : Calibrates h g) (a : O) :
    Lv (D β) h a = Sec (1+β) h a ∨ deriv (Lv (D β) h a) = Sec (1+β) h a := by
  induction a using Ordinal.limitRecOn with
  | zero => exact Or.inl (by rw [Lv_zero, sec_zero_coef])
  | add_one a ih =>
    have ca := (calibrationG (good_depth β) c a).1
    apply Or.inr
    rw [Lv_succ, deriv_D_nonlimit nl ca,
      sec_base (epsilonBase_of_cal ca) ih le_self_add one_ne_zero,
      sec_succ_eq _ c.normal c.positive]
  | limit a ha _ => exact Or.inl (Lv_D_eq_sec β c ha)

/-- **Successor-stage evaluation.** The depth must be non-limit; at limit depth use
`Lv_D_limit`, which identifies the stage itself with its section. -/
theorem deriv_Lv_D_succ {β : O} (nl : ¬ IsSuccLimit β) (c : Calibrates h g) (a : O) :
    deriv (Lv (D β) h (a+1)) = Sec (1+β) h (a+1) := by
  have ca := (calibrationG (good_depth β) c a).1
  rw [Lv_succ, deriv_D_nonlimit nl ca,
    sec_base (epsilonBase_of_cal ca) (Lv_D_base nl c a) le_self_add one_ne_zero,
    sec_succ_eq _ c.normal c.positive]

/-- Positive literal stems do not see the recalibration from a next-range operator. -/
theorem base_cal_lit (hΦ : EpsilonBase Φ) (H : Base Φ g) {γ : O} (hγ : 1 ≤ γ) :
    ∃ f g', Calibrates f g' ∧ EpsilonBase f ∧ (f = Φ ∨ deriv f = Φ) ∧
      lit γ g = lit γ g' ∧
      ∀ a, a ≠ 0 → it (lit γ) a g = it (lit γ) a g' := by
  rcases H with ⟨f, c, hf, ef⟩ | H
  · exact ⟨f, g, c, hf, ef, rfl, fun _ _ => rfl⟩
  · have hg : Exp g := Base.exp (Or.inr H)
    have c := calibrate_next hΦ.normal hΦ.positive hΦ.epsilon H
    have hd : lit γ g = lit γ (Delta g) := (lit_delta γ hγ g hg).symm
    refine ⟨Φ, Delta g, c, hΦ, Or.inl rfl, hd, fun a ha => ?_⟩
    have one : 1 ≤ a := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 ha)
    rw [← Ordinal.add_sub_cancel_of_le one,
      ← iter_add (lit_raises γ) hg, ← iter_add (lit_raises γ) c.expansive,
      iter_one, iter_one, hd]

/-- Calibrated iteration identifies the non-limit literal with its depth operator. -/
theorem iter_lit_E {β : O} (nl : ¬ IsSuccLimit β) (c : Calibrates h g) (a : O) :
    it (lit (1+β)) a g = it (E β) a g :=
  iter_agree (fun _ gh => agree_goodIn (fun c' => (lit_E β c').1 nl)
    (lit_delta (1+β) le_self_add) (fun _ hh => (good_depth β).delta hh) gh)
    (goodIn_iter_good (good_depth β) c) a

/-- **Transfinite block closure.** Any positive literal stem may be repeated any positive
ordinal number of times, including successor counts of successor stems. -/
theorem block (hΦ : EpsilonBase Φ) (H : Base Φ g) {γ a : O} (hγ : 1 ≤ γ) (ha : a ≠ 0) :
    Base (Sec γ Φ a) (it (lit γ) a g) := by
  obtain ⟨f, g', c, hf, ef, -, hit⟩ := base_cal_lit hΦ H hγ
  rw [hit a ha]
  by_cases lγ : IsSuccLimit γ
  · have hn := it_lit_lim_all lγ c ha
    rw [sec_base hf ef hγ ha] at hn
    exact Or.inr hn
  · obtain ⟨β, nl, rfl⟩ := nonlimit_one_add hγ lγ
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl | ⟨b, rfl⟩ | la
    · exact (ha rfl).elim
    · rw [Order.succ_eq_add_one, iter_lit_E nl c]
      have ca := (calibrationG (good_depth β) c (b+1)).1
      have w : wrkG (E β) g' (b+1) = it (E β) (b+1) g' := by
        unfold wrkG
        rw [if_neg (not_limit_succ b)]
      rw [w] at ca
      refine Or.inl ⟨Lv (D β) f (b+1), ca, epsilonBase_of_cal ca, Or.inr ?_⟩
      rw [deriv_Lv_D_succ nl c b, sec_base hf ef le_self_add (by simp)]
    · have hn := it_lit_limit (show 1 ≤ 1+β from le_self_add) c la
      rw [sec_base hf ef le_self_add la.ne_bot] at hn
      exact Or.inr hn

/-- A limit iteration count yields an exact least-next-range operator. -/
theorem block_limit (hΦ : EpsilonBase Φ) (H : Base Φ g) {γ a : O}
    (hγ : 1 ≤ γ) (ha : IsSuccLimit a) :
    NextRange (Sec γ Φ a) (it (lit γ) a g) := by
  obtain ⟨f, g', c, hf, ef, -, hit⟩ := base_cal_lit hΦ H hγ
  rw [hit a ha.ne_bot]
  have hn := it_lit_limit hγ c ha
  rwa [sec_base hf ef hγ ha.ne_bot] at hn

/-- At a limit stem, every positive count yields an exact next-range operator. -/
theorem block_limit_stem (hΦ : EpsilonBase Φ) (H : Base Φ g) {γ a : O}
    (hγ : IsSuccLimit γ) (ha : a ≠ 0) :
    NextRange (Sec γ Φ a) (it (lit γ) a g) := by
  have hγ1 := (Ordinal.one_lt_of_isSuccLimit hγ).le
  obtain ⟨f, g', c, hf, ef, -, hit⟩ := base_cal_lit hΦ H hγ1
  rw [hit a ha]
  have hn := it_lit_lim_all hγ c ha
  rwa [sec_base hf ef hγ1 ha] at hn

/-- Infinite coefficients absorb one base derivative even at position zero. -/
theorem sec_base_infinite (hf : EpsilonBase f) (e : f = Φ ∨ deriv f = Φ)
    (p : O) {a : O} (ha : ω ≤ a) : Sec p f a = Sec p Φ a := by
  by_cases hp : p = 0
  · subst p
    rcases e with rfl | rfl
    · rfl
    · rw [TransfiniteVeblenCodeFinite.sec_zero_eq hf.normal hf.positive,
        TransfiniteVeblenCodeFinite.sec_zero_eq (isNormal_deriv f)
          (DeepTermCompare7.deriv_pos hf.normal hf.positive),
        ← veblenWith_one hf.normal, LogicUnity.Lanes.AstraA6.veblenWith_rebase hf.normal,
        one_add_of_omega0_le ha]
  · exact sec_base hf e (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hp))
      (ne_of_gt (omega0_pos.trans_le ha))

/-- **A successor stem at a unit.** Its value is the least section value above the owner,
for every base state admitted by `Base`, including earlier successor-stem blocks. -/
theorem unit_succ (hΦ : EpsilonBase Φ) (H : Base Φ g) (q x : O) :
    IsLeast {z : O | x < z ∧ z ∈ Set.range (Sec q Φ (ω ^ ω ^ x))}
      (lit (q+1) g x) := by
  have hγ : (1 : O) ≤ q+1 := by exact Order.one_le_iff_pos.2 (by positivity)
  obtain ⟨f, g', c, hf, ef, he, -⟩ := base_cal_lit hΦ H hγ
  rw [he]
  have hn := DeepTermCompare7.lit_succ_val q c x
  have big : ω ≤ ω ^ ω ^ x := by
    have hh := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 (opow_pos x omega0_pos))
    rwa [opow_one] at hh
  rwa [sec_base_infinite hf ef q big] at hn

/-- **A limit stem at a unit.** Its value reads the first section above the owner. -/
theorem unit_limit (hΦ : EpsilonBase Φ) (H : Base Φ g) {γ : O}
    (hγ : IsSuccLimit γ) : NextRange (Sec γ Φ 1) (lit γ g) := by
  have hn := block_limit_stem hΦ H hγ (one_ne_zero : (1 : O) ≠ 0)
  rwa [iter_one] at hn

end LogicUnity.CrossRepo.DeepTermSuccessorStem

#print axioms LogicUnity.CrossRepo.DeepTermSuccessorStem.deriv_Lv_D_succ
#print axioms LogicUnity.CrossRepo.DeepTermSuccessorStem.block
