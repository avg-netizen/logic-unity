import LogicUnity.CrossRepo.ImageCore

/-! Ranks of valid patterns below the core of the image system.

`hasRankRaw_le_top`: for every valid pattern, completion included, the raw rank is at most the
top of any certificate in a system with the chain form of the image axiom.  So it is below
every core point of the image system (`rank_lt_core`), and under a normal measure every valid
pattern has a rank below the least core point (`ranks_below_core`). -/

namespace LogicUnity.CrossRepo.ImageCore

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ReflectionCompletion LogicUnity.CrossRepo.ReflectionCertificates
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder RawMacroLeaves
open LogicUnity.CrossRepo.TriplesMeasureSeeds

/-- **The rank of a valid pattern is at most the top of any certificate**, in any system with
the chain form of the image axiom.  No restriction to clean patterns. -/
theorem hasRankRaw_le_top (S : Sys Ordinal.{0}) (supply : ChainImage S) {P : Pat}
    {α : Ordinal.{0}} (hr : HasRankRaw P α) :
    ∀ {θ : ℕ → Ordinal.{0}}, Valid P → Cert S P θ → α ≤ θ (P.length + 1) := by
  induction hr with
  | zero _ =>
    intro _ _ _
    exact zero_le
  | @del P α hc _ ih =>
    intro θ v c
    have hstep : rawStep P 0 = some P.dropLast := by simp [rawStep, hc]
    obtain ⟨θ', c', lt⟩ := cert_call_chain S supply v c ⟨0, hstep⟩
    exact (ih (raw_call_valid v hstep) c').trans lt.le
  | @succ P α hc _ ih =>
    intro θ v c
    have hstep : rawStep P 0 = some P.dropLast := by simp [rawStep, hc]
    obtain ⟨θ', c', lt⟩ := cert_call_chain S supply v c ⟨0, hstep⟩
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt ((ih (raw_call_valid v hstep) c').trans_lt lt)
  | @lim P f q hc hE _ ih =>
    intro θ v c
    refine Ordinal.iSup_le fun m => ?_
    have hstep : rawStep P m = some (q m) := by simp [rawStep, hc, hE m]
    obtain ⟨θ', c', lt⟩ := cert_call_chain S supply v c ⟨m, hstep⟩
    exact (ih m (raw_call_valid v hstep) c').trans lt.le
  | @trans P q α hc hM _ ih =>
    intro θ v c
    have hstep : rawStep P 0 = some q := by simp [rawStep, hc, hM]
    obtain ⟨θ', c', lt⟩ := cert_call_chain S supply v c ⟨0, hstep⟩
    exact (ih (raw_call_valid v hstep) c').trans lt.le

/-- A certified valid pattern has its rank below every core point of the image system. -/
theorem rank_lt_core {a : Ordinal.{0}} (core : CoreI a) {P : Pat} {θ : ℕ → Ordinal.{0}}
    (v : Valid P) (c : Cert (imageSystem Ordinal.{0}).toSys P θ) {α : Ordinal.{0}}
    (hr : HasRankRaw P α) : α < a := by
  obtain ⟨θ', c', lt⟩ := cert_below core c
  exact (hasRankRaw_le_top _ (imageSystem Ordinal.{0}).chainImage hr v c').trans_lt (lt _)

/-- **All ranks lie below the core.** There is a least core point of the image system on the
ordinals; it is countable; and if a normal measure exists on some well-order, every valid
pattern, completion included, has a rank, and that rank is below it. -/
theorem ranks_below_core : ∃ c : Ordinal.{0}, CoreI c ∧ (Set.Iio c).Countable ∧
    (∀ c', CoreI c' → c ≤ c') ∧
    ∀ {Ω : Type} [LinearOrder Ω] [WellFoundedLT Ω] (_ : NormalMeasure Ω) (P : Pat),
      Valid P → ∃ α, HasRankRaw P α ∧ α < c := by
  obtain ⟨c, core, cc, least, cert⟩ := ordinal_core.{0}
  refine ⟨c, core, cc, least, fun M P v => ?_⟩
  obtain ⟨θ, cθ, -⟩ := cert M P v
  obtain ⟨α, hr⟩ := ranked_of_imageCert (imageSystem Ordinal.{0}) v cθ
  exact ⟨α, hr, rank_lt_core core v cθ hr⟩

end LogicUnity.CrossRepo.ImageCore

#print axioms LogicUnity.CrossRepo.ImageCore.hasRankRaw_le_top
#print axioms LogicUnity.CrossRepo.ImageCore.ranks_below_core
