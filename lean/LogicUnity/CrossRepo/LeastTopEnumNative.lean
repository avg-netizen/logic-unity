import LogicUnity.CrossRepo.LeastTopEnum
import LogicUnity.CrossRepo.AppRank
import LogicUnity.CrossRepo.ReflectionDiagramInterpolation
import LogicUnity.CrossRepo.ReflectionCountableNativeMotion

/-!
# Least-top enumeration, part (c): why no current instance decides continuity

Part (c) of lemma L3 asks for one concrete `ImageSys` that certifies `succPat n` for every
`n` and one rank-ω pattern, and then compares τ_S(ω) with sup_n τ_S(n).  This file records
the obstruction met by every `ImageSys` instance in the repository.

* `succPat_root`: for `n ≥ 1`, `succPat n` contains the suitable row `([0,1,2,3,4], 2)`
  (length `2·2+1`, step 2).  So `cert_succPat_fact`: any certificate of `succPat (n+1)` in
  any system makes `[θ 0, …, θ 4]` a step-two fact of length five.
* `not_cert_succPat_of_noSuitable`: a system with no fact of length `2l+1`, `l ≥ 2`
  (in particular every `ImageSys.ofNoSuitable`) certifies no `succPat (n+1)`.
* `native_cert_succPat_suitable`: in the canonical native diagram
  (`DiagramRecursion.imageSystem` on the ordinals) a certificate of `succPat (n+1)` is a
  native suitable fact, i.e. the G35 suitable overlap whose existence in ZFC is open.
* `native_cert_succPat_above_triple`: and every certificate top of `succPat (n+1)` lies at or
  above the least native moving roof, which is strictly above `3C = TripleLimitSource.triple`,
  i.e. outside the exactly classified native fragment.
-/

namespace LogicUnity.CrossRepo.LeastTopEnum.Native

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo
open ReflectionCertificates ReflectionCompletion
open LogicUnity.CrossRepo.AppRank (succPat rootRows)

/-- The first root row of every nontrivial successor pattern is suitable. -/
theorem succPat_root (n : ℕ) : (([0, 1, 2, 3, 4] : Row), 2) ∈ succPat (n + 1) := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos n), by decide⟩

theorem cert_succPat_fact {Ω : Type*} [LinearOrder Ω] {S : Sys Ω} {n : ℕ} {θ : ℕ → Ω}
    (c : Cert S (succPat (n + 1)) θ) : S.Fact [θ 0, θ 1, θ 2, θ 3, θ 4] 2 :=
  c.rows _ (succPat_root n)

/-- A system without suitable facts certifies no nontrivial successor pattern. -/
theorem not_cert_succPat_of_noSuitable {Ω : Type*} [LinearOrder Ω] (S : Sys Ω)
    (none : ∀ xs l, S.Fact xs l → xs.length = 2 * l + 1 → l < 2) (n : ℕ) (θ : ℕ → Ω) :
    ¬ Cert S (succPat (n + 1)) θ := by
  intro c
  have h := none _ _ (cert_succPat_fact c) (by simp)
  omega

theorem not_cert_succPat_ofNoSuitable {Ω : Type*} [LinearOrder Ω] (S : Sys Ω)
    (none : ∀ xs l, S.Fact xs l → xs.length = 2 * l + 1 → l < 2) (n : ℕ) (θ : ℕ → Ω) :
    ¬ Cert (ImageSys.ofNoSuitable S none).toSys (succPat (n + 1)) θ :=
  not_cert_succPat_of_noSuitable S none n θ

section NativeDiagram

open DiagramRecursion

/-- In the native diagram a certificate of `succPat (n+1)` is a suitable fact: a step-two
fact of length `2·2+1`.  (`DiagramRecursion.all_clean_forests_of_suitable` and
`suitable_five_core` turn it into a genuine suitable overlap.) -/
theorem native_cert_succPat_suitable {n : ℕ} {θ : ℕ → Ordinal.{0}}
    (c : Cert (imageSystem (Ω := Ordinal.{0})).toSys (succPat (n + 1)) θ) :
    DiagramRecursion.Fact [θ 0, θ 1, θ 2, θ 3, θ 4] 2 ∧
      ([θ 0, θ 1, θ 2, θ 3, θ 4] : List Ordinal.{0}).length = 2 * 2 + 1 :=
  ⟨cert_succPat_fact c, rfl⟩

/-- The last point of that suitable fact is a native moving roof. -/
theorem native_cert_succPat_moving {n : ℕ} {θ : ℕ → Ordinal.{0}}
    (c : Cert (imageSystem (Ω := Ordinal.{0})).toSys (succPat (n + 1)) θ) :
    CountableNativeMotion.MovingRoof (θ 4) :=
  ⟨[θ 0, θ 1, θ 2, θ 3, θ 4], 2, rfl, cert_succPat_fact c, by simp⟩

/-- **Least tops of `succPat (n+1)` leave the classified native fragment.** There is one
least native moving roof `c₀`, strictly above `3C`, and every native certificate of every
`succPat (n+1)` has all its points from the name `4` on, in particular its top, at or
above `c₀`. -/
theorem native_cert_succPat_above_triple :
    ∃ c₀ : Ordinal.{0}, CountableNativeMotion.MovingRoof c₀ ∧
      (∀ z < c₀, ¬ CountableNativeMotion.MovingRoof z) ∧
      TripleLimitSource.triple < c₀ ∧
      ∀ (n : ℕ) (θ : ℕ → Ordinal.{0}),
        Cert (imageSystem (Ω := Ordinal.{0})).toSys (succPat (n + 1)) θ →
          c₀ ≤ θ 4 ∧ c₀ ≤ θ ((succPat (n + 1)).length + 1) := by
  obtain ⟨c₀, _, roof, least, d, dc, td, _⟩ := CountableNativeMotion.first_countable_moving_roof
  refine ⟨c₀, roof, least, td.trans dc, ?_⟩
  intro n θ c
  have m := native_cert_succPat_moving c
  have h4 : c₀ ≤ θ 4 := not_lt.mp (fun lt => least _ lt m)
  have len : 4 ≤ (succPat (n + 1)).length + 1 := by
    simp [succPat, rootRows, base]
  exact ⟨h4, h4.trans (c.le len le_rfl)⟩

end NativeDiagram

end LogicUnity.CrossRepo.LeastTopEnum.Native

#print axioms LogicUnity.CrossRepo.LeastTopEnum.Native.succPat_root
#print axioms LogicUnity.CrossRepo.LeastTopEnum.Native.not_cert_succPat_ofNoSuitable
#print axioms LogicUnity.CrossRepo.LeastTopEnum.Native.native_cert_succPat_suitable
#print axioms LogicUnity.CrossRepo.LeastTopEnum.Native.native_cert_succPat_above_triple
