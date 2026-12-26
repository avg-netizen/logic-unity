-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightChainReachUpsilon; 73 of 526 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.RoadmapHeight

/-! # HeightChainReachUpsilon

7 of the 47 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightChainReachUpsilon:
`chainValue_lt_succ`, `chainValue_hardWall`, `coreBound_eq_iSup_chainValue`.
-/

namespace LogicUnity.CrossRepo.HeightChainReachUpsilon

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open Order (IsSuccLimit)

open Cardinal (aleph0)

open Alexander313.Carlson (coreBound)

open LogicUnity.CrossRepo.RoadmapHeight (Rich Stops rich_iff stops_upper)

open LogicUnity.CrossRepo.RnKappaIndex (Laws Closed Wall Min1 IsLh BoundedReach laws closed canonical_hardWall canonical_lt_coreBound)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le rows2_rows1)

open LogicUnity.CrossRepo.RnAnFamily (rows1_between)

open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)

open LogicUnity.CrossRepo.RnBeyondCore (coreBound_min1_of coreBound_rowOne_all hardWall_add_one)

open LogicUnity.CrossRepo.RnChainVeblenCube (chainCode chainCode_size chainCode_second chainCode_pattern chainValue chainCanon chainValue_spec)

open LogicUnity.CrossRepo.RnCodedMinima

open LogicUnity.CrossRepo.RnRow1Exactness

open scoped Ordinal Cardinal

abbrev O := Ordinal.{0}

private abbrev rows := RnWilken313.rows

private theorem hR0 : presents (· ≤ 2) false rows := RnWilken313.presents_rows

section ChainHierarchyAndCofinality

/-- `chainValue n` is the exact minimum top of any `n`-point `<₂`-chain (`n > 0`). -/
theorem chainValue_le_top_of_chain {n : ℕ} (hn : 0 < n)
    (f : Fin n → O) (hmono : StrictMono f)
    (hrel : ∀ i j, i ≤ j → rows 2 (f i) (f j)) :
    chainValue n ≤ f ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
  have hp : pattern 2 (chainCode n) := chainCode_pattern hn
  have hsz : size (chainCode n) = n := chainCode_size n
  let g : Fin (size (chainCode n)) → O := fun i => f ⟨i.val, by omega⟩
  have hg_mono : StrictMono g := fun i j hij => hmono (Fin.mk_lt_mk.2 hij)
  have hcov : covers rows 2 (chainCode n) g := by
    refine ⟨hg_mono, ?_⟩
    intro k hk i j hij
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact (hR0.1 _ _).mpr (hg_mono.monotone ((rel_zero_iff ..).mp hij))
    · have hle : (⟨i.val, by omega⟩ : Fin n) ≤ ⟨j.val, by omega⟩ :=
        rel_le hp (by decide) i.isLt j.isLt hpos hk hij
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · exact rows2_rows1 hR0 (hrel _ _ hle)
      · exact hrel _ _ hle
  let last : Fin (size (chainCode n)) := ⟨size (chainCode n) - 1, Nat.sub_lt hp.1 (by decide)⟩
  have hgr : IsGreatest (Set.range g) (g last) := by
    refine ⟨⟨last, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hg_mono.monotone (Nat.le_sub_one_of_lt i.isLt)
  have hbound := (codeValue_valueIs hR0 hp).2 ⟨g, hcov, hgr⟩
  rw [codeValue_eq_canonical hR0 hp] at hbound
  have hlast_eq : g last = f ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
    dsimp [g, last]
    congr 1
    exact Fin.ext (by simp [hsz])
  rwa [hlast_eq] at hbound

/-- For every `d : ℕ`, `chainValue (d + 2) < chainValue (d + 3)`. -/
theorem chainValue_lt_succ (d : ℕ) : chainValue (d + 2) < chainValue (d + 3) := by
  obtain ⟨⟨f, ⟨hf_mono, hf_rel⟩, _, hf_max⟩, _⟩ :=
    chainValue_spec hR0 (N := d + 3) (by omega)
  have hsz : size (chainCode (d + 3)) = d + 3 := chainCode_size (d + 3)
  let g : Fin (d + 2) → O := fun i => f ⟨i.val, by rw [hsz]; omega⟩
  have hg_mono : StrictMono g := fun i j hij => hf_mono (Fin.mk_lt_mk.2 hij)
  have hg_rel : ∀ i j, i ≤ j → rows 2 (g i) (g j) := fun i j hij =>
    hf_rel 2 (by decide) ⟨i.val, by rw [hsz]; omega⟩ ⟨j.val, by rw [hsz]; omega⟩
      ((chainCode_second (N := d + 3) (by omega) (by omega)).2 hij)
  have hle : chainValue (d + 2) ≤ g ⟨d + 1, by omega⟩ :=
    chainValue_le_top_of_chain (by omega) g hg_mono hg_rel
  have hlt : g ⟨d + 1, by omega⟩ < f ⟨d + 2, by rw [hsz]; omega⟩ :=
    hf_mono (Fin.mk_lt_mk.2 (by omega))
  have htop : f ⟨d + 2, by rw [hsz]; omega⟩ ≤ chainValue (d + 3) :=
    hf_max ⟨⟨d + 2, by rw [hsz]; omega⟩, rfl⟩
  exact (hle.trans_lt hlt).trans_le htop

/-- Every `chainValue (d + 2)` is a hard wall in pure `R₂`. -/
theorem chainValue_hardWall (d : ℕ) : HardWall rows (chainValue (d + 2)) :=
  canonical_hardWall hR0 (chainCanon (N := d + 2) (by omega))

/-- `coreBound = ⨆ d : ℕ, chainValue (d + 2)`. -/
theorem coreBound_eq_iSup_chainValue : coreBound = ⨆ d : ℕ, chainValue (d + 2) := by
  apply le_antisymm
  · rw [← rich_iff hR0]
    intro n hn
    obtain ⟨⟨f, ⟨hf_mono, hf_rel⟩, _, hf_max⟩, _⟩ :=
      chainValue_spec hR0 (N := n + 1) (by omega)
    have hsz : size (chainCode (n + 1)) = n + 1 := chainCode_size (n + 1)
    let g : Fin n → O := fun i => f ⟨i.val, by omega⟩
    have hg_mono : StrictMono g := fun i j hij => hf_mono (Fin.mk_lt_mk.2 hij)
    have htop : f ⟨n, by omega⟩ ≤ ⨆ d : ℕ, chainValue (d + 2) := by
      have hle : f ⟨n, by omega⟩ ≤ chainValue (n + 1) := hf_max ⟨⟨n, by omega⟩, rfl⟩
      have hcv : chainValue (n + 1) = chainValue ((n - 1) + 2) := congrArg chainValue (by omega)
      exact hle.trans (hcv.le.trans (Ordinal.le_iSup (fun d : ℕ => chainValue (d + 2)) (n - 1)))
    refine ⟨g, hg_mono, fun i => ?_, fun i j hij => ?_⟩
    · exact (hf_mono (Fin.mk_lt_mk.2 i.isLt)).trans_le htop
    · exact hf_rel 2 (by decide) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        ((chainCode_second (N := n + 1) (by omega) (by omega)).2 hij)
  · exact Ordinal.iSup_le fun d => (canonical_lt_coreBound (chainCanon (N := d + 2) (by omega))).le

end ChainHierarchyAndCofinality

end LogicUnity.CrossRepo.HeightChainReachUpsilon
