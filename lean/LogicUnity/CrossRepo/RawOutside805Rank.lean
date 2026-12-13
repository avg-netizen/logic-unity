import LogicUnity.CrossRepo.RawDoubleOverlapPairs
import LogicUnity.CrossRepo.RawNativeFamilyBoundary

/-! Exact rank of the independent A-R805 boundary tape.
It is not covered by the native starter alphabet, even
after allowing prefix steps. -/
namespace LogicUnity.CrossRepo.RawOutside805Rank
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableFrontier RawCallOrder
open RawTransientClosure RawThreePairFirst RawDoubleOverlapPairs RawMacroLeaves
open LogicUnity.Lanes.AstraA8.Wide.Excess
open scoped Ordinal

private abbrev O := Ordinal.{0}
def boundaryLimit : Pat := run base 1++[nodeRow 5 7]

theorem native_open : Raw.case outside805=.M ∧ M outside805=some boundaryLimit := by decide

private theorem stableBase : Stable base := stable_of_local (by decide)
private theorem validBase : Valid base := valid_iff_syntax.mpr (by decide)

private theorem copies_pairs (k : ℕ) : copies 5 (pair 3 4 5) k=pairs 3 4 5 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [RawTransientClosure.copies,ih,pairs]
    congr 1
    simp [pair,LogicUnity.Lanes.AstraA7.Resumption.rt,wide,mapRow,sh]
    all_goals omega

theorem limit_valid : Valid boundaryLimit := valid_iff_syntax.mpr (by decide)

theorem boundary_children (m : ℕ) : E boundaryLimit (m+1)=some (run base (2^(m+1))) := by
  let Y := run base 1
  have eq : boundaryLimit=Y++[nodeRow 5 (Y.length+1)] := rfl
  have cs : Raw.case boundaryLimit=.limit := by decide
  have a := node_step (Y:=Y) (a:=5) (eq ▸ limit_valid) (by decide) (by decide) m
  rw [←eq,rawStep,cs,show Y.take (5-1)=run base 0 from rfl,
    show Y.drop (5-1)=pair 3 4 5 from rfl,copies_pairs] at a
  simpa only [RawDoubleOverlapPairs.run,pairs,List.append_nil,base,List.length_cons,List.length_nil] using a

theorem exact_limit_rank : HasRankRaw boundaryLimit (ω*ω) := by
  let a (m : ℕ) : O := ω*((2^(2^(m+1)):ℕ):O)
  have proof (m : ℕ) : HasRankRaw (run base (2^(m+1))) (a m) := by
    simpa [a] using run_exact_rank (2^(m+1)) validBase stableBase (.zero (by decide) : HasRankRaw base 0)
  have cofinal : (⨆ m,a m)=ω*ω := by
    rw [←iSup_mul_natCast]
    apply le_antisymm
    · exact Ordinal.iSup_le (fun m=>Ordinal.le_iSup (fun k : ℕ=>ω*(k:O)) (2^(2^(m+1))))
    · apply Ordinal.iSup_le
      intro k
      have bound : k ≤ 2^(2^(k+1)) :=
        (Nat.lt_two_pow_self (n:=k)).le.trans <|
          (Nat.pow_le_pow_right (by decide) (by
            have := Nat.lt_two_pow_self (n:=k+1);omega))
      have gain : ω*(k:O) ≤ a k :=
        mul_le_mul_right (by exact_mod_cast bound) ω
      exact gain.trans (Ordinal.le_iSup a k)
  rw [←cofinal]
  exact .lim a (fun m=>run base (2^(m+1))) (by decide) boundary_children proof

theorem outside805_exact_rank : HasRankRaw outside805 (ω*ω) :=
  .trans native_open.1 native_open.2 exact_limit_rank

theorem outside805_ranked : Ranked outside805 := ⟨_,outside805_exact_rank⟩

#print axioms outside805_exact_rank
end LogicUnity.CrossRepo.RawOutside805Rank
