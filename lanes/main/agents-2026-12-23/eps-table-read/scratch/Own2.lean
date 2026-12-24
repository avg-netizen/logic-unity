import LogicUnity.CrossRepo.RoadCrossRootEpsZetaNames
import LogicUnity.CrossRepo.RoadCrossRootPlainBaseProof
import LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen
/-! Second reading of `RoadCrossRootEpsZeta`, `RoadCrossRootEpsZetaNames`: the statements in the plain words of the exposition. Scratch, no module. -/
set_option synthInstance.maxSize 2000
set_option maxRecDepth 20000
namespace EpsTabRead2
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open LogicUnity.CrossRepo.RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Compose LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsLow LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "ζF" => deriv (fun a : O => ε_ a)

/-- `deriv` counts the fixed points of a ↦ ε_a in order, from 0 on. -/
theorem zeta_enum : ζF = enumOrd {a : O | ε_ a = a} := deriv_eq_enumOrd base_step.normal
/-- ζ_ω is the supremum of ζ_0, ζ_1, …, as the page says. -/
theorem zeta_lub : IsLUB (Set.range fun n : ℕ => ζF n) (ζF ω) := by
  refine ⟨?_,fun b hb => ?_⟩
  · rintro _ ⟨n,rfl⟩; exact (isNormal_deriv εF).strictMono.monotone (natCast_lt_omega0 n).le
  · by_contra! h
    obtain ⟨c,lc,m⟩ := ((isNormal_deriv εF).lt_iff_exists_lt isSuccLimit_omega0).mp h
    obtain ⟨n,rfl⟩ := lt_omega0.mp lc
    exact (hb ⟨n,rfl⟩).not_gt m
/-- The hypothesis of `namesC_of_zetaOm_gap` is not empty: ζ_ω < C. The library has φ(ω,0) < C, by Gemini. -/
theorem zetaOm_lt : ζF ω < (coreBound:O) := by
  refine lt_of_le_of_lt ?_ GeminiCrossRootFreeBaseVeblen.phi_omega_lt_coreBound
  refine le_trans ?_ (Ordinal.le_iSup (fun k => GeminiCrossRootFreeBaseVeblen.fVeb k 0) 2)
  have f : ζF (deriv ζF 0) = deriv ζF 0 := deriv_fp (isNormal_deriv εF) 0
  have w : ω ≤ deriv ζF 0 := (omega0_lt_epsilon _).le.trans (((zfix (deriv ζF 0)).trans f).le.trans' (by rw [f]))
  exact ((isNormal_deriv εF).strictMono.monotone w).trans f.le

/-- The rows, as the note gives them. -/
theorem ztape_rows : ztape = [([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([3,4,5,7,8],2)] := by decide
theorem zstep_rows {j : ℕ} (h : 0 < j) : zstep j = [([3,4,j,j+1],1),([3,4,j,j+1,j+2],2),([0,1,2,j,j+2,j+3],3)] := by
  have h : j ≠ 0 := by omega
  simp [zstep,capStep,DotCrossRootIterEpsLibrary.feed2,back,BOGainMultiplication.stub,nodeRow,h,Nat.add_assoc]

open LogicUnity.CrossRepo.RoadCrossRoot.Plain (Tape PlainRank Reached T eight epsJump next)
theorem plain_jump {U : Pat} {n : ℕ} (r : Reaches (family epsStep n) (BOPath.Above.Product.stem++Product.advance U)) : Reached (T n) (Plain.stem ++ (U ++ epsJump (next U))) := by
  rw [Plain.reached_iff (Plain.T_valid n),Plain.T_eq,Plain.next_eq,Plain.epsJump_eq (by rw [slot_eq]; omega),Plain.stem_eq]
  rw [advance_step] at r
  exact r
/-- **The blocks of rank ζ_n**, in plain words; the jump is reached already from the first tape of the chain. -/
theorem blocks (n : ℕ) : Plain.PlainBase.Block (zblk n) (enumOrd {a : O | ε_ a = a} n) ∧ Reached (T 0) (Plain.stem ++ (zblk n ++ epsJump (next (zblk n)))) := by
  rw [← zeta_enum]
  exact ⟨Plain.PlainBase.block_iff.mpr (zblk_jump n).1,plain_jump (reached_of_inplace epsilon_jump 0 (.trans (.pre (List.prefix_append ..) (.refl _)) (zblk_jump n).2))⟩
/-- **The step**, in plain words. -/
theorem step {U : Tape} {x : O} (h : Plain.PlainBase.Block U (enumOrd {a : O | ε_ a = a} x)) (l : U ≠ []) :
    Plain.PlainBase.Block (U ++ [([3,4,next U,next U+1],1),([3,4,next U,next U+1,next U+2],2),([0,1,2,next U,next U+2,next U+3],3)]) (enumOrd {a : O | ε_ a = a} (x+1)) := by
  rw [← zeta_enum] at h ⊢
  rw [← zstep_rows (by unfold next; omega),Plain.next_eq]
  exact Plain.PlainBase.block_iff.mpr (zeta_step (Plain.PlainBase.block_iff.mp h) (List.length_pos_iff.mpr l))

/-- **The joined table**, in plain words. -/
theorem ownW : ∃ A : ℕ → Tape, Computable A ∧
    (∀ k, ∃ z : O, Plain.PlainBase.Block (A k) z ∧ ω^z = z ∧ z < Plain.H ∧ ∃ n, Reached (T n) (Plain.stem ++ (A k ++ epsJump (next (A k))))) ∧
    ∀ c w, PlainRank eight c → IsLUB (Set.range fun n : ℕ => enumOrd {a : O | ε_ a = a} n) w → ∀ e, e < Plain.H → ω^e = e → e < w ∨ c ≤ e → ∃ k, Plain.PlainBase.Block (A k) e := by
  refine ⟨tabW,tabW_spec.1,fun k => ?_,fun c w hc hw e hi he h => ?_⟩
  · obtain ⟨a,n,b,r⟩ := tabW_spec.2.1 k
    exact ⟨_,Plain.PlainBase.block_iff.mpr b,omega0_opow_epsilon a,by rw [Plain.H_eq]; exact (base_step.normal.strictMono (lt_add_one a)).trans (RoadCrossRoot.Calc.Gen.reach_low r b.next.rank),n,plain_jump r⟩
  · have v : RawBLPWellFormed.Valid eight := factor_block.root.valid
    obtain rfl := hasRankRaw_unique ((Plain.PlainMain.rank_iff v).mp hc) factor_block.rank
    rw [← zeta_enum] at hw
    obtain rfl := hw.unique zeta_lub
    obtain ⟨a,rfl⟩ := eps_index he
    obtain ⟨k,b⟩ := tabW_spec.2.2 a (by rw [← Plain.H_eq]; exact hi) h
    exact ⟨k,Plain.PlainBase.block_iff.mpr b⟩
end EpsTabRead2
#print axioms EpsTabRead2.zeta_lub
#print axioms EpsTabRead2.zetaOm_lt
#print axioms EpsTabRead2.blocks
#print axioms EpsTabRead2.step
#print axioms EpsTabRead2.ownW
#eval LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta.zblk 1
