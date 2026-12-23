import LogicUnity.CrossRepo.RoadCrossRootOpsClosed
import LogicUnity.CrossRepo.RoadCrossRootOpsEx

/-!
# CROSS-ROOT: how the class with products and powers lies to the other classes

* `rankP_height`: all ranks of `OrdP` are below the height.
* `eps_outP`: a tape whose rank is an epsilon number but no attained described rank is outside `OrdP`. Hence `epsT_outP`, `selfT_outP`.
* **`ordP_ordK`**: neither of `OrdP`, `OrdK` contains the other. `mixP` (9 rows, the product of the blocks of ω and of the seed) is in `OrdP`
  and not in `OrdK`; `epsT` is in `OrdK` and not in `OrdP`.
* `joint_not_ordP`: `JointInput WideZ` is not contained in `OrdP`. Whether it contains `OrdP` is not settled here.
* `ordZ_lt_ordP`: `OrdP` is larger than `OrdZ`, also in its ranks.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
variable {P Q : Pat} {D : Desc} {x y : O} {t : Te Ix}

/-! ## Ranks -/

theorem all_height : ∀ {t : Te Ix}, AllAtt t → vl t < height εF
  | .z, _ => (zero_lt_one.trans one_low : (0:O) < height εF)
  | .pw e r, h => by
    refine height_add ?_ (all_height h.2)
    rw [← height_pow]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr (all_height h.1)
  | .ep D r, h => by
    rw [vl_ep]
    obtain ⟨x,r',l⟩ := OrdK.low (tapeW_ordZ D.ok h.1).toK
    rw [hasRankRaw_unique r' (tapeW_reads D.ok).block.rank] at l
    exact height_add l (all_height h.2)

/-- **All ranks of the class are below the height.** -/
theorem rankP_height (h : RankP x) : x < height εF := by
  obtain ⟨t,_,b,rfl⟩ := ordP_ranks.mp h
  exact all_height b

/-- An epsilon number that is a rank of the class is an attained described rank. -/
theorem rankP_fix (h : RankP x) (e : (ω:O)^x = x) : ∃ D : Desc, D.Ok ∧ Att D ∧ x = D.rank := by
  obtain ⟨t,n,b,rfl⟩ := ordP_ranks.mp h
  obtain ⟨D,rfl⟩ := Te.eps_form n e
  exact ⟨D.d,D.ok,b.1,vl_atom D⟩

theorem eps_outP (r : HasRankRaw P x) (e : (ω:O)^x = x) (no : ∀ D : Desc, D.Ok → x ≠ D.rank) : ¬ OrdP P := by
  intro h
  obtain ⟨D,ok,_,q⟩ := rankP_fix ⟨P,h,r⟩ e
  exact no D ok q

/-- The ranks `ε_(zr 1 + s)` with `s` below `zr 1` do not occur. -/
theorem index_outP {s : O} (ls : s < Calc.zr εF 1) (r : HasRankRaw P (ε_ (Calc.zr εF 1 + s))) : ¬ OrdP P := by
  refine eps_outP r (omega0_opow_epsilon _) fun D ok => idx_ne le_self_add ?_ ok
  calc _ < Calc.zr εF 1 + Calc.zr εF 1 := (add_lt_add_iff_left _).mpr ls
    _ = Calc.zr εF 1 * 2 := by rw [← one_add_one_eq_two,mul_add,mul_one]
    _ ≤ _ := mul_le_mul_right (natCast_lt_omega0 2).le _

theorem omega_zr : (ω:O) < Calc.zr εF 1 := by
  have h := nonote_repr_lt_coreBound omegaNote
  rw [omegaNote_repr] at h
  exact h.trans core_lt_zr

theorem epsT_outP : ¬ OrdP epsT := index_outP omega_zr epsT_outside.1.2.1

theorem selfT_outP : ¬ OrdP (selfT 0) := by
  refine index_outP (s:=0) (omega0_pos.trans omega_zr) ?_
  rw [add_zero,zr_eps]; exact self_rank

/-! ## A product outside `OrdK` -/

/-- The product of the block of ω and the block of the seed. -/
def mixP : Pat := stem ++ product atomRows factorRows

theorem factor_tree : TreeBase factorRows :=
  (tapeW_long (w:=.seed) ⟨trivial,trivial,trivial⟩ trivial).1

theorem mixP_in : OrdP mixP := .block (.mul (.asm atom_asm) (.tree factor_tree))

theorem mixP_out : ¬ OrdK mixP := by
  intro h
  refine askB_cls (cls_iff.mpr h) 1 ?_
  have a : omegaB (askB leafK 0) mixP = some false := by decide +kernel
  have b : anyT (sumB (askB leafK 0) mixP) mixP.length = some false := by decide +kernel
  have c : backB (askB leafK 0) mixP = some false := by decide +kernel
  have l : leafK mixP = false := by decide +kernel
  rw [askB,if_pos (valid_iff_syntax.mp mixP_in.valid),if_neg (by rw [l]; exact Bool.false_ne_true),a,b,c]
  rfl

/-- **Neither class contains the other.** -/
theorem ordP_ordK : (OrdP mixP ∧ ¬ OrdK mixP) ∧ (OrdK epsT ∧ ¬ OrdP epsT) :=
  ⟨⟨mixP_in,mixP_out⟩,epsT_in,epsT_outP⟩

/-- **The class of the names is not contained in `OrdP`.** -/
theorem joint_not_ordP : Joint.JointInput Joint.WideZ epsT ∧ ¬ OrdP epsT := ⟨epsT_joint,epsT_outP⟩

/-- **`OrdP` has more ranks than `OrdZ`.** -/
theorem ordZ_lt_ordP : ∃ P x, OrdP P ∧ HasRankRaw P x ∧ ¬ RankIn x := by
  obtain ⟨P,p,x,r,_,_,_,o⟩ := square_leaves
  obtain ⟨a,b⟩ := mulP_spec p.toP p.toP r r
  exact ⟨_,_,a,b,o⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
