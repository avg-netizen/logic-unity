import LogicUnity.CrossRepo.RoadCrossRootOpsMeet
import LogicUnity.CrossRepo.RoadCrossRootLeafRest

/-!
# CROSS-ROOT: a tape of the common class outside `OrdK` and `OrdP`

* **`newT_spec`**: `newT` (16 rows, the product of the block of ω and a cone block) is in `OrdC`, not in `OrdK`, not in `OrdP`; it has a name.
* `ordC_closed`: the ranks of `OrdC` are closed under sum, product and power.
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
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te Some' AtomsOk Cl opR opR_sound opR_settles opR_only named_iff cl_op cl_pos cl_gap opens_eps)
open Joint (JointInput)
variable {U V W P Q R : Pat} {x y z : O} {n k f : ℕ} {i j : CutAddr} {A : ℕ → Pat}



/-- **The ranks of the class are closed under sum, product and power** (existence of the tapes; programs: `nameCl` with `opR`). -/
theorem ordC_closed (p : OrdC P) (q : OrdC Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    (∃ R, OrdC R ∧ HasRankRaw R (x+y)) ∧ (∃ R, OrdC R ∧ HasRankRaw R (x*y)) ∧ ∃ R, OrdC R ∧ HasRankRaw R (x^y) := by
  have a := ordC_ranks.mp ⟨P,p,hx⟩
  have b := ordC_ranks.mp ⟨Q,q,hy⟩
  exact ⟨ordC_ranks.mpr (height_add a b),ordC_ranks.mpr (height_mul a b),ordC_ranks.mpr (height_opow a b)⟩

/-- The product of the block of ω and the block `pb epsStep 0` of the chain. -/
def newT : Pat := stem ++ product atomRows (pb epsStep 0)

theorem pb_cone (n : ℕ) : ConeB (pb epsStep n) := ⟨(pb_block epsilon_jump n).linked,0,self_reach n⟩

theorem newT_rank : HasRankRaw newT (Calc.zr εF 1) := by
  have h := (atom_asm.block.mul (pb_block epsilon_jump 0)).rank
  have e : (ω:O)*Calc.zr εF (0+1) = Calc.zr εF 1 := by
    have w : (ω:O)^(Calc.zr εF 1) = Calc.zr εF 1 := by
      have := omega0_opow_epsilon (Calc.zr εF 1)
      rwa [zr_eps] at this
    have o : (1:O)+Calc.zr εF 1 = Calc.zr εF 1 := one_add_of_omega0_le omega_zr.le
    calc (ω:O)*Calc.zr εF 1 = ω^(1:O)*ω^(Calc.zr εF 1) := by rw [opow_one,w]
      _ = Calc.zr εF 1 := by rw [← opow_add,o,w]
  rwa [e] at h

/-- The new tape has a name by the standard table. -/
theorem newT_named : NamedC tabS newT := by
  have a : Cl tabS (ω:O) := cl_seed.1 _ ((omega0_lt_epsilon 0).trans_le (base_step.normal.monotone zero_le))
  exact .extra (atom_asm.block.mul (pb_block epsilon_jump 0)).root.valid
    (.inr ⟨_,rfl,.mul (.leaf (.asm atom_asm)) (.leaf (.cone (pb_cone 0))) atom_asm.block (pb_block epsilon_jump 0) a
      (cl_pos epsilon_jump [] 1)⟩)

theorem newT_in : OrdC newT := newT_named.toC

theorem newT_outP : ¬ OrdP newT := by
  refine index_outP (s:=0) (omega0_pos.trans omega_zr) ?_
  rw [add_zero,zr_eps]; exact newT_rank

/-- A tape of this rank that is not in the chain cone is no leaf of `OrdK`. -/
theorem leaf_level (r : HasRankRaw P (Calc.zr εF 1)) (p : (endpointQ (tapeFuel P.length) P).isSome = false) :
    leafK P = false := by
  have o : ¬ OrdP P := by
    refine index_outP (s:=0) (omega0_pos.trans omega_zr) ?_
    rw [add_zero,zr_eps]; exact r
  have a : (leafF P).isSome = false := by
    by_contra h
    rcases leafF_iff.mp (Bool.eq_true_of_not_eq_false h) with ⟨v,c⟩|⟨U,e,t|⟨x,t⟩⟩
    · exact o (.clear v c)
    · exact o (e ▸ .block (.tree t))
    · exact o (e ▸ .block (.asm t))
  have g : (decide (P = stem ++ P.drop 3) && (gapT (P.drop 3)).isSome) = false := by
    by_contra h
    obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false h)
    exact (GapT.rank ⟨of_decide_eq_true e,h⟩ r).not_gt core_lt_zr
  unfold leafK
  rw [a,p,g]; rfl

/-- The rank is closed under successors. -/
theorem level_add (l : x < Calc.zr εF 1) : x+1 < Calc.zr εF 1 := by
  have e : (ω:O)^(Calc.zr εF 1) = Calc.zr εF 1 := by
    have := omega0_opow_epsilon (Calc.zr εF 1)
    rwa [zr_eps] at this
  have p := isPrincipal_add_omega0_opow (Calc.zr εF 1)
  rw [e] at p
  exact p l (one_lt_omega0.trans omega_zr)

/-- The unary child of `newT` (20 rows). -/
def newC : Pat := (Compose.childOf newT).getD []

theorem newC_eq : Compose.childOf newT = some newC := by decide +kernel
theorem newC_valid : Valid newC := valid_iff_syntax.mpr (by decide +kernel)

theorem newC_leaf : leafK newC = false := by
  by_contra h
  have h := Bool.eq_true_of_not_eq_false h
  obtain ⟨x,r,_⟩ := (cls_iff.mp (.leaf newC_valid h)).low
  have q := hasRankRaw_unique (unary_rank (Compose.childOf_iff.mp newC_eq) r) newT_rank
  have e : x = Calc.zr εF 1 := by
    split at q
    · exact absurd (q ▸ lt_add_one x) (fun l => ((level_add l).ne q))
    · exact q
  rw [leaf_level (e ▸ r) (by decide +kernel)] at h
  cases h

theorem newT_outK : ¬ OrdK newT := by
  intro h
  refine askB_cls (cls_iff.mpr h) 2 ?_
  have a : omegaB (askB leafK 1) newT = some false := by decide +kernel
  have b : anyT (sumB (askB leafK 1) newT) newT.length = some false := by decide +kernel
  have a' : omegaB (askB leafK 0) newC = some false := by decide +kernel
  have b' : anyT (sumB (askB leafK 0) newC) newC.length = some false := by decide +kernel
  have c' : backB (askB leafK 0) newC = some false := by decide +kernel
  have c : backB (askB leafK 1) newT = some false := by
    unfold backB
    rw [newC_eq]
    change askB leafK 1 newC = some false
    rw [askB,if_pos (valid_iff_syntax.mp newC_valid),if_neg (by rw [newC_leaf]; exact Bool.false_ne_true),a',b',c']
    rfl
  have l := leaf_level newT_rank (by decide +kernel)
  rw [askB,if_pos (valid_iff_syntax.mp newT_in.valid),if_neg (by rw [l]; exact Bool.false_ne_true),a,b,c]
  rfl

/-- **The common class is larger than the union**: `newT` is in neither class, has a name, and its rank is that of a tape of `OrdK`. -/
theorem newT_spec : OrdC newT ∧ ¬ OrdK newT ∧ ¬ OrdP newT ∧ NamedC tabS newT ∧ HasRankRaw newT (Calc.zr εF 1) ∧
    OrdK (selfT 0) ∧ HasRankRaw (selfT 0) (Calc.zr εF 1) :=
  ⟨newT_in,newT_outK,newT_outP,newT_named,newT_rank,.path (self_reach 0),self_rank⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.newT_spec
