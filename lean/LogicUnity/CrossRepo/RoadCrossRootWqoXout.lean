import LogicUnity.CrossRepo.RoadCrossRootWqoXfast
import LogicUnity.CrossRepo.RoadCrossRootWqoWex
/-!
# CROSS-ROOT: the class over the wider blocks against `OrdP`, `OrdK` and `OrdC`

* **`stubP_out`**: `stubP` (12 rows: one row over the product of the block of ω and the seed block) is in `OrdW`, not in `OrdC`.
* **`wideP_out`**: `wideP` (18 rows: a closed ε-step over the block of ε₀, with the letter `C²`) is in `OrdW`, not in `OrdC`, and its rank `ε_(ω^(C·2))`
  is the rank of no tape of `OrdP`. A tape of `OrdK` has this rank.
* **`selfT_outW`**: the tape `selfT 0` of `OrdK` is not in `OrdW`; its rank `zr εF 1` is no rank of `OrdW`.
* `ordW_ordC`: so neither of `OrdW`, `OrdC` contains the other, nor of `OrdW`, `OrdK`. `rank_chain`: the ranks of `OrdP`, `OrdW`, `OrdK` grow strictly.
The leaf tests for the two tapes (`leaf_out`) and one round of the search for `OrdC` are kernel runs.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix)
namespace Wide
variable {x : O} {P : Pat} {a p q : At} {c : Tm} {i : ℕ}

/-! ## The kernel run -/

/-- One round of the search is enough to refute membership in `OrdC`. -/
theorem out_of_run (l : leafCF P = false) (a : omegaB (askB leafCF 0) P = some false)
    (b : anyT (sumB (askB leafCF 0) P) P.length = some false) (c : backB (askB leafCF 0) P = some false) : ¬ OrdC P := by
  intro h
  have v : OmegaLinedSeeds.patternSyntax P = true := valid_iff_syntax.mp (clsC_iff.mpr h).valid
  refine askB_cls (clsC_iff.mpr h) 1 ?_
  rw [← leafCF_eq,askB,if_pos v,if_neg (by rw [l]; exact Bool.false_ne_true),a,b,c]
  rfl

/-- One row over the product of the block of ω and the seed block. -/
def stubB : Bl := .stub (.mul (.leaf atomRows) seedB)
def stubP : Pat := stem ++ stubB.rows

theorem stub_n : (LogicUnity.CrossRepo.DotCrossRootJunkWord.noteFor (stem++stubB.rows)).isSome = false := by decide +kernel
theorem stub_d : (Tool.fastD stubB.rows).isSome = false := by decide +kernel
theorem stub_a : (Tool.asmIR stubB.rows).isSome = false := by decide +kernel
theorem stub_g : (Tool.gapR Tool.reader stubB.rows).isSome = false := by decide +kernel
theorem stub_e : (endF (tapeFuel (stem++stubB.rows).length) (stem++stubB.rows)).isSome = false := by decide +kernel
theorem stub_s : shapeB stubB.rows = false := by decide +kernel
theorem stubP_leaf : leafCF stubP = false := leaf_out stub_n stub_d stub_a stub_g stub_e stub_s

theorem stubP_out : (OrdW stubP ∧ stubP.length = 12) ∧ ¬ OrdC stubP := by
  refine ⟨⟨.block ⟨stubB,rfl,?_⟩,by decide +kernel⟩,?_⟩
  · have e : add oneT (.at .sd .z) = .at .sd .z := by
      obtain ⟨u,v⟩ := add_spec one_spec.1 (nf_atom sd_nf)
      refine Tm.inj _ _ u (nf_atom sd_nf) ?_
      rw [v,one_spec.2,vat,At.val,← core_power]
      refine Ordinal.add_of_omega0_opow_le ?_ le_rfl
      rw [core_power]
      exact one_lt_omega0.trans (om_e0.trans_le e0_core)
    rw [stubB,Bl.ex,Bl.ex,atom_ex,seed_ex,Option.bind_some,Option.map_some,e]; rfl
  · exact out_of_run stubP_leaf
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## A letter that is a product -/

/-- The closed ε-step over the block of `ε₀`, with the letter `C²`. -/
def wideB : Bl := .row e0B (.ov (.st .eps) (cpB 1))
def wideP : Pat := stem ++ wideB.rows

theorem two_new (w : Expr) (f : NONote) : coreBound*((2:ℕ):O) ≠ w.val εF + f.repr := by
  have t : coreBound*((2:ℕ):O) = coreBound + coreBound := by rw [show ((2:ℕ):O) = 1+1 by norm_num,mul_add_one,mul_one]
  refine no_digit (a:=.sd) ?_ ?_ w f <;> rw [At.val,t]
  · exact (add_le_add_iff_left _).mpr e0_core
  · have lt : coreBound < ε_ (coreBound+1) := by
      conv_lhs => rw [← core_fixed]
      exact epsilon_jump.normal.strictMono (lt_add_one _)
    have p := isPrincipal_add_omega0_opow (ε_ (coreBound+1))
    rw [eps_fix] at p
    exact p lt lt

theorem wideB_ex : ∃ a : At, wideB.ex = some (.at a .z) ∧ a.Nf ∧ a.val = ε_ ((ω:O)^(coreBound*((2:ℕ):O))) := by
  obtain ⟨e,h,u,v⟩ := cpB_ex 1
  obtain ⟨n1,v1⟩ := mulPow_spec one_spec.1 u (by rw [one_spec.2]; exact zero_lt_one)
  rw [one_spec.2,one_mul,v] at v1
  have le : coreBound ≤ coreBound*((2:ℕ):O) := Ordinal.le_mul_left _ (by exact_mod_cast Nat.zero_lt_two)
  have om : ω ≤ (mulPow oneT e).val := by
    rw [v1]
    exact ((om_e0.trans_le e0_core).le.trans le).trans (right_le_opow _ one_lt_omega0)
  have n : (At.ix (mulPow oneT e)).Nf := by
    refine ⟨n1,fun q => ?_⟩
    have f := eps_fix (mulPow oneT e).val
    rw [q,v1] at f
    have g := (opow_right_inj one_lt_omega0).mp f
    have b : coreBound*((2:ℕ):O) < coreBound*ω := (mul_lt_mul_iff_right₀ core_pos).mpr (natCast_lt_omega0 _)
    have c : coreBound*ω = (ω:O)^(coreBound+1) := by rw [opow_add,opow_one,core_power]
    have d : (ω:O)^(coreBound+1) ≤ (ω:O)^(coreBound*((2:ℕ):O)) := by
      refine opow_le_opow_right omega0_pos ?_
      rw [show ((2:ℕ):O) = 1+1 by norm_num,mul_add_one,mul_one]
      exact (add_le_add_iff_left _).mpr (Order.one_le_iff_pos.mpr core_pos)
    exact absurd g (b.trans_le (c.le.trans d)).ne'
  have w := pc_row e0_ex (pc_ov (s:=.eps) rfl h (h ▸ cpB_let 1)) n1 om
  rw [out_eps n om] at w
  exact ⟨_,w,n,by rw [At.ix_fix,v1]⟩

theorem wideP_in : OrdW wideP ∧ HasRankRaw wideP (ε_ ((ω:O)^(coreBound*((2:ℕ):O)))) := by
  obtain ⟨a,h,_,v⟩ := wideB_ex
  have r := (Bl.reads _ h).2.rank
  rw [vat,a.val_eps,v] at r
  exact ⟨.block ⟨wideB,rfl,by rw [h]; rfl⟩,r⟩

theorem two_out : ¬ RankP (ε_ ((ω:O)^(coreBound*((2:ℕ):O)))) := by
  intro h
  obtain ⟨D,ok,_,e⟩ := rankP_fix h (eps_fix _)
  exact new_index two_new (Ordinal.le_mul_left _ (by exact_mod_cast Nat.zero_lt_two)) ok e.symm

theorem wide_n : (LogicUnity.CrossRepo.DotCrossRootJunkWord.noteFor (stem++wideB.rows)).isSome = false := by decide +kernel
theorem wide_d : (Tool.fastD wideB.rows).isSome = false := by decide +kernel
theorem wide_a : (Tool.asmIR wideB.rows).isSome = false := by decide +kernel
theorem wide_g : (Tool.gapR Tool.reader wideB.rows).isSome = false := by decide +kernel
theorem wide_e : (endF (tapeFuel (stem++wideB.rows).length) (stem++wideB.rows)).isSome = false := by decide +kernel
theorem wide_s : shapeB wideB.rows = false := by decide +kernel
theorem wideP_leaf : leafCF wideP = false := leaf_out wide_n wide_d wide_a wide_g wide_e wide_s

/-- **A tape of `OrdW` outside `OrdC`, with a rank that no tape of `OrdP` has.** -/
theorem wideP_out : (OrdW wideP ∧ wideP.length = 18) ∧ ¬ OrdC wideP ∧ HasRankRaw wideP (ε_ ((ω:O)^(coreBound*((2:ℕ):O)))) ∧
    (¬ RankP (ε_ ((ω:O)^(coreBound*((2:ℕ):O))))) ∧ ∃ Q, OrdK Q ∧ HasRankRaw Q (ε_ ((ω:O)^(coreBound*((2:ℕ):O)))) :=
  ⟨⟨wideP_in.1,by decide +kernel⟩,
    out_of_run wideP_leaf (by decide +kernel) (by decide +kernel) (by decide +kernel),wideP_in.2,two_out,
    (rankW_ordK ⟨_,wideP_in⟩).1⟩

/-! ## A rank of `OrdK` that is missing -/

/-- `zr 1` lies below all points of steps with position and coefficient from the seed on. -/
theorem zr_lt_mv (n : (At.mv i p q c).Nf) (lq : coreBound ≤ q.val) : Calc.zr εF 1 < (At.mv i p q c).val := by
  have g := epsilon_jump
  have mem := At.mv_mem i p q c
  have cu := n.2.2.2.1
  have cp : coreBound < (At.mv i p q c).val := cu.trans_lt (At.mv_gt i p q c)
  have o : (1:O) < coreBound := one_lt_omega0.trans (om_e0.trans_le e0_core)
  have fx : level coreBound (stage εF 0) 1 (At.mv i p q c).val = (At.mv i p q c).val := by
    refine lower_fixed g q.val_pos mem ?_ cp (o.trans cp)
    rcases Nat.eq_zero_or_pos i with rfl|h
    · rcases cu.eq_or_lt with h|h
      · exact .inr (.inr ⟨rfl,h,o.trans_le lq⟩)
      · exact .inr (.inl ⟨rfl,h⟩)
    · exact .inl h
  have fx : level coreBound εF 1 (At.mv i p q c).val = (At.mv i p q c).val := fx
  have G := level_normal g.normal g.eps coreBound (1:O)
  have a : coreBound < level coreBound εF 1 1 :=
    (point_ge_pos g.normal g.eps zero_lt_one ⟨0,rfl⟩).trans_lt (G.strictMono zero_lt_one)
  rw [Calc.zr_succ]
  refine ((next_spec G coreBound).2 ⟨a,1,rfl⟩).trans_lt ?_
  rw [← fx]
  exact G.strictMono (o.trans cp)

/-- **`zr 1` is no rank of `OrdW`.** -/
theorem zr_outW : ¬ RankW (Calc.zr εF 1) := by
  intro h
  obtain ⟨a,n,k,e⟩ := (rankW_eps zr_pow).mp h
  cases a with
  | sd => rw [At.val] at e; exact core_lt_zr.ne e
  | ix c =>
    rw [At.ix_fix] at e
    have q : c.val = Calc.zr εF 1 := epsilon_jump.normal.strictMono.injective (e.trans zr_eps.symm)
    exact n.2 (e.trans q.symm)
  | mv i p q c =>
    rw [attA,Bool.and_eq_true,Bool.and_eq_true] at k
    have lq := k.1.2
    rw [large_iff (nf_atom n.2.1),vat] at lq
    exact (zr_lt_mv n lq).ne' e

theorem selfT_outW : OrdK (selfT 0) ∧ ¬ OrdW (selfT 0) := ⟨.path (self_reach 0),fun h => zr_outW ⟨_,h,self_rank⟩⟩

/-! ## The relations -/

/-- **Neither of `OrdW`, `OrdC` contains the other; the same for `OrdW`, `OrdK`.** -/
theorem ordW_ordC : (∃ P, OrdW P ∧ ¬ OrdC P ∧ ¬ OrdK P) ∧ ∃ P, OrdK P ∧ OrdC P ∧ ¬ OrdW P :=
  ⟨⟨stubP,stubP_out.1.1,stubP_out.2,fun h => stubP_out.2 h.toC⟩,selfT 0,selfT_outW.1,selfT_outW.1.toC,selfT_outW.2⟩

/-- **The ranks grow strictly** from `OrdP` to `OrdW` and from `OrdW` to `OrdK`, whose ranks are all ordinals below the height. -/
theorem rank_chain : ((∀ x, RankP x → RankW x) ∧ ∃ x, RankW x ∧ ¬ RankP x) ∧
    (∀ x, RankW x → ∃ Q, OrdK Q ∧ HasRankRaw Q x) ∧ ∃ x, (∃ Q, OrdK Q ∧ HasRankRaw Q x) ∧ ¬ RankW x :=
  ⟨⟨fun _ => RankP.toW,_,⟨_,wideP_in⟩,two_out⟩,fun _ h => (rankW_ordK h).1,_,⟨_,selfT_outW.1,self_rank⟩,zr_outW⟩

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
