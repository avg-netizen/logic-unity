import LogicUnity.CrossRepo.RoadCrossRootPlainBase
import LogicUnity.CrossRepo.RoadCrossRootPlainMoreProof
import LogicUnity.CrossRepo.RoadCrossRootBasesZeta
import LogicUnity.CrossRepo.RoadCrossRootUniqFar
import LogicUnity.CrossRepo.RoadCrossRootUniqTwice

/-! # Names at other bases: proofs

`block_iff`, `base_iff`: the plain blocks and bases are `Block` and `Jumps` of the library. `chain_eq`: the plain chain is `family`. `baseResults` proves all statements of `RoadCrossRootPlainBase`. -/
set_option maxRecDepth 4000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainBase

open PlainMain PlainMore
open LogicUnity.TrackA
open LogicUnity.TrackA.Raw (Pat HasRankRaw hasRankRaw_unique)
open LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RawLiteralReach
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open PointerCover.Stack
open BOPath.Above.Product (epsStep epsilon_jump Jumps slot nextOf next_spec factorRows upgrade)
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}
private abbrev LBlock := BOPath.Above.Product.Block
private abbrev LValid := RawBLPWellFormed.Valid
local notation "εF" => (fun a : O => ε_ a)
variable {P Q U : Tape} {x y z : O} {J K : ℕ → Tape} {F : O → O} {n : ℕ}

/-! ## Blocks and bases -/

theorem block_iff : PlainBase.Block U z ↔ LBlock U z := by
  constructor
  · rintro ⟨a,v,s,d,r⟩
    have w := valid_iff.mp v
    rw [stem_eq] at v s d r w
    have r' := (PlainMain.rank_iff w).mp r
    exact ⟨fun r m => (blockRow_iff r).mp (a r m),⟨w,(stable_iff v).mp s,fun Q h c => d Q ((reached_iff v).mpr h) (by rw [rule_eq (reaches_valid w h),c]; rfl),⟨z,r'⟩⟩,r'⟩
  · intro h
    have w := h.root.valid
    have v := valid_iff.mpr w
    refine ⟨fun r m => (blockRow_iff r).mpr (h.linked r m),?_⟩
    rw [stem_eq]
    exact ⟨v,(stable_iff v).mpr h.root.stable,fun Q q c => h.root.free ((reached_iff v).mp q) (rule_case (c:=.del) (reaches_valid w ((reached_iff v).mp q)) c),(PlainMain.rank_iff w).mpr h.rank⟩
theorem raise_eq (c d : ℕ) (U : Tape) : raise c d U = BOPath.Above.liftAt c d U := rfl
/-- **The plain bases are the supported bases of the library.** -/
theorem base_iff : Base J F ↔ Jumps J F := by
  constructor
  · rintro ⟨n,e,h,s,t⟩
    refine ⟨⟨h,fun j hj c hc l d => s j hj c hc l d⟩,n,e,fun U z b fx l => ?_⟩
    obtain ⟨y,hy,b'⟩ := t U z (block_iff.mpr b) fx (List.length_pos_iff.mp l)
    rw [next_eq] at b'
    rw [IsLeast.unique (next_spec n z) hy]
    exact block_iff.mp b'
  · intro g
    refine ⟨g.normal,g.eps,g.head,fun j hj c hc l d => g.shift j hj c hc l d,fun U z b fx l => ⟨_,next_spec g.normal z,?_⟩⟩
    rw [next_eq]; exact block_iff.mpr (g.step (block_iff.mp b) fx (List.length_pos_iff.mpr l))
theorem base_congr (h : Base J F) (e : ∀ j, 0 < j → J j = K j) : Base K F := by
  obtain ⟨a,b,c,d,t⟩ := h
  refine ⟨a,b,fun j hj => ?_,fun j hj c' hc l d' => ?_,fun U z u fx l => ?_⟩
  · rw [← e j (by omega)]; exact c j hj
  · rw [← e j (by omega),← e _ (by omega)]; exact d j hj c' hc l d'
  · rw [← e (next U) (by unfold next; omega)]; exact t U z u fx l
theorem epsBase : EpsBase := base_congr (base_iff.mpr epsilon_jump) fun _ h => (epsJump_eq h).symm
theorem up_eq {j : ℕ} (h : 0 < j) : up J j = upgrade J j := by
  have h : j ≠ 0 := by omega
  simp [up,upgrade,BOPath.Above.Product.capStep,BOPath.Above.Product.feed,BOPath.Above.Product.back,Raw.nodeRow,h,Nat.add_assoc]
theorem baseDerived : BaseDerived := fun J F h => by
  have g := base_iff.mp h
  have d := base_iff.mpr g.derivative
  rw [deriv_eq_enumOrd g.normal] at d
  exact base_congr d fun _ h => (up_eq h).symm

/-! ## Chains and names -/

open BOPath.Above.Product PointerCover.Stack in
theorem lift_eq {j : ℕ} (h : 0 < j) (n : ℕ) : lift J j n = lifted J n j := by
  have h : j ≠ 0 := by omega
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lifted_succ,lift,ih]
    generalize lifted J n = S
    simp [largeRows,BOPath.Above.Product.capStep,movePosition,BOPath.Above.Product.attach,atBlock,extendBy,arityPair,pairAt,BOPath.Above.Product.placed,BOPath.Above.Product.relabel,BOPath.Above.Product.back,
      readAt,sixRows,Raw.nodeRow,Nat.add_assoc,h]
/-- **The plain chain is the chain of the library.** -/
theorem chain_eq (J : ℕ → Tape) (n : ℕ) : Chain J n = family J n := by
  rw [Chain,lift_eq (by decide),lifted,Function.iterate_succ_apply']; rfl
theorem lift_congr {j : ℕ} (e : J j = K j) : ∀ n, lift J j n = lift K j n
  | 0 => e
  | n+1 => by rw [lift,lift,lift_congr e n]
theorem chain_congr (e : J 9 = K 9) (n : ℕ) : Chain J n = Chain K n := by rw [Chain,Chain,lift_congr e]
theorem chain_root (g : Jumps J F) (n : ℕ) : LValid (Chain J n) := by rw [chain_eq]; exact (rootAt g n).1.valid
theorem chain_rk (g : Jumps J F) (n : ℕ) : PlainRank (Chain J n) x ↔ x = ceilingAt (stage F n) := by
  rw [PlainMain.rank_iff (chain_root g n),chain_eq]
  have r := (rootAt g n).2
  exact ⟨fun h => hasRankRaw_unique h r,fun h => h ▸ r⟩
theorem height_eq (g : Jumps J F) : Height J = height F := by
  have e : {x | ∃ n, PlainRank (Chain J n) x} = Set.range fun n => ceilingAt (stage F n) := by
    ext x; exact exists_congr fun n => (chain_rk g n).trans eq_comm
  rw [Height,e]; rfl
theorem over_iff (g : Jumps J F) (n : ℕ) (ms : List Move) : NamesOver J n ms x ↔ denotesE J (n,ms.map Move.step) x := by
  obtain ⟨e,w⟩ := follow_eq ms (chain_root g n)
  unfold NamesOver denotesE CResult
  rw [e,chain_eq] at *
  exact exists_congr fun Q => and_congr_right fun h => PlainMain.rank_iff (w Q h)
theorem steps_back (ss : List Step) : (ss.map ofStep).map Move.step = ss := by
  rw [List.map_map]
  exact (List.map_congr_left fun s _ => by cases s <;> rfl).trans (List.map_id ss)
theorem baseNames : BaseNames := by
  refine ⟨funext fun n => ?_,fun J F h => ?_⟩
  · rw [T_eq,← chain_eq]; exact chain_congr (epsJump_eq (by decide)) n
  · have g := base_iff.mp h
    refine ⟨fun n => valid_iff.mpr (chain_root g n),⟨_,ceiling_strict g,fun n => (chain_rk g n).mpr rfl⟩,fun x => ?_,?_⟩
    · rw [height_eq g,← Compose.named_iff g]
      constructor
      · rintro ⟨n,ms,h⟩; exact ⟨_,(over_iff g n ms).mp h⟩
      · rintro ⟨⟨n,ss⟩,h⟩; exact ⟨n,ss.map ofStep,(over_iff g _ _).mpr (by rwa [steps_back])⟩
    · rw [height_eq g,H_eq]; exact Compose.eps_height g

/-! ## The example -/

theorem fixed_least : IsLeast {a : O | ε_ a = a} (deriv (fun a => ε_ a) 0) := by
  have N := epsilon_jump.normal
  rw [deriv_zero_right]
  exact ⟨nfp_fp N 0,fun a h => nfp_le_fp N.strictMono.monotone (zero_le (a:=a)) h.le⟩
theorem baseExample : BaseExample := by
  have a : stem ++ rootZero = eight.take 6 := by decide
  have b : stem ++ Compose.zetaStep = eight.take 6 ++ up epsJump 7 := by decide
  have g : Jumps (up epsJump) (deriv fun a => ε_ a) := by
    have := base_iff.mp (baseDerived _ _ epsBase)
    rwa [show enumOrd {x : O | ε_ x = x} = deriv fun a => ε_ a from (deriv_eq_enumOrd epsilon_jump.normal).symm] at this
  have r := (block_iff.mpr rootZero_block).2.2.2.2
  have s := (block_iff.mpr Compose.zetaStep_rank).2.2.2.2
  rw [a] at r
  rw [b] at s
  refine ⟨r,_,fixed_least,s,?_⟩
  have w := Compose.zetaWalk_rank
  have e : Chain (up epsJump) 0 = family Compose.dBase 0 := by
    rw [← chain_eq]; exact chain_congr (by decide) 0
  rw [over_iff g]
  obtain ⟨Q,h,k⟩ := w
  refine ⟨Q,?_,k⟩
  rw [← h,← chain_eq,e]; rfl

/-! ## The least number of rows -/

theorem reached_chain (g : Jumps J F) : Reached (Chain J n) Q ↔ Reaches (family J n) Q := by
  rw [reached_iff (valid_iff.mpr (chain_root g n)),chain_eq]
theorem baseLeast : BaseLeast := fun v l => by
  obtain ⟨t,h,rfl⟩ := Compose.Tm.term_exists l
  have b := Compose.Tm.pTape_block h l
  refine ⟨_,(PlainMain.rank_iff b.root.valid).mpr b.rank,fun J F hJ n => ?_⟩
  have g := base_iff.mp hJ
  refine ⟨(reached_chain g).mpr (least_reached g n h l),fun Q u r => ?_⟩
  have u := (reached_chain g).mp u
  exact family_least g h l u ((PlainMain.rank_iff ((rootAt g n).1.reached u).valid).mp r)
theorem low_note {f : O} (l : f < ω^(ω:O)) : ∃ g : NONote, g.repr = f := by
  refine note_ex (l.trans ?_)
  have := (isNormal_opow one_lt_omega0).strictMono (omega0_lt_epsilon (0:O))
  rwa [omega0_opow_epsilon] at this
theorem baseShort : BaseShort := by
  constructor
  · rintro f l P ⟨v,r,s⟩ J F hJ n u
    obtain ⟨f,rfl⟩ := low_note l
    have g := base_iff.mp hJ
    obtain ⟨t,q,_⟩ := class_least l
    have t := recTape_iff.mpr t
    exact short_outside g l ((PlainMain.rank_iff (valid_iff.mp v)).mp r) (s _ t ((rec_rank t).mpr q)) n ((reached_chain g).mp u)
  · intro f l h1 h2
    obtain ⟨f,rfl⟩ := low_note l
    obtain ⟨P,Q,o,_,r,_,_,lt,low⟩ := low_save_both l h1 h2
    exact ⟨P,valid_iff.mpr o.valid,(PlainMain.rank_iff o.valid).mpr r,fun R t q => lt.trans_le (low R (recTape_iff.mp t) ((rec_rank t).mp q))⟩

/-- **All statements of `RoadCrossRootPlainBase`.** -/
theorem baseResults : BaseResults := ⟨⟨epsBase,baseDerived⟩,⟨baseNames,baseExample⟩,baseLeast,baseShort⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainBase
