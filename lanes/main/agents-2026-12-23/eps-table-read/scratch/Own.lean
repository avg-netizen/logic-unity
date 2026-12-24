import LogicUnity.CrossRepo.RoadCrossRootEpsTabNames
import LogicUnity.CrossRepo.RoadCrossRootEpsNext
import LogicUnity.CrossRepo.RoadCrossRootPlainBaseProof
import LogicUnity.CrossRepo.RoadCrossRootEpsLowNames
import LogicUnity.CrossRepo.RoadCrossRootWqoFzeta
/-! Second reading of `RoadCrossRootEpsTab*`: the main theorem in the plain words of the exposition, and three facts that the texts use. Scratch, no module. -/
set_option synthInstance.maxSize 2000
set_option maxRecDepth 4000
namespace EpsTabRead
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open LogicUnity.CrossRepo.RawLiteralReach LogicUnity.CrossRepo.RawStableFrontier
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Compose LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab LogicUnity.CrossRepo.RoadCrossRoot.Open
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen (tabS tabS_ok NamedC)
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-- The jump of an entry lies in the cone, so its rank, and with it the rank of the entry, is below H. -/
theorem entry_hi {A : ℕ → Pat} (ok : AtomsOk epsStep A) (k : ℕ) : ∃ a n, Block (A k) (ε_ a) ∧ ε_ a < height εF ∧ Reaches (family epsStep n) (BOPath.Above.Product.stem++Product.advance (A k)) := by
  obtain ⟨a,n,b,r⟩ := ok k
  exact ⟨a,n,b,(base_step.normal.strictMono (lt_add_one a)).trans (RoadCrossRoot.Calc.Gen.reach_low r b.next.rank),r⟩

/-- **Old**: already the class of the standard table has a tape for every epsilon number below H, also between ε_(ε₀) and C. What a larger table adds are products and powers over such blocks. -/
theorem old_names {a : O} (hi : ε_ a < height εF) : ∃ U, Block U (ε_ a) ∧ NamedC tabS (BOPath.Above.Product.stem++U) := by
  obtain ⟨U,l,b⟩ := gap_leaf hi
  exact ⟨U,b,.extra b.root.valid (.inr ⟨U,rfl,.leaf l⟩)⟩

section Plain
open LogicUnity.CrossRepo.RoadCrossRoot.Plain (Tape PlainRank Reached T eight epsJump next)
/-- **The main theorem, in plain words.** There is one computable list `A` of lists of rows such that: every entry is a block in the sense of appendix E, its rank is an epsilon number below H, and the
entry with the ε-jump behind it is reached by calls from a tape of the chain; and every ordinal e with ω^e = e that is at least the rank of the eight rows and below H is the rank of an entry. -/
theorem own : ∃ A : ℕ → Tape, Computable A ∧
    (∀ k, ∃ z : O, Plain.PlainBase.Block (A k) z ∧ ω^z = z ∧ z < Plain.H ∧ ∃ n, Reached (T n) (Plain.stem ++ (A k ++ epsJump (next (A k))))) ∧
    ∀ c, PlainRank eight c → ∀ e, c ≤ e → e < Plain.H → ω^e = e → ∃ k, Plain.PlainBase.Block (A k) e := by
  refine ⟨aboveCoreTab epsStep,epsTab_spec.1,fun k => ?_,fun c hc e lo hi he => ?_⟩
  · obtain ⟨a,n,b,l,r⟩ := entry_hi epsTab_spec.2.1 k
    refine ⟨_,Plain.PlainBase.block_iff.mpr b,omega0_opow_epsilon a,by rw [Plain.H_eq]; exact l,n,?_⟩
    rw [Plain.reached_iff (Plain.T_valid n),Plain.T_eq,Plain.next_eq,Plain.epsJump_eq (by rw [slot_eq]; omega),Plain.stem_eq]
    rw [advance_step] at r
    exact r
  · have q : c = coreBound := by
      have v : RawBLPWellFormed.Valid eight := factor_block.root.valid
      exact hasRankRaw_unique ((Plain.PlainMain.rank_iff v).mp hc) factor_block.rank
    subst q
    obtain ⟨a,rfl⟩ := eps_index he
    obtain ⟨k,b⟩ := epsTab_spec.2.2 a lo (by rw [← Plain.H_eq]; exact hi)
    exact ⟨k,Plain.PlainBase.block_iff.mpr b⟩
end Plain

/-- A checked step does not lower the rank. -/
theorem step_up {f : ℕ} {s : EpsStep} (ok : stepOk epsStep f s = true) {U : Pat} {z : O} (hU : Block U z) (ez : (ω:O)^z = z) (lU : 0 < U.length) :
    ∃ z', z ≤ z' ∧ Block (evalStep epsStep U s) z' := by
  have up : ∀ (h : O → O), (∀ x, x ≤ h x) → ∀ k, z ≤ h^[k] z := fun h i k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (i _)
  have g₀ := epsilon_jump
  cases s with
  | feed b k =>
    obtain ⟨F,gb⟩ := baseOk_sound g₀ ok
    have adv := fromBase_adv gb ez
    have h0 : Block U (fromBase F z 0) := by rwa [fromBase,pre_zero]
    refine ⟨_,?_,adv.feeds h0 lU k⟩
    calc z = fromBase F z 0 := by rw [fromBase,pre_zero]
      _ ≤ _ := adv.normal.monotone zero_le
  | emit b ds =>
    obtain ⟨hb,hds⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨F,gb⟩ := baseOk_sound g₀ hb
    have adv := fromBase_adv gb ez
    have h0 : Block U (fromBase F z 0) := by rwa [fromBase,pre_zero]
    obtain ⟨c,hW,_⟩ := emit_value adv ds h0 lU (digitsOk_blocks g₀ hds)
    refine ⟨_,?_,hW⟩
    calc z = fromBase F z 0 := by rw [fromBase,pre_zero]
      _ ≤ _ := adv.normal.monotone zero_le
  | reader p b k =>
    obtain ⟨hp,hb⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨π,t⟩ := posOk_sound g₀ hp
    obtain ⟨F,gb⟩ := baseOk_sound g₀ hb
    exact ⟨_,up _ (fun x => (sliding_up gb.normal gb.eps π x).le) k,t.copies gb hU ez lU k⟩
  | move b k =>
    obtain ⟨F,gb⟩ := baseOk_sound g₀ ok
    exact ⟨_,up _ (fun x => (next_spec ((by_position gb.normal gb.eps).normal x) x).1.1.le) k,gb.axis_copies hU ez lU k⟩

theorem prog_up {f : ℕ} : ∀ {prog : List EpsStep}, progOk epsStep f prog = true → ∀ {U : Pat} {z : O}, Block U z → (ω:O)^z = z → 0 < U.length →
    ∃ z', z ≤ z' ∧ Block (runProgFrom epsStep U prog) z'
  | [],_,U,z,h,_,_ => ⟨z,le_rfl,h⟩
  | s::ss,ok,U,z,h,e,l => by
    rw [progOk,List.all_cons,Bool.and_eq_true_iff] at ok
    obtain ⟨y,ly,b⟩ := step_up ok.1 h e l
    obtain ⟨y',b',e',l'⟩ := stepOk_sound epsilon_jump ok.1 h e l
    obtain rfl := hasRankRaw_unique b.rank b'.rank
    obtain ⟨w,lw,c⟩ := prog_up (prog:=ss) ok.2 b e' l'
    exact ⟨w,ly.trans lw,c⟩

/-- **What else is in the table**: an entry is the filler, of rank ε₀, or has a rank from C on. -/
theorem entry_lo (k : ℕ) : aboveCoreTab epsStep k = rootZero ∨ ∃ z, coreBound ≤ z ∧ Block (aboveCoreTab epsStep k) z := by
  unfold aboveCoreTab
  dsimp only
  split_ifs with h
  · exact .inr (prog_up (Bool.and_eq_true_iff.mp h).1 factor_block core_power (by decide))
  · exact .inl rfl

/-- **The gap of the joint table**: below C the closure of `tabU` is still exactly the interval below ε_(ε₀). The note of `eps-table` read this off without a proof. -/
theorem gapU {x : O} (hi : x < coreBound) : Cl tabU x ↔ x < ε_ (ε₀) := by
  refine ⟨fun c => ?_,fun l => cl_more (cl_low [] l)⟩
  by_contra! lo
  obtain ⟨m,a,b,u,v⟩ := cl_floor tabU_ok c ((base_step.normal.monotone zero_le).trans lo)
  have la : ε₀ ≤ a := Order.lt_add_one_iff.mp (base_step.normal.strictMono.lt_iff_lt.mp (lo.trans_lt v))
  have ha : ε_ a < coreBound := u.trans_lt hi
  unfold tabU zipTab at b
  split_ifs at b
  · exact ((cl_gap epsilon_jump epsilon_jump opens_eps opens_eps ha).mp (.atom b)).not_ge (base_step.normal.monotone la)
  · rcases entry_lo (m/2) with e|⟨z,lz,e⟩
    · rw [e] at b
      have q := hasRankRaw_unique b.rank rootZero_block.rank
      exact ((epsilon_pos 0).trans_le la).ne' (base_step.normal.strictMono.injective q)
    · exact (hasRankRaw_unique b.rank e.rank ▸ lz).not_gt ha

/-- **The hypothesis of `namesC_of_gap` is the same as a full table**, in both directions. -/
theorem gap_iff_full : (∃ B : ℕ → Pat, Computable B ∧ AtomsOk epsStep B ∧ ∀ a, ε_ (ε₀) ≤ ε_ a → ε_ a < coreBound → ∃ k, Block (B k) (ε_ a)) ↔
    ∃ A : ℕ → Pat, Computable A ∧ AtomsOk epsStep A ∧ ∀ a, ε_ a < height εF → ∃ k, Block (A k) (ε_ a) := by
  constructor
  · rintro ⟨B,c,ok,all⟩
    refine ⟨zipTab tabU B,zipTab_comp tabU_spec.1 c,zipTab_ok tabU_ok ok,fun a hi => ?_⟩
    by_cases l : ε_ a < ε_ (ε₀) ∨ coreBound ≤ ε_ a
    · obtain ⟨k,b⟩ := tabU_spec.2.2 a hi l
      exact ⟨2*k,by rw [zipTab_left]; exact b⟩
    · obtain ⟨u,v⟩ := not_or.mp l
      obtain ⟨k,b⟩ := all a (not_lt.mp u) (not_le.mp v)
      exact ⟨2*k+1,by rw [zipTab_right]; exact b⟩
  · rintro ⟨A,c,ok,all⟩
    refine ⟨A,c,ok,fun a _ h => all a (h.trans ?_)⟩
    exact entry_top
where
  entry_top : (coreBound:O) < height εF := by
    exact EpsLow.core_height

/-- Not trivially true: `tabU` itself does not do it, since the gap is not empty. -/
theorem gap_open (ne : ε_ (ε₀) < (coreBound:O)) : ¬ ∀ a, ε_ (ε₀) ≤ ε_ a → ε_ a < coreBound → ∃ k, Block (tabU k) (ε_ a) := fun h => by
  obtain ⟨k,b⟩ := h ε₀ le_rfl ne
  exact lt_irrefl _ ((gapU ne).mp (.atom b))

/-- One entry behind the first ones, by the kernel: place 444 is the block with one feed; its rank is ε_(C·2). -/
theorem at444 : Block (aboveCoreTab epsStep 444) (ε_ (coreBound+coreBound)) := by
  have e : aboveCoreTab epsStep 444 = Product.sequence factorRows (feed epsStep (slot factorRows)) 1 := by decide +kernel
  have adv := fromBase_adv epsilon_jump core_power
  have h0 : Block factorRows (fromBase εF coreBound 0) := by rw [fromBase,pre_zero]; exact factor_block
  have h := adv.feeds h0 (by decide) 1
  rw [e]
  convert h using 1
  have p : (coreBound:O) ≠ 0 := fun h => by have := core_power; rw [h,opow_zero] at this; exact one_ne_zero this
  have i : walkIndex (fromBase εF coreBound) 0 1 = coreBound := by simp [walkIndex,fromBase,pre_zero]
  have w : (1:O)+coreBound = coreBound := one_add_of_omega0_le (epsilon_ge core_power)
  rw [i,show fromBase εF coreBound coreBound = fromBase εF coreBound (1+coreBound) by rw [w],fromBase,pre_add,offset_fixed epsilon_jump.normal core_epsilon,add_assoc,w]

/-! ## The table below ζ₀ -/
section Low
open EpsLow DotCrossRootIterEpsLibrary DotCrossRootIterEpsDigits DotCrossRootIterEpsCompile

/-- `zeta` is the least fixed point of a ↦ ε_a, as the texts say. -/
theorem zeta_least : IsLeast {a : O | ε_ a = a} zeta := by
  refine ⟨zeta_fixed,fun b hb => ?_⟩
  have h : deriv εF 0 ≤ b := by rw [deriv_zero_right]; exact nfp_le_fp base_step.normal.strictMono.monotone zero_le (le_of_eq hb)
  exact h

section Plain
open LogicUnity.CrossRepo.RoadCrossRoot.Plain (Tape PlainRank Reached T eight epsJump next)
/-- **The joined table, in plain words.** -/
theorem ownV : ∃ A : ℕ → Tape, Computable A ∧
    (∀ k, ∃ z : O, Plain.PlainBase.Block (A k) z ∧ ω^z = z ∧ z < Plain.H ∧ ∃ n, Reached (T n) (Plain.stem ++ (A k ++ epsJump (next (A k))))) ∧
    ∀ c z₀, PlainRank eight c → IsLeast {a : O | ε_ a = a} z₀ → ∀ e, e < Plain.H → ω^e = e → e < z₀ ∨ c ≤ e → ∃ k, Plain.PlainBase.Block (A k) e := by
  refine ⟨tabV,tabV_spec.1,fun k => ?_,fun c z₀ hc hz e hi he h => ?_⟩
  · obtain ⟨a,n,b,l,r⟩ := entry_hi tabV_spec.2.1 k
    refine ⟨_,Plain.PlainBase.block_iff.mpr b,omega0_opow_epsilon a,by rw [Plain.H_eq]; exact l,n,?_⟩
    rw [Plain.reached_iff (Plain.T_valid n),Plain.T_eq,Plain.next_eq,Plain.epsJump_eq (by rw [slot_eq]; omega),Plain.stem_eq]
    rw [advance_step] at r
    exact r
  · have v : RawBLPWellFormed.Valid eight := factor_block.root.valid
    obtain rfl := hasRankRaw_unique ((Plain.PlainMain.rank_iff v).mp hc) factor_block.rank
    obtain rfl := hz.unique zeta_least
    obtain ⟨a,rfl⟩ := eps_index he
    obtain ⟨k,b⟩ := tabV_spec.2.2 a (by rw [← Plain.H_eq]; exact hi) h
    exact ⟨k,Plain.PlainBase.block_iff.mpr b⟩
end Plain

/-- Every entry of the table below ζ₀ has a rank below ζ₀. -/
theorem low_entry (k : ℕ) : ∃ x, x < zeta ∧ Block (zetaTab k) x := by
  have z0 : ∃ x, x < zeta ∧ Block rootZero x := ⟨_,(zeta_fixed ▸ base_step.normal.strictMono (zeta_least.1 ▸ epsilon_pos zeta : (0:O) < zeta) : ε_ (0:O) < zeta),rootZero_block⟩
  unfold EpsLow.zetaTab
  set f := k.unpair.1
  set i := nameN k.unpair.2
  split_ifs with hcw
  · obtain ⟨Q,hQ⟩ := Option.isSome_iff_exists.mp hcw
    have rQ := (rootAt epsilon_jump i.1).1.reached (cwalk_reach (rootAt epsilon_jump i.1).1 hQ)
    obtain ⟨x,hx⟩ := rQ.ranked
    have hd : denotesE epsStep i x := ⟨Q,hQ,hx⟩
    cases hp : pickStage f i with
    | none => exact z0
    | some n =>
      cases hdig : digitsOf epsStep (i.1+1) f i with
      | none => exact z0
      | some r =>
        have hf := digitsOf_sound epsilon_jump hd (below_root epsilon_jump hd (Nat.lt_succ_self _)) hdig
        have st := pickStage_sound hd hp
        obtain ⟨hb,_⟩ := emitAt_advance (ceiling_block (support epsilon_jump (i.1+1))) (.pre (List.prefix_append ..) (.refl _)) hf.fits hf.pos st
        refine ⟨_,?_,hb⟩
        have l : x < zeta := st.2.trans (a_succ n ▸ a_lt_zeta (n+1))
        exact (base_step.normal.strictMono l).trans_eq zeta_fixed
  · exact z0

/-- **The gap of the joined table is exactly from ζ₀ to C.** -/
theorem gapV {x : O} (hi : x < coreBound) : Cl tabV x ↔ x < zeta := by
  refine ⟨fun c => ?_,cl_below_zeta⟩
  by_contra! lo
  have big : ε₀ < zeta := by
    have h := base_step.normal.strictMono (zeta_least.1 ▸ epsilon_pos zeta : (0:O) < zeta)
    exact h.trans_eq zeta_fixed
  obtain ⟨m,a,b,u,v⟩ := cl_floor tabV_ok c (big.le.trans lo)
  have la : zeta ≤ a := Order.lt_add_one_iff.mp (base_step.normal.strictMono.lt_iff_lt.mp ((zeta_fixed.trans_le lo).trans_lt v))
  have za : zeta ≤ ε_ a := zeta_fixed.symm.trans_le (base_step.normal.monotone la)
  unfold tabV zipTab at b
  split_ifs at b
  · have s := (gapU (u.trans_lt hi)).mp (.atom b)
    have t : ε_ (ε₀:O) < zeta := (base_step.normal.strictMono big).trans_eq zeta_fixed
    exact (za.trans_lt (s.trans t)).false
  · obtain ⟨y,ly,b'⟩ := low_entry (m/2)
    exact (hasRankRaw_unique b.rank b'.rank ▸ za).not_gt ly

/-- The hypothesis of `namesC_of_zeta_gap` is again the same as a full table. -/
theorem zeta_gap_iff_full : (∃ B : ℕ → Pat, Computable B ∧ AtomsOk epsStep B ∧ ∀ a, zeta ≤ ε_ a → ε_ a < coreBound → ∃ k, Block (B k) (ε_ a)) ↔
    ∃ A : ℕ → Pat, Computable A ∧ AtomsOk epsStep A ∧ ∀ a, ε_ a < height εF → ∃ k, Block (A k) (ε_ a) := by
  constructor
  · rintro ⟨B,c,ok,all⟩
    refine ⟨zipTab tabV B,zipTab_comp tabV_spec.1 c,zipTab_ok tabV_ok ok,fun a hi => ?_⟩
    by_cases l : ε_ a < zeta ∨ coreBound ≤ ε_ a
    · obtain ⟨k,b⟩ := tabV_spec.2.2 a hi l
      exact ⟨2*k,by rw [zipTab_left]; exact b⟩
    · obtain ⟨u,v⟩ := not_or.mp l
      obtain ⟨k,b⟩ := all a (not_lt.mp u) (not_le.mp v)
      exact ⟨2*k+1,by rw [zipTab_right]; exact b⟩
  · rintro ⟨A,c,ok,all⟩
    exact ⟨A,c,ok,fun a _ h => all a (h.trans core_height)⟩

/-- `tabV` itself does not satisfy it, if ζ₀ < C. -/
theorem tabV_not_full (ne : zeta < (coreBound:O)) : ¬ ∃ k, Block (tabV k) zeta := fun ⟨_,b⟩ => lt_irrefl _ ((gapV ne).mp (.atom b))
theorem gap_true : ε_ (ε₀) < (coreBound:O) := Calc.Gen.core_gap
theorem zeta_lt_core : zeta < (coreBound:O) := (Calc.Gen.zet_mono (show (0:O) < 2 by norm_num)).trans Calc.Gen.zet_core
/-- So the hypotheses of `namesC_of_gap` and `namesC_of_zeta_gap` speak of numbers that exist, and the tables at hand do not meet them. -/
theorem not_yet : (¬ ∃ k, Block (tabU k) (ε_ (ε₀))) ∧ ¬ ∃ k, Block (tabV k) zeta := ⟨fun ⟨_,b⟩ => lt_irrefl _ ((gapU gap_true).mp (.atom b)),tabV_not_full zeta_lt_core⟩
/-- The closure did grow: ε_(ε₀) is new. -/
theorem grew : Cl tabV (ε_ (ε₀)) ∧ ¬ Cl tabU (ε_ (ε₀)) :=
  ⟨cl_below_zeta ((base_step.normal.strictMono ((base_step.normal.strictMono (zeta_least.1 ▸ epsilon_pos zeta : (0:O) < zeta)).trans_eq zeta_fixed)).trans_eq zeta_fixed),fun c => lt_irrefl _ ((gapU gap_true).mp c)⟩
end Low
end EpsTabRead
#print axioms EpsTabRead.own
#print axioms EpsTabRead.entry_lo
#print axioms EpsTabRead.gapU
#print axioms EpsTabRead.gap_iff_full
#print axioms EpsTabRead.ownV
#print axioms EpsTabRead.gapV
#print axioms EpsTabRead.zeta_gap_iff_full
#print axioms EpsTabRead.at444
#print axioms EpsTabRead.zeta_least
#print axioms EpsTabRead.not_yet
#print axioms EpsTabRead.grew
#print axioms EpsTabRead.old_names
