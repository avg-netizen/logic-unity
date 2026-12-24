import LogicUnity.CrossRepo.RoadCrossRootEpsLowNames
/-!
# CROSS-ROOT: a table of blocks for the epsilon numbers from ζ₀ up to ζ_ω

ζ_x is the x-th fixed point of ε: `deriv (fun a => ε_ a) x`. The blocks used here are built with `feed2`, `lib`-style repetitions and `emit`, all from Dot's `DotCrossRootIterEpsLibrary` and `DotCrossRootGapAll`; the first tape was found by a survey of calls (Claude, Opus 5.6).

* `zblk n`: the tape Z and n times the rows `zstep`. **`zblk_rank`**: its rank is ζ_n. **`zeta_step`**: the uniform step, from any block of rank ζ_x to one of rank ζ_(x+1).
* `closing`: one tape in place below the block of C, from which all `zblk n` are in place (`zblk_place`).
* `spine n j`: between ζ_n and ζ_(n+1), the repetitions of `feed2`.
* `zetaOmTab`: the table. **`zetaOmTab_ok`**: entries allowed at every supported base. **`zetaOmTab_all`**: every epsilon number from ζ₀ on and below ζ_ω is the rank of an entry.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Open
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsLow
open DotCrossRootGapEmit DotCrossRootIterEpsLibrary DotCrossRootIterEpsDigits DotCrossRootIterEpsCompile
open DotCrossRootGapScalar DotCrossRootGapLift
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "ζF" => deriv (fun a : O => ε_ a)

theorem zfix (x : O) : ε_ (ζF x) = ζF x := deriv_fp base_step.normal x

/-! ## The uniform step -/

theorem feed2_rank' {U : Pat} {a : O} (h : Block U (ε_ a)) (l : 0<U.length) :
    Block (U++feed2 (slot U)) (ε_ (a+ε_ a)) := by
  have r := feed2_copy h l
  rwa [←omega_eps a,phi_mul (epsilon_pos a)] at r

/-- Repetitions of `feed2` over U. -/
def reps (U : Pat) (n : ℕ) : Pat := Product.sequence U (feed2 (slot U)) n

theorem reps_len {U : Pat} (l : 0<U.length) (n : ℕ) : 0<(reps U n).length := by
  simp only [reps,Product.sequence,List.length_append]; omega

theorem reps_step {U : Pat} (l : 0<U.length) (n : ℕ) : reps U (n+1) = reps U n++feed2 (slot (reps U n)) :=
  feed2_segment.repeat_step l n

theorem reps_rank {U : Pat} {a : O} (h : Block U (ε_ a)) (l : 0<U.length) : ∀ n, Block (reps U n) (ε_ (walkIndex εF a n))
  | 0 => by rw [reps,sequence_zero]; exact h
  | n+1 => by rw [reps_step l,walk_next]; exact feed2_rank' (reps_rank h l n) (reps_len l n)

/-- The step: `feed2`, closed by a row of form 3. -/
def zstep : ℕ → Pat := capStep feed2

/-- **The uniform step**: over any block of rank ζ_x, the rows `zstep` give a block of rank ζ_(x+1). -/
theorem zeta_step {U : Pat} {x : O} (h : Block U (ζF x)) (l : 0<U.length) : Block (U++zstep (slot U)) (ζF (x+1)) := by
  have u : Block U (ε_ (ζF x)) := by rwa [zfix]
  have e := epsilon_jump.eps
  have limit : (⨆ m : ℕ, ε_ (walkIndex εF (ζF x) (2^(m+1))))=ζF (x+1) := by
    rw [dyadic_subseq (f:=fun n=>ε_ (walkIndex εF (ζF x) n))
      (base_step.normal.monotone.comp (e.strict _).monotone),←base_step.normal.map_iSup bddAbove_of_small,
      e.fix base_step.normal,zfix]
  rw [zstep,cap_eq,←limit]
  exact Block.close (feed2_rank' u l) (by simp [feed2]) (fun m=>reps_rank u l (2^(m+1)))

theorem zstep_segment : Segment zstep := feed2_segment.cap

/-! ## The blocks of rank ζ_n -/

/-- Another tape of rank ζ₀, whose ε-jump lies in the cone. -/
def ztape : Pat := lib 0 ++ [back 5 7]

theorem ztape_rank : Block ztape (ζF 0) := by
  have e : lib 0 = atomRows++feed2 (slot atomRows) := by decide
  have base : Block (atomRows++feed2 (slot atomRows)) (ε_ (a 0)) := e ▸ lib_rank 0
  have c : copied (stem++(atomRows++feed2 (slot atomRows))++[back (slot atomRows) (slot (atomRows++feed2 (slot atomRows)))]) = some (stem++zetaTape) := by decide
  have q := transient_rank base (back_upper (by decide) (by decide)) (back_at (by decide) (by decide))
      (back_stable (by decide) base.root.stable ⟨[back (slot atomRows) (slot atomRows+1)],rfl⟩ _) c zeta_rank.root zeta_rank.rank
  have t : ztape = (atomRows++feed2 (slot atomRows))++[back (slot atomRows) (slot (atomRows++feed2 (slot atomRows)))] := by decide
  rw [t]; exact q

def zblk (n : ℕ) : Pat := Product.sequence ztape (zstep (slot ztape)) n
theorem zblk_len (n : ℕ) : 0<(zblk n).length := by
  simp only [zblk,Product.sequence,List.length_append,ztape,List.length_singleton]; omega
theorem zblk_step (n : ℕ) : zblk (n+1) = zblk n++zstep (slot (zblk n)) := zstep_segment.repeat_step (by decide) n
theorem zblk_rank : ∀ n : ℕ, Block (zblk n) (ζF n)
  | 0 => by rw [zblk,sequence_zero]; exact_mod_cast ztape_rank
  | n+1 => by rw [zblk_step]; exact_mod_cast zeta_step (zblk_rank n) (zblk_len n)

/-- The tape that closes the repetitions of `zstep`. -/
def closing : Pat := closeAt ztape (zstep (slot ztape))
def closingWalk : List Walk.Step := [.cut 7,.call 0,.cut 7,.call 0,.call 1,.cut 8,.call 0,.call 0,.call 0,.cut 11,.call 0,.call 0]
set_option maxRecDepth 20000 in
theorem closing_walk : cwalk (stem++factorRows) closingWalk = some (stem++closing) := by decide +kernel
theorem closing_sup : ∃ x, Block closing x := ⟨_,Block.close (zeta_step ztape_rank (by decide)) (by decide) (fun m => zblk_rank (2^(m+1)))⟩
theorem closing_place : InPlace factorRows closing := by
  obtain ⟨x,h⟩ := closing_sup
  exact inplace_complete _ (raw_calls_accessible factor_block.rank) factor_block (.refl _) h.linked (cwalk_reach factor_block.root closing_walk)
theorem zblk_place (n : ℕ) : InPlace factorRows (zblk n) :=
  closing_place.trans (inplace_close (zeta_step ztape_rank (by decide)) (by decide) (by decide) n
    (.pre (sequence_mono ((Nat.le_succ n).trans (Nat.lt_two_pow_self (n:=n+1)).le)) (.refl _)))

/-! ## Between ζ_n and ζ_(n+1) -/

def spine (n j : ℕ) : Pat := reps (zblk n) j
/-- The index of `spine n j`. -/
noncomputable def widx (n j : ℕ) : O := walkIndex εF (ζF n) j

theorem spine_len (n j : ℕ) : 0<(spine n j).length := reps_len (zblk_len n) j
theorem spine_step (n j : ℕ) : spine n (j+1) = spine n j++feed2 (slot (spine n j)) := reps_step (zblk_len n) j
theorem zblk_rank' (n : ℕ) : Block (zblk n) (ε_ (ζF n)) := by rw [zfix]; exact zblk_rank n
theorem spine_rank (n j : ℕ) : Block (spine n j) (ε_ (widx n j)) := reps_rank (zblk_rank' n) (zblk_len n) j
theorem spine_place (n j : ℕ) : InPlace factorRows (spine n j) := by
  have p := zblk_place (n+1)
  rw [zblk_step,zstep,cap_eq] at p
  exact p.trans (inplace_close (feed2_rank' (zblk_rank' n) (zblk_len n)) (by simp [feed2]) (zblk_len n) j
    (.pre (sequence_mono ((Nat.le_succ j).trans (Nat.lt_two_pow_self (n:=j+1)).le)) (.refl _)))

theorem spine_absorbed (n j : ℕ) : InPlace factorRows (spine n j++seg (spine n j) (slot (spine n j))) := by
  have h := spine_rank n j
  have l := spine_len n j
  have d := spine_place n (j+1)
  rw [spine_step] at d
  have base : Block (Calc.ready (spine n j)) ((ε_ (widx n j))^(ε_ (widx n j))) := h.diagonal_rank l
  have t : spine n j++feed2 (slot (spine n j)) =
      (Calc.ready (spine n j))++[back (slot (spine n j)) (slot (Calc.ready (spine n j)))] := by
    simp [feed2,Calc.ready,slot_add,List.append_assoc]
  rw [t] at d
  rw [shift_eq]
  exact d.trans (inplace_back h base l (by simp) (.refl _))

/-- **The block for ε of `widx n j + y`**, from the digits of y; its ε-jump is in place. -/
theorem spine_emit {R : Pat} {r : O} (hR : Block R r) (fr : InPlace R factorRows) {ds : Digits} {y : O}
    (d : Fits R ds y) (pos : NonemptyDigits ds) {n j : ℕ} (yl : y < ε_ (widx n j)) :
    Block (emit (spine n j) (weightDigits ds)) (ε_ (widx n j+y)) ∧
      InPlace factorRows (Product.advance (emit (spine n j) (weightDigits ds))) := by
  have h := spine_rank n j
  have l := spine_len n j
  have yl' : (ω:O)*y<ε_ (widx n j) := by
    have m := isPrincipal_mul_omega0_opow_opow (ε_ (widx n j))
    rw [omega0_opow_epsilon,omega0_opow_epsilon] at m
    exact m (omega0_lt_epsilon _) yl
  obtain ⟨b,z⟩ := (weightFits hR fr d (.refl _) pos h (fr.trans (spine_place n j)) yl').advance h l h l
  exact ⟨b,(spine_absorbed n j).trans z⟩

/-- **The ε-jump of the block of rank ζ_n is in the cone**; for n = 0 this is Z. -/
theorem zblk_jump (n : ℕ) : Block (zblk n) (ζF n) ∧ InPlace factorRows (Product.advance (zblk n)) := by
  have h := spine_rank n 0
  have l := spine_len n 0
  have e : spine n 0 = zblk n := sequence_zero _ _
  have z := (spine_absorbed n 0).trans ((QFits.nil _).advance h l h l).2
  rw [e] at z
  exact ⟨zblk_rank n,z⟩

/-- Every x from ζ₀ on and below ζ_ω is `widx n j + y` with y < ε_(widx n j). -/
theorem split_index {x : O} (lo : ζF 0 ≤ x) (hi : x < ζF ω) :
    ∃ n j y, y < ε_ (widx n j) ∧ widx n j+y = x := by
  classical
  have e := epsilon_jump.eps
  have ex : ∃ n : ℕ, x < ζF n := by
    obtain ⟨b,lb,m⟩ := ((isNormal_deriv εF).lt_iff_exists_lt isSuccLimit_omega0).mp hi
    obtain ⟨n,rfl⟩ := lt_omega0.mp lb
    exact ⟨n,m⟩
  obtain ⟨n,hn⟩ : ∃ n, Nat.find ex = n+1 := Nat.exists_eq_succ_of_ne_zero fun z => by
    have := Nat.find_spec ex
    rw [z] at this
    exact lo.not_gt (by exact_mod_cast this)
  have up : x < ζF ((n:O)+1) := by have := Nat.find_spec ex; rw [hn] at this; exact_mod_cast this
  have dn : ζF n ≤ x := not_lt.mp (Nat.find_min ex (by omega))
  rw [←e.fix base_step.normal] at up
  have ex2 : ∃ j, x < widx n j := Ordinal.lt_iSup_iff.mp up
  obtain ⟨j,hj⟩ : ∃ j, Nat.find ex2 = j+1 := Nat.exists_eq_succ_of_ne_zero fun z => by
    have := Nat.find_spec ex2
    rw [z] at this
    exact dn.not_gt this
  have up2 := Nat.find_spec ex2
  rw [hj,widx,walk_next] at up2
  have dn2 : widx n j ≤ x := not_lt.mp (Nat.find_min ex2 (by omega))
  refine ⟨n,j,x-widx n j,?_,Ordinal.add_sub_cancel_of_le dn2⟩
  rw [Ordinal.sub_lt_of_le dn2]
  exact up2

/-! ## The table -/

/-- **The table from ζ₀ up to ζ_ω.** The number codes n, j, a budget and a name for y; the test compares names. -/
def zetaOmTab (k : ℕ) : Pat :=
  let n := k.unpair.1
  let j := k.unpair.2.unpair.1
  let f := k.unpair.2.unpair.2.unpair.1
  let i := EpsLow.nameN k.unpair.2.unpair.2.unpair.2
  if (cwalk (family epsStep i.1) i.2).isSome = true then
    match endpointE epsStep f (stem++spine n j), digitsOf epsStep (i.1+1) f i with
    | some m, some r => if ltE epsStep i m = true then emit (spine n j) (weightDigits r.1) else rootZero
    | _, _ => rootZero
  else rootZero

private theorem ceil_factor (n : ℕ) : InPlace (ceilingRows epsStep n) factorRows := .pre (List.prefix_append ..) (.refl _)

/-- **Every entry is allowed**, at every supported base. -/
theorem zetaOmTab_ok {T : ℕ → Pat} {F : O → O} (g : Jumps T F) : AtomsOk T zetaOmTab := by
  intro k
  unfold zetaOmTab
  dsimp only
  set n := k.unpair.1
  set j := k.unpair.2.unpair.1
  set f := k.unpair.2.unpair.2.unpair.1
  set i := EpsLow.nameN k.unpair.2.unpair.2.unpair.2
  split_ifs with hcw
  · obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp hcw
    have rQ := (rootAt epsilon_jump i.1).1.reached (cwalk_reach (rootAt epsilon_jump i.1).1 hQ)
    obtain ⟨y, hy⟩ := rQ.ranked
    have hd : denotesE epsStep i y := ⟨Q, hQ, hy⟩
    cases hm : endpointE epsStep f (stem++spine n j) with
    | none => exact zero_atom g
    | some m =>
      cases hdig : digitsOf epsStep (i.1 + 1) f i with
      | none => exact zero_atom g
      | some r =>
        dsimp only
        split_ifs with lt
        · have yl := (comparisonE epsilon_jump hd (endpointE_rank epsilon_jump hm (spine_rank n j).rank)).mp lt
          have hf := digitsOf_sound epsilon_jump hd (below_root epsilon_jump hd (Nat.lt_succ_self _)) hdig
          obtain ⟨hb, hadv⟩ := spine_emit (ceiling_block (support epsilon_jump (i.1 + 1))) (ceil_factor _) hf.fits hf.pos yl
          exact ⟨_, 0, hb, reached_of_inplace g 0 (.trans (.pre (List.prefix_append ..) (.refl _)) hadv)⟩
        · exact zero_atom g
  · exact zero_atom g

theorem spine_core (n j : ℕ) : ε_ (widx n j) ≤ coreBound := by
  obtain ⟨y, l, r⟩ := reach_rank ((spine_place n j).reaches factor_block) factor_block.rank
  exact (hasRankRaw_unique (spine_rank n j).rank r).trans_le l

/-- **Every epsilon number from ζ₀ on and below ζ_ω is the rank of an entry.** -/
theorem zetaOmTab_all {x : O} (lo : ζF 0 ≤ ε_ x) (hi : ε_ x < ζF ω) : ∃ k, Block (zetaOmTab k) (ε_ x) := by
  have lo' : ζF 0 ≤ x := not_lt.mp fun h => lo.not_gt ((base_step.normal.strictMono h).trans_eq (zfix 0))
  obtain ⟨n,j,y,yl,e⟩ := split_index lo' ((base_step.normal.strictMono.le_apply (x := x)).trans_lt hi)
  obtain ⟨i, di⟩ := (named_iff epsilon_jump).mpr ((yl.trans_le (spine_core n j)).trans core_height)
  obtain ⟨N, hN⟩ := endpointE_halts epsilon_jump (n := 0) (P := stem++spine n j)
    (InPlace.reaches (.pre (List.prefix_append ..) (spine_place n j)) (ceiling_block (support epsilon_jump 0)))
  obtain ⟨M, r, hr⟩ := digitsOf_halts epsilon_jump di (below_root epsilon_jump di (Nat.lt_succ_self _))
  have hf := digitsOf_sound epsilon_jump di (below_root epsilon_jump di (Nat.lt_succ_self _)) (hr M le_rfl)
  obtain ⟨Q, hQ, _⟩ := id di
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hN _ (le_max_left N M))
  have hr' : digitsOf epsStep (i.1+1) (max N M) i = some r := hr _ (le_max_right N M)
  have lt := (comparisonE epsilon_jump di (endpointE_rank epsilon_jump hm (spine_rank n j).rank)).mpr yl
  refine ⟨Nat.pair n (Nat.pair j (Nat.pair (max N M) (Encodable.encode i))), ?_⟩
  have e' : EpsLow.nameN (Encodable.encode i) = i := by rw [EpsLow.nameN, Encodable.encodek]; rfl
  unfold zetaOmTab
  simp only [Nat.unpair_pair, e']
  rw [if_pos (by rw [hQ]; rfl), hm, hr']
  dsimp only
  rw [if_pos lt, ← e]
  exact (spine_emit (ceiling_block (support epsilon_jump (i.1 + 1))) (ceil_factor _) hf.fits hf.pos yl).1

/-- ζ_ω is at most C. -/
theorem zetaOm_core : ζF ω ≤ coreBound := by
  by_contra! h
  obtain ⟨b,lb,m⟩ := ((isNormal_deriv εF).lt_iff_exists_lt isSuccLimit_omega0).mp h
  obtain ⟨n,rfl⟩ := lt_omega0.mp lb
  obtain ⟨y, l, r⟩ := reach_rank ((zblk_place n).reaches factor_block) factor_block.rank
  exact m.not_ge ((hasRankRaw_unique (zblk_rank n).rank r).trans_le l)
end LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta.zeta_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta.ztape_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta.zblk_jump
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta.zetaOmTab_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta.zetaOmTab_all
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta.zetaOm_core
