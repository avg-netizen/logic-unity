import LogicUnity.CrossRepo.RoadCrossRootGenDesc

/-!
# CROSS-ROOT: general descriptions are canonical, comparable and named

`idxName` names `ε_c` for every good sum `c` with an expression as leading digit, however large
the other digits are.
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
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)

open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Some' lowT lowT_iff)
variable {T : ℕ → Pat} {F : O → O} {U V : Pat} {u v w : Expr} {c d : Cnf} {f g : NONote}
  {x : O} {n fuel : ℕ} {D E : Desc} {i : CutAddr}

/-! ## Names -/

/-- `writeF_spare` in the cone of any later root. -/
theorem writeF_spareAt (g : Jumps T F) (pw : Fine 0 w) (cl : Clean F w) (l : lastStage w ≤ n) :
    ∃ r, Hits (writeF T w) r ∧ Spare (ceilingRows T n) (upgrade T) r.1 (w.val F) := by
  cases w with
  | seed =>
    refine ⟨(factorRows,[]),by rw [writeF]; exact ret_hits _,
      (root_spare (T:=T) (F:=F) g (Nat.zero_le n)).shorten ?_⟩
    exact upgrade_large T _
  | move i u v s =>
    obtain ⟨pr,cu,cv,cs,ss⟩ := cl
    obtain ⟨_,pu,pv,ps⟩ := pw
    have a := l
    rw [lastStage] at a
    simp only [max_le_iff] at a
    obtain ⟨A,h₁,g₁⟩ := (writeF_aux g n (u.wt+1)).1 i u (by omega) a.2.1 pu cu
    obtain ⟨B,h₂,g₂⟩ := (writeF_aux g n (v.wt+1)).1 i v (by omega) a.2.2.1 pv cv
    obtain ⟨C,h₃,g₃⟩ := (writeF_aux g n (cnfWt s+1)).2 i s (by omega) a.2.2.2 ps cs ss
    obtain ⟨out,R,y⟩ := record_spareR g g₁ g₂ g₃ pr a.1
    refine ⟨out,?_,y.shorten (upgrade_stage T _ _ _ i)⟩
    rw [writeF]
    exact h₁.next (h₂.next (h₃.next R))

def idxName (T : ℕ → Pat) (w : Expr) (c : Cnf) : Trial (List Step) :=
  (writeF T w).thenDo fun r => (writeFS T c).thenDo fun s =>
    ((debitR r.1 s.1).thenDo fun e => spendR T r.1 (e.getD [])).thenDo fun Y =>
      atRootR T (lastSum c) Y

/-- **A name for `ε_c`.** -/
theorem idxName_hits {t : Cnf} (gc : Good ((some w,f)::t)) (pc : Pos ((some w,f)::t)) :
    ∃ m, Hits (idxName epsStep w ((some w,f)::t)) m ∧
      denotesC epsStep (lastSum ((some w,f)::t),m) (ε_ (cnfVal εF ((some w,f)::t))) := by
  have g := epsilon_jump
  set c := (some w,f)::t with hc
  have lw : lastStage w ≤ lastSum c := le_max_left _ _
  obtain ⟨r,hr,sp⟩ := writeF_spareAt g (gc.fine _ _ List.mem_cons_self w rfl) gc.clean.1 lw
  obtain ⟨s,hs,ws⟩ := (writeF_aux g (lastSum c) (cnfWt c+1)).2 0 c (Nat.lt_succ_self _) le_rfl
    (gc.fineSum pc) gc.clean gc.sorted
  have hB : Block (ceilingRows epsStep (lastSum c)) (ceilingAt (stage εF (lastSum c))) :=
    ceiling_block (support g _)
  have wc : w.val εF ≤ cnfVal εF c :=
    (le_sum_iff g gc.sorted (Expr.val_eps g w) (w.val_ge_coreBound g)).mpr le_rfl
  obtain ⟨Y,hY,sy⟩ := spend_fixedR hB g.advances g.eps sp ws.cost (expr_fixed w) wc
    (fun k lt fx => by
      have fx : ε_ k = k := fx
      have es : (ω:O)^k = k := by
        have h : (ω:O)^(ε_ k) = ε_ k := eps_range k
        rwa [fx] at h
      refine lt_of_not_ge fun h => ?_
      exact absurd ((le_sum_iff g gc.sorted es ((w.val_ge_coreBound g).trans lt.le)).mp h)
        (not_le.mpr lt))
  obtain ⟨ms,q,z⟩ := atRootR_hits g (sy.here g.toSegment)
  obtain ⟨_,_,y,e,m,_⟩ := nameCut_sound g z
  rw [hasRankRaw_unique e sy.block.rank] at m
  exact ⟨ms,hr.next (hs.next (hY.next q)),m⟩

def nameG (fuel : ℕ) : Desc → Option CutAddr
  | .low f => nameD fuel (.low f)
  | .idx ((some w,f)::t) => ((idxName epsStep w ((some w,f)::t)).run fuel).map fun m =>
      toE (lastSum ((some w,f)::t),m)
  | .idx _ => none

theorem nameG_sound (ok : D.Ok) (h : nameG fuel D = some i) : denotesE epsStep i D.rank := by
  cases D with
  | low f => exact nameD_sound (D:=.low f) trivial h
  | idx c =>
    obtain ⟨gc,pc,w,f,t,rfl⟩ := ok
    obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨m',hit,d⟩ := idxName_hits gc pc
    obtain rfl := trial_value hit hm
    exact denotesE_of d

theorem nameG_total (ok : D.Ok) (far : Far D.rank) : Some' fun fuel => nameG fuel D := by
  cases D with
  | low f => exact nameD_total (D:=.low f) trivial far
  | idx c =>
    obtain ⟨gc,pc,w,f,t,rfl⟩ := ok
    obtain ⟨m,⟨N,hit⟩,_⟩ := idxName_hits gc pc
    refine ⟨N,fun fuel hf => ?_⟩
    change (((idxName epsStep w ((some w,f)::t)).run fuel).map _).isSome = true
    rw [(idxName epsStep w ((some w,f)::t)).stays hf hit]
    rfl

/-! ## Uniqueness and comparison -/

theorem idx_ge (h : Lead c) : coreBound ≤ (Desc.idx c).rank := by
  rw [← core_fixed]
  exact epsilon_jump.normal.strictMono.monotone h.ge

theorem low_lt_idx (f : NONote) (h : Lead c) : (Desc.low f).rank < (Desc.idx c).rank :=
  (low_lt_core f).trans_le (idx_ge h)

/-- **Good descriptions of equal rank are equal.** -/
theorem Desc.unique (a : D.Ok) (b : E.Ok) (h : D.rank = E.rank) : D = E := by
  have inj := epsilon_jump.normal.strictMono.injective
  cases D with
  | low f =>
    cases E with
    | low f' => rw [note_inj (inj h)]
    | idx d => exact absurd h (low_lt_idx f b.2.2).ne
  | idx c =>
    cases E with
    | low f' => exact absurd h.symm (low_lt_idx f' a.2.2).ne
    | idx d => rw [(unique_pair epsilon_jump (cnfWt c+1)).2 c d (Nat.lt_succ_self _) a.1.clean
        b.1.clean a.1.sorted b.1.sorted (inj h)]

theorem Reads.unique (a : Reads U D) (b : Reads U E) : D = E :=
  Desc.unique a.ok b.ok (hasRankRaw_unique a.block.rank b.block.rank)

def cmpG : Desc → Desc → Ordering
  | .low f, .low g => cmpNONote f g
  | .low _, .idx _ => .lt
  | .idx _, .low _ => .gt
  | .idx c, .idx d => cmpCnfFuel (cnfWt c+cnfWt d+1) c d

/-- **Exact comparison of described ranks.** -/
theorem cmpG_spec (a : D.Ok) (b : E.Ok) : (cmpG D E).Compares D.rank E.rank := by
  have m := epsilon_jump.normal.strictMono
  have lift : ∀ {o : Ordering} {x y : O}, o.Compares x y → o.Compares (ε_ x) (ε_ y) := by
    intro o x y h
    cases o
    · exact m h
    · exact congrArg εF h
    · exact m h
  cases D with
  | low f =>
    cases E with
    | low f' => exact lift (cmpNONote_spec f f')
    | idx d => exact low_lt_idx f b.2.2
  | idx c =>
    cases E with
    | low f' => exact low_lt_idx f' a.2.2
    | idx d => exact lift ((cmpFuel_correct epsilon_jump (cnfWt c+cnfWt d+1)).2.2 c d
        a.1.sorted b.1.sorted (Nat.lt_succ_self _))

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
