import LogicUnity.CrossRepo.RoadCrossRootSymRead

/-!
# CROSS-ROOT: descriptions are canonical, comparable, and named

* `Desc.unique`: good descriptions of equal rank are equal.
* `cmpD`, `cmpD_spec`: the order of the ranks, computed from the descriptions.
* `nameD`: a name from a description. It returns on every `tail`, and on `low f` exactly when
  `f ≤ ω^ω`. Between `ε_(ω^ω)` and `C` no name is computed.
* `symC`, `SymIn`: the clause and its class, in the form used by the joint recursion.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Some' lowT lowT_iff)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (termName)

local notation "εF" => (fun a : O => ε_ a)

variable {U V P Q : Pat} {D E : Desc} {x y : O} {fuel k : ℕ} {i : CutAddr} {f g : NONote}

/-! ## Uniqueness -/

theorem note_inj (h : f.repr = g.repr) : f = g := by
  have a := f.2
  have b := g.2
  exact Subtype.ext (ONote.repr_inj.mp h)

theorem tail_ge (w : Expr) (s : Cnf) : coreBound ≤ (Desc.tail w s).rank := by
  refine (w.val_ge_coreBound epsilon_jump).trans ?_
  conv_lhs => rw [← expr_fixed w]
  exact epsilon_jump.normal.strictMono.monotone le_self_add

theorem low_lt_tail (f : NONote) (w : Expr) (s : Cnf) :
    (Desc.low f).rank < (Desc.tail w s).rank := (low_lt_core f).trans_le (tail_ge w s)

theorem allNone_clean {s : Cnf} (h : AllNone s) : CleanSum εF s := by
  refine Digs.clean fun o e m w ow => ?_
  rw [h o e m] at ow
  cases ow

/-- The base part decides the order first. -/
theorem tail_lt {u v : Expr} {σ τ : O} (l : σ < coreBound) (h : u.val εF < v.val εF) :
    ε_ (u.val εF + σ) < ε_ (v.val εF + τ) := by
  refine epsilon_jump.normal.strictMono ?_
  exact (Expr.val_add_principal epsilon_jump v h
    (l.trans_le (v.val_ge_coreBound epsilon_jump))).trans_le le_self_add

/-- **Good descriptions of equal rank are equal.** -/
theorem Desc.unique (a : D.Ok) (b : E.Ok) (h : D.rank = E.rank) : D = E := by
  have g := epsilon_jump
  cases D with
  | low f =>
    cases E with
    | low f' => rw [note_inj (g.normal.strictMono.injective h)]
    | tail w s => exact absurd h (low_lt_tail f w s).ne
  | tail u s =>
    cases E with
    | low f' => exact absurd h.symm (low_lt_tail f' u s).ne
    | tail v t =>
      have ls := allNone_small g a.2.1 a.2.2
      have lt := allNone_small g b.2.1 b.2.2
      have e : u.val εF = v.val εF := by
        rcases lt_trichotomy (u.val εF) (v.val εF) with l|e|l
        · exact absurd h (tail_lt ls l).ne
        · exact e
        · exact absurd h.symm (tail_lt lt l).ne
      obtain rfl := unique g a.1.2.1 b.1.2.1 e
      have q := add_left_cancel (g.normal.strictMono.injective h)
      rw [(unique_pair g (cnfWt s+1)).2 s t (Nat.lt_succ_self _) (allNone_clean a.2.1)
        (allNone_clean b.2.1) a.2.2 b.2.2 q]

theorem Reads.unique (a : Reads U D) (b : Reads V E) (r : HasRankRaw (stem ++ U) x)
    (s : HasRankRaw (stem ++ V) x) : D = E :=
  Desc.unique a.ok b.ok ((hasRankRaw_unique a.block.rank r).trans
    (hasRankRaw_unique s b.block.rank))

/-! ## Comparison -/

/-- The order of two described ranks. -/
def cmpD : Desc → Desc → Ordering
  | .low f, .low g => cmpNONote f g
  | .low _, .tail _ _ => .lt
  | .tail _ _, .low _ => .gt
  | .tail u s, .tail v t => (cmpExpr u v).then (cmpCnfFuel (cnfWt s+cnfWt t+1) s t)

/-- **Exact comparison of described ranks.** -/
theorem cmpD_spec (a : D.Ok) (b : E.Ok) : (cmpD D E).Compares D.rank E.rank := by
  have g := epsilon_jump
  have m := g.normal.strictMono
  cases D with
  | low f =>
    cases E with
    | low f' =>
      have c := cmpNONote_spec f f'
      change (cmpNONote f f').Compares _ _
      cases e : cmpNONote f f' <;> rw [e] at c
      · exact m c
      · exact congrArg εF c
      · exact m c
    | tail w s => exact low_lt_tail f w s
  | tail u s =>
    cases E with
    | low f' => exact low_lt_tail f' u s
    | tail v t =>
      have c := cmpExpr_spec g a.1.1 b.1.1
      change ((cmpExpr u v).then (cmpCnfFuel (cnfWt s+cnfWt t+1) s t)).Compares _ _
      cases e : cmpExpr u v <;> rw [e] at c
      · exact tail_lt (allNone_small g a.2.1 a.2.2) c
      · have c : u.val εF = v.val εF := c
        have d := (cmpFuel_correct g (cnfWt s+cnfWt t+1)).2.2 s t a.2.2 b.2.2 (Nat.lt_succ_self _)
        change (cmpCnfFuel (cnfWt s+cnfWt t+1) s t).Compares _ _
        cases q : cmpCnfFuel (cnfWt s+cnfWt t+1) s t <;> rw [q] at d
        · exact m ((add_lt_add_iff_left (u.val εF)).mpr d |>.trans_eq (by rw [c]))
        · have d : cnfVal εF s = cnfVal εF t := d
          change ε_ _ = ε_ _
          rw [c,d]
        · exact m ((add_lt_add_iff_left (v.val εF)).mpr d |>.trans_eq (by rw [c]))
      · exact tail_lt (allNone_small g b.2.1 b.2.2) c

/-- Compare two tapes: `none` until both are read. -/
def cmpT (fuel : ℕ) (P Q : Pat) : Option Ordering :=
  if P = stem ++ P.drop 3 ∧ Q = stem ++ Q.drop 3 then
    (symD fuel ((P.drop 3).length+1) (P.drop 3)).bind fun D =>
      (symD fuel ((Q.drop 3).length+1) (Q.drop 3)).map fun E => cmpD D E
  else none

/-- **The comparison is correct whenever it answers.** -/
theorem cmpT_sound {o : Ordering} (h : cmpT fuel P Q = some o) (r : HasRankRaw P x)
    (s : HasRankRaw Q y) : o.Compares x y := by
  unfold cmpT at h
  split at h
  next c =>
    obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
    have a := symD_sound _ hD
    have b := symD_sound _ hE
    rw [c.1] at r
    rw [c.2] at s
    rw [hasRankRaw_unique r a.block.rank,hasRankRaw_unique s b.block.rank]
    exact cmpD_spec a.ok b.ok
  next => cases h

/-- **It answers on every pair of tapes from the class**, with no bound on the ranks. -/
theorem cmpT_total (h : SymBase U) (k : SymBase V) :
    ∃ N, ∀ fuel, N ≤ fuel → (cmpT fuel (stem ++ U) (stem ++ V)).isSome = true := by
  obtain ⟨N,a⟩ := h.found
  obtain ⟨M,b⟩ := k.found
  refine ⟨max N M,fun fuel hf => ?_⟩
  obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp (a fuel (by omega) _ (Nat.lt_succ_self _))
  obtain ⟨E,hE⟩ := Option.isSome_iff_exists.mp (b fuel (by omega) _ (Nat.lt_succ_self _))
  have d (W : Pat) : (stem ++ W).drop 3 = W := rfl
  rw [cmpT,d,d,if_pos ⟨rfl,rfl⟩,hD,Option.bind_some,hE]
  rfl

/-! ## Names -/

def wall : NONote := powN omegaNote

theorem wall_rank : ε_ wall.repr = powerLimit := by
  rw [wall,powN_repr,omegaNote_repr]
  rfl

def nameD (fuel : ℕ) : Desc → Option CutAddr
  | .low f => if lowT (.ep f .z) = true then termName epsStep fuel (.ep f .z)
      else if f.1 = wall.1 then endpointE epsStep fuel (stem ++ fixedPair) else none
  | .tail w s => ((tailName epsStep w s).run fuel).map fun c => toE (lastStage w,c)

theorem ep_val (f : NONote) : Compose.Tm.val (.ep f .z) = ε_ f.repr := by
  simp [Compose.Tm.val]

theorem nameD_sound (ok : D.Ok) (h : nameD fuel D = some i) : denotesE epsStep i D.rank := by
  cases D with
  | low f =>
    change (if lowT (.ep f .z) = true then termName epsStep fuel (.ep f .z)
      else if f.1 = wall.1 then endpointE epsStep fuel (stem ++ fixedPair) else none) =
        some i at h
    split at h
    next l =>
      have r := Compose.Tm.termName_sound epsilon_jump (Compose.Tm.nf_atom f)
        (lowT_iff.mp l) h
      rwa [ep_val] at r
    next =>
      split at h
      next e =>
        obtain rfl : f = wall := Subtype.ext e
        have r := endpointE_rank epsilon_jump h fixedPair_block.rank
        rwa [← wall_rank] at r
      next => cases h
  | tail w s =>
    obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨c',hit,d⟩ := tailName_hits epsilon_jump core_fixed ok.1.2.2 ok.1.2.1 ok.2.1 ok.2.2
    obtain rfl := trial_value hit hc
    exact denotesE_of d

/-- The ranks at which a name is computed. -/
def Far (x : O) : Prop := x ≤ powerLimit ∨ coreBound ≤ x

theorem nameD_total (ok : D.Ok) (far : Far D.rank) : Some' fun fuel => nameD fuel D := by
  cases D with
  | low f =>
    have le : ε_ f.repr ≤ powerLimit := far.resolve_right (not_le.mpr (low_lt_core f))
    rcases le.eq_or_lt with e|l
    · have n : ¬ lowT (.ep f .z) = true := by
        rw [lowT_iff,ep_val,e]
        exact lt_irrefl _
      obtain rfl : f = wall :=
        note_inj (epsilon_jump.normal.strictMono.injective (e.trans wall_rank.symm))
      have d : InPlace (ceilingRows epsStep 0) fixedPair :=
        .pre (List.prefix_append ..) fixedPair_place
      obtain ⟨N,h⟩ := endpointE_halts epsilon_jump
        (d.reaches (ceiling_block (support epsilon_jump 0)))
      refine ⟨N,fun fuel hf => ?_⟩
      dsimp only
      rw [nameD,if_neg n,if_pos rfl]
      exact h fuel hf
    · have l' : Compose.Tm.val (.ep f .z) < powerLimit := by rwa [ep_val]
      obtain ⟨N,h⟩ := Compose.Tm.termName_halts epsilon_jump (Compose.Tm.nf_atom f) l'
      refine ⟨N,fun fuel hf => ?_⟩
      dsimp only
      rw [nameD,if_pos (lowT_iff.mpr l')]
      exact h fuel hf
  | tail w s =>
    obtain ⟨c,⟨N,hit⟩,_⟩ :=
      tailName_hits epsilon_jump core_fixed ok.1.2.2 ok.1.2.1 ok.2.1 ok.2.2
    refine ⟨N,fun fuel hf => ?_⟩
    dsimp only
    rw [nameD,(tailName epsStep w s).stays hf hit]
    rfl

/-! ## The clause -/

def symC (fuel : ℕ) (P : Pat) : Option CutAddr :=
  if P = stem ++ P.drop 3 then
    (symD fuel ((P.drop 3).length+1) (P.drop 3)).bind (nameD fuel)
  else none

/-- **Sound on every tape, with no promise.** -/
theorem symC_sound (h : symC fuel P = some i) : ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := by
  unfold symC at h
  split at h
  next c =>
    obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
    have r := symD_sound _ hD
    refine ⟨D.rank,?_,nameD_sound r.ok h⟩
    rw [c]
    exact r.block.rank
  next => cases h

/-- The class: iterated closings, of a rank at which a name is computed. -/
def SymIn (P : Pat) : Prop := ∃ U, P = stem ++ U ∧ SymBase U ∧ ∃ x, HasRankRaw P x ∧ Far x

theorem symC_settles (h : SymIn P) : Some' fun fuel => symC fuel P := by
  obtain ⟨U,rfl,h,x,r,far⟩ := h
  obtain ⟨N,f⟩ := h.found
  obtain ⟨D,rd⟩ := h.reads
  rw [hasRankRaw_unique r rd.block.rank] at far
  obtain ⟨M,n⟩ := nameD_total rd.ok far
  refine ⟨max N M,fun fuel hf => ?_⟩
  obtain ⟨E,hE⟩ := Option.isSome_iff_exists.mp (f fuel (by omega) _ (Nat.lt_succ_self _))
  have d : (stem ++ U).drop 3 = U := rfl
  obtain rfl := (symD_sound _ hE).unique rd rd.block.rank rd.block.rank
  dsimp only
  rw [symC,d,if_pos rfl,hE]
  exact n fuel (by omega)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
