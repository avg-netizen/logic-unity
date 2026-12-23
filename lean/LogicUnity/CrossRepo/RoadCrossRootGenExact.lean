import LogicUnity.CrossRepo.RoadCrossRootGenSyn

/-!
# CROSS-ROOT: which closings have a describable rank

`parts_of_describable`: let a closing or interior row stand over a described base of rank at
least `C`, over a described word in the inscribed step of stage `i` with ANY blocks as position
and coefficient. If its rank is the rank of a description, then the position and the
coefficient have the ranks of expressions that are fine at stage `i`.
`small_parts_outside`: so with a position or a coefficient of rank below `C` the rank has no
description, and a reader needs new terms for these tapes.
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
variable {a b s x r : O} {i j k n : ℕ} {u v w : Expr} {c d : Cnf} {f : NONote} {o : Op}
variable {D E : Desc} {U P Q : Pat}

/-- The value of a head is not reproduced by its own function. -/
theorem head_moved (cl : Clean εF (.move j u v c)) :
    level (u.val εF) (stage εF j) (v.val εF) (headVal εF j u v c) ≠ headVal εF j u v c := by
  intro h
  have g := epsilon_jump
  have ji := support g j
  have nG := level_normal ji.normal ji.eps (u.val εF) (v.val εF)
  obtain ⟨pr,_⟩ := cl
  have as := (head_data g j u v c).1
  have es : (ω:O)^(headVal εF j u v c) = headVal εF j u v c := Expr.val_eps g (.move j u v c)
  have pp := isPrincipal_add_omega0_opow (headVal εF j u v c)
  rw [es] at pp
  have e : level (u.val εF) (stage εF j) (v.val εF)
      (offset (level (u.val εF) (stage εF j) (v.val εF)) (u.val εF) + cnfVal εF c) =
        headVal εF j u v c := rfl
  have q := nG.strictMono.injective (e.trans h.symm)
  have ol : offset (level (u.val εF) (stage εF j) (v.val εF)) (u.val εF) ≤ u.val εF + 1 :=
    (offset_spec nG _).2 ((lt_add_one _).trans_le nG.strictMono.le_apply)
  have one : (1:O) < headVal εF j u v c := one_lt_omega0.trans_le (epsilon_ge es)
  exact absurd q (pp (ol.trans_lt (pp as one)) pr.last).ne

/-- An amount with a positive last exponent is not an epsilon number, also after a smaller
summand. -/
theorem amount_not_eps (ss : cnfSorted εF c) {t : NONote} (ht : (0:NONote) < t) (es : (ω:O)^s = s)
    (cs : coreBound ≤ s) (y : O) (p : 0 < cnfVal εF c) :
    y + cnfVal εF (cnfMulPow c t) ≠ s := by
  intro h
  have g := epsilon_jump
  have pp := isPrincipal_add_omega0_opow s
  rw [es] at pp
  rcases c with _|⟨⟨q,e⟩,l⟩
  · exact lt_irrefl _ p
  have form : cnfMulPow ((q,e)::l) t = [(q,e+t)] := if_pos ht
  rw [form] at h
  have v : cnfVal εF [(q,e+t)] = (ω:O)^optExp εF q (e+t) := by
    rw [cnfVal_cons]; exact add_zero _
  rw [v] at h
  have pz : (0:O) < (ω:O)^optExp εF q (e+t) := opow_pos _ omega0_pos
  have ys : y < s := lt_of_not_ge fun q => absurd h (q.trans_lt (lt_add_of_pos_right y pz)).ne'
  have eq : (ω:O)^optExp εF q (e+t) = s := by
    refine le_antisymm (h ▸ le_add_self) (not_lt.mp fun q => absurd h (pp ys q).ne)
  rw [← es] at eq
  have eq := (isNormal_opow one_lt_omega0).strictMono.injective eq
  have small : (e+t).repr < s := (nonote_repr_lt_coreBound _).trans_le cs
  have tp : 0 < (e+t).repr := by
    rw [NONote.repr_add]
    exact (show (0:O) < t.repr from ht).trans_le le_add_self
  cases q with
  | none => exact absurd eq small.ne
  | some w =>
    change w.val εF + (e+t).repr = s at eq
    have ws : w.val εF < s := by rw [← eq]; exact lt_add_of_pos_right _ tp
    exact absurd eq (pp ws small).ne

theorem amount_op (ho : o ≠ .opn) (h : opAmt o c = some d) :
    ∃ t : NONote, (0:NONote) < t ∧ d = cnfMulPow c t := by
  cases o with
  | opn => exact absurd rfl ho
  | cls => exact ⟨nOne,nOne_pos,(Option.some.inj h).symm⟩
  | inn => exact ⟨omegaNote,omega_pos_note,(Option.some.inj h).symm⟩

/-- **Only expression parts give a describable rank.** -/
theorem parts_of_value (hb : 0 < b) (rC : coreBound ≤ r) (gc : Good c) (pc : 0 < cnfVal εF c)
    {t : NONote} (ht : (0:NONote) < t) (ok : E.Ok)
    (h : level a (stage εF i) b (offset (level a (stage εF i) b) r +
      cnfVal εF (cnfMulPow c t)) = E.rank) :
    ∃ u v, GoodE u ∧ GoodE v ∧ Fine i u ∧ Fine i v ∧ u.val εF = a ∧ v.val εF = b := by
  have g := epsilon_jump
  have ji := support g i
  have nG := level_normal ji.normal ji.eps a b
  set x := offset (level a (stage εF i) b) r + cnfVal εF (cnfMulPow c t) with hx
  set s := E.rank with hs
  have mem : s ∈ Set.range (level a (stage εF i) b) := ⟨x,h⟩
  have rs : r < s := by
    rw [← h]
    refine (next_spec nG r).1.1.trans_le ?_
    rw [← offset_next nG r]
    exact nG.strictMono.monotone le_self_add
  have cs : coreBound ≤ s := rC.trans rs.le
  have es : (ω:O)^s = s := E.rank_eps
  have fx : ε_ s = s := by
    have q := base_fix_of_sec a ji.normal (ji.eps.pos 0) hb mem
    refine le_antisymm ?_ g.normal.strictMono.le_apply
    conv_rhs => rw [← q]
    exact stage_mono g (Nat.zero_le i) _
  have xs : x ≠ s := amount_not_eps gc.sorted ht es cs _ pc
  have moved : level a (stage εF i) b s ≠ s := fun q =>
    xs (nG.strictMono.injective (h.trans q.symm))
  have x0 : 0 < x := by
    refine lt_of_lt_of_le ?_ le_add_self
    obtain ⟨_,sv⟩ := cnfMulPow_spec gc.sorted t
    rw [sv]; exact mul_pos pc (opow_pos _ omega0_pos)
  have as : a < s := by
    rw [← h]; exact (point_ge_pos ji.normal ji.eps hb ⟨0,rfl⟩).trans_lt (nG.strictMono x0)
  have bs : b < s := by
    rw [← h]; exact (reach_coeff ji.normal ji.eps ⟨0,rfl⟩).trans_lt (nG.strictMono x0)
  obtain ⟨w,gw,vw⟩ : ∃ w, GoodE w ∧ w.val εF = s := by
    cases E with
    | low f => exact absurd (low_lt_core f) (not_lt.mpr cs)
    | idx c' =>
      obtain ⟨g1,_,_⟩ := ok
      have e : cnfVal εF c' = s := g.normal.strictMono.injective (fx.symm ▸ hs.symm)
      obtain ⟨w,rfl⟩ := single_of_eps g1 es cs e
      exact ⟨w,⟨g1.sorted.1.1,g1.clean.1,g1.fine _ _ List.mem_cons_self w rfl⟩,
        by rw [← digit_val]; exact e⟩
  cases w with
  | seed => exact absurd (rs.trans_eq vw.symm : r < coreBound) (not_lt.mpr rC)
  | move j u v e =>
    have hw : headVal εF j u v e = s := vw
    have dat := head_data g j u v e
    rw [hw] at dat
    have cl := gw.clean
    have mv := head_moved cl
    rw [hw] at mv
    obtain ⟨pr,cu,cv,_,_⟩ := cl
    obtain ⟨wu,wv,_,_⟩ := gw.wf
    obtain ⟨_,fu,fv,_⟩ := gw.fine
    have vs : v.val εF < s := hw ▸ pr.coeff
    have up : ¬ (i < j ∨ (i = j ∧ a < u.val εF) ∨ (i = j ∧ a = u.val εF ∧ b < v.val εF)) :=
      fun q => moved (lower_fixed g (v.val_pos g) dat.2 q as bs)
    have dn : ¬ (j < i ∨ (j = i ∧ u.val εF < a) ∨ (j = i ∧ u.val εF = a ∧ v.val εF < b)) :=
      fun q => mv (lower_fixed g hb mem q dat.1 vs)
    have ij : i = j := by
      rcases lt_trichotomy i j with q|q|q
      · exact absurd (.inl q) up
      · exact q
      · exact absurd (.inl q) dn
    subst ij
    have ea : u.val εF = a := by
      rcases lt_trichotomy (u.val εF) a with q|q|q
      · exact absurd (.inr (.inl ⟨rfl,q⟩)) dn
      · exact q
      · exact absurd (.inr (.inl ⟨rfl,q⟩)) up
    have eb : v.val εF = b := by
      rcases lt_trichotomy (v.val εF) b with q|q|q
      · exact absurd (.inr (.inr ⟨rfl,ea,q⟩)) dn
      · exact q
      · exact absurd (.inr (.inr ⟨rfl,ea.symm,q⟩)) up
    exact ⟨u,v,⟨wu,cu,fu.lower (Nat.zero_le _)⟩,⟨wv,cv,fv.lower (Nat.zero_le _)⟩,fu,fv,ea,eb⟩

/-- **The same for tapes**, with any blocks as position and coefficient. -/
theorem parts_of_describable (rU : Reads U D) (rC : coreBound ≤ D.rank) (hP : Block P a)
    (hQ : Block Q b) {e : Wrd} (he : e.inc = some c) (ho : o ≠ .opn)
    (h : Reads (opRows o U (e.den (inscribe (atBlock P) Q (lifted epsStep i)) (slot U))) E) :
    ∃ u v, GoodE u ∧ GoodE v ∧ Fine i u ∧ Fine i v ∧ u.val εF = a ∧ v.val εF = b := by
  obtain ⟨gc,pc,sp⟩ := Wrd.spec e he
  obtain ⟨d,hd⟩ : ∃ d, opAmt o c = some d := by
    cases o with
    | opn => exact absurd rfl ho
    | cls => exact ⟨_,rfl⟩
    | inn => exact ⟨_,rfl⟩
  obtain ⟨gd,pd,nd,vd⟩ := opAmt_spec hd gc pc
  have jl := linked_level hP hQ (support epsilon_jump i)
  have bl := jump_op jl rU.block D.rank_eps rU.len o
    (S:=e.den (inscribe (atBlock P) Q (lifted epsStep i))) sp pc (vd ▸ omega_le_sum pd nd)
  have eq := hasRankRaw_unique bl.rank h.block.rank
  obtain ⟨t,ht,rfl⟩ := amount_op ho hd
  rw [← vd] at eq
  have hb : 0 < b := by
    obtain ⟨y,rfl⟩ := (RankLinked.ofBlock hQ).power
    exact opow_pos _ omega0_pos
  exact parts_of_value hb rC gc pc ht h.ok eq

/-- **No description with a part of rank below `C`.** -/
theorem small_parts_outside (rU : Reads U D) (rC : coreBound ≤ D.rank) (hP : Block P a)
    (hQ : Block Q b) {e : Wrd} (he : e.inc = some c) (ho : o ≠ .opn)
    (sm : a < coreBound ∨ b < coreBound) :
    ¬ ∃ E, Reads (opRows o U (e.den (inscribe (atBlock P) Q (lifted epsStep i)) (slot U))) E := by
  rintro ⟨E,h⟩
  obtain ⟨u,v,_,_,_,_,rfl,rfl⟩ := parts_of_describable rU rC hP hQ he ho h
  exact sm.elim (fun q => absurd (u.val_ge_coreBound epsilon_jump) (not_le.mpr q))
    fun q => absurd (v.val_ge_coreBound epsilon_jump) (not_le.mpr q)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
