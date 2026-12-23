import LogicUnity.CrossRepo.RoadCrossRootLeafIn

/-!
# CROSS-ROOT: tapes of the joint class outside `OrdZ`

* `OrdZ.lead`: a positive rank in `OrdZ` has a leading exponent below `powerLimit`, or `D.rank + n`
  for a description `D` and a natural `n`. `not_ordZ`, `not_ordZ_eps`: criteria for tapes outside.
* `gap_outside`: an assembled term. `zr_lt_move`, `zr_ne`: the rank of the first self-position base is
  no expression value; `path_outside`: this base, in the cone of the first chain root.
  `epsT_outside`, `innT_outside`: two limit clauses on it. All four have ranks below the height.
* `joint_not_ordZ`: so `JointInput WideZ` is larger than `OrdZ` at ranks that have names.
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
open LogicUnity.CrossRepo.DotCrossRootJunkWord (Clear)
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.DotCrossRootGapTermAssembly (redundant)
variable {U V P Q : Pat} {D E : Desc} {x y a b e : O} {n : ℕ}

/-! ## The leading exponents of the ranks in `OrdZ` -/

/-- The leading exponents that occur: small ones, and finite successors of described ranks. -/
def ExpZ (e : O) : Prop := e < powerLimit ∨ ∃ (D : Desc) (n : ℕ), D.Ok ∧ e = D.rank + n

def LeadE (x e : O) : Prop := (ω:O)^e ≤ x ∧ x < (ω:O)^(e+1)

theorem LeadE.unique (h : LeadE x a) (k : LeadE x b) : a = b := by
  have go : ∀ {a b : O}, LeadE x a → LeadE x b → a ≤ b := fun h k => by
    have := (opow_lt_opow_iff_right one_lt_omega0).mp (h.1.trans_lt k.2)
    exact Order.lt_add_one_iff.mp this
  exact le_antisymm (go h k) (go k h)

theorem lead_pow (e : O) : LeadE ((ω:O)^e) e :=
  ⟨le_rfl,(opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one e)⟩

theorem ExpZ.next (h : ExpZ e) : ExpZ (e+1) := by
  rcases h with h|⟨D,n,ok,rfl⟩
  · refine .inl ?_
    have p : (1:O) < powerLimit := one_lt_omega0.trans (omega0_lt_epsilon _)
    have q := isPrincipal_add_omega0_opow (powerLimit : O)
    rw [powerLimit_fixed] at q
    exact q h p
  · exact .inr ⟨D,n+1,ok,by rw [add_assoc]; norm_cast⟩

/-- The rank is 0 or has a leading exponent of the two kinds. -/
def RankZ (x : O) : Prop := x = 0 ∨ ∃ e, ExpZ e ∧ LeadE x e

theorem RankZ.small (h : x < powerLimit) : RankZ x := by
  rcases eq_or_ne x 0 with z|z
  · exact .inl z
  · refine .inr ⟨Ordinal.log ω x,.inl ((Ordinal.log_le_self _ _).trans_lt h),
      Ordinal.opow_log_le_self _ z,?_⟩
    exact Ordinal.lt_opow_succ_log_self one_lt_omega0 x

theorem RankZ.add (h : RankZ a) (k : RankZ b) : RankZ (a+b) := by
  rcases h with rfl|⟨e,he,l⟩
  · rwa [zero_add]
  rcases k with rfl|⟨f,hf,m⟩
  · rw [add_zero]; exact .inr ⟨e,he,l⟩
  rcases le_or_gt f e with c|c
  · refine .inr ⟨e,he,l.1.trans le_self_add,isPrincipal_add_omega0_opow _ l.2 (m.2.trans_le ?_)⟩
    exact opow_le_opow_right omega0_pos (add_le_add_left c 1)
  · refine .inr ⟨f,hf,m.1.trans le_add_self,isPrincipal_add_omega0_opow _ (l.2.trans_le ?_) m.2⟩
    exact opow_le_opow_right omega0_pos ((Order.add_one_le_of_lt c).trans le_self_add)

theorem RankZ.times (h : RankZ a) : RankZ (a*ω) := by
  rcases h with rfl|⟨e,he,l⟩
  · rw [zero_mul]; exact .inl rfl
  · have q : a*ω = (ω:O)^(e+1) := by
      apply le_antisymm
      · refine (Ordinal.mul_le_iff_of_isSuccLimit isSuccLimit_omega0).mpr fun n hn => ?_
        obtain ⟨n,rfl⟩ := lt_omega0.mp hn
        have := l.2
        rw [opow_add,opow_one] at this ⊢
        obtain ⟨m,hm,k⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp this
        calc a*n ≤ ((ω:O)^e*m)*n := mul_le_mul_left k.le _
          _ = (ω:O)^e*(m*n) := mul_assoc ..
          _ ≤ _ := mul_le_mul_right (isPrincipal_mul_omega0 hm (natCast_lt_omega0 n)).le _
      · rw [opow_add,opow_one]; exact mul_le_mul_left l.1 _
    rw [q]; exact .inr ⟨_,he.next,lead_pow _⟩

theorem RankZ.one : RankZ 1 := .small (one_lt_omega0.trans (omega0_lt_epsilon _))

theorem OrdZ.lead (h : OrdZ P) : ∀ {x : O}, HasRankRaw P x → RankZ x := by
  induction h with
  | base h =>
    intro x r
    obtain ⟨D,rd,_⟩ := h.found
    obtain rfl := hasRankRaw_unique rd.block.rank r
    refine .inr ⟨D.rank,.inr ⟨D,0,rd.ok,by simp⟩,?_⟩
    have := lead_pow D.rank
    rwa [D.rank_eps] at this
  | block h =>
    intro x r
    obtain rfl := hasRankRaw_unique h.block.rank r
    exact .small h.bound
  | clear v c =>
    intro x r
    obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp
      ((DotCrossRootJunkWord.noteFor_domain _).mpr ⟨v,c⟩)
    obtain rfl := hasRankRaw_unique (DotCrossRootJunkWord.noteFor_sound hn).2.2 r
    refine .small (lt_of_lt_of_le (Compose.small_limit (note_small n.1)) le_rfl)
  | add hu hv s d iu iv =>
    intro x r
    obtain ⟨a,b,ra,rb,rfl⟩ := Joint.sum_parts hu.valid s hv.valid d r
    exact (iu ra).add (iv rb)
  | times u s d l iu =>
    intro x r
    obtain ⟨a,ra,rfl⟩ := Joint.omega_part u.valid s d l r
    exact (iu ra).times
  | back q v w iq =>
    intro x r
    rcases w with ⟨c,e⟩|⟨c,e⟩|⟨c,e⟩ <;> cases r <;> simp_all
    exact (iq (by assumption)).add .one

/-- **A criterion for tapes outside `OrdZ`.** -/
theorem not_ordZ (r : HasRankRaw P x) (l : LeadE x e) (lo : powerLimit ≤ e)
    (no : ∀ D : Desc, D.Ok → ∀ n : ℕ, e ≠ D.rank + n) : ¬ OrdZ P := by
  intro h
  rcases h.lead r with rfl|⟨f,hf,m⟩
  · exact absurd l.1 (not_le.mpr (opow_pos _ omega0_pos))
  obtain rfl := l.unique m
  rcases hf with q|⟨D,n,ok,q⟩
  · exact absurd lo (not_le.mpr q)
  · exact no D ok n q

/-- For an additively principal exponent only the described ranks themselves matter. -/
theorem no_succ (hp : IsPrincipal (· + ·) e) (lo : powerLimit ≤ e)
    (no : ∀ D : Desc, D.Ok → e ≠ D.rank) : ∀ D : Desc, D.Ok → ∀ n : ℕ, e ≠ D.rank + n := by
  intro D ok n q
  rcases Nat.eq_zero_or_pos n with rfl|h
  · exact no D ok (by simpa using q)
  · have l : D.rank < e := by
      rw [q]; exact lt_add_of_pos_right _ (by exact_mod_cast h)
    have m : (n:O) < e := (natCast_lt_omega0 n).trans ((omega0_lt_epsilon _).trans_le lo)
    exact absurd (hp l m) (by change ¬ D.rank + (n:O) < e; rw [← q]; exact lt_irrefl e)

/-- An ε-number that is no described rank, from `powerLimit` on. -/
theorem not_ordZ_eps (r : HasRankRaw P x) (ex : (ω:O)^x = x) (lo : powerLimit ≤ x)
    (no : ∀ D : Desc, D.Ok → x ≠ D.rank) : ¬ OrdZ P := by
  have l := lead_pow x
  rw [ex] at l
  have p := isPrincipal_add_omega0_opow x
  rw [ex] at p
  exact not_ordZ r l lo (no_succ p lo no)

/-! ## The assembled terms above `powerLimit` -/

theorem low_of_name {i : CutAddr} (d : denotesE epsStep i x) : x < height (fun a => ε_ a) :=
  (Walk.below_root epsilon_jump d (Nat.lt_succ_self _)).trans (under_height epsilon_jump _)

open LogicUnity.CrossRepo.DotCrossRootGapTerm (sampleTerm sampleTerm_nf sampleTerm_above name_every_term
  termNameG_sound) in
/-- **The clause of the assembled terms is not inside `OrdZ`**, at a rank that has names. -/
theorem gap_outside : ∃ x, Calc.Target (stem ++ redundant) x ∧
    DotCrossRootGapTermAssembly.GapAssembly (stem ++ redundant) ∧ ¬ OrdZ (stem ++ redundant) := by
  have g := epsilon_jump
  have b := DotCrossRootGapTermAssembly.redundant_rank
  have q := Compose.Tm.pow_spec sampleTerm_nf
  obtain ⟨n,hn⟩ := name_every_term q.1
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp (hn n le_rfl)
  have low := low_of_name (termNameG_sound g q.1 (DotCrossRootGapTerm.all_low q.1) hi)
  rw [q.2] at low
  refine ⟨_,⟨b.root.valid,b.rank,low⟩,⟨_,rfl,DotCrossRootGapTermAssembly.redundant_assembly⟩,?_⟩
  have h := (Compose.Tm.add_spec (Compose.Tm.nf_atom DotCrossRootGapJoint.gapSample)
    DotCrossRootGapCompile.oneT_ok.1)
  have v : Compose.Tm.val sampleTerm = (ω:O)^(ε_ DotCrossRootGapJoint.gapSample.repr + 1) := by
    rw [sampleTerm,(Compose.Tm.pow_spec h.1).2,h.2,Compose.Tm.val_atom,DotCrossRootGapCompile.oneT_ok.2]
  refine not_ordZ b.rank (lead_pow _) sampleTerm_above.le (no_succ ?_ sampleTerm_above.le ?_)
  · rw [v]; exact isPrincipal_add_omega0_opow _
  · intro D ok q
    have e := D.rank_eps
    rw [← q] at e
    nth_rewrite 2 [v] at e
    have e := (opow_right_inj one_lt_omega0).mp e
    set r := ε_ DotCrossRootGapJoint.gapSample.repr
    have p : (ω:O)^r = r := omega0_opow_epsilon _
    have o : (1:O) < r := one_lt_omega0.trans (omega0_lt_epsilon _)
    rw [v,opow_add,opow_one,p] at e
    have t : r + 1 < r * ω := calc
      r + 1 < r + r := (add_lt_add_iff_left r).mpr o
      _ = r * 2 := by rw [← one_add_one_eq_two,mul_add,mul_one]
      _ ≤ r * ω := mul_le_mul_right (natCast_lt_omega0 2).le r
    exact t.ne' e

/-! ## The first self-position level -/

theorem move_lt (i : ℕ) (u v : Expr) (s : Cnf) : u.val εF < (Expr.move i u v s).val εF := by
  have ji := support epsilon_jump i
  have g := level_normal ji.normal ji.eps (u.val εF) (v.val εF)
  exact (PointerCover.Stack.offset_spec g (u.val εF)).1.trans_le
    (g.strictMono.monotone le_self_add)

/-- The rank of the first self-position base is below every expression value except the seed. -/
theorem zr_lt_move (i : ℕ) (u v : Expr) (s : Cnf) : Calc.zr εF 1 < (Expr.move i u v s).val εF := by
  have g := epsilon_jump
  set p := (Expr.move i u v s).val εF with hp
  have mem : p ∈ Set.range (level (u.val εF) (stage εF i) (v.val εF)) := ⟨_,rfl⟩
  have cu := u.val_ge_coreBound g
  have cv := v.val_ge_coreBound g
  have cp : coreBound < p := cu.trans_lt (move_lt i u v s)
  have o : (1:O) < coreBound := by
    have h := nonote_repr_lt_coreBound nOne
    rwa [nOne_repr] at h
  have fx : level coreBound (stage εF 0) 1 p = p := by
    refine lower_fixed g (v.val_pos g) mem ?_ cp (o.trans cp)
    rcases Nat.eq_zero_or_pos i with rfl|h
    · rcases cu.eq_or_lt with h|h
      · exact .inr (.inr ⟨rfl,h,o.trans_le cv⟩)
      · exact .inr (.inl ⟨rfl,h⟩)
    · exact .inl h
  have fx : level coreBound εF 1 p = p := fx
  have G := level_normal g.normal g.eps coreBound (1:O)
  have a : coreBound < level coreBound εF 1 1 :=
    (point_ge_pos g.normal g.eps zero_lt_one ⟨0,rfl⟩).trans_lt (G.strictMono zero_lt_one)
  rw [Calc.zr_succ]
  refine ((next_spec G coreBound).2 ⟨a,1,rfl⟩).trans_lt ?_
  rw [← fx]
  exact G.strictMono (o.trans cp)

theorem core_lt_zr : (coreBound : O) < Calc.zr εF 1 := by
  rw [Calc.zr_succ]
  exact (next_spec (level_normal epsilon_jump.normal epsilon_jump.eps coreBound (1:O)) coreBound).1.1

theorem zr_ne (w : Expr) : w.val εF ≠ Calc.zr εF 1 := by
  cases w with
  | seed => exact core_lt_zr.ne
  | move i u v s => exact (zr_lt_move i u v s).ne'

theorem zr_eps : ε_ (Calc.zr εF 1) = Calc.zr εF 1 := hasRankRaw_unique (pb_fixed epsilon_jump 0).rank (pb_block epsilon_jump 0).rank

/-- A described rank with an index from `zr 1` on, less than its double, comes from `zr 1` itself. -/
theorem idx_ne (l : Calc.zr εF 1 ≤ y) (m : y < Calc.zr εF 1 * ω) (ok : D.Ok) : ε_ y ≠ D.rank := by
  intro h
  have inj := epsilon_jump.normal.strictMono.injective
  have zp : (ω:O)^(Calc.zr εF 1) = Calc.zr εF 1 := by
    conv_lhs => rw [← zr_eps]
    rw [omega0_opow_epsilon,zr_eps]
  cases D with
  | low f =>
    have h : y = f.repr := inj h
    exact absurd (nonote_repr_lt_coreBound f) (not_lt.mpr (h ▸ core_lt_zr.le.trans l))
  | idx c =>
    have h : y = cnfVal εF c := inj h
    obtain ⟨gc,pc,w,f,t,rfl⟩ := ok
    have a := (le_sum_iff epsilon_jump gc.sorted zp core_lt_zr.le).mp (h ▸ l)
    have a := a.lt_of_ne (zr_ne w).symm
    have b := (le_sum_iff epsilon_jump gc.sorted (expr_eps w) (w.val_ge_coreBound epsilon_jump)).mpr le_rfl
    rw [← h] at b
    have c := (opow_le_opow_iff_right one_lt_omega0).mpr (Order.add_one_le_of_lt a)
    rw [expr_eps,opow_add,opow_one,zp] at c
    exact absurd m (not_lt.mpr (c.trans b))

theorem reach_low (r : Reaches (family epsStep n) P) (h : HasRankRaw P x) :
    x < height (fun a => ε_ a) := by
  obtain ⟨xs,w⟩ := reach_walk r
  exact low_of_name (i:=(n,xs.map .call)) ⟨P,by rw [cwalk_plain]; exact w,h⟩

/-- The self-position base of level `n`, as a tape. -/
def selfT (n : ℕ) : Pat := stem ++ pb epsStep n

theorem self_reach (n : ℕ) : Reaches (family epsStep 0) (selfT n) := by
  have a := pb_reached epsilon_jump n
  exact a.trans (reach_pre ((rootAt epsilon_jump 0).1.reached a)
    ((List.prefix_append_right_inj stem).mpr (List.prefix_append _ _)) (by rw [selfT,List.length_append]; have : stem.length = 3 := rfl; omega))

theorem self_rank : HasRankRaw (selfT 0) (Calc.zr εF 1) := (pb_block epsilon_jump 0).rank

theorem zr_pow : (ω:O)^(Calc.zr εF 1) = Calc.zr εF 1 := by
  conv_lhs => rw [← zr_eps]
  rw [omega0_opow_epsilon,zr_eps]

theorem zr_double : Calc.zr εF 1 < Calc.zr εF 1 * ω := by
  have p : (0:O) < Calc.zr εF 1 := (Expr.val_pos epsilon_jump .seed).trans core_lt_zr
  calc _ = Calc.zr εF 1 * 1 := (mul_one _).symm
    _ < _ := mul_lt_mul_of_pos_left one_lt_omega0 p

/-- **The chain cones are not inside `OrdZ`**: the self-position base of level 0. Its rank is an
ε-number between the seed and every other expression value, and has a name. -/
theorem path_outside : Reaches (family epsStep 0) (selfT 0) ∧
    Calc.Target (selfT 0) (Calc.zr εF 1) ∧ ¬ OrdZ (selfT 0) := by
  have b := pb_block epsilon_jump 0
  refine ⟨self_reach 0,⟨b.root.valid,b.rank,reach_low (self_reach 0) b.rank⟩,?_⟩
  refine not_ordZ_eps b.rank zr_pow (power_lt_core.trans core_lt_zr).le fun D ok => ?_
  have h := idx_ne (D:=D) le_rfl zr_double ok
  rwa [zr_eps] at h

/-- The closing over the ε-step on the self-position base of level 0. -/
def epsT : Pat := stem ++ closeAt (pb epsStep 0) (epsStep (slot (pb epsStep 0)))

/-- The smallest interior row there. -/
def innT : Pat := innerTape (pb epsStep 0)

theorem zr_offset : offset εF (Calc.zr εF 1) = Calc.zr εF 1 + 1 := by
  have g := epsilon_jump
  have m := g.normal.strictMono
  apply le_antisymm
  · exact (PointerCover.Stack.offset_spec g.normal _).2 (by
      change Calc.zr εF 1 < ε_ (Calc.zr εF 1 + 1)
      conv_lhs => rw [← zr_eps]
      exact m (lt_add_one _))
  · have h := (PointerCover.Stack.offset_spec g.normal (Calc.zr εF 1)).1
    have h : Calc.zr εF 1 < ε_ (offset εF (Calc.zr εF 1)) := h
    conv_lhs at h => rw [← zr_eps]
    exact Order.add_one_le_of_lt (m.lt_iff_lt.mp h)

theorem epsT_block : Block (closeAt (pb epsStep 0) (epsStep (slot (pb epsStep 0))))
    (ε_ (Calc.zr εF 1 + ω)) := by
  have h := (expr_twin epsilon_jump (.atom ()) (pb_block epsilon_jump 0) zr_pow (pb_len _ _)).1
  have e : offset εF (Calc.zr εF (0+1)) + (ω:O)^((SegE.atom ()).ht+1) = Calc.zr εF 1 + ω := by
    rw [show (SegE.atom ()).ht = 0 from rfl]
    change offset εF (Calc.zr εF 1) + _ = _
    rw [zr_offset]
    simp [add_assoc]
  exact e ▸ h

theorem below_zr2 (h : x < Calc.zr εF 2) : x < height (fun a => ε_ a) :=
  h.trans (reach_low (self_reach 1) (pb_block epsilon_jump 1).rank)

theorem zr_step : Calc.zr εF 1 < Calc.zr εF 2 := by
  rw [Calc.zr_succ _ 1]
  exact (next_spec (level_normal epsilon_jump.normal epsilon_jump.eps _ (1:O)) _).1.1

theorem zr2_eps : ε_ (Calc.zr εF 2) = Calc.zr εF 2 :=
  hasRankRaw_unique (pb_fixed epsilon_jump 1).rank (pb_block epsilon_jump 1).rank

/-- The ranks `ε_(zr 1 + s)` with a small sum `s` have names and are no described ranks. -/
theorem index_out {s : O} (v : Valid P) (ls : s < Calc.zr εF 1) (r : HasRankRaw P (ε_ (Calc.zr εF 1 + s))) :
    Calc.Target P (ε_ (Calc.zr εF 1 + s)) ∧ ¬ OrdZ P := by
  have m := epsilon_jump.normal.strictMono
  have p : IsPrincipal (· + ·) (Calc.zr εF 2) := by
    have q := isPrincipal_add_omega0_opow (Calc.zr εF 2)
    conv at q => rw [← zr2_eps,omega0_opow_epsilon,zr2_eps]
    exact q
  refine ⟨⟨v,r,below_zr2 ?_⟩,not_ordZ_eps r (omega0_opow_epsilon _) ?_ fun D ok =>
    idx_ne le_self_add ?_ ok⟩
  · conv_rhs => rw [← zr2_eps]
    exact m (p zr_step (ls.trans zr_step))
  · refine (power_lt_core.trans core_lt_zr).le.trans ?_
    conv_lhs => rw [← zr_eps]
    exact m.monotone le_self_add
  · calc _ < Calc.zr εF 1 + Calc.zr εF 1 := (add_lt_add_iff_left _).mpr ls
      _ = Calc.zr εF 1 * 2 := by rw [← one_add_one_eq_two,mul_add,mul_one]
      _ ≤ _ := mul_le_mul_right (natCast_lt_omega0 2).le _

theorem epsT_covered : EpsC epsT := ⟨.seed,0,0,0,.atom (),rfl,le_rfl,by
  rw [gBase,seqB_zero]; rfl⟩

theorem epsT_limit : Raw.case epsT = .limit := by decide +kernel

/-- **The limit clauses are not inside `OrdZ`**: a closing over the ε-step on a chain base. -/
theorem epsT_outside : Calc.Target epsT (ε_ (Calc.zr εF 1 + ω)) ∧ ¬ OrdZ epsT := by
  have o : (ω:O) < Calc.zr εF 1 := by
    rw [← zr_eps]; exact omega0_lt_epsilon _
  exact index_out epsT_block.root.valid o epsT_block.rank

theorem innT_covered : InnerC innT := ⟨.seed,0,0,0,rfl,le_rfl,by rw [gBase,seqB_zero]; rfl⟩

theorem innT_limit : Raw.case innT = .limit := by decide +kernel

/-- The smallest interior row on the same base. -/
theorem innT_outside : Calc.Target innT (ε_ (Calc.zr εF 1 + (ω:O)^(ω:O))) ∧ ¬ OrdZ innT := by
  have b := pb_block epsilon_jump 0
  change Block _ (Calc.zr εF 1) at b
  rw [← zr_eps] at b
  have c := inner_close b (pb_len _ _)
  refine index_out c.root.valid ?_ c.rank
  have h := (opow_lt_opow_iff_right one_lt_omega0).mpr
    (show (ω:O) < Calc.zr εF 1 by rw [← zr_eps]; exact omega0_lt_epsilon _)
  rwa [zr_pow] at h

theorem epsT_joint : Joint.JointInput Joint.WideZ epsT :=
  .extra epsT_outside.1.1 (.inl (.inl (.inl (.inr (.inr ⟨epsT_limit,
    .inl (.inl (.inl (.inr (.inr (.inr (.inl epsT_covered))))))⟩)))))

theorem innT_joint : Joint.JointInput Joint.WideZ innT :=
  .extra innT_outside.1.1 (.inl (.inl (.inl (.inr (.inr ⟨innT_limit,
    .inl (.inl (.inl (.inr (.inr (.inr (.inr innT_covered))))))⟩)))))

theorem selfT_joint : Joint.JointInput Joint.WideZ (selfT 0) := .path (self_reach 0)

/-- **`JointInput WideZ` is larger than `OrdZ`**, already at ranks below the height. -/
theorem joint_not_ordZ : ∃ P x, Calc.Target P x ∧ Joint.JointInput Joint.WideZ P ∧ ¬ OrdZ P :=
  ⟨_,_,path_outside.2.1,selfT_joint,path_outside.2.2⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdZ.lead
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.not_ordZ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.gap_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.zr_ne
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.path_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.epsT_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.innT_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.epsT_joint
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.innT_joint
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.joint_not_ordZ
