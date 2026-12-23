import LogicUnity.CrossRepo.RoadCrossRootLeafCls

/-!
# CROSS-ROOT: names, comparison and decision on one class with the chain cones and the assembled terms

* `gapT`: reads the assembled terms (`GapAssembly`) without a budget; `gap_in`.
* `OrdK`: the closure of the trees, the clear tapes, the assembled blocks, the terms read by `gapT`
  and the chain cones. `OrdK.low`: every tape of it has a rank below the height. **`decOrdK`**:
  decidable on valid ranked tapes. `nameOf_spec`, **`cmpK_spec`**: a name and the comparison for all
  its tapes, with no hypothesis on ranks.
* `wideZ_split`: a leaf of `WideZ` is a leaf of `OrdK` or in `RestK`, the limit clauses over a chain
  base, at the own position, or over the reading segment.
* `OrdR`: the closure with `RestK`. `joint_split : JointInput WideZ P → OrdR P`; `cmpR_spec`: the
  comparison at ranks below the height; `decOrdR`: a decision of `RestK` gives one of `OrdR`.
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
open LogicUnity.CrossRepo.DotCrossRootJunkWord (Clear clearName clearName_sound clearName_halts)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Some')
open LogicUnity.CrossRepo.DotCrossRootGapTerm (termNameG termNameG_sound name_every_term pTape_blockG)
open LogicUnity.CrossRepo.DotCrossRootGapTermParse (expoG expoG_reads ExG)
open LogicUnity.CrossRepo.DotCrossRootGapTermAssembly (AssemblyG GapAssembly)
open RawFrozenSuffixCopy RawIsolatedProduct
open Joint (JointInput WideZ SoundOn SettlesOn Low nameJ nameJ_sound nameJ_halts low_closed low_leaves)
variable {U V W P Q : Pat} {x y : O} {n k : ℕ}

/-! ## Assembled terms without a budget -/

/-- Read a described block of rank below `ε_ ε₀`. -/
def lowTm (U : Pat) : Option Compose.Tm :=
  match descT U with
  | some (.low f) => some (.ep f .z)
  | _ => none

theorem lowT_low {f : NONote} (h : descT U = some (.low f)) : lowTm U = some (.ep f .z) := by
  unfold lowTm; rw [h]

theorem lowT_sound : Compose.Tm.Sound lowTm := by
  intro U A h
  unfold lowTm at h
  split at h
  next f e =>
    obtain rfl := Option.some.inj h
    have r := descT_sound e
    refine ⟨Compose.Tm.nf_atom _,?_⟩
    rw [Compose.Tm.val_atom,Compose.Tm.eps_fix]
    exact r.block
  next => cases h

/-- Read an assembled term, with one row more of depth than the block has rows. -/
def gapT (U : Pat) : Option Compose.Tm := expoG lowTm (U.length+1) U

theorem gapT_reads {A : Compose.Tm} (h : gapT U = some A) : Compose.Tm.Reads U A :=
  expoG_reads lowT_sound _ h

theorem gapT_of (h : AssemblyG U) : ExG lowTm U := by
  induction h with
  | term t nf => exact DotCrossRootGapTermParse.pTape_exG lowT_sound nf
  | @sym U f h r =>
    obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp ((descT_class U).mpr h.gen.tree)
    refine ExG.old (Compose.Tm.Ex.leaf ?_)
    have rd := descT_sound hD
    have e : D.rank = ε_ f.repr := hasRankRaw_unique rd.block.rank r.block.rank
    cases D with
    | low f' => rw [lowT_low hD]; rfl
    | idx c =>
      exfalso
      have e : cnfVal εF c = f.repr := epsilon_jump.normal.strictMono.injective e
      obtain ⟨gc,pc,w,f',t,rfl⟩ := rd.ok
      have a := (le_sum_iff epsilon_jump gc.sorted (expr_eps w)
        (w.val_ge_coreBound epsilon_jump)).mpr le_rfl
      rw [e] at a
      exact absurd ((w.val_ge_coreBound epsilon_jump).trans a) (not_le.mpr (nonote_repr_lt_coreBound f))
  | product _ _ p q => exact p.mul q
  | power _ _ n p q => exact p.power q n
  | self _ n p => exact p.self n
  | next _ n p => exact p.next n
  | absorb _ _ vb wb lo hi p q =>
    exact ExG.absorb lowT_sound (fun k U A e => expoG_reads lowT_sound k e) p q vb wb lo hi

/-- The tapes over the assembled terms that `gapT` reads. -/
def GapT (P : Pat) : Prop := P = stem ++ P.drop 3 ∧ (gapT (P.drop 3)).isSome = true

theorem gap_in (h : GapAssembly P) : GapT P := by
  obtain ⟨U,rfl,h⟩ := h
  exact ⟨rfl,gapT_of h _ (Nat.lt_succ_self _)⟩

/-! ## The class -/

/-- Trees, clear tapes and assembled terms. -/
def WideK (P : Pat) : Prop := TreeIn P ∨ Clear P ∨ GapT P

def leafK (P : Pat) : Bool :=
  (leafF P).isSome || (endpointQ (tapeFuel P.length) P).isSome ||
    (decide (P = stem ++ P.drop 3) && (gapT (P.drop 3)).isSome)

theorem pathK : (endpointQ (tapeFuel P.length) P).isSome = true ↔ ∃ n, Reaches (family epsStep n) P := by
  rw [endpointQ_eq,← endpointE_iff epsilon_jump]
  constructor
  · intro h
    obtain ⟨i,h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,i,h⟩
  · rintro ⟨f,i,h⟩
    rw [endpointE_enough epsilon_jump h]; rfl

theorem leafK_iff (v : Valid P) : leafK P = true ↔
    recognized epsStep P = true ∨ (∃ n, Reaches (family epsStep n) P) ∨ RawNodeProjection.Pure P ∨
      (∃ U x, P = stem ++ U ∧ Assembled U x) ∨ WideK P := by
  have h := leafF_iff (P:=P)
  unfold leafK
  rw [Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_iff,h,pathK]
  constructor
  · rintro (((⟨_,c⟩|⟨U,e,t|⟨x,a⟩⟩)|p)|g)
    · exact .inr (.inr (.inr (.inr (.inr (.inl c)))))
    · exact .inr (.inr (.inr (.inr (.inl ⟨U,e,t⟩))))
    · exact .inr (.inr (.inr (.inl ⟨U,x,e,a⟩)))
    · exact .inr (.inl p)
    · exact .inr (.inr (.inr (.inr (.inr (.inr g)))))
  · rintro (r|p|q|⟨U,x,e,a⟩|⟨U,e,t⟩|c|g)
    · obtain ⟨U,e,t⟩ := mixed_tree r
      exact .inl (.inl (.inr ⟨U,e,.inl t⟩))
    · exact .inl (.inr p)
    · exact .inl (.inl (.inl ⟨v,pure_clear v q⟩))
    · exact .inl (.inl (.inr ⟨U,e,.inr ⟨x,a⟩⟩))
    · exact .inl (.inl (.inr ⟨U,e,.inl t⟩))
    · exact .inl (.inl (.inl ⟨v,c⟩))
    · exact .inr g

/-- **The class**: the closure of `OrdZ` with the chain cones and all assembled terms. -/
abbrev OrdK (P : Pat) : Prop := JointInput WideK P

theorem cls_iff : Cls leafK P ↔ OrdK P := cls_joint fun _ v => leafK_iff v

/-- **It is decidable on every valid ranked tape.** -/
def decOrdK (v : Valid P) (r : Ranked P) : Decidable (OrdK P) :=
  @decidable_of_iff _ _ cls_iff (decCls leafK v r)

theorem OrdZ.toK (h : OrdZ P) : OrdK P := by
  induction h with
  | base h => exact .extra (OrdZ.base h).valid (.inl ⟨_,rfl,h⟩)
  | block h => exact .block h
  | clear v c => exact .extra v (.inr (.inl c))
  | add _ _ s h u v => exact .add u v s h
  | times _ s h l u => exact .times u s h l
  | back _ v w q => exact .back q v w

/-! ## Names -/

def gapN (f : ℕ) (P : Pat) : Option CutAddr :=
  if P = stem ++ P.drop 3 then (gapT (P.drop 3)).bind fun A => termNameG epsStep f (Compose.Tm.pow A)
  else none

theorem gapN_sound {i : CutAddr} (h : gapN n P = some i) :
    ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := by
  unfold gapN at h
  split at h
  next e =>
    obtain ⟨A,p,h⟩ := Option.bind_eq_some_iff.mp h
    have r := gapT_reads p
    obtain ⟨m,v⟩ := Compose.Tm.pow_spec r.1
    have rk := r.2.rank
    rw [← e] at rk
    refine ⟨_,rk,?_⟩
    rw [← v]
    exact termNameG_sound epsilon_jump m (DotCrossRootGapTerm.all_low m) h
  next => cases h

theorem gapN_settles (h : GapT P) : Some' fun f => gapN f P := by
  obtain ⟨e,h⟩ := h
  obtain ⟨A,hA⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨M,m⟩ := name_every_term (Compose.Tm.pow_spec (gapT_reads hA).1).1
  refine ⟨M,fun f hf => ?_⟩
  dsimp only
  rw [gapN,if_pos e,hA]
  exact m f hf

def clauseK : Joint.Clause := fun f P =>
  ((treeC f P).orElse fun _ => clearName f P).orElse fun _ => gapN f P

theorem clauseK_sound {i : CutAddr} (h : clauseK n P = some i) :
    ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := by
  rcases Compose.Tm.orElse_cases h with h|h
  · rcases Compose.Tm.orElse_cases h with h|h
    · exact treeC_sound h
    · exact (clearName_sound h).2
  · exact gapN_sound h

theorem clauseK_settles (v : Valid P) (h : WideK P) : Some' fun f => clauseK f P := by
  rcases h with h|h|h
  · obtain ⟨N,a⟩ := treeC_settles h
    exact ⟨N,fun n l => orElse_some' (orElse_some' (a n l))⟩
  · obtain ⟨N,a⟩ := clearName_halts v h
    exact ⟨N,fun n l => orElse_some' (orElse_some (a n l))⟩
  · obtain ⟨N,a⟩ := gapN_settles h
    exact ⟨N,fun n l => orElse_some (a n l)⟩

theorem height_pow : (ω:O)^(height εF) = height εF := by
  have e : ε_ (height εF) = height εF := height_fixes epsilon_jump 0
  conv_lhs => rw [← e]
  rw [omega0_opow_epsilon,e]

theorem height_add (h : x < height εF) (k : y < height εF) : x+y < height εF := by
  have p := isPrincipal_add_omega0_opow (height εF)
  rw [height_pow] at p
  exact p h k

theorem core_low : (coreBound : O) < height εF :=
  core_lt_zr.trans path_outside.2.1.2.2

theorem one_low : (1:O) < height εF := by
  have h := nonote_repr_lt_coreBound nOne
  rw [nOne_repr] at h
  exact h.trans core_low

theorem height_times (h : x < height εF) : x*ω < height εF := by
  rcases eq_or_ne x 0 with rfl|n
  · rwa [zero_mul]
  have a : Ordinal.log ω x + 1 < height εF :=
    height_add ((Ordinal.log_le_self _ _).trans_lt h) one_low
  have b := (Ordinal.lt_opow_succ_log_self one_lt_omega0 x).le
  calc x*ω ≤ (ω:O)^(Ordinal.log ω x+1)*ω := mul_le_mul_left b _
    _ = (ω:O)^(Ordinal.log ω x+1+1) := (opow_add_one _ _).symm
    _ < (ω:O)^(height εF) := (opow_lt_opow_iff_right one_lt_omega0).mpr
      (height_add a (lt_of_le_of_lt le_add_self a))
    _ = _ := height_pow

/-- **Every tape of the class is ranked, below the height**: no hypothesis on the rank is needed. -/
theorem OrdK.low (h : OrdK P) : Joint.Low P := by
  induction h with
  | mixed r =>
    obtain ⟨N,a⟩ := treeC_settles (mixed_tree r)
    obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (a N le_rfl)
    obtain ⟨x,r,d⟩ := treeC_sound e
    exact ⟨x,r,low_of_name d⟩
  | path r =>
    rename_i n
    obtain ⟨_,x,h⟩ := Joint.reach_ranked r (rootAt epsilon_jump n).1.valid (rootAt epsilon_jump n).1.ranked
    exact ⟨x,h,reach_low r h⟩
  | pure v q =>
    obtain ⟨N,a⟩ := clearName_halts v (pure_clear v q)
    obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (a N le_rfl)
    obtain ⟨_,x,r,d⟩ := clearName_sound e
    exact ⟨x,r,low_of_name d⟩
  | block p => exact ⟨_,p.block.rank,p.bound.trans (power_lt_core.trans core_low)⟩
  | extra v k =>
    obtain ⟨N,a⟩ := clauseK_settles v k
    obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (a N le_rfl)
    obtain ⟨x,r,d⟩ := clauseK_sound e
    exact ⟨x,r,low_of_name d⟩
  | add hu hv s d iu iv =>
    obtain ⟨x,rx,lx⟩ := iu
    obtain ⟨y,ry,ly⟩ := iv
    exact ⟨_,add_isolated hu.valid s hv.valid d rx ry,height_add lx ly⟩
  | times u s d l iu =>
    obtain ⟨x,rx,lx⟩ := iu
    exact ⟨_,omega_pointer_rank l u.valid s d rx,height_times lx⟩
  | back q v w iq =>
    obtain ⟨x,rx,lx⟩ := iq
    refine ⟨_,unary_rank w rx,?_⟩
    split
    · exact height_add lx one_low
    · exact lx

def nameK : ℕ → Pat → Option CutAddr := nameJ clauseK

theorem nameK_some (h : OrdK P) : ∃ n, (nameK n P).isSome = true := by
  obtain ⟨N,a⟩ := nameJ_halts (g:=clauseK) (K:=fun P => Valid P ∧ Joint.Low P ∧ WideK P) low_closed
    (fun _ h => clauseK_sound h) (fun h => clauseK_settles h.1 h.2.2) (low_leaves h (OrdK.low h)) (OrdK.low h)
  exact ⟨N,a N le_rfl⟩

/-- **A name of the rank**, without a budget. -/
def nameOf (P : Pat) (h : OrdK P) : CutAddr :=
  (nameK (Nat.find (nameK_some h)) P).get (Nat.find_spec (nameK_some h))

theorem nameOf_spec (h : OrdK P) : ∃ x, HasRankRaw P x ∧ denotesE epsStep (nameOf P h) x :=
  (nameJ_sound low_closed (fun _ h => clauseK_sound h) (OrdK.low h) (Option.some_get _).symm).2

/-- **The comparison of the ranks of any two tapes of the class.** -/
def cmpK (P Q : Pat) (p : OrdK P) (q : OrdK Q) : Ordering := cmpE epsStep (nameOf P p) (nameOf Q q)

theorem cmpK_spec (p : OrdK P) (q : OrdK Q) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ (cmpK P Q p q).Compares x y := by
  obtain ⟨x,r,d⟩ := nameOf_spec p
  obtain ⟨y,s,e⟩ := nameOf_spec q
  exact ⟨x,y,r,s,cmpE_spec epsilon_jump d e⟩

/-! ## What is left of the old class -/

/-- The rows of the limit clauses that are not reduced: over a chain base, at the own position, over
the reading segment. -/
def RestK (P : Pat) : Prop :=
  Raw.case P = .limit ∧ Covered13 P ∧ (ChainIn P ∨ SelfClosing P ∨ ReadIn P)

/-- **Every other clause of `WideZ` lies in the class.** -/
theorem wideZ_split (h : WideZ P) : WideK P ∨ RestK P := by
  rcases h with ((h|h)|h)|h
  · rcases h with h|h|⟨l,h⟩
    · exact .inl (.inl h.tree)
    · exact .inl (.inr (.inl h))
    · rcases covered_split h with t|t
      · exact .inl (.inl t)
      · exact .inr ⟨l,h,t⟩
  · exact .inl (.inr (.inr (gap_in h)))
  · exact .inl (.inl h.tree)
  · exact .inl (.inl h)

/-- The class with the remaining rows as leaves. -/
abbrev OrdR (P : Pat) : Prop := JointInput (fun P => WideK P ∨ RestK P) P

/-- **It contains the whole class of the earlier names.** -/
theorem joint_split (h : JointInput WideZ P) : OrdR P := h.mono fun _ h => wideZ_split h

theorem OrdK.toR (h : OrdK P) : OrdR P := h.mono fun _ h => .inl h

def clauseR : Joint.Clause := fun f P => (clauseK f P).orElse fun _ => Joint.allZ f P

theorem clauseR_sound : SoundOn Joint.Low clauseR := by
  intro P n i l h
  rcases Compose.Tm.orElse_cases h with h|h
  · exact clauseK_sound h
  · exact Joint.allZ_sound l h

theorem clauseR_settles : SettlesOn (fun P => Valid P ∧ Joint.Low P ∧ (WideK P ∨ RestK P)) clauseR := by
  rintro P ⟨v,l,h|h⟩
  · obtain ⟨N,a⟩ := clauseK_settles v h
    exact ⟨N,fun n m => orElse_some' (a n m)⟩
  · obtain ⟨N,a⟩ := Joint.allZ_settles ⟨v,l,.inl (.inl (.inl (.inr (.inr ⟨h.1,h.2.1⟩))))⟩
    exact ⟨N,fun n m => orElse_some (a n m)⟩

def nameR : ℕ → Pat → Option CutAddr := nameJ clauseR

theorem nameR_some (h : OrdR P) (t : Calc.Target P x) : ∃ n, (nameR n P).isSome = true := by
  have low : Joint.Low P := ⟨x,t.2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed clauseR_sound clauseR_settles (low_leaves h low) low
  exact ⟨N,a N le_rfl⟩

def nameAt (P : Pat) (h : ∃ n, (nameR n P).isSome = true) : CutAddr :=
  (nameR (Nat.find h) P).get (Nat.find_spec h)

theorem nameAt_spec (h : OrdR P) (t : Calc.Target P x) :
    denotesE epsStep (nameAt P (nameR_some h t)) x := by
  obtain ⟨_,y,r,d⟩ := nameJ_sound low_closed clauseR_sound ⟨x,t.2⟩
    (Option.some_get (Nat.find_spec (nameR_some h t))).symm
  exact hasRankRaw_unique t.2.1 r ▸ d

/-- **The comparison on the larger class**, at ranks below the height. -/
def cmpR (P Q : Pat) (p : ∃ n, (nameR n P).isSome = true) (q : ∃ n, (nameR n Q).isSome = true) :
    Ordering := cmpE epsStep (nameAt P p) (nameAt Q q)

theorem cmpR_spec (p : OrdR P) (q : OrdR Q) (s : Calc.Target P x) (t : Calc.Target Q y) :
    (cmpR P Q (nameR_some p s) (nameR_some q t)).Compares x y :=
  cmpE_spec epsilon_jump (nameAt_spec p s) (nameAt_spec q t)

/-- **The decision on ranked tapes needs only a decision of `RestK`.** -/
def decOrdR (d : DecidablePred RestK) (v : Valid P) (r : Ranked P) : Decidable (OrdR P) :=
  @decidable_of_iff _ _ (cls_joint (lf:=fun P => leafK P || @decide (RestK P) (d P)) fun P v => by
    rw [Bool.or_eq_true,leafK_iff v,@decide_eq_true_iff _ (d P)]
    simp only [or_assoc]) (decCls _ v r)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.gap_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cls_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decOrdK
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdK.low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nameOf_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpK_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.wideZ_split
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.joint_split
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpR_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decOrdR
