import LogicUnity.CrossRepo.RoadCrossRootWqoYrun
import LogicUnity.CrossRepo.RoadCrossRootOpsNew
/-!
# CROSS-ROOT: one class containing `OrdW` and `OrdC`

* `BlkA`: the blocks of `LeafC` and the wide blocks, closed under product, power and self-power. `blkA_iff`: decided on every tape.
* **`OrdA`**: the leaves of `OrdK` and all tapes over such blocks, closed under isolated sums, ω-pointers and unary calls backwards. **`OrdC.toA`, `OrdW.toA`**.
  **`decOrdA`**: decided on valid ranked tapes, by a program that runs.
* **`ordA_ranks`**: the ranks are all ordinals below the height. `ordA_closed`: sum, product, power (existence).
* **`newA_spec`**: `newA` (24 rows) is in the class, and in neither of `OrdC`, `OrdW`.
* `cmpJ`: comparison by terms of `OrdW`, or by `cmpC`. `cmpJ_spec`: every answer is right; `cmpJ_iff`: where it answers.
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
open LogicUnity.CrossRepo.DotCrossRootJunkWord (Clear)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te AtomsOk)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer)
open Joint (JointInput)
namespace Wide
variable {U V P Q : Pat} {x y : O} {n k i : ℕ}

/-! ## Blocks -/

/-- The blocks that are not composed, and the wide blocks. -/
def LeafA (U : Pat) : Prop := LeafC U ∨ WideT U
abbrev BlkA : Pat → Prop := BlkG LeafA

theorem BlkG.mono {L M : Pat → Prop} (h : ∀ U, L U → M U) (b : BlkG L U) : BlkG M U := by
  induction b with
  | leaf l => exact .leaf (h _ l)
  | mul _ _ u v => exact .mul u v
  | pow _ _ l u v => exact .pow u v l
  | self _ l u => exact .self u l
theorem BlkC.toA (h : BlkC U) : BlkA U := BlkG.mono (fun _ => .inl) h

theorem wide_low (h : WideT U) : ∃ x, Block U x ∧ x < height εF := by
  obtain ⟨B,rfl,h⟩ := h
  obtain ⟨e,h⟩ := Option.isSome_iff_exists.mp h
  refine ⟨_,(Bl.reads B h).2,?_⟩
  calc (ω:O)^e.val < ω^(height εF) := (opow_lt_opow_iff_right one_lt_omega0).mpr e.low
    _ = height εF := height_pow

/-- **Every block of the class is a block with a rank below the height.** -/
theorem BlkA.block (h : BlkA U) : ∃ x, Block U x ∧ x < height εF := by
  induction h with
  | leaf h => exact h.elim LeafC.block wide_low
  | mul _ _ u v =>
    obtain ⟨x,a,l⟩ := u
    obtain ⟨y,b,m⟩ := v
    exact ⟨_,a.mul b,height_mul l m⟩
  | pow _ _ n u v =>
    obtain ⟨x,a,l⟩ := u
    obtain ⟨y,b,m⟩ := v
    exact ⟨_,a.opow b (List.length_pos_iff.mpr n),height_opow l m⟩
  | self _ n u =>
    obtain ⟨x,a,l⟩ := u
    exact ⟨_,a.diagonal_rank (List.length_pos_iff.mpr n),height_opow l l⟩

def leafAB (U : Pat) : Bool := leafBF U || (rdF U).isSome
theorem leafAB_iff : leafAB U = true ↔ LeafA U := by
  unfold leafAB LeafA
  rw [Bool.or_eq_true,leafBF_eq,leafCB_iff,wideT_rdF]
def blkAQ (U : Pat) : Bool := blkCB leafAB (U.length+1) U
/-- **Blocks of the class are decided on every tape.** -/
theorem blkA_iff : blkAQ U = true ↔ BlkA U :=
  ⟨blkCB_sound (fun _ => leafAB_iff) _,fun h => blkCB_all (fun _ => leafAB_iff) h _ (Nat.lt_succ_self _)⟩

/-! ## The class -/

def WideA (P : Pat) : Prop := WideK P ∨ ∃ U, P = stem++U ∧ BlkA U
/-- **The common class of `OrdC` and `OrdW`.** -/
abbrev OrdA (P : Pat) : Prop := JointInput WideA P

theorem OrdC.toA (h : OrdC P) : OrdA P := h.mono fun _ h => h.imp id fun ⟨U,e,b⟩ => ⟨U,e,BlkC.toA b⟩
theorem BlkA.ordA (h : BlkA U) : OrdA (stem++U) := .extra h.block.choose_spec.1.root.valid (.inr ⟨U,rfl,h⟩)
theorem OrdW.toA (h : OrdW P) : OrdA P := by
  induction h with
  | block h => exact BlkA.ordA (.leaf (.inr h))
  | clear v c => exact .extra v (.inl (.inr (.inl c)))
  | add _ _ s h u v => exact .add u v s h
  | times _ s h l u => exact .times u s h l
  | back _ v w q => exact .back q v w

def leafA (P : Pat) : Bool := Tool.leafKR Tool.reader P || (decide (P = stem ++ P.drop 3) && blkAQ (P.drop 3))

theorem clsA_iff : Cls leafA P ↔ OrdA P := cls_joint fun P v => by
  unfold leafA WideA
  rw [Bool.or_eq_true,Tool.leafKR_eq,leafK_iff v,Bool.and_eq_true,decide_eq_true_iff,blkA_iff]
  have e : (P = stem ++ P.drop 3 ∧ BlkA (P.drop 3)) ↔ ∃ U, P = stem++U ∧ BlkA U :=
    ⟨fun h => ⟨_,h⟩,fun ⟨U,e,h⟩ => by subst e; exact ⟨rfl,h⟩⟩
  rw [e]
  simp only [or_assoc]

/-- **`OrdA` is decidable on valid ranked tapes.** -/
def decOrdA (v : Valid P) (r : Ranked P) : Decidable (OrdA P) := @decidable_of_iff _ _ clsA_iff (decCls leafA v r)

/-- **Every tape of the class has a rank below the height.** -/
theorem OrdA.low (h : OrdA P) : Joint.Low P := by
  induction h with
  | mixed r => exact OrdK.low (.mixed r)
  | path r => exact OrdK.low (.path r)
  | pure v q => exact OrdK.low (.pure v q)
  | block p => exact OrdK.low (.block p)
  | extra v k =>
    rcases k with k|⟨U,rfl,h⟩
    · exact OrdK.low (.extra v k)
    · obtain ⟨x,b,l⟩ := BlkA.block h
      exact ⟨x,b.rank,l⟩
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

/-- **The ranks of the class** are all ordinals below the height. -/
theorem ordA_ranks : (∃ P, OrdA P ∧ HasRankRaw P x) ↔ x < height εF := by
  constructor
  · rintro ⟨P,h,r⟩
    obtain ⟨y,s,l⟩ := OrdA.low h
    exact hasRankRaw_unique s r ▸ l
  · intro l
    obtain ⟨P,h,r⟩ := ordC_ranks.mpr l
    exact ⟨P,OrdC.toA h,r⟩
theorem ordA_closed (p : OrdA P) (q : OrdA Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    (∃ R, OrdA R ∧ HasRankRaw R (x+y)) ∧ (∃ R, OrdA R ∧ HasRankRaw R (x*y)) ∧ ∃ R, OrdA R ∧ HasRankRaw R (x^y) := by
  have a := ordA_ranks.mp ⟨P,p,hx⟩
  have b := ordA_ranks.mp ⟨Q,q,hy⟩
  exact ⟨ordA_ranks.mpr (height_add a b),ordA_ranks.mpr (height_mul a b),ordA_ranks.mpr (height_opow a b)⟩

/-! ## Comparison, as far as it goes -/

/-- **Comparison of two tapes** by terms of `OrdW`, or as in `cmpC`, with a budget. -/
def cmpJ (A : ℕ → Pat) (f : ℕ) (P Q : Pat) : Option Ordering :=
  ((valWF f P).bind fun s => (valWF f Q).map fun t => Te.cmp s t).orElse fun _ => cmpC A f P Q
theorem cmpJ_spec {A : ℕ → Pat} (ok : AtomsOk epsStep A) {f : ℕ} {o : Ordering} (h : cmpJ A f P Q = some o) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    o.Compares x y := by
  rcases Compose.Tm.orElse_cases h with h|h
  · obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [valWF_eq] at hs ht
    have p := valW_in f hs
    have q := valW_in f ht
    have c := cmpW_spec p q hx hy
    rwa [cmpW,(termW_spec p).unique (valW_sound f hs),(termW_spec q).unique (valW_sound f ht)] at c
  · exact cmpC_spec ok h hx hy
/-- **Where it answers**: both tapes are in `OrdW`, or `cmpC` answers. -/
theorem cmpJ_iff {A : ℕ → Pat} : (∃ f, (cmpJ A f P Q).isSome = true) ↔ (OrdW P ∧ OrdW Q) ∨ ∃ f, (cmpC A f P Q).isSome = true := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨o,h⟩ := Option.isSome_iff_exists.mp h
    rcases Compose.Tm.orElse_cases h with h|h
    · obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨t,ht,_⟩ := Option.map_eq_some_iff.mp h
      rw [valWF_eq] at hs ht
      exact .inl ⟨valW_in f hs,valW_in f ht⟩
    · exact .inr ⟨f,by rw [h]; rfl⟩
  · rintro (⟨p,q⟩|⟨f,h⟩)
    · obtain ⟨N,hN⟩ := p.found
      obtain ⟨M,hM⟩ := q.found
      refine ⟨max N M,orElse_some' ?_⟩
      obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp (hN (max N M) (le_max_left _ _))
      obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (hM (max N M) (le_max_right _ _))
      rw [valWF_eq,hs,ht]; rfl
    · exact ⟨f,orElse_some h⟩

/-! ## A tape in neither class -/

/-- The wide block `stubB` times the cone block `pb epsStep 0`. -/
def newA : Pat := stem ++ product stubB.rows (pb epsStep 0)

theorem stub_ex : ∃ a : At, stubB.ex = some (.at a .z) ∧ a.val = ε_ (coreBound + (ω:O)^(ω:O)) := by
  have e : add oneT (.at .sd .z) = .at .sd .z := by
    obtain ⟨u,v⟩ := add_spec one_spec.1 (nf_atom sd_nf)
    refine Tm.inj _ _ u (nf_atom sd_nf) ?_
    rw [v,one_spec.2,vat,At.val,← core_power]
    refine Ordinal.add_of_omega0_opow_le ?_ le_rfl
    rw [core_power]
    exact one_lt_omega0.trans (om_e0.trans_le e0_core)
  refine ⟨outA none .sd towT,by rw [stubB,Bl.ex,Bl.ex,atom_ex,seed_ex,Option.bind_some,Option.map_some,e]; rfl,?_⟩
  obtain ⟨_,v⟩ := outA_spec (k:=none) trivial sd_nf tow_spec.1 (by rw [tow_spec.2]; exact right_le_opow _ one_lt_omega0)
  rw [v,tow_spec.2]
  change ε_ (offset εF At.sd.val + _) = _
  rw [(idE_spec sd_nf).2,add_assoc,Ordinal.one_add_of_omega0_le (right_le_opow _ one_lt_omega0),show idE .sd = .at .sd .z from rfl,vat,At.val]
theorem stub_wide : WideT stubB.rows := by obtain ⟨a,h,_⟩ := stub_ex; exact ⟨stubB,rfl,by rw [h]; rfl⟩

theorem stub_lt : ε_ (coreBound + (ω:O)^(ω:O)) < Calc.zr εF 1 := by
  rw [← zr_eps]
  refine epsilon_jump.normal.strictMono ?_
  have p := isPrincipal_add_omega0_opow (Calc.zr εF 1)
  rw [zr_pow] at p
  refine p core_lt_zr ?_
  rw [← zr_pow]
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr omega_zr

theorem newA_in : OrdA newA := BlkA.ordA (.mul (.leaf (.inr stub_wide)) (.leaf (.inl (.cone (pb_cone 0)))))
theorem newA_rank : HasRankRaw newA (Calc.zr εF 1) := by
  obtain ⟨a,h,v⟩ := stub_ex
  have b := (Bl.reads _ h).2
  rw [vat] at b
  have r := (b.mul (pb_block epsilon_jump 0)).rank
  have e : (ω:O)^a.val*Calc.zr εF (0+1) = Calc.zr εF 1 := by
    change (ω:O)^a.val*Calc.zr εF 1 = _
    conv_lhs => rw [← zr_pow]
    rw [← opow_add,Ordinal.add_of_omega0_opow_le (by rw [zr_pow,v]; exact stub_lt) (by rw [zr_pow]),zr_pow]
  rw [e] at r; exact r

/-- **`newA` is not in `OrdW`**: its rank is not. -/
theorem newA_outW : ¬ OrdW newA := fun h => zr_outW ⟨_,h,newA_rank⟩

/-- The only cut as a product or a power, if there is one, is after `stubB`; no self-power. -/
def cutS (U : Pat) : Bool := !decide (U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast) && (List.range U.length).all fun i =>
  !(decide (0 < i ∧ i < U.length) && (decide (U = product (U.take i) (unlayer 0 i (U.drop i))) || decide (U = layer 1 (U.take i) (unlayer 1 i (U.drop i))))) ||
    decide (U.take i = stubB.rows)

theorem stub_blk : ¬ BlkC stubB.rows := fun h => stubP_out.2 (BlkC.ordC h)

/-- A block of this rank that is in no chain cone and has only cuts after `stubB` is not in `BlkC`. -/
theorem blk_level (r : HasRankRaw (stem++U) (Calc.zr εF 1)) (p : (endpointQ (tapeFuel (stem++U).length) (stem++U)).isSome = false)
    (s : cutS U = true) : blkQ U = false := by
  have o : ¬ OrdP (stem++U) := by
    refine index_outP (s:=0) (omega0_pos.trans omega_zr) ?_
    rw [add_zero,zr_eps]; exact r
  have l : leafCB U = false := by
    by_contra h
    rcases leafCB_iff.mp (Bool.eq_true_of_not_eq_false h) with t|t|t|t
    · exact o (.block (.tree t))
    · exact o (.block (.asm t))
    · exact (GapT.rank (P:=stem++U) ⟨rfl,t⟩ r).not_gt core_lt_zr
    · have := pathK.mpr t.2
      rw [p] at this; cases this
  unfold cutS at s
  obtain ⟨s1,s2⟩ := Bool.and_eq_true_iff.mp s
  rw [blkQ,blkCB,l,(Bool.not_eq_true' _).mp s1,Bool.false_and,Bool.false_or,Bool.false_or]
  refine Bool.eq_false_iff.mpr fun q => ?_
  obtain ⟨i,m,q⟩ := List.any_eq_true.mp q
  have t := List.all_eq_true.mp s2 i m
  unfold cutC at q
  simp only [Bool.and_eq_true,Bool.or_eq_true] at q
  rcases Bool.or_eq_true_iff.mp t with t|t
  · have t := (Bool.not_eq_true' _).mp t
    rw [q.1.1,Bool.true_and] at t
    obtain ⟨t1,t2⟩ := Bool.or_eq_false_iff.mp t
    rcases q.2 with q|q
    · rw [t1] at q; exact absurd q.1 (by simp)
    · rw [t2] at q; exact absurd q.1 (by simp)
  · have q := q.1.2
    rw [of_decide_eq_true t] at q
    exact stub_blk (blkCB_sound (fun _ => leafCB_iff) _ q)

theorem leafC_level (r : HasRankRaw P (Calc.zr εF 1)) (p : (endF (tapeFuel P.length) P).isSome = false) (s : cutS (P.drop 3) = true) :
    leafC P = false := by
  rw [endF_eq] at p
  unfold leafC
  rw [leaf_level r p,Bool.false_or]
  by_cases e : P = stem ++ P.drop 3
  · rw [blk_level (by rw [← e]; exact r) (by rw [← e]; exact p) s,Bool.and_false]
  · rw [decide_eq_false e]; rfl

/-- The unary child of `newA` (28 rows). -/
def newAc : Pat := (Compose.childOf newA).getD []
theorem newAc_eq : Compose.childOf newA = some newAc := by decide +kernel
theorem newAc_valid : Valid newAc := valid_iff_syntax.mpr (by decide +kernel)
theorem newAc_rank {x : O} (r : HasRankRaw newAc x) : x = Calc.zr εF 1 := by
  have q := hasRankRaw_unique (unary_rank (Compose.childOf_iff.mp newAc_eq) r) newA_rank
  split at q
  · exact absurd (q ▸ lt_add_one x) (fun l => ((level_add l).ne q))
  · exact q
theorem newA_end : (endF (tapeFuel newA.length) newA).isSome = false := by decide +kernel
theorem newAc_end : (endF (tapeFuel newAc.length) newAc).isSome = false := by decide +kernel
theorem newA_cut : cutS (newA.drop 3) = true := by decide +kernel
theorem newAc_cut : cutS (newAc.drop 3) = true := by decide +kernel
theorem newAc_leaf : leafC newAc = false := by
  by_contra h
  have h := Bool.eq_true_of_not_eq_false h
  obtain ⟨x,r,_⟩ := OrdC.low (clsC_iff.mp (.leaf newAc_valid h))
  rw [leafC_level (newAc_rank r ▸ r) newAc_end newAc_cut] at h
  cases h

theorem run_a : omegaB (askB leafC 1) newA = some false := by decide +kernel
theorem run_b : anyT (sumB (askB leafC 1) newA) newA.length = some false := by decide +kernel
theorem run_a' : omegaB (askB leafC 0) newAc = some false := by decide +kernel
theorem run_b' : anyT (sumB (askB leafC 0) newAc) newAc.length = some false := by decide +kernel
theorem run_c' : backB (askB leafC 0) newAc = some false := by decide +kernel
/-- **`newA` is not in `OrdC`.** -/
theorem newA_outC : ¬ OrdC newA := by
  intro h
  refine askB_cls (clsC_iff.mpr h) 2 ?_
  have c : backB (askB leafC 1) newA = some false := by
    unfold backB
    rw [newAc_eq]
    change askB leafC 1 newAc = some false
    rw [askB,if_pos (valid_iff_syntax.mp newAc_valid),if_neg (by rw [newAc_leaf]; exact Bool.false_ne_true),run_a',run_b',run_c']
    rfl
  rw [askB,if_pos (valid_iff_syntax.mp newA_in.valid),if_neg (by rw [leafC_level newA_rank newA_end newA_cut]; exact Bool.false_ne_true),run_a,run_b,c]
  rfl

/-- **The class is larger than the union of `OrdC` and `OrdW`.** -/
theorem newA_spec : (OrdA newA ∧ newA.length = 24) ∧ ¬ OrdC newA ∧ ¬ OrdW newA ∧ HasRankRaw newA (Calc.zr εF 1) ∧
    OrdK (selfT 0) ∧ HasRankRaw (selfT 0) (Calc.zr εF 1) :=
  ⟨⟨newA_in,by decide +kernel⟩,newA_outC,newA_outW,newA_rank,.path (self_reach 0),self_rank⟩

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
