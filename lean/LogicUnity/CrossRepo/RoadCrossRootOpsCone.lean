import LogicUnity.CrossRepo.RoadCrossRootOpsPlace
import LogicUnity.CrossRepo.RoadCrossRootBasesTable
import LogicUnity.CrossRepo.RoadCrossRootBasesExt

/-!
# CROSS-ROOT: one class for `OrdP` and `OrdK`

* `BlkC U`: described trees, assembled blocks, assembled terms, and every linked block `U` with `stem ++ U` in a chain cone; closed under products,
  powers and self-powers. `blkQ_iff`: decided on every tape.
* `OrdC`: the class of the names with all tapes over such blocks. **`OrdP.toC`, `OrdK.toC`**: it contains both classes. **`decOrdC`**: decided on
  valid ranked tapes. `OrdC.low`: every tape has a rank below the height.
* **`ordC_ranks`, `ordK_ranks`**: the ranks of `OrdC`, and those of `OrdK`, are all ordinals below the height. So `OrdC` has no new ranks
  (`ordC_ordK`), and every rank of `OrdP` is a rank of `OrdK` (`rankP_ordK`).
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (named_iff height_eps)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer lay_parts)
open Joint (JointInput)
variable {U V W P Q : Pat} {x y : O} {n k i : ℕ}

/-! ## Blocks -/

/-- `stem ++ U` is reached from a chain root, and all rows have the form of a block. -/
def ConeB (U : Pat) : Prop := Linked U ∧ ∃ n, Reaches (family epsStep n) (stem++U)

theorem ConeB.block (h : ConeB U) : ∃ x, Block U x ∧ x < height εF := by
  obtain ⟨l,n,r⟩ := h
  have R := (rootAt epsilon_jump n).1.reached r
  obtain ⟨x,rk⟩ := R.ranked
  exact ⟨x,⟨l,R,rk⟩,reach_low r rk⟩

/-- The blocks that are not composed. -/
inductive LeafC : Pat → Prop
  | tree {U : Pat} (h : TreeBase U) : LeafC U
  | asm {U : Pat} {x : O} (h : Assembled U x) : LeafC U
  | gap {U : Pat} (h : (gapT U).isSome = true) : LeafC U
  | cone {U : Pat} (h : ConeB U) : LeafC U

/-- Products, powers and self-powers of the blocks of `L`. -/
inductive BlkG (L : Pat → Prop) : Pat → Prop
  | leaf {U : Pat} (h : L U) : BlkG L U
  | mul {U V : Pat} (u : BlkG L U) (v : BlkG L V) : BlkG L (product U V)
  | pow {U V : Pat} (u : BlkG L U) (v : BlkG L V) (l : U ≠ []) : BlkG L (layer 1 U V)
  | self {U : Pat} (u : BlkG L U) (l : U ≠ []) : BlkG L (Calc.ready U)

abbrev BlkC : Pat → Prop := BlkG LeafC

theorem LeafC.ordK (h : LeafC U) : OrdK (stem++U) := by
  cases h with
  | tree h => exact (OrdZ.base h).toK
  | asm h => exact .block h
  | gap h =>
    obtain ⟨A,e⟩ := Option.isSome_iff_exists.mp h
    exact .extra (gapT_reads e).2.root.valid (.inr (.inr ⟨rfl,h⟩))
  | cone h => exact .path h.2.choose_spec

theorem LeafC.block (h : LeafC U) : ∃ x, Block U x ∧ x < height εF := by
  have k := h.ordK
  have b : ∃ x, Block U x := by
    cases h with
    | tree h =>
      obtain ⟨D,e⟩ := Option.isSome_iff_exists.mp ((descT_class U).mpr h)
      exact ⟨_,(descT_sound e).block⟩
    | asm h => exact ⟨_,h.block⟩
    | gap h =>
      obtain ⟨A,e⟩ := Option.isSome_iff_exists.mp h
      exact ⟨_,(gapT_reads e).2⟩
    | cone h => exact ⟨_,h.block.choose_spec.1⟩
  obtain ⟨x,b⟩ := b
  obtain ⟨y,r,l⟩ := k.low
  exact ⟨x,b,hasRankRaw_unique r b.rank ▸ l⟩

theorem height_mul (h : x < height εF) (k : y < height εF) : x*y < height εF := by
  have m := isPrincipal_mul_omega0_opow_opow (height εF)
  rw [height_pow,height_pow] at m
  exact m h k

theorem height_opow (h : x < height εF) (k : y < height εF) : x^y < height εF := by
  calc x^y ≤ ((ω:O)^x)^y := opow_le_opow_left _ (right_le_opow _ one_lt_omega0)
    _ = ω^(x*y) := (opow_mul _ _ _).symm
    _ < ω^(height εF) := (opow_lt_opow_iff_right one_lt_omega0).mpr (height_mul h k)
    _ = height εF := height_pow

/-- **Every block of the class is a block with a rank below the height.** -/
theorem BlkC.block (h : BlkC U) : ∃ x, Block U x ∧ x < height εF := by
  induction h with
  | leaf h => exact h.block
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

theorem BlkM.toC (h : BlkM U) : BlkC U := by
  induction h with
  | tree h => exact .leaf (.tree h)
  | asm h => exact .leaf (.asm h)
  | mul _ _ u v => exact .mul u v
  | pow _ _ l u v => exact .pow u v l
  | self _ l u => exact .self u l

/-! ## The test for blocks -/

def leafCB (U : Pat) : Bool := (descT U).isSome || (asmI U).isSome || (gapT U).isSome ||
  (U.all formOK && (endpointQ (tapeFuel (stem++U).length) (stem++U)).isSome)

theorem leafCB_iff : leafCB U = true ↔ LeafC U := by
  unfold leafCB
  rw [Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true,pathK,asmI_iff,descT_class,List.all_eq_true]
  have q : (∀ r ∈ U, formOK r = true) ↔ Linked U := forall₂_congr fun _ _ => formOK_iff
  rw [q]
  constructor
  · rintro (((h|⟨x,h⟩)|h)|h)
    exacts [.tree h,.asm h,.gap h,.cone h]
  · rintro (h|h|h|h)
    exacts [.inl (.inl (.inl h)),.inl (.inl (.inr ⟨_,h⟩)),.inl (.inr h),.inr h]

/-- One reading as a product or a power, cut at `i`. -/
def cutC (rec : Pat → Bool) (U : Pat) (i : ℕ) : Bool :=
  decide (0 < i ∧ i < U.length) && rec (U.take i) &&
    ((decide (U = product (U.take i) (unlayer 0 i (U.drop i))) && rec (unlayer 0 i (U.drop i))) ||
      (decide (U = layer 1 (U.take i) (unlayer 1 i (U.drop i))) && rec (unlayer 1 i (U.drop i))))

def blkCB (lf : Pat → Bool) : ℕ → Pat → Bool
  | 0, _ => false
  | k+1, U => lf U || (decide (U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast) && blkCB lf k U.dropLast) ||
      (List.range U.length).any (cutC (blkCB lf k) U)

section
variable {L : Pat → Prop} {lf : Pat → Bool} (iff : ∀ U, lf U = true ↔ L U)
include iff

theorem blkCB_sound : ∀ k {U}, blkCB lf k U = true → BlkG L U
  | 0, _, h => by cases h
  | k+1, U, h => by
    unfold blkCB at h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with h|h
      · exact .leaf ((iff U).mp h)
      · obtain ⟨c,h⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨n,e⟩ := of_decide_eq_true c
        rw [e]; exact .self (blkCB_sound k h) n
    · obtain ⟨i,_,h⟩ := List.any_eq_true.mp h
      unfold cutC at h
      rw [Bool.and_eq_true,Bool.and_eq_true] at h
      obtain ⟨⟨c,a⟩,h⟩ := h
      have c := of_decide_eq_true c
      have n : U.take i ≠ [] := by
        intro e
        have := congrArg List.length e
        rw [List.length_take,List.length_nil] at this; omega
      rcases Bool.or_eq_true_iff.mp h with h|h
      · obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp h
        rw [of_decide_eq_true e]; exact .mul (blkCB_sound k a) (blkCB_sound k h)
      · obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp h
        rw [of_decide_eq_true e]; exact .pow (blkCB_sound k a) (blkCB_sound k h) n

theorem blkCB_all (h : BlkG L U) : ∀ k, U.length < k → blkCB lf k U = true := by
  have cut : ∀ (p : ℕ) {V W : Pat}, p = 0 ∨ p = 1 → V ≠ [] → W ≠ [] → (∀ k, V.length < k → blkCB lf k V = true) →
      (∀ k, W.length < k → blkCB lf k W = true) → ∀ k, (layer p V W).length < k → blkCB lf k (layer p V W) = true := by
    rintro p V W hp v w hv hw (_|k) l
    · omega
    have vp := List.length_pos_iff.mpr v
    have wp := List.length_pos_iff.mpr w
    have ln := Compose.Tm.lay_len p V W
    obtain ⟨a,b⟩ := lay_parts p V W
    unfold blkCB
    refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨V.length,List.mem_range.mpr (by omega),?_⟩))
    unfold cutC
    rw [a,decide_eq_true (show 0 < V.length ∧ V.length < (layer p V W).length by omega),hv k (by omega)]
    rcases hp with rfl|rfl
    · rw [b,decide_eq_true (layer_mul : layer 0 V W = product V W),hw k (by omega)]; rfl
    · rw [b,hw k (by omega)]; simp
  induction h with
  | leaf h =>
    rintro (_|k) l
    · omega
    · unfold blkCB; rw [(iff _).mpr h]; rfl
  | @mul V W _ _ u v =>
    rcases eq_or_ne V [] with rfl|a
    · have e : product [] W = W := by
        simp only [product,liftAt,List.nil_append,List.length_nil]
        exact (List.map_congr_left fun r _ => RawTransientClosure.mapRow_zero 4 r).trans (List.map_id _)
      rwa [e]
    rcases eq_or_ne W [] with rfl|b
    · rwa [show product V [] = V by simp [product,liftAt]]
    rw [← layer_mul]; exact cut 0 (.inl rfl) a b u v
  | @pow V W _ _ a u v =>
    rcases eq_or_ne W [] with rfl|b
    · rwa [Compose.Tm.layer_nil]
    exact cut 1 (.inr rfl) a b u v
  | @self V _ a u =>
    rintro (_|k) l
    · omega
    have e : (Calc.ready V).dropLast = V := by simp [Calc.ready]
    unfold blkCB
    rw [e,decide_eq_true (show V ≠ [] ∧ Calc.ready V = Calc.ready V from ⟨a,rfl⟩),
      u k (by simp only [Calc.ready,List.length_append,List.length_singleton] at l; omega)]
    simp
end

def blkQ (U : Pat) : Bool := blkCB leafCB (U.length+1) U
/-- **Blocks of the class are decided on every tape.** -/
theorem blkQ_iff : blkQ U = true ↔ BlkC U :=
  ⟨blkCB_sound (fun _ => leafCB_iff) _,fun h => blkCB_all (fun _ => leafCB_iff) h _ (Nat.lt_succ_self _)⟩

/-! ## The class -/

def WideC (P : Pat) : Prop := WideK P ∨ ∃ U, P = stem++U ∧ BlkC U

/-- **The common class**: the leaves of `OrdK` and all tapes over blocks of `BlkC`, closed under isolated sums, ω-pointers and unary calls backwards. -/
abbrev OrdC (P : Pat) : Prop := JointInput WideC P

theorem OrdK.toC (h : OrdK P) : OrdC P := h.mono fun _ h => .inl h

theorem BlkC.ordC (h : BlkC U) : OrdC (stem++U) :=
  .extra (h.block.choose_spec.1.root.valid) (.inr ⟨U,rfl,h⟩)

theorem OrdP.toC (h : OrdP P) : OrdC P := by
  induction h with
  | block h => exact h.toC.ordC
  | clear v c => exact .extra v (.inl (.inr (.inl c)))
  | add _ _ s h u v => exact .add u v s h
  | times _ s h l u => exact .times u s h l
  | back _ v w q => exact .back q v w

def leafC (P : Pat) : Bool := leafK P || (decide (P = stem ++ P.drop 3) && blkQ (P.drop 3))

theorem clsC_iff : Cls leafC P ↔ OrdC P := cls_joint fun P v => by
  unfold leafC WideC
  rw [Bool.or_eq_true,leafK_iff v,Bool.and_eq_true,decide_eq_true_iff,blkQ_iff]
  have e : (P = stem ++ P.drop 3 ∧ BlkC (P.drop 3)) ↔ ∃ U, P = stem++U ∧ BlkC U :=
    ⟨fun h => ⟨_,h⟩,fun ⟨U,e,h⟩ => by subst e; exact ⟨rfl,h⟩⟩
  rw [e]
  simp only [or_assoc]

/-- **`OrdC` is decidable on valid ranked tapes.** -/
def decOrdC (v : Valid P) (r : Ranked P) : Decidable (OrdC P) := @decidable_of_iff _ _ clsC_iff (decCls leafC v r)

/-- **Every tape of the class has a rank below the height.** -/
theorem OrdC.low (h : OrdC P) : Joint.Low P := by
  induction h with
  | mixed r => exact OrdK.low (.mixed r)
  | path r => exact OrdK.low (.path r)
  | pure v q => exact OrdK.low (.pure v q)
  | block p => exact OrdK.low (.block p)
  | extra v k =>
    rcases k with k|⟨U,rfl,h⟩
    · exact OrdK.low (.extra v k)
    · obtain ⟨x,b,l⟩ := h.block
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

/-! ## The ranks -/

/-- The tape of a name. -/
theorem name_tape {j : CutAddr} (d : denotesE epsStep j x) : ∃ Q, cwalk (family epsStep j.1) j.2 = some Q ∧ OrdK Q ∧ HasRankRaw Q x := by
  obtain ⟨Q,w,r⟩ := d
  exact ⟨Q,w,.path (cwalk_reach (rootAt epsilon_jump j.1).1 w),r⟩

/-- **The ranks of `OrdK` are all ordinals below the height.** -/
theorem ordK_ranks : (∃ P, OrdK P ∧ HasRankRaw P x) ↔ x < height εF := by
  constructor
  · rintro ⟨P,h,r⟩
    obtain ⟨y,s,l⟩ := h.low
    exact hasRankRaw_unique s r ▸ l
  · intro l
    obtain ⟨j,d⟩ := (named_iff epsilon_jump).mpr l
    obtain ⟨Q,_,q⟩ := name_tape d
    exact ⟨Q,q⟩

/-- **The ranks of the common class**: the same. -/
theorem ordC_ranks : (∃ P, OrdC P ∧ HasRankRaw P x) ↔ x < height εF := by
  constructor
  · rintro ⟨P,h,r⟩
    obtain ⟨y,s,l⟩ := h.low
    exact hasRankRaw_unique s r ▸ l
  · intro l
    obtain ⟨P,h,r⟩ := ordK_ranks.mpr l
    exact ⟨P,h.toC,r⟩

/-- **No rank of `OrdC` is new**: `OrdK` has it. -/
theorem ordC_ordK (h : OrdC P) (r : HasRankRaw P x) : ∃ Q, OrdK Q ∧ HasRankRaw Q x := ordK_ranks.mpr (ordC_ranks.mp ⟨P,h,r⟩)

/-- **Every rank of `OrdP` is a rank of `OrdK`**, not conversely (`index_outP`). -/
theorem rankP_ordK (h : RankP x) : ∃ Q, OrdK Q ∧ HasRankRaw Q x := ordK_ranks.mpr (rankP_height h)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decOrdC
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ordC_ranks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdP.toC
