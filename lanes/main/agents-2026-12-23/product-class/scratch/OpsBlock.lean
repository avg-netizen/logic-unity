import LogicUnity.CrossRepo.RoadCrossRootOpsArith

/-!
# CROSS-ROOT: blocks closed under products and powers, and their reader

* `BlkM U`: the closure of the rows of described trees and the assembled blocks under `product`, `layer 1` and `ready`.
* `expP k U`: the exponent `e` (a term of `Te Ix`) of the rank ω^e of `U`, by search over all cuts; `expQ U`: at depth `rows+1`.
* **`expP_reads`**: an answer is right, on every tape. **`expQ_iff`**: there is an answer exactly on `BlkM`.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (expo unlayer lay_parts lay_len orElse_cases)
variable {U V W P Q : Pat} {D E : Desc} {x y a b : O} {n k i : ℕ} {A B : Te Ix}

/-! ## The class -/

/-- Blocks built from described trees and assembled blocks by products, powers and self-powers. -/
inductive BlkM : Pat → Prop
  | tree {U : Pat} (h : TreeBase U) : BlkM U
  | asm {U : Pat} {x : O} (h : Assembled U x) : BlkM U
  | mul {U V : Pat} (u : BlkM U) (v : BlkM V) : BlkM (product U V)
  | pow {U V : Pat} (u : BlkM U) (v : BlkM V) (l : U ≠ []) : BlkM (layer 1 U V)
  | self {U : Pat} (u : BlkM U) (l : U ≠ []) : BlkM (Calc.ready U)

/-- `U` is a block of rank ω^(value). -/
def ReadsP (U : Pat) (A : Te Ix) : Prop := Nz A ∧ Block U ((ω:O)^vl A)

theorem ReadsP.unique (h : ReadsP U A) (k : ReadsP U B) : A = B :=
  Te.val_inj h.1 k.1 ((isNormal_opow one_lt_omega0).strictMono.injective (hasRankRaw_unique h.2.rank k.2.rank))

theorem ReadsP.pos (h : ReadsP U A) (l : U ≠ []) : 0 < vl A :=
  positive_exponent h.2 (List.length_pos_iff.mpr l)

theorem ReadsP.mul (p : ReadsP V A) (q : ReadsP W B) : ReadsP (product V W) (Te.add A B) := by
  obtain ⟨a,b⟩ := Te.add_spec p.1 q.1
  refine ⟨a,?_⟩
  rw [vl,b,opow_add]
  exact p.2.mul q.2

theorem ReadsP.power (p : ReadsP V A) (q : ReadsP W B) (l : V ≠ []) : ReadsP (layer 1 V W) (Te.mulPow A B) := by
  obtain ⟨a,b⟩ := Te.mulPow_spec p.1 q.1 (p.pos l)
  refine ⟨a,?_⟩
  rw [vl,b,opow_mul]
  exact p.2.opow q.2 (List.length_pos_iff.mpr l)

theorem ReadsP.self (p : ReadsP V A) (l : V ≠ []) : ReadsP (Calc.ready V) (Te.mulPow A A) := by
  obtain ⟨a,b⟩ := Te.mulPow_spec p.1 p.1 (p.pos l)
  refine ⟨a,?_⟩
  rw [vl,b]
  exact powerBody_block (d:=true) p.2 p.2 (List.length_pos_iff.mpr l) (fun _ => rfl)

/-! ## The reader -/

/-- The term of a described block. -/
def descI (U : Pat) : Option (Te Ix) :=
  match e : descT U with
  | none => none
  | some D => some (.ep ⟨D,(descT_sound e).ok⟩ .z)

theorem descI_reads (h : descI U = some A) : ReadsP U A := by
  unfold descI at h
  split at h
  next => cases h
  next D e =>
    obtain rfl := Option.some.inj h
    refine ⟨atom_nz _,?_⟩
    rw [vl_atom,D.rank_eps]
    exact (descT_sound e).block

theorem descI_iff : (descI U).isSome = true ↔ TreeBase U := by
  rw [← descT_class]
  unfold descI
  split
  next e => rw [e]; rfl
  next D e => exact iff_of_true rfl (by rw [e]; rfl)

/-- The term of an assembled block. -/
def asmI (U : Pat) : Option (Te Ix) := (expo (pathQ (rowsFuel U.length)) (U.length+1) U).map ofTmZ

theorem asmI_reads (h : asmI U = some A) : ReadsP U A := by
  obtain ⟨B,e,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [pathQ_eq] at e
  have r := Compose.Tm.expo_reads (fun h => Compose.Tm.pathLeaf_sound epsilon_jump _ h) _ e
  obtain ⟨p,q⟩ := ofTmZ_spec r.1
  exact ⟨p,by rw [q]; exact r.2⟩

theorem asmI_iff : (asmI U).isSome = true ↔ ∃ x, Assembled U x := by
  rw [asmI,Option.isSome_map,pathQ_eq,expo_iff]

/-- One reading as a product or a power, cut at position `i`. -/
def cutMul (rec : Pat → Option (Te Ix)) (U : Pat) (i : ℕ) : Option (Te Ix) :=
  let V := U.take i
  let R := U.drop i
  let W₀ := unlayer 0 i R
  let W₁ := unlayer 1 i R
  if 0 < i ∧ i < U.length then
    (if U = product V W₀ then (rec V).bind fun A => (rec W₀).map fun B => Te.add A B else none).orElse
      fun _ => if U = layer 1 V W₁ then (rec V).bind fun A => (rec W₁).map fun B => Te.mulPow A B else none
  else none

def selfP (rec : Pat → Option (Te Ix)) (U : Pat) : Option (Te Ix) :=
  if U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast then (rec U.dropLast).map fun A => Te.mulPow A A else none

/-- **The exponent of a block**, to a given depth. -/
def expP : ℕ → Pat → Option (Te Ix)
  | 0, _ => none
  | k+1, U => (((asmI U).orElse fun _ => descI U).orElse fun _ => selfP (expP k) U).orElse
      fun _ => firstSome (cutMul (expP k) U) U.length

/-- At the depth that is always enough. -/
def expQ (U : Pat) : Option (Te Ix) := expP (U.length+1) U

/-! ## An answer is right -/

theorem cutMul_good {rec : Pat → Option (Te Ix)} (r : ∀ {U A}, rec U = some A → ReadsP U A ∧ BlkM U)
    (h : cutMul rec U i = some A) : ReadsP U A ∧ BlkM U := by
  unfold cutMul at h
  dsimp only at h
  split at h
  swap; · cases h
  next lt =>
  have ne : U.take i ≠ [] := by
    intro e
    have := congrArg List.length e
    rw [List.length_take,List.length_nil] at this
    omega
  rcases orElse_cases h with h|h
  · split at h
    next e =>
      obtain ⟨a,p,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b,q,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [e]; exact ⟨(r p).1.mul (r q).1,.mul (r p).2 (r q).2⟩
    next => cases h
  · split at h
    next e =>
      obtain ⟨a,p,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b,q,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [e]; exact ⟨(r p).1.power (r q).1 ne,.pow (r p).2 (r q).2 ne⟩
    next => cases h

theorem expP_good : ∀ k {U A}, expP k U = some A → ReadsP U A ∧ BlkM U
  | 0, _, _, h => by cases h
  | k+1, U, A, h => by
    have ih := @expP_good k
    unfold expP at h
    rcases orElse_cases h with h|h
    · rcases orElse_cases h with h|h
      · rcases orElse_cases h with h|h
        · obtain ⟨x,a⟩ := asmI_iff.mp (by rw [h]; rfl)
          exact ⟨asmI_reads h,.asm a⟩
        · exact ⟨descI_reads h,.tree (descI_iff.mp (by rw [h]; rfl))⟩
      · unfold selfP at h
        split at h
        next e =>
          obtain ⟨a,p,rfl⟩ := Option.map_eq_some_iff.mp h
          rw [e.2]; exact ⟨(ih p).1.self e.1,.self (ih p).2 e.1⟩
        next => cases h
    · obtain ⟨i,h⟩ := firstSome_some h
      exact cutMul_good (fun h => ih h) h

/-- **An answer is the exponent of the rank**, on every tape. -/
theorem expP_reads (h : expP k U = some A) : ReadsP U A := (expP_good k h).1

/-! ## On the class there is an answer -/

/-- Every depth above the number of rows gives an answer. -/
def ExP (U : Pat) : Prop := ∀ k, U.length < k → (expP k U).isSome = true

theorem ExP.cut (l : i < U.length) (h : ∀ k, U.length ≤ k → (cutMul (expP k) U i).isSome = true) : ExP U := by
  rintro (_|k) m
  · omega
  · exact orElse_some (firstSome_hits (h k (by omega)) l)

theorem ExP.mul (h : ExP V) (j : ExP W) : ExP (product V W) := by
  rcases eq_or_ne V [] with rfl|v
  · have e : product [] W = W := by
      simp only [product,liftAt,List.nil_append,List.length_nil]
      exact (List.map_congr_left fun r _ => RawTransientClosure.mapRow_zero 4 r).trans (List.map_id _)
    rwa [e]
  rcases eq_or_ne W [] with rfl|w
  · rwa [show product V [] = V by simp [product,liftAt]]
  have vp := List.length_pos_iff.mpr v
  have wp := List.length_pos_iff.mpr w
  rw [← layer_mul]
  have ln := Compose.Tm.lay_len 0 V W
  obtain ⟨p,q⟩ := Compose.Tm.lay_parts 0 V W
  refine .cut (i:=V.length) (by omega) fun k l => ?_
  unfold cutMul
  dsimp only
  rw [if_pos ⟨vp,by omega⟩,p,q]
  refine orElse_some' ?_
  rw [if_pos layer_mul]
  obtain ⟨A,ha⟩ := Option.isSome_iff_exists.mp (h k (by omega))
  obtain ⟨B,hb⟩ := Option.isSome_iff_exists.mp (j k (by omega))
  rw [ha,hb]; rfl

theorem ExP.power (h : ExP V) (j : ExP W) (v : V ≠ []) : ExP (layer 1 V W) := by
  rcases eq_or_ne W [] with rfl|w
  · rwa [Compose.Tm.layer_nil]
  have vp := List.length_pos_iff.mpr v
  have wp := List.length_pos_iff.mpr w
  have ln := Compose.Tm.lay_len 1 V W
  obtain ⟨p,q⟩ := Compose.Tm.lay_parts 1 V W
  refine .cut (i:=V.length) (by omega) fun k l => ?_
  unfold cutMul
  dsimp only
  rw [if_pos ⟨vp,by omega⟩,p,q]
  refine orElse_some ?_
  rw [if_pos rfl]
  obtain ⟨A,ha⟩ := Option.isSome_iff_exists.mp (h k (by omega))
  obtain ⟨B,hb⟩ := Option.isSome_iff_exists.mp (j k (by omega))
  rw [ha,hb]; rfl

theorem ExP.self (h : ExP V) (v : V ≠ []) : ExP (Calc.ready V) := by
  rintro (_|k) l
  · omega
  refine orElse_some' (orElse_some ?_)
  have e : (Calc.ready V).dropLast = V := by simp [Calc.ready]
  rw [selfP,e,if_pos ⟨v,rfl⟩,Option.isSome_map]
  exact h k (by simp only [Calc.ready,List.length_append,List.length_singleton] at l; omega)

theorem BlkM.ex (h : BlkM U) : ExP U := by
  induction h with
  | tree h =>
    rintro (_|k) l
    · omega
    · exact orElse_some' (orElse_some' (orElse_some (descI_iff.mpr h)))
  | asm h =>
    rintro (_|k) l
    · omega
    · exact orElse_some' (orElse_some' (orElse_some' (asmI_iff.mpr ⟨_,h⟩)))
  | mul _ _ u v => exact u.mul v
  | pow _ _ l u v => exact u.power v l
  | self _ l u => exact u.self l

/-- **The reader answers exactly on the class.** -/
theorem expQ_iff : (expQ U).isSome = true ↔ BlkM U := by
  refine ⟨fun h => ?_,fun h => h.ex _ (Nat.lt_succ_self _)⟩
  obtain ⟨A,h⟩ := Option.isSome_iff_exists.mp h
  exact (expP_good _ h).2

theorem expQ_reads (h : expQ U = some A) : ReadsP U A := expP_reads h

/-- An answer at any depth is the answer of `expQ`. -/
theorem expQ_eq (h : expP k U = some A) : expQ U = some A := by
  obtain ⟨B,e⟩ := Option.isSome_iff_exists.mp (expQ_iff.mpr (expP_good k h).2)
  rw [e,(expP_reads h).unique (expP_reads e)]

/-- **Blocks of the class are decidable**, without a hypothesis on the tape. -/
def decBlkM (U : Pat) : Decidable (BlkM U) := decidable_of_iff _ expQ_iff

theorem BlkM.reads (h : BlkM U) : ∃ A, ReadsP U A := by
  obtain ⟨A,e⟩ := Option.isSome_iff_exists.mp (expQ_iff.mpr h)
  exact ⟨A,expP_reads e⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.expQ_iff
