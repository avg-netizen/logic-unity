import LogicUnity.CrossRepo.RoadCrossRootPlainOps
import LogicUnity.CrossRepo.RoadCrossRootPlainNames
import LogicUnity.CrossRepo.RoadCrossRootMain

/-! # Assembled blocks (appendix C) and the joint class (section 3) of the exposition, as worded -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain

open LogicUnity.TrackA
open RawBLPWellFormed (raw_call_valid)
open scoped Ordinal
open Ordinal
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen (TreeBase OrdZ askF askF_unique)

private abbrev O := Ordinal.{0}
variable {P Q U V D : Tape} {i j k n : ℕ} {x y z a : O} {K : Tape → Prop}

/-! ## As worded -/

/-- The stem `(0,1,2)(0,1,2,3)(0,1,2,3,4)`. -/
def stem : Tape := two ++ [([0,1,2,3,4],2)]

/-- The block `V` *placed over a, from row k on*: 0,1,2 stay, 3 becomes `a`, and an entry x ≥ 4 becomes x + (k-4). -/
def place (a k : ℕ) (V : Tape) : Tape := V.map fun r => (r.1.map fun x => if x < 3 then x else if x = 3 then a else x + (k-4), r.2)

/-- The number of the first row after `stem ++ U`. -/
def next (U : Tape) : ℕ := (stem ++ U).length + 1

/-- The rows allowed in a block: all entries ≥ 3 and at least l+3 of them, l the step; or 0,1,2 and three entries ≥ 3, with step 3. -/
def BlockRow (r : Row) : Prop :=
  ((∀ x ∈ r.1, x ≥ 3) ∧ r.1.length ≥ r.2+3) ∨ ∃ z, r = ([0,1,2] ++ z,3) ∧ z.length = 3 ∧ ∀ x ∈ z, x ≥ 3

/-- The limit of x, x^x, x^(x^x), …: `z` is the supremum of these numbers. -/
noncomputable def tower (x : O) : ℕ → O
  | 0 => x
  | n+1 => x ^ tower x n

/-- **Assembled blocks** with their ranks. -/
inductive Assembled : Tape → O → Prop
  /-- Basic: every row has the form `(0,1,2,p,j,j+1)/3` with p ≥ 3. -/
  | pointers {U : Tape} {x : O} : (∀ r ∈ U, ∃ p j, p ≥ 3 ∧ r = ([0,1,2,p,j,j+1],3)) → Valid (stem ++ U) → PlainRank (stem ++ U) x → Assembled U x
  /-- Basic: a list of allowed rows whose tape is reached from some `T_n` by calls and has a rank below `ε_(ω^ω)`. -/
  | reached {U : Tape} {x : O} {n : ℕ} : (∀ r ∈ U, BlockRow r) → Reached (T n) (stem ++ U) → PlainRank (stem ++ U) x → x < ε_ (ω^ω) → Assembled U x
  /-- x·y: `V` is placed over 3. -/
  | mul {U V : Tape} {x y : O} : Assembled U x → Assembled V y → Assembled (U ++ place 3 (next U) V) (x*y)
  /-- x^y: `V` is placed over 4. -/
  | pow {U V : Tape} {x y : O} : Assembled U x → Assembled V y → U ≠ [] → Assembled (U ++ place 4 (next U) V) (x^y)
  /-- x^x: the row `(3,4,j,j+1)` is appended. -/
  | self {U : Tape} {x : O} : Assembled U x → U ≠ [] → Assembled (U ++ [([3,4,next U,next U+1],1)]) (x^x)
  /-- The limit of x, x^x, x^(x^x), …: the ε-jump is appended. -/
  | tower {U : Tape} {x z : O} : Assembled U x → U ≠ [] → IsLUB (Set.range (tower x)) z → Assembled (U ++ epsJump (next U)) z
  /-- ε_(a+y): the ε-jump is appended, and `V` is placed over the row number of the jump. -/
  | index {U V : Tape} {a y : O} : Assembled U (ε_ a) → Assembled V y → y < ω^ω →
      Assembled (U ++ epsJump (next U) ++ place (next U) (next U+2) V) (ε_ (a+y))

/-- Rule 2, 3 or 5 leads from `P` to `Q`. -/
def Leads (P Q : Tape) : Prop := (rule P = 2 ∨ rule P = 3 ∨ rule P = 5) ∧ call P 0 = some Q

/-- **The joint class over a class `K` of blocks**: the smallest class of tapes with the five closure properties of the text. -/
inductive Joint (K : Tape → Prop) : Tape → Prop
  /-- It contains the tapes with a block of `K`. -/
  | recursive {U : Tape} : K U → Joint K (stem ++ U)
  /-- It contains the valid tapes for which rule 5 is never used, at any depth of the recursion. -/
  | without5 {P : Tape} : Valid P → (∀ Q, Reached P Q → rule Q ≠ 5) → Joint K P
  /-- It contains the tapes with an assembled block. -/
  | assembled {U : Tape} {x : O} : Assembled U x → Joint K (stem ++ U)
  /-- It is closed under the sum … -/
  | sum {U D : Tape} : Joint K U → Joint K (two ++ D) → Stable U → Isolated D → Joint K (sum U D)
  /-- … and the ω-pointer. -/
  | pointer {D : Tape} : Joint K (two ++ D) → Stable (two ++ D) → Isolated D → D ≠ [] → Joint K (pointer D)
  /-- If `P` is valid, rule 2, 3 or 5 leads from `P` to `Q`, and `Q` is in the class, then `P` is in the class. -/
  | back {P Q : Tape} : Valid P → Leads P Q → Joint K Q → Joint K P

/-! ## Agreement: rows -/

theorem stem_eq : stem = LogicUnity.CrossRepo.BOPath.Above.Product.stem := by decide

theorem next_eq (U : Tape) : next U = BOPath.Above.Product.slot U := by unfold next BOPath.Above.Product.slot; rw [stem_eq]

theorem next_len (U : Tape) : next U = U.length+4 := by simp [next,stem,two]

theorem place_eq (p d : ℕ) (V : Tape) : BOPath.Above.Product.relabel p d V = place (3 + min p d) (d+4) V := by
  unfold BOPath.Above.Product.relabel place
  refine List.map_congr_left fun r _ => ?_
  change (r.1.map _,r.2) = _
  congr 1
  refine List.map_congr_left fun x _ => ?_
  unfold BOPath.Above.Product.jump Raw.sh
  split_ifs <;> omega

theorem product_eq (U V : Tape) : BOPath.Above.Product.product U V = U ++ place 3 (next U) V := by
  unfold BOPath.Above.Product.product
  congr 1
  rw [next_len]
  refine List.map_congr_left fun r _ => ?_
  change (r.1.map _,r.2) = _
  congr 1
  refine List.map_congr_left fun x _ => ?_
  unfold Raw.sh
  split_ifs <;> omega

theorem layer_eq (h : U ≠ []) (V : Tape) : BOPath.Above.Product.layer 1 U V = U ++ place 4 (next U) V := by
  have := List.length_pos_iff.mpr h
  rw [BOPath.Above.Product.layer,place_eq,next_len,show 3 + min 1 U.length = 4 by omega]

theorem epsJump_eq (h : 0 < j) : epsJump j = BOPath.Above.Product.epsStep j := by
  have h : j ≠ 0 := by omega
  simp [epsJump,BOPath.Above.Product.epsStep,BOGainMultiplication.stub,Raw.nodeRow,h]

theorem advance_eq (U : Tape) : BOPath.Above.Product.advance U = U ++ epsJump (next U) := by
  rw [epsJump_eq (by rw [next_len]; omega),next_eq]
  simp [BOPath.Above.Product.advance,BOPath.Above.Product.closeAt,BOPath.Above.Product.epsStep,BOPath.Above.Product.slot_eq,Nat.add_assoc]

theorem ready_eq (U : Tape) : Calc.ready U = U ++ [([3,4,next U,next U+1],1)] := by rw [next_eq]; rfl

theorem index_eq (U V : Tape) : U ++ BOPath.Above.Product.placed BOPath.Above.Product.epsStep V (BOPath.Above.Product.slot U) =
    U ++ epsJump (next U) ++ place (next U) (next U+2) V := by
  have l := next_len U
  rw [← next_eq,BOPath.Above.Product.placed,← epsJump_eq (by omega),place_eq,List.append_assoc]
  congr 3 <;> simp [epsJump] <;> omega

theorem blockRow_iff (r : Row) : BlockRow r ↔ BOPath.Above.Product.Form r := by
  constructor
  · rintro (⟨h,l⟩|⟨z,rfl,l,h⟩)
    · exact .upper ⟨h,l⟩
    · exact .link l h
  · intro h
    cases h with
    | upper h => exact .inl ⟨h.1,h.2⟩
    | link l h => exact .inr ⟨_,rfl,l,h⟩

/-- The first kind of basic block: the pure blocks of the library. -/
theorem pointers_iff (v : RawBLPWellFormed.Valid (stem ++ U)) : (∀ r ∈ U, ∃ p j, p ≥ 3 ∧ r = ([0,1,2,p,j,j+1],3)) ↔
    BOPath.Above.Product.Linked U ∧ RawNodeProjection.Pure (stem ++ U) := by
  constructor
  · intro h
    constructor
    · intro r m
      obtain ⟨p,j,hp,rfl⟩ := h r m
      refine .link (w := [p,j,j+1]) rfl ?_
      obtain ⟨k,hk,e⟩ := List.getElem_of_mem (List.mem_append_right stem m)
      have o := (v.rows k hk).increasing
      rw [e] at o
      have : p < j := by simp [RawOrderedCopy.Increasing] at o; omega
      intro x hx
      simp at hx
      omega
    · unfold RawNodeProjection.Pure RawNodeProjection.skeleton
      rw [List.map_append]
      congr 1
      refine (List.map_congr_left fun r m => ?_).trans (List.map_id U)
      obtain ⟨p,j,hp,rfl⟩ := h r m
      have e : (([0,1,2,p,j,j+1],3) : Row) = Raw.nodeRow p j := by simp [Raw.nodeRow,show p ≠ 0 by omega]
      rw [e]; exact RawNodeProjection.skeletal_node hp
  · rintro ⟨l,q⟩ r m
    have s : RawNodeProjection.skeletal r = r := by
      unfold RawNodeProjection.Pure RawNodeProjection.skeleton at q
      exact List.map_eq_map_iff.mp (q.trans (List.map_id _).symm) r (List.mem_append_right stem m)
    unfold RawNodeProjection.skeletal at s
    dsimp only at s
    have big : 3 ≤ Raw.fromEnd r.1 2 := by
      obtain ⟨k,hk,e⟩ := List.getElem_of_mem (List.mem_append_right stem m)
      cases l r m with
      | upper h => exact RawFrozenSuffixCopy.high_fromEnd h.1 (by omega) (by have := h.2; omega)
      | @link w lw h =>
        obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp lw
        exact h b (by simp)
    split at s
    next c =>
      obtain ⟨c,e⟩ := c.resolve_left (by omega)
      refine ⟨Raw.fromEnd r.1 3,Raw.fromEnd r.1 2,c,?_⟩
      rw [Raw.nodeRow,if_neg (by omega)] at e
      exact e
    next c =>
      exfalso
      have f := l r m
      rw [← s] at f
      generalize Raw.fromEnd r.1 2 = n at f
      cases f with
      | upper h => exact absurd (h.1 0 (by simp [Raw.nodeRow])) (by omega)

theorem tower_sup (h : IsLUB (Set.range (tower x)) z) : z = BOPath.Above.Product.endHeight x := by
  have e : ∀ n, tower x n = (fun y : O => x^y)^[n+1] 1 := by
    intro n
    induction n with
    | zero => simp [tower]
    | succ n ih => rw [tower,ih,← Function.iterate_succ_apply' (fun y : O => x^y)]
  apply h.unique
  rw [BOPath.Above.Product.endHeight,← iSup_iterate_eq_nfp]
  have b : BddAbove (Set.range fun n => (fun y : O => x^y)^[n] 1) := Ordinal.bddAbove_of_small
  constructor
  · rintro _ ⟨n,rfl⟩
    rw [e]; exact le_ciSup b (n+1)
  · intro u hu
    refine ciSup_le' fun n => ?_
    have h1 := hu ⟨n,rfl⟩
    rw [e] at h1
    rcases n with _|n
    · have h0 := hu ⟨0,rfl⟩
      change x ≤ u at h0
      change (1:O) ≤ u
      by_contra c
      have z : u = 0 := Order.lt_one_iff.mp (not_le.mp c)
      subst z
      obtain rfl : x = 0 := le_antisymm h0 zero_le
      have h2 := hu ⟨1,rfl⟩
      rw [tower,tower,opow_zero] at h2
      exact c h2
    · have h2 := hu ⟨n,rfl⟩
      rwa [e] at h2

/-! ## Agreement: assembled blocks -/

theorem limit_eq : (ε_ (ω^ω) : O) = Calc.powerLimit := rfl

theorem reach_valid (h : Reached (T n) Q) : RawBLPWellFormed.Valid Q := by
  have r := (reached_iff (T_valid n)).mp h
  rw [T_eq] at r
  exact ((rootAt BOPath.Above.Product.epsilon_jump n).1.reached r).valid

theorem Assembled.library (h : Assembled U x) : Calc.Assembled U x := by
  induction h with
  | pointers f v r =>
    have w := valid_iff.mp v
    obtain ⟨l,q⟩ := (pointers_iff w).mp f
    rw [plainRank_iff v] at r
    rw [stem_eq] at w q r
    exact .pure l w q r
  | @reached U x n f h r b =>
    have v := reach_valid h
    rw [plainRank_iff (valid_iff.mpr v)] at r
    have h := (reached_iff (T_valid n)).mp h
    rw [T_eq,stem_eq] at h
    rw [stem_eq] at r
    exact .path (fun t m => (blockRow_iff t).mp (f t m)) h r b
  | mul _ _ p q => rw [← product_eq]; exact p.mul q
  | pow _ _ l p q => rw [← layer_eq l]; exact p.pow q (List.length_pos_iff.mpr l)
  | self _ l p => rw [← ready_eq]; exact p.diag (List.length_pos_iff.mpr l)
  | tower _ l s p => rw [tower_sup s,← advance_eq]; exact p.next (List.length_pos_iff.mpr l)
  | index _ _ b p q => rw [← index_eq]; exact p.index q b

theorem tower_lub (x : O) : IsLUB (Set.range (tower x)) (BOPath.Above.Product.endHeight x) := by
  have h : IsLUB (Set.range (tower x)) (sSup (Set.range (tower x))) := isLUB_csSup ⟨_,0,rfl⟩ Ordinal.bddAbove_of_small
  rwa [tower_sup h] at h

/-- **The assembled blocks of the text are those of the library, with the same ranks.** -/
theorem assembled_iff : Assembled U x ↔ Calc.Assembled U x := by
  refine ⟨Assembled.library,fun h => ?_⟩
  replace h := Compose.blk_eps.mpr h
  induction h with
  | @pure U x l v q r =>
    rw [← stem_eq] at v q r
    exact .pointers ((pointers_iff v).mpr ⟨l,q⟩) (valid_iff.mpr v) ((plainRank_iff (valid_iff.mpr v)).mpr r)
  | @path S n U x m l v r b =>
    rw [List.mem_singleton.mp m,← T_eq,← stem_eq] at v
    have h := (reached_iff (T_valid n)).mpr v
    rw [← stem_eq] at r
    exact .reached (fun t m => (blockRow_iff t).mpr (l t m)) h ((plainRank_iff (valid_iff.mpr (reach_valid h))).mpr r) b
  | mul _ _ p q => rw [product_eq]; exact .mul p q
  | pow _ _ l p q =>
    have l := List.length_pos_iff.mp l
    rw [layer_eq l]; exact .pow p q l
  | diag _ l p => rw [ready_eq]; exact .self p (List.length_pos_iff.mp l)
  | next _ l p => rw [advance_eq]; exact .tower p (List.length_pos_iff.mp l) (tower_lub _)
  | index _ _ b p q => rw [index_eq]; exact .index p q b

/-! ## Agreement: the joint class -/

theorem leads_iff (v : RawBLPWellFormed.Valid P) : Leads P Q ↔ Calc.Unary P Q := by
  unfold Leads Calc.Unary
  rw [call_eq v,rule_eq v,RawCallOrder.rawStep]
  cases c : Raw.case P <;> simp [number]

theorem reaches_valid (v : RawBLPWellFormed.Valid P) (h : RawLiteralReach.Reaches P Q) : RawBLPWellFormed.Valid Q := by
  induction h with
  | refl => exact v
  | tail _ r ih => exact ih (by first | exact raw_call_valid v r | (obtain ⟨_,r⟩ := r; exact raw_call_valid v r))

theorem without5_iff (v : Valid P) : (∀ Q, Reached P Q → rule Q ≠ 5) ↔ DotCrossRootJunkWord.Clear P := by
  constructor
  · intro h Q r
    have w := reaches_valid (valid_iff.mp v) r
    have := h Q ((reached_iff v).mpr r)
    rw [rule_eq w] at this
    intro c; exact this (by rw [c]; rfl)
  · intro h Q r
    have r := (reached_iff v).mp r
    have w := reaches_valid (valid_iff.mp v) r
    have := h Q r
    rw [rule_eq w]
    cases c : Raw.case Q <;> simp_all [number]

/-- **The joint class of the text over the recursive class is the class `OrdZ` of the library.** -/
theorem joint_iff : Joint TreeBase P ↔ OrdZ P := by
  constructor
  · intro h
    induction h with
    | recursive h => rw [stem_eq]; exact .base h
    | without5 v h => exact .clear (valid_iff.mp v) ((without5_iff v).mp h)
    | assembled h => rw [stem_eq]; exact .block (assembled_iff.mp h)
    | sum _ _ s i p q => rw [sum_eq]; exact .add p q ((stable_iff (valid_iff.mpr p.valid)).mp s) (isolated_iff.mp i)
    | pointer _ s i l p =>
      rw [pointer_eq]
      exact .times p ((stable_iff (valid_iff.mpr p.valid)).mp s) (isolated_iff.mp i) (List.length_pos_iff.mpr l)
    | back v l _ q => exact .back q (valid_iff.mp v) ((leads_iff (valid_iff.mp v)).mp l)
  · intro h
    induction h with
    | base h => rw [← stem_eq]; exact .recursive h
    | block h => rw [← stem_eq]; exact .assembled (assembled_iff.mpr h)
    | clear v c => exact .without5 (valid_iff.mpr v) ((without5_iff (valid_iff.mpr v)).mpr c)
    | add u v s i p q => rw [← sum_eq]; exact .sum p q ((stable_iff (valid_iff.mpr u.valid)).mpr s) (isolated_iff.mpr i)
    | times u s i l p =>
      rw [← pointer_eq]
      exact .pointer p ((stable_iff (valid_iff.mpr u.valid)).mpr s) (isolated_iff.mpr i) (List.length_pos_iff.mp l)
    | back _ v w q => exact .back (valid_iff.mpr v) ((leads_iff v).mpr w) q

theorem Joint.valid (h : Joint TreeBase P) : Valid P := valid_iff.mpr (joint_iff.mp h).valid

/-- **The program on the joint class, in plain terms.** If `P` is in the class, the search gives one and the same term for all large k, and
the value of this term is the only rank of `P`. -/
theorem joint_answer (h : Joint TreeBase P) : ∃ t N, (∀ k ≥ N, askF k P = some (some t)) ∧ ∀ x, PlainRank P x ↔ x = t.val := by
  have o := joint_iff.mp h
  obtain ⟨u,r⟩ := o.ranked
  obtain ⟨N,e⟩ := Main.ordZ_search_ends o.valid ⟨_,r.rank⟩
  have one : ∀ k ≥ N, ∃ t, askF k P = some (some t) := fun k l => by
    obtain ⟨a,q⟩ := Option.isSome_iff_exists.mp (e k l)
    cases a with
    | none => exact absurd o (Main.ordZ_search_no q)
    | some t => exact ⟨t,q⟩
  obtain ⟨t,q⟩ := one N le_rfl
  have s := (Main.ordZ_search_yes q).2
  refine ⟨t,N,fun k l => ?_,fun x => ?_⟩
  · obtain ⟨t',q'⟩ := one k l
    rw [q',Option.some.inj (askF_unique q' q)]
  · rw [plainRank_iff h.valid]
    exact ⟨fun a => Raw.hasRankRaw_unique a s,fun a => a ▸ s⟩

/-- **Every answer is right**, on every tape and for every k. -/
theorem joint_right {k : ℕ} : (∀ t, askF k P = some (some t) → Joint TreeBase P ∧ ∀ x, PlainRank P x ↔ x = t.val) ∧
    (askF k P = some none → ¬ Joint TreeBase P) := by
  refine ⟨fun t e => ?_,fun e h => Main.ordZ_search_no e (joint_iff.mp h)⟩
  obtain ⟨o,r⟩ := Main.ordZ_search_yes e
  refine ⟨joint_iff.mpr o,fun x => ?_⟩
  rw [plainRank_iff (valid_iff.mpr o.valid)]
  exact ⟨fun a => Raw.hasRankRaw_unique a r,fun a => a ▸ r⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.assembled_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.joint_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.joint_answer
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.joint_right
