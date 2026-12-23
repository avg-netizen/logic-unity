import LogicUnity.CrossRepo.RoadCrossRootPlainRank
import LogicUnity.CrossRepo.RoadCrossRootOpsCone

/-! # The chain and the names of section 4 of the exposition, as worded -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain

open LogicUnity.TrackA
open LogicUnity.CrossRepo.RawCallOrder

variable {P Q : Tape} {i n j k : ℕ} {x y : Ordinal.{0}}

/-! ## As worded -/

/-- The ε-jump at the row number `j`: `(3,4,j,j+1)(0,1,2,j,j+1,j+2)/3`. -/
def epsJump (j : ℕ) : Tape := [([3,4,j,j+1],1),([0,1,2,j,j+1,j+2],3)]

/-- The six rows that lead from one jump to the next; `j` is the row number of the jump, `k` that of the first of the six rows. -/
def sixRows (j k : ℕ) : Tape :=
  [([3,4,j,k,k+1],2),([0,1,2,j,k+1,k+2],3),([3,4,j,k,k+2,k+3],3),([0,1,2,j,k+3,k+4],3),
   ([3,4,j,k+2,k+4,k+5],3),([0,1,2,j,k+5,k+6],3)]

/-- The jumps `J_0, J_1, …` at the row number `j`: `J_0` is the ε-jump, and six rows are appended each time. -/
def jumpRows (j : ℕ) : ℕ → Tape
  | 0 => epsJump j
  | n+1 => jumpRows j n ++ sixRows j (j + (jumpRows j n).length)

/-- The 8 rows of the tape of C: the stem and five further rows. -/
def eight : Tape := two ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3)]

/-- **The chain**: `T_n` is the tape of C followed by `J_(n+1)`. -/
def T (n : ℕ) : Tape := eight ++ jumpRows 9 (n+1)

/-- A move: *cut k* or *call i*. -/
inductive Move
  | cut (k : ℕ)
  | call (i : ℕ)

/-- Cut k keeps the first k rows (at least two, and not all); call i passes to call i. -/
def move (P : Tape) : Move → Option Tape
  | .cut k => if 2 ≤ k ∧ k < P.length then some (P.take k) else none
  | .call i => call P i

/-- The tape reached by a list of moves. -/
def follow : Tape → List Move → Option Tape
  | P, [] => some P
  | P, m::ms => (move P m).bind fun Q => follow Q ms

/-- **Names**: the number `n` with the list `ms` is a name of `x` if x is the rank of the tape reached from `T_n`. -/
def Names (n : ℕ) (ms : List Move) (x : Ordinal.{0}) : Prop := ∃ Q, follow (T n) ms = some Q ∧ PlainRank Q x

/-- `Q` is reached from `P` by calls. -/
inductive Reached (P : Tape) : Tape → Prop
  | refl : Reached P P
  | call {Q R : Tape} {i : ℕ} : Reached P Q → call Q i = some R → Reached P R

/-- **The ordinal H**: the supremum of the ranks of `T_0, T_1, …`. -/
noncomputable def H : Ordinal.{0} := sSup {x | ∃ n, PlainRank (T n) x}

/-! ## Agreement -/

open BOPath.Above.Product PointerCover.Stack in
theorem jumpRows_eq (h : 0 < j) (n : ℕ) : jumpRows j n = lifted BOPath.Above.Product.epsStep n j := by
  have h : j ≠ 0 := by omega
  induction n with
  | zero => simp [jumpRows,epsJump,lifted,BOPath.Above.Product.epsStep,BOGainMultiplication.stub,Raw.nodeRow,h]
  | succ n ih =>
    rw [lifted_succ,jumpRows,ih]
    generalize lifted BOPath.Above.Product.epsStep n = S
    simp [largeRows,capStep,movePosition,BOPath.Above.Product.attach,atBlock,extendBy,arityPair,pairAt,placed,relabel,back,
      readAt,sixRows,Raw.nodeRow,Nat.add_assoc,h]

/-- **The tapes `T_n` are the tapes of the chain.** -/
theorem T_eq (n : ℕ) : T n = family BOPath.Above.Product.epsStep n := by
  rw [T,jumpRows_eq (by decide),PointerCover.Stack.lifted,Function.iterate_succ_apply']
  rfl

open BOPath.Above.Product (epsStep epsilon_jump)
open PointerCover.Stack (ceilingAt stage height ceiling_strict)
open Walk (Step cstep cwalk denotesE CResult)
local notation "εF" => (fun a : Ordinal.{0} => Ordinal.epsilon a)

theorem T_valid (n : ℕ) : Valid (T n) := by
  rw [T_eq]; exact valid_iff.mpr (rootAt epsilon_jump n).1.valid

/-- **The rank of `T_n`** is the first value of `F_(n+1)` above C, in the words of the library. -/
theorem T_rank (n : ℕ) : PlainRank (T n) x ↔ x = ceilingAt (stage εF n) := by
  rw [plainRank_iff (T_valid n),T_eq]
  have r := (rootAt epsilon_jump n).2
  exact ⟨fun h => Raw.hasRankRaw_unique h r,fun h => h ▸ r⟩

/-- **`H` is the height of the library.** -/
theorem H_eq : H = height εF := by
  have e : {x | ∃ n, PlainRank (T n) x} = Set.range fun n => ceilingAt (stage εF n) := by
    ext x; exact exists_congr fun n => (T_rank n).trans eq_comm
  rw [H,e]; rfl

/-- `H` is the supremum of the ranks; the ranks increase, and none of them is `H`. -/
theorem H_lub : IsLUB {x | ∃ n, PlainRank (T n) x} H ∧ ∀ n x, PlainRank (T n) x → x < H := by
  refine ⟨isLUB_csSup ⟨_,0,(T_rank 0).mpr rfl⟩ ⟨height εF,?_⟩,?_⟩
  · rintro x ⟨n,h⟩
    rw [(T_rank n).mp h]; exact (PointerCover.Stack.under_height epsilon_jump n).le
  · intro n x h
    rw [(T_rank n).mp h,H_eq]; exact PointerCover.Stack.under_height epsilon_jump n

/-- The step of the library for a move. -/
def Move.step : Move → Step
  | .cut k => .cut k
  | .call i => .call i

def ofStep : Step → Move
  | .cut k => .cut k
  | .call i => .call i

theorem move_eq (v : RawBLPWellFormed.Valid P) (m : Move) : move P m = cstep P m.step := by
  cases m with
  | cut k => rfl
  | call i => exact call_eq v i

theorem move_valid (v : RawBLPWellFormed.Valid P) {m : Move} (h : move P m = some Q) : RawBLPWellFormed.Valid Q := by
  cases m with
  | call i => exact RawBLPWellFormed.raw_call_valid v ((call_eq v i).symm.trans h)
  | cut k =>
    change (if 2 ≤ k ∧ k < P.length then some (P.take k) else none) = some Q at h
    split at h
    next c =>
      obtain rfl := Option.some.inj h
      refine v.prefix ?_ (List.take_prefix ..)
      exact List.prefix_of_prefix_length_le v.starts (List.take_prefix ..) (by
        rw [List.length_take]; change 2 ≤ _; omega)
    next => cases h

theorem follow_eq : ∀ (ms : List Move) {P : Tape}, RawBLPWellFormed.Valid P →
    follow P ms = cwalk P (ms.map Move.step) ∧ ∀ Q, follow P ms = some Q → RawBLPWellFormed.Valid Q
  | [], P, v => ⟨rfl,fun Q h => Option.some.inj h ▸ v⟩
  | m::ms, P, v => by
    change (move P m).bind _ = (cstep P m.step).bind _ ∧ ∀ Q, (move P m).bind _ = some Q → _
    rw [← move_eq v]
    cases e : move P m with
    | none => exact ⟨rfl,fun Q h => by cases h⟩
    | some R => exact follow_eq ms (move_valid v e)

/-- **The names of the text are the names of the library.** -/
theorem names_eq (n : ℕ) (ms : List Move) (x : Ordinal.{0}) : Names n ms x ↔ denotesE epsStep (n,ms.map Move.step) x := by
  obtain ⟨e,w⟩ := follow_eq ms (valid_iff.mp (T_valid n))
  unfold Names denotesE CResult
  rw [e,T_eq] at *
  exact exists_congr fun Q => and_congr_right fun h => plainRank_iff (valid_iff.mpr (w Q h))

/-- **The ordinals that have a name are exactly those below `H`.** -/
theorem names_iff : (∃ n ms, Names n ms x) ↔ x < H := by
  rw [H_eq,← Compose.named_iff epsilon_jump]
  constructor
  · rintro ⟨n,ms,h⟩; exact ⟨_,(names_eq n ms x).mp h⟩
  · rintro ⟨⟨n,ss⟩,h⟩
    refine ⟨n,ss.map ofStep,(names_eq _ _ _).mpr ?_⟩
    have : (ss.map ofStep).map Move.step = ss := by
      rw [List.map_map]
      exact (List.map_congr_left fun s _ => by cases s <;> rfl).trans (List.map_id ss)
    rwa [this]

/-- **"Reached by calls" is the relation of the library**, from a valid tape. -/
theorem reached_iff (v : Valid P) : Reached P Q ↔ RawLiteralReach.Reaches P Q := by
  have v := valid_iff.mp v
  constructor
  · intro h
    have : RawLiteralReach.Reaches P Q ∧ RawBLPWellFormed.Valid Q := by
      induction h with
      | refl => exact ⟨Relation.ReflTransGen.refl,v⟩
      | call _ e ih =>
        have e' := (call_eq ih.2 _).symm.trans e
        exact ⟨Relation.ReflTransGen.head ⟨_,e'⟩ ih.1,RawBLPWellFormed.raw_call_valid ih.2 e'⟩
    exact this.1
  · intro h
    have : Reached P Q ∧ RawBLPWellFormed.Valid Q := by
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨.refl,v⟩
      | head e _ ih =>
        obtain ⟨i,e⟩ := e
        exact ⟨.call ih.1 ((call_eq ih.2 i).trans e),RawBLPWellFormed.raw_call_valid ih.2 e⟩
    exact this.1

end LogicUnity.CrossRepo.RoadCrossRoot.Plain

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.T_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.H_lub
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.names_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.names_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.reached_iff
