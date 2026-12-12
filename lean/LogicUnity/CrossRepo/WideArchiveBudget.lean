import LogicUnity.CrossRepo.WidePacketWord
import LogicUnity.CrossRepo.RawOrdinalCover

/-! A closed archive cell and its active version must
not receive the same potential. Lower tag phases pay
for copying arbitrarily many cells of the same word. -/
namespace LogicUnity.CrossRepo.WideArchiveBudget

open Ordinal Order
open LogicUnity.CrossRepo.WidePacketWord RawOrdinalCover

inductive Mode where
  | opened
  | warmArchive
  | liveX (height : ℕ)
  | xArchive (height : ℕ)
  deriving DecidableEq

def Mode.phase : Mode→ℕ
  | .opened => 0
  | .warmArchive => 1
  | .liveX h => 2*h+2
  | .xArchive h => 2*h+1

structure Cell where
  word : List ℕ
  mode : Mode

noncomputable def Cell.power (C : Cell) : Ordinal.{0} :=
  ω*archiveWeight C.word+C.mode.phase

noncomputable def Cell.charge (C : Cell) : Ordinal.{0} := ω^C.power

noncomputable def tape : List Cell→Ordinal.{0}
  | [] => 0
  | c::cs => c.charge+tape cs

theorem tape_append (A B : List Cell) : tape (A++B)=tape A+tape B := by
  induction A with
  | nil => simp [tape]
  | cons x xs ih => simp [tape,ih,add_assoc]

theorem tape_repeat (c : Cell) (n : ℕ) : tape (List.replicate n c)=c.charge*n := by
  induction n with
  | zero => simp [tape]
  | succ n ih =>
    rw [List.replicate_add,tape_append,ih,Nat.cast_succ,mul_add_one]
    simp [tape,List.replicate_succ]

theorem power_descends {C D : Cell}
    (less : archiveWeight C.word<archiveWeight D.word ∨
      (archiveWeight C.word=archiveWeight D.word ∧ C.mode.phase<D.mode.phase)) :
    C.power<D.power := by
  refine lex_budget_lt (natCast_lt_omega0 _) ?_
  exact less.elim Or.inl (fun ⟨e,h⟩=>Or.inr ⟨e,Nat.cast_lt.mpr h⟩)

theorem charge_descends {C D : Cell} (less : C.power<D.power) :
    C.charge<D.charge := (opow_lt_opow_iff_right one_lt_omega0).mpr less

theorem replace_last (P : List Cell) {C D : Cell} (less : C.power<D.power) :
    tape (P++[C])<tape (P++[D]) := by
  simp only [tape_append,tape,add_zero]
  exact add_lt_add_right (charge_descends less) _

theorem replace_by_copies (P : List Cell) (n : ℕ) {A C D : Cell}
    (ac : C.power<A.power) (ad : A.power<D.power) :
    tape ((P++List.replicate n A)++[C])<tape (P++[D]) := by
  simp only [tape_append,tape_repeat,tape,add_zero,add_assoc]
  exact add_lt_add_right
    (opow_mul_add_lt_opow (natCast_lt_omega0 n) (charge_descends ac) ad) _

theorem cold_E (P : List Cell) (w : List ℕ) (n : ℕ) :
    tape ((P++List.replicate n ⟨w,.warmArchive⟩)++[⟨w,.opened⟩])<
    tape (P++[⟨w,.liveX 0⟩]) := by
  apply replace_by_copies <;> apply power_descends <;> right <;> constructor <;> simp [Mode.phase]

theorem X_E (P : List Cell) (w : List ℕ) (h n : ℕ) :
    tape ((P++List.replicate n ⟨w,.xArchive (h+1)⟩)++[⟨w,.liveX h⟩])<
    tape (P++[⟨w,.liveX (h+1)⟩]) := by
  apply replace_by_copies <;> apply power_descends <;> right <;> constructor
  all_goals simp [Mode.phase] <;> omega

theorem wake_warm (P : List Cell) (w : List ℕ) :
    tape (P++[⟨w,.opened⟩])<tape (P++[⟨w,.warmArchive⟩]) := by
  apply replace_last
  exact power_descends (Or.inr ⟨rfl,by simp [Mode.phase]⟩)

theorem wake_X (P : List Cell) (w : List ℕ) (h : ℕ) :
    tape (P++[⟨w,.liveX h⟩])<tape (P++[⟨w,.xArchive (h+1)⟩]) := by
  apply replace_last
  apply power_descends
  right
  simp [Mode.phase]
  omega

theorem lower_word (P : List Cell) (w z : List ℕ) (a b : Mode)
    (small : archiveWeight z<archiveWeight w) :
    tape (P++[⟨z,b⟩])<tape (P++[⟨w,a⟩]) :=
  replace_last P (power_descends (Or.inl small))

theorem pay_link {P Q : List Cell} {a b : ℕ}
    (smaller : tape P<tape Q ∨ (tape P=tape Q ∧ a<b)) :
    ω*tape P+(a:Ordinal)<ω*tape Q+(b:Ordinal) :=
  lex_budget_lt (natCast_lt_omega0 a) (smaller.elim Or.inl (fun ⟨e,h⟩=>Or.inr ⟨e,Nat.cast_lt.mpr h⟩))

end LogicUnity.CrossRepo.WideArchiveBudget

#print axioms LogicUnity.CrossRepo.WideArchiveBudget.cold_E
#print axioms LogicUnity.CrossRepo.WideArchiveBudget.X_E
#print axioms LogicUnity.CrossRepo.WideArchiveBudget.wake_X
#print axioms LogicUnity.CrossRepo.WideArchiveBudget.pay_link
