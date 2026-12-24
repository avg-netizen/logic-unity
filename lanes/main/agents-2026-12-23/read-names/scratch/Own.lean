import LogicUnity.CrossRepo.RoadCrossRootMainComp
import LogicUnity.CrossRepo.RoadCrossRootOpsNew
import LogicUnity.CrossRepo.GeminiCrossRootCompareGap
import LogicUnity.CrossRepo.RoadCrossRootPlainMainProof
/-! Second reading of `names_named`, `names_ordK`, `ordK_ranks`. Scratch, no module: the theorems in other words, derived from them. -/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.ReadNames
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RawLiteralReach
open BOPath.Above BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Open
local notation "εF" => (fun a : Ordinal.{0} => ε_ a)
/-- H, the supremum of the ranks of the tapes `T_n` (`Plain.H_lub`). -/
local notation "HH" => PointerCover.Stack.height εF

/-- The moves of the name i lead from the tape `T_n` to the tape Q. -/
def Leads (i : CutAddr) (Q : Pat) : Prop := cwalk (family epsStep i.1) i.2 = some Q

/-- The program itself: try the budgets 0, 1, 2, … and return the first answer. -/
abbrev prog : Pat →. CutAddr := run (nameCl tabS)

/-- **Tapes of the class are valid and have a rank below H**, so the three hypotheses in `NamesBy` are met by themselves there. -/
theorem no_hyp {P : Pat} (h : NamedC tabS P) : Valid P ∧ ∃ x < HH, HasRankRaw P x := by
  obtain ⟨x,r,l⟩ := h.toC.low
  exact ⟨h.valid,x,l,r⟩

/-- **The main theorem in other words.** The program is partial recursive. On every tape P of the class it halts, with moves that lead from some `T_n` to a tape Q of the same rank as P. On any tape at all: if it halts, P is valid and the same holds. -/
theorem mine : Partrec prog ∧ (∀ P, NamedC tabS P → (prog P).Dom) ∧
    ∀ P, ∀ i ∈ prog P, Valid P ∧ ∃ Q, Leads i Q ∧ ∃ x < HH, HasRankRaw P x ∧ HasRankRaw Q x := by
  refine ⟨run_partrec Comp.nameCl_computable,fun P h => ?_,fun P i m => ?_⟩
  · obtain ⟨v,x,l,r⟩ := no_hyp h
    obtain ⟨i,m,_⟩ := named_known P x h v r l
    exact Part.dom_iff_mem.mpr ⟨i,m⟩
  · obtain ⟨_,h⟩ := Nat.rfindOpt_spec m
    obtain ⟨v,x,r,Q,w,q⟩ := nameCl_sound tabS_ok h
    exact ⟨v,Q,w,x,(Compose.named_iff epsilon_jump).mp ⟨i,Q,w,q⟩,r,q⟩

/-- `mine` gives `names_named` back, so nothing was lost. -/
theorem back : Names (NamedC tabS) := by
  obtain ⟨p,h,s⟩ := mine
  refine ⟨prog,p,fun P x k _ r _ => ?_⟩
  obtain ⟨i,m⟩ := Part.dom_iff_mem.mp (h P k)
  obtain ⟨_,Q,w,y,_,a,b⟩ := s P i m
  exact ⟨i,m,Q,w,hasRankRaw_unique a r ▸ b⟩

/-- **Outside the class.** On a tape that is not valid, or has no rank, or a rank from H on, the program runs for ever. -/
theorem silent {P : Pat} (h : ¬ (Valid P ∧ ∃ x < HH, HasRankRaw P x)) : ¬ (prog P).Dom := fun d => by
  obtain ⟨i,m⟩ := Part.dom_iff_mem.mp d
  obtain ⟨v,_,_,x,l,r,_⟩ := mine.2.2 P i m
  exact h ⟨v,x,l,r⟩
/-- It also runs for ever on a valid tape with 19 rows, in `OrdC`, whose rank is below H and is the rank of a tape in `OrdK`. -/
theorem silent_in : ∃ P, Valid P ∧ OrdC P ∧ P.length = 19 ∧ ¬ (prog P).Dom ∧ ∃ x < HH, HasRankRaw P x ∧ ∃ Q, OrdK Q ∧ HasRankRaw Q x := by
  have c := GeminiCrossRootCompareGap.badC_ordC
  obtain ⟨x,r,l⟩ := c.low
  refine ⟨_,c.valid,c,GeminiCrossRootCompareGap.badC_len,fun d => ?_,x,l,r,ordC_ordK c r⟩
  obtain ⟨k,h⟩ := Nat.rfindOpt_dom.mp d
  obtain ⟨i,h⟩ := h
  exact GeminiCrossRootCompareGap.badC_not_hasN ⟨k,by rw [h]; rfl⟩

/-- **`OrdK` lies in the class, and is smaller**: `newT` has a name and is not in `OrdK`. -/
theorem inside : (∀ P, OrdK P → NamedC tabS P) ∧ ∃ P, NamedC tabS P ∧ ¬ OrdK P :=
  ⟨fun _ h => h.named,newT,newT_spec.2.2.2.1,newT_spec.2.1⟩

/-- **`ordK_ranks` comes from the chain alone**: every ordinal below H is the rank of a tape that calls reach from some `T_n`, and these tapes are in `OrdK` by definition. -/
theorem from_chain {x : Ordinal.{0}} : x < HH ↔ ∃ n P, Reaches (family epsStep n) P ∧ HasRankRaw P x := by
  constructor
  · intro l
    obtain ⟨j,Q,w,r⟩ := (Compose.named_iff epsilon_jump).mpr l
    exact ⟨_,Q,cwalk_reach (rootAt epsilon_jump j.1).1 w,r⟩
  · rintro ⟨n,P,w,r⟩
    exact ordK_ranks.mp ⟨P,.path w,r⟩

/-- Tapes are coded as mathlib codes lists of pairs of a list of numbers and a number. -/
example : (inferInstance : Primcodable Pat) = @Primcodable.list (List ℕ × ℕ) (@Primcodable.prod (List ℕ) ℕ Primcodable.list inferInstance) := rfl

/-- The same in plain definitions, as the project has it. -/
example : Plain.PlainMain.NamesKnown := Plain.PlainMain.namesKnown

/-! Two evaluated answers, proved right without the program: the empty rank and the seed. -/
example : Leads (0,[.cut 2]) [([0,1,2],1),([0,1,2,3],1)] := by unfold Leads; decide

#print axioms mine
#print axioms back
#print axioms silent
#print axioms silent_in
#print axioms inside
#print axioms from_chain
#print axioms Comp.names_named
#print axioms Comp.names_ordK
#print axioms ordK_ranks
end LogicUnity.CrossRepo.ReadNames
