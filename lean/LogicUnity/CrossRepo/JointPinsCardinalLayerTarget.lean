import LogicUnity.CrossRepo.JointPinsCardinalLayerRead

/-!
# Target evaluation in every gap

A family may vary its parameters arbitrarily with the first
coordinate, keeping the probe and sign fixed. Every such test agrees
almost everywhere with one obtained from a pair of parameter vectors
in the iterate. Reading it at the gap point is precisely target truth.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Traces.Layer

variable {T U : Test Ω} {n : ℕ} {z : IterUlt M}

theorem same (h : {a | T a = U a} ∈ M.U) (n : ℕ) (z : I) :
    Reads M n T z ↔ Reads M n U z := by
  induction n generalizing z with
  | zero =>
    rw [Reads,Reads]
    constructor <;> intro v <;>
      refine Filter.mem_of_superset (M.U.inter_mem v h) ?_
    · rintro a ⟨⟨b,e,w⟩,k⟩
      exact ⟨b,e,(show T a = U a from k) ▸ w⟩
    rintro a ⟨⟨b,e,w⟩,k⟩
    exact ⟨b,e,(show U a = T a from Eq.symm k) ▸ w⟩
  | succ n ih =>
    simp only [Reads,ih]

theorem target (P : Probe) (p : Prop) (x y : ℕ → I) (b : z < s (n+1)) :
    (p ↔ truth P z (Direct.advance M n ∘ x) (Direct.advance M n ∘ y)) ↔
      Reads M n (profile P p x y) z := by
  induction n generalizing z with
  | zero =>
    obtain ⟨f,rfl⟩ := below_unary b
    have j : Direct.advance M 0 = id := funext (shift_id M)
    rw [reads_zero,j,Function.id_comp,Function.id_comp]
    apply transfer
    refine Filter.mem_of_superset (M.U.inter_mem (slice_truth P (unaryAt M 0 f) x y)
      (unary_slices M f)) ?_
    rintro a ⟨v,t⟩
    change truth _ _ _ _ ↔ truth _ _ _ _ at v
    rw [show slice (unaryAt M 0 f) a = konst M (f a) from t] at v
    exact iff_congr Iff.rfl v
  | succ n ih =>
    have e : Direct.advance M (n+1) = up M ∘ Direct.advance M n := by
      funext r
      rw [Function.comp_apply,up,Direct.advance,Direct.advance,←shift_comp]
      rfl
    have g : up M (s (n+1)) = s (n+1+1) := shift_seed _ _ succ_strict _
    rw [←g,lt_up] at b
    rw [e,Function.comp_assoc,Function.comp_assoc,step,Reads]
    constructor <;> intro w <;>
      refine Filter.mem_of_superset (M.U.inter_mem w b) fun _ h => ?_
    · exact (ih h.2).mp h.1
    exact (ih h.2).mpr h.1

def Native (M : NormalMeasure Ω) (T : Test Ω) : Prop :=
  ∃ (P : Probe) (p : Prop) (x y : Ω → ℕ → IterUlt M),
    (∀ a, T a = {b | p ↔ truth P (konst M b) (x a) (y a)}) ∧
      {a | T a ∈ M.U} ∈ M.U

theorem vectors (x : Ω → ℕ → I) : ∃ y : ℕ → I, {a | vec y a = x a} ∈ M.U := by
  choose y h using fun i => assemble fun a => x a i
  exact ⟨y,vector_eq _ x h⟩

theorem native (h : Native M T) :
    ∃ (P : Probe) (p : Prop) (x y : ℕ → I),
      (p ↔ truth P (s 1) (kShift M ∘ x) (kShift M ∘ y)) ∧
        {a | profile P p x y a = T a} ∈ M.U := by
  obtain ⟨P,p,X,Y,e,w⟩ := h
  obtain ⟨x,u⟩ := vectors X
  obtain ⟨y,v⟩ := vectors Y
  have q : {a | profile P p x y a = T a} ∈ M.U := by
    refine Filter.mem_of_superset (M.U.inter_mem u v) ?_
    rintro a ⟨l,r⟩
    change profile _ _ _ _ a = _
    rw [profile,e,show vec x a = X a from l,show vec y a = Y a from r]
  refine ⟨P,p,x,y,(source P p x y).mpr ?_,q⟩
  refine Filter.mem_of_superset (M.U.inter_mem q w) fun a t => ?_
  change profile _ _ _ _ a ∈ M.U
  rw [show profile P p x y a = T a from t.1]
  exact t.2

theorem profile_native (P : Probe) (x y : ℕ → I) :
    Native M (profile P (truth P (s 1) (kShift M ∘ x) (kShift M ∘ y)) x y) :=
  ⟨P,_,vec x,vec y,fun _ => rfl,(source P _ x y).mp Iff.rfl⟩

end Traces.Layer

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.same
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.target
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.native
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.profile_native
