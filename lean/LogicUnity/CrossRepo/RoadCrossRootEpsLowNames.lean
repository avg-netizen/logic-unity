import LogicUnity.CrossRepo.RoadCrossRootEpsLow
/-!
# CROSS-ROOT: the table below ζ₀ is computable; what the joined table gives

* **`zetaTab_computable`**, and `zetaTab_spec`: computable, entries allowed, every epsilon number below ζ₀ reached.
* `tabV`: `tabU` and `zetaTab` together. **`tabV_spec`**: it has a block for every epsilon number below ζ₀ and for every one from C on and below H.
* `names_tabV`: one partial recursive function names the ranks on `NamedC tabV`, which contains `NamedC tabU` (`named_tabV`).
* `cl_below_zeta`: every ordinal below ζ₀ is in the closure of the table, so product and power on names are computed there.
* **`namesC_of_zeta_gap`**: a computable table with allowed entries for the epsilon numbers from ζ₀ on and below C would give `NamesC`. This is a hypothesis; no such table is known here.
-/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsLow
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.CrossRepo.RoadCrossRoot.Open
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen (NamedC WideN BlkA)
open DotCrossRootGapEmit DotCrossRootIterEpsLibrary DotCrossRootIterEpsDigits DotCrossRootIterEpsCompile
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## Computable -/

@[rcomp] theorem c_nameN : Computable fun p : ℕ => nameN p := by comp
@[rcomp] theorem c_lib : Computable fun p : ℕ => lib p := by comp
@[rcomp] theorem c_libName : Computable fun p : ℕ × ℕ => libName p.1 p.2 := by comp
@[rcomp] theorem c_atStage : Computable fun p : ℕ × CutAddr × ℕ => atStage p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_pickStage : Computable fun p : ℕ × CutAddr => pickStage p.1 p.2 := by comp
@[rcomp] theorem c_weightBlock : Computable fun p : Pat => weightBlock p := by comp
@[rcomp] theorem c_weightDigits : Computable fun p : Digits => weightDigits p := by comp
@[rcomp] theorem c_stripDigit : Computable fun p : Pat × Digits => stripDigit p.1 p.2 := by comp
@[rcomp] theorem c_stripAt : Computable fun p : ℕ × Digits => stripAt p.1 p.2 := by comp
@[rcomp] theorem c_emitAt : Computable fun p : ℕ × Digits => emitAt p.1 p.2 := by comp
theorem zetaTab_computable : Computable zetaTab := by
  have h : Computable fun p : ℕ => zetaTab p := by comp
  exact h
/-- **The table below ζ₀**: computable, entries allowed, every epsilon number below ζ₀ reached. -/
theorem zetaTab_spec : Computable zetaTab ∧ AtomsOk epsStep zetaTab ∧ ∀ a, ε_ a < zeta → ∃ k, Block (zetaTab k) (ε_ a) :=
  ⟨zetaTab_computable,zetaTab_ok epsilon_jump,fun _ => zetaTab_all⟩

/-! ## The joined table -/

def tabV : ℕ → Pat := zipTab tabU zetaTab
theorem tabV_ok : AtomsOk epsStep tabV := zipTab_ok tabU_ok (zetaTab_ok epsilon_jump)
/-- **A computable table for all epsilon numbers below H except those from ζ₀ on and below C.** -/
theorem tabV_spec : Computable tabV ∧ AtomsOk epsStep tabV ∧
    ∀ a, ε_ a < height εF → ε_ a < zeta ∨ coreBound ≤ ε_ a → ∃ k, Block (tabV k) (ε_ a) := by
  refine ⟨zipTab_comp tabU_spec.1 zetaTab_computable,tabV_ok,fun a hi h => ?_⟩
  rcases h with h|h
  · obtain ⟨k,b⟩ := zetaTab_all h
    exact ⟨2*k+1,by rw [tabV,zipTab_right]; exact b⟩
  · obtain ⟨k,b⟩ := tabU_spec.2.2 a hi (.inr h)
    exact ⟨2*k,by rw [tabV,zipTab_left]; exact b⟩

/-- Every ordinal below ζ₀ is in the closure of the table. -/
theorem cl_below_zeta {x : O} (h : x < zeta) : Cl tabV x :=
  cl_interval (fun x l e => by
    obtain ⟨a,rfl⟩ := eps_index e
    obtain ⟨k,b⟩ := tabV_spec.2.2 a (l.trans_le (zeta_le_core.trans core_height.le)) (.inl l)
    exact .atom b) h
/-- **Product and power on names below ζ₀**: all large budgets give one name, and it is right. -/
theorem op_below_zeta (o : Op) {i j : CutAddr} {x y : O} (dx : denotesE epsStep i x) (dy : denotesE epsStep j y) (hx : x < zeta) (hy : y < zeta) :
    ∃ k, Settles (fun f => opR epsStep tabV o f i j) k ∧ denotesE epsStep k (o.ord x y) :=
  opR_settles tabV_ok epsilon_jump o dx dy (cl_below_zeta hx) (cl_below_zeta hy)

theorem clV {x : O} (h : Cl tabU x) : Cl tabV x := h.mono fun k _ b => .atom (k:=2*k) (by rw [tabV,zipTab_left]; exact b)
theorem blkV {U : Pat} (h : BlkA tabU U) : BlkA tabV U := by
  induction h with
  | leaf h => exact .leaf h
  | mul _ _ a b hx hy u v => exact .mul u v a b (clV hx) (clV hy)
  | pow _ _ a b hx hy l u v => exact .pow u v a b (clV hx) (clV hy) l
  | self _ a hx l u => exact .self u a (clV hx) l
/-- The joined table loses no tape. -/
theorem named_tabV {P : Pat} (h : NamedC tabU P) : NamedC tabV P := h.mono fun _ h => h.imp id fun ⟨U,e,h⟩ => ⟨U,e,blkV h⟩
/-- **Names on the class of the joined table.** -/
theorem names_tabV : Open.Names (NamedC tabV) := GeminiCrossRootNamesBridge.names_namedC_of_computable tabV_spec.1 tabV_ok

/-- **What is left for `NamesC` on this way**: a computable table for the epsilon numbers from ζ₀ on and below C. (Below ζ_ω there is one now; what is left then: `namesC_of_zetaOm_gap` in `RoadCrossRootEpsZetaNames`.) -/
theorem namesC_of_zeta_gap (h : ∃ B : ℕ → Pat, Computable B ∧ AtomsOk epsStep B ∧
    ∀ a, zeta ≤ ε_ a → ε_ a < coreBound → ∃ k, Block (B k) (ε_ a)) : NamesC := by
  obtain ⟨B,c,ok,all⟩ := h
  refine namesC_of_gap ⟨zipTab zetaTab B,zipTab_comp zetaTab_computable c,zipTab_ok (zetaTab_ok epsilon_jump) ok,fun a _ hi => ?_⟩
  rcases lt_or_ge (ε_ a) zeta with l|l
  · obtain ⟨k,b⟩ := zetaTab_all l
    exact ⟨2*k,by rw [zipTab_left]; exact b⟩
  · obtain ⟨k,b⟩ := all a l hi
    exact ⟨2*k+1,by rw [zipTab_right]; exact b⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsLow

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsLow.zetaTab_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsLow.tabV_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsLow.op_below_zeta
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsLow.named_tabV
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsLow.names_tabV
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsLow.namesC_of_zeta_gap
