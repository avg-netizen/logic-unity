import LogicUnity.CrossRepo.RoadCrossRootEpsZeta
/-!
# CROSS-ROOT: the table from ζ₀ up to ζ_ω is computable; the joined table

* **`zetaOmTab_spec`**: computable, entries allowed, every epsilon number from ζ₀ on and below ζ_ω reached.
* **`tabW_spec`**: joined with `tabV`: a block for every epsilon number below H that is below ζ_ω or at least C.
* `names_tabW`, `named_tabW`: names on the class of the joined table, which contains `NamedC tabV`.
* `op_below_zetaOm`: product and power on names of ordinals below ζ_ω.
* **`namesC_of_zetaOm_gap`**: `NamesC` from a computable table with allowed entries for the epsilon numbers from ζ_ω on and below C. This is a hypothesis; no such table is known here.
-/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.CrossRepo.RoadCrossRoot.Open
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsLow
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen (NamedC WideN BlkA)
open DotCrossRootGapEmit DotCrossRootIterEpsLibrary DotCrossRootIterEpsDigits DotCrossRootIterEpsCompile
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "ζF" => deriv (fun a : O => ε_ a)

@[rcomp] theorem c_feed2 : Computable fun p : ℕ => feed2 p := by comp
@[rcomp] theorem c_reps : Computable fun p : Pat × ℕ => reps p.1 p.2 := by comp
@[rcomp] theorem c_zstep : Computable fun p : ℕ => zstep p := by comp
@[rcomp] theorem c_zblk : Computable fun p : ℕ => zblk p := by comp
@[rcomp] theorem c_spine : Computable fun p : ℕ × ℕ => spine p.1 p.2 := by comp
theorem zetaOmTab_computable : Computable zetaOmTab := by
  have h : Computable fun p : ℕ => zetaOmTab p := by comp
  exact h

/-- **The table from ζ₀ up to ζ_ω**: computable, entries allowed, every epsilon number there reached. -/
theorem zetaOmTab_spec : Computable zetaOmTab ∧ AtomsOk epsStep zetaOmTab ∧
    ∀ a, ζF 0 ≤ ε_ a → ε_ a < ζF ω → ∃ k, Block (zetaOmTab k) (ε_ a) :=
  ⟨zetaOmTab_computable,zetaOmTab_ok epsilon_jump,fun _ => zetaOmTab_all⟩

def tabW : ℕ → Pat := zipTab tabV zetaOmTab
theorem tabW_ok : AtomsOk epsStep tabW := zipTab_ok tabV_ok (zetaOmTab_ok epsilon_jump)
/-- **A computable table for all epsilon numbers below H except those from ζ_ω on and below C.** -/
theorem tabW_spec : Computable tabW ∧ AtomsOk epsStep tabW ∧
    ∀ a, ε_ a < height εF → ε_ a < ζF ω ∨ coreBound ≤ ε_ a → ∃ k, Block (tabW k) (ε_ a) := by
  refine ⟨zipTab_comp tabV_spec.1 zetaOmTab_computable,tabW_ok,fun a hi h => ?_⟩
  have left (h : ε_ a < zeta ∨ coreBound ≤ ε_ a) : ∃ k, Block (tabW k) (ε_ a) := by
    obtain ⟨k,b⟩ := tabV_spec.2.2 a hi h
    exact ⟨2*k,by rw [tabW,zipTab_left]; exact b⟩
  rcases h with h|h
  · rcases lt_or_ge (ε_ a) zeta with l|l
    · exact left (.inl l)
    · obtain ⟨k,b⟩ := zetaOmTab_all l h
      exact ⟨2*k+1,by rw [tabW,zipTab_right]; exact b⟩
  · exact left (.inr h)

theorem cl_below_zetaOm {x : O} (h : x < ζF ω) : Cl tabW x :=
  cl_interval (fun x l e => by
    obtain ⟨a,rfl⟩ := eps_index e
    obtain ⟨k,b⟩ := tabW_spec.2.2 a (l.trans_le (zetaOm_core.trans core_height.le)) (.inl l)
    exact .atom b) h
/-- **Product and power on names below ζ_ω**: all large budgets give one name, and it is right. -/
theorem op_below_zetaOm (o : Op) {i j : CutAddr} {x y : O} (dx : denotesE epsStep i x) (dy : denotesE epsStep j y) (hx : x < ζF ω) (hy : y < ζF ω) :
    ∃ k, Settles (fun f => opR epsStep tabW o f i j) k ∧ denotesE epsStep k (o.ord x y) :=
  opR_settles tabW_ok epsilon_jump o dx dy (cl_below_zetaOm hx) (cl_below_zetaOm hy)

theorem clW {x : O} (h : Cl tabV x) : Cl tabW x := h.mono fun k _ b => .atom (k:=2*k) (by rw [tabW,zipTab_left]; exact b)
theorem blkW {U : Pat} (h : BlkA tabV U) : BlkA tabW U := by
  induction h with
  | leaf h => exact .leaf h
  | mul _ _ a b hx hy u v => exact .mul u v a b (clW hx) (clW hy)
  | pow _ _ a b hx hy l u v => exact .pow u v a b (clW hx) (clW hy) l
  | self _ a hx l u => exact .self u a (clW hx) l
/-- The joined table loses no tape. -/
theorem named_tabW {P : Pat} (h : NamedC tabV P) : NamedC tabW P := h.mono fun _ h => h.imp id fun ⟨U,e,h⟩ => ⟨U,e,blkW h⟩
/-- **Names on the class of the joined table.** -/
theorem names_tabW : Open.Names (NamedC tabW) := GeminiCrossRootNamesBridge.names_namedC_of_computable tabW_spec.1 tabW_ok

/-- **What is left for `NamesC` on this way**: a computable table for the epsilon numbers from ζ_ω on and below C. -/
theorem namesC_of_zetaOm_gap (h : ∃ B : ℕ → Pat, Computable B ∧ AtomsOk epsStep B ∧
    ∀ a, ζF ω ≤ ε_ a → ε_ a < coreBound → ∃ k, Block (B k) (ε_ a)) : NamesC := by
  obtain ⟨B,c,ok,all⟩ := h
  refine namesC_of_zeta_gap ⟨zipTab zetaOmTab B,zipTab_comp zetaOmTab_computable c,zipTab_ok (zetaOmTab_ok epsilon_jump) ok,fun a lo hi => ?_⟩
  rcases lt_or_ge (ε_ a) (ζF ω) with l|l
  · obtain ⟨k,b⟩ := zetaOmTab_all lo l
    exact ⟨2*k,by rw [zipTab_left]; exact b⟩
  · obtain ⟨k,b⟩ := all a l hi
    exact ⟨2*k+1,by rw [zipTab_right]; exact b⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta.zetaOmTab_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta.tabW_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta.op_below_zetaOm
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta.named_tabW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta.names_tabW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsZeta.namesC_of_zetaOm_gap
