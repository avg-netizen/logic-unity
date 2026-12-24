import LogicUnity.CrossRepo.RoadCrossRootEpsTabComp
import LogicUnity.CrossRepo.GeminiCrossRootNamesBridge
/-!
# CROSS-ROOT: what the table from C on gives for names

* `tabU`: the standard table `tabS` and the table of `RoadCrossRootEpsTab` together. **`tabU_spec`**: it is computable, its entries are allowed (`AtomsOk`), and it has a block for every epsilon number below `ε_(ε₀)` and for every one from C on and below H.
* **`names_tabU`**: one partial recursive function names the ranks of the tapes in `NamedC tabU`. This class contains `NamedC tabS` (`named_more`).
* `gap_leaf`: the epsilon numbers from `ε_(ε₀)` on and below C are ranks of leaves of `OrdC`, so they cannot be left out.
* **`namesC_of_gap`**: a computable table, with allowed entries, for the epsilon numbers from `ε_(ε₀)` on and below C would give `NamesC`. This is a hypothesis; no such table is known here.

The step from a table to names is `GeminiCrossRootNamesBridge.names_namedC_of_computable` and `namesC_of_full_table`.
-/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.CrossRepo.RoadCrossRoot.Open
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen (tabS tabS_ok NamedC WideN BlkA LeafC)
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-- Two tables in turn. -/
def zipTab (A B : ℕ → Pat) (k : ℕ) : Pat := if k%2 = 0 then A (k/2) else B (k/2)
theorem zipTab_left (A B : ℕ → Pat) (k : ℕ) : zipTab A B (2*k) = A k := by
  unfold zipTab; rw [if_pos (by omega),show 2*k/2 = k by omega]
theorem zipTab_right (A B : ℕ → Pat) (k : ℕ) : zipTab A B (2*k+1) = B k := by
  unfold zipTab; rw [if_neg (by omega),show (2*k+1)/2 = k by omega]
theorem zipTab_ok {A B : ℕ → Pat} (a : AtomsOk epsStep A) (b : AtomsOk epsStep B) : AtomsOk epsStep (zipTab A B) := fun k => by
  unfold zipTab; split_ifs; exacts [a _,b _]
theorem zipTab_comp {A B : ℕ → Pat} (a : Computable A) (b : Computable B) : Computable (zipTab A B) := by
  have d : Computable fun k : ℕ => k/2 := (Primrec.nat_div.comp .id (.const 2)).to_comp
  have c : Computable fun k : ℕ => decide (k%2 = 0) := by comp
  exact (Computable.cond c (a.comp d) (b.comp d)).of_eq fun k => by unfold zipTab; by_cases h : k%2 = 0 <;> simp [h]

def tabU : ℕ → Pat := zipTab tabS (aboveCoreTab epsStep)
theorem tabU_ok : AtomsOk epsStep tabU := zipTab_ok tabS_ok (aboveCoreTab_ok epsilon_jump)
theorem tabU_spec : Computable tabU ∧ AtomsOk epsStep tabU ∧
    ∀ a, ε_ a < height εF → ε_ a < ε_ (ε₀) ∨ coreBound ≤ ε_ a → ∃ k, Block (tabU k) (ε_ a) := by
  refine ⟨zipTab_comp tab_computable epsTab_computable,tabU_ok,fun a hi h => ?_⟩
  rcases h with h|h
  · obtain ⟨k,b⟩ := cl_eps (cl_low (S:=epsStep) (T:=epsStep) [] h) (omega0_opow_epsilon a)
    exact ⟨2*k,by rw [tabU,zipTab_left]; exact b⟩
  · obtain ⟨k,b⟩ := epsTab_all.2 a h hi
    exact ⟨2*k+1,by rw [tabU,zipTab_right]; exact b⟩

/-- The epsilon numbers from C on are in the closure, so products and powers of names are computed for them (`opR_settles`). -/
theorem cl_core {a : O} (lo : coreBound ≤ ε_ a) (hi : ε_ a < height εF) : Cl tabU (ε_ a) := by
  obtain ⟨k,b⟩ := tabU_spec.2.2 a hi (.inr lo)
  exact .atom b
theorem cl_more {x : O} (h : Cl tabS x) : Cl tabU x :=
  h.mono fun k _ b => .atom (k:=2*k) (by rw [tabU,zipTab_left]; exact b)
theorem blkA_more {U : Pat} (h : BlkA tabS U) : BlkA tabU U := by
  induction h with
  | leaf h => exact .leaf h
  | mul _ _ a b hx hy u v => exact .mul u v a b (cl_more hx) (cl_more hy)
  | pow _ _ a b hx hy l u v => exact .pow u v a b (cl_more hx) (cl_more hy) l
  | self _ a hx l u => exact .self u a (cl_more hx) l
/-- The larger table loses no tape. -/
theorem named_more {P : Pat} (h : NamedC tabS P) : NamedC tabU P :=
  h.mono fun _ h => h.imp id fun ⟨U,e,h⟩ => ⟨U,e,blkA_more h⟩

/-- **Names on the class of the larger table.** -/
theorem names_tabU : Open.Names (NamedC tabU) := GeminiCrossRootNamesBridge.names_namedC_of_computable tabU_spec.1 tabU_ok

/-- **The gap occurs in the class**: every epsilon number below H, in particular every one from `ε_(ε₀)` on and below C, is the rank of a leaf of `OrdC` (existence, from `eps_block_in_cone`). -/
theorem gap_leaf {a : O} (hi : ε_ a < height εF) : ∃ U, LeafC U ∧ Block U (ε_ a) := by
  obtain ⟨n,U,b,_,r⟩ := GeminiCrossRootEpsBlocks.eps_block_in_cone epsilon_jump (omega0_opow_epsilon a) hi
  exact ⟨U,.cone ⟨b.linked,n,r⟩,b⟩

/-- **What is left for `NamesC` on this way**: a computable table for the epsilon numbers from `ε_(ε₀)` on and below C. (Below ζ_ω there is one now; what is left then: `namesC_of_zetaOm_gap` in `RoadCrossRootEpsZetaNames`.) -/
theorem namesC_of_gap (h : ∃ B : ℕ → Pat, Computable B ∧ AtomsOk epsStep B ∧
    ∀ a, ε_ (ε₀) ≤ ε_ a → ε_ a < coreBound → ∃ k, Block (B k) (ε_ a)) : NamesC := by
  obtain ⟨B,c,ok,all⟩ := h
  refine GeminiCrossRootNamesBridge.namesC_of_full_table ⟨zipTab tabU B,zipTab_comp tabU_spec.1 c,zipTab_ok tabU_ok ok,fun a hi => ?_⟩
  by_cases l : ε_ a < ε_ (ε₀) ∨ coreBound ≤ ε_ a
  · obtain ⟨k,b⟩ := tabU_spec.2.2 a hi l
    exact ⟨2*k,by rw [zipTab_left]; exact b⟩
  · obtain ⟨u,v⟩ := not_or.mp l
    obtain ⟨k,b⟩ := all a (not_lt.mp u) (not_le.mp v)
    exact ⟨2*k+1,by rw [zipTab_right]; exact b⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab.tabU_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab.names_tabU
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab.namesC_of_gap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab.cl_core
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab.named_more
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab.gap_leaf
