import LogicUnity.CrossRepo.RoadWeakBaseRamRed
import LogicUnity.CrossRepo.RoadWeakBaseLopSen

/-!
# WEAK BASE: `phiSent` and `ndSent` give that S + TI has no derivation of the empty sequent, in every model of RCA₀

S + TI (`RoadWeakBaseRamDrv`): number and set variables, set terms {x : A} for A without quantifiers over sets, induction for all formulas, and **transfinite induction for all formulas, along the notations below N, for each notation N
below φ(1,0,0,0)**; with the sequents of a list V as further axioms.
* **`ram_of_phi`, `ram_of_nd`**: if `phiSent` (or `ndSent`) is true in a model of RCA₀, then in this model no `Der V d` has the end sequent 0, for each V with `Val V`.
* `val_nil`, `val_cons`: when V is valid. Examples: `val_num` (the constant n+1 is S of the constant n), `val_tr` (≺ is transitive), `val_irr` (≺ is irreflexive).

Not here: the statement as a sentence of second-order arithmetic, so not yet "RCA₀ derives"; the recursion clauses of ≺ as a list V; that the usual form of the system, with comprehension as axioms, goes into S + TI.
Nothing here says how strong S + TI is.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ram
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Uni RCA0

set_option autoImplicit false

section
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐] {V G : 𝔐.N}
theorem val_nil : Val (0 : 𝔐.N) := fun _ h => absurd h mem_nil
theorem val_cons : Val (cons G V) ↔ (∀ ρ, ∃ X, Mem X G ∧ Tru (ev ρ X)) ∧ Val V := by
  refine ⟨fun h => ⟨h G (by simp), fun H m => h H (by simp [m])⟩, fun ⟨a, b⟩ H m => ?_⟩
  rcases (mem_cons.mp m) with rfl | m; exacts [a, b H m]
/-- The constant for n + 1 is S of the constant for n. -/
theorem val_num (n : 𝔐.N) (h : Val V) : Val (cons (cons (Eq' (cst (n + 1)) (Sc (cst n))) 0) V) :=
  val_cons.mpr ⟨fun ρ => ⟨_, mem_cons.mpr (.inl rfl), by rw [ev_Eq, ev_cst, ev_Sc (ev_cst ρ n), tru_Eq]⟩, h⟩
/-- ≺ is transitive. -/
theorem val_tr (h : Val V) : Val (cons (cons (Nt' (fv 0) (fv 1)) (cons (Nt' (fv 1) (fv (1 + 1))) (cons (Lt' (fv 0) (fv (1 + 1))) 0))) V) := by
  refine val_cons.mpr ⟨fun ρ => ?_, h⟩
  by_cases a : Tru (ev ρ (Nt' (fv 0) (fv 1)))
  · exact ⟨_, by simp, a⟩
  by_cases b : Tru (ev ρ (Nt' (fv 1) (fv (1 + 1))))
  · exact ⟨_, by simp, b⟩
  have a := not_not.mp (mt (tru_Nt (ev_fv ρ _) (ev_fv ρ _)).mpr a)
  have b := not_not.mp (mt (tru_Nt (ev_fv ρ _) (ev_fv ρ _)).mpr b)
  exact ⟨Lt' (fv 0) (fv (1 + 1)), by simp, (tru_Lt (ev_fv ρ _) (ev_fv ρ _)).mpr ⟨a.1, b.2.1, vLt_tr a.2.2 b.2.2⟩⟩
/-- ≺ is irreflexive. -/
theorem val_irr (h : Val V) : Val (cons (cons (Nt' (fv 0) (fv 0)) 0) V) :=
  val_cons.mpr ⟨fun ρ => ⟨_, mem_cons.mpr (.inl rfl), (tru_Nt (ev_fv ρ _) (ev_fv ρ _)).mpr fun c => vLt_irr c.2.2⟩, h⟩
end

/-- **If `phiSent` is true in a model of RCA₀, then in it S + TI has no derivation of the empty sequent**, with any valid sequents as further axioms. -/
theorem ram_of_phi {𝔐 : Model.{0}} [RCA0 𝔐] (w : Syn.Tru 𝔐 phiSent) {V : 𝔐.N} (hV : Val V) : ¬ ∃ d : 𝔐.N, Der V d ∧ need d = 0 := s_of_phi ((tru_phiSent 𝔐).mp w) hV
/-- **The same from `ndSent`**: no sequence of canonical codes descends. -/
theorem ram_of_nd {𝔐 : Model.{0}} [RCA0 𝔐] (w : Syn.Tru 𝔐 ndSent) {V : 𝔐.N} (hV : Val V) : ¬ ∃ d : 𝔐.N, Der V d ∧ need d = 0 := s_of_phi (phi_nd_cod ((dNd.tru_iff 𝔐).mp w)) hV
end LogicUnity.CrossRepo.WeakBase.Ram
