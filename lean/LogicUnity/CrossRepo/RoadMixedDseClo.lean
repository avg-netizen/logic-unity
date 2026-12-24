import LogicUnity.CrossRepo.RoadMixedDseDia

/-!
# Closed sets of critical names: the definition, and what holds without work

A finite set of critical names is closed (`Clo`) if its first four points lie on one orbit and each later pair of neighbours ends
a row whose places are smaller points of the set, with an allowed step. These are exactly the charts of valid tapes (`closed_iff`).
The pattern of a closed set is its complete row diagram, not the tape: `cld`.

* `Clo.copy`: a tuple with the diagram of a closed one is closed. So "closed" is read from the pattern.
* `cld_few`, `cld_typesC`: finitely many patterns of each size, and each determines what its copies look like.
* `cld_not_lies`, `cld_not_types`: 0, 2, 3 lie in no closed set, so `Lies` and `Types` fail.
* `CldLeast`: the question, open here: does each of these patterns have a least copy? Nothing is proved about it.
-/

namespace LogicUnity.CrossRepo.MainBench
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed LogicUnity.CrossRepo.RealizeTapeRecognition
open RealizeRowSolver RawOrderedCopy

set_option autoImplicit false

namespace Dse

theorem asked_of {i n : ℕ} {r : Row × ℕ} (h : RowAt i r) (hi : i + 1 < n) : Asked n r.1 r.2 := by
  obtain ⟨s, -, e, sl, -⟩ := row_split h
  refine ⟨h.increasing, fun a ha => ?_, h.nontrivial, h.step⟩
  rw [e] at ha
  rcases List.mem_append.mp ha with ha | ha
  · have := sl a ha; omega
  · simp at ha; omega

/-- **Copies of closed sets are closed.** -/
theorem Clo.copy {xs ys : List ℕ} (h : Clo xs) (so : ys.Pairwise (· < ·)) (r : SameRows xs ys) : Clo ys := by
  obtain ⟨-, l, b, H⟩ := h
  have bv := (valid_iff_syntax (P := base)).mpr (by decide)
  refine ⟨so, r.1 ▸ l, fun q m => ?_, fun i i3 il => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp m
    have k2 : k < 2 := hk
    have := r.2 _ _ (asked_of (bv.rows k hk) (show k + 1 + 1 < xs.length by omega))
    exact this.symm.trans (b _ m)
  · obtain ⟨q, hq, t⟩ := H i i3 (r.1 ▸ il)
    exact ⟨q, hq, (r.2 _ _ (asked_of hq (r.1 ▸ il))).symm.trans t⟩

/-- **The level of the closed sets.** The patterns are the complete diagrams of closed sets. -/
def cld : Level.{0, 0} := { dia with Copy := fun P w c => Clo P ∧ dia.Copy P w c }

theorem cld_copy {n : ℕ} (x : Fin n → ℕ) {P : List ℕ} (e : P.length = n) :
    cld.Copy P () (x ∘ Fin.cast e) ↔ Clo P ∧ StrictMono x ∧ SameRows P (List.ofFn x) := and_congr_right fun _ => dia_copy x e

theorem cld_closed {P : List ℕ} {c : Fin P.length → ℕ} (h : cld.Copy P () c) : Clo (List.ofFn c) :=
  h.1.copy (List.pairwise_ofFn.mpr fun _ _ l => h.2.1 l) h.2.2

theorem cld_few : cld.Few := by
  intro n
  refine ((dia_few n).union (Set.finite_singleton fun _ => ∅)).subset ?_
  rintro C ⟨P, e, rfl⟩
  by_cases v : Clo P
  · exact .inl ⟨P, e, funext fun _ => Set.ext fun c => ⟨fun h => h.2, fun h => ⟨v, h⟩⟩⟩
  · exact .inr (Set.mem_singleton_iff.mpr (funext fun _ => Set.eq_empty_iff_forall_notMem.mpr fun c hc => v hc.1))

theorem cld_typesC : cld.TypesC := by
  rintro ⟨⟩ P x hx
  refine ⟨P, rfl, hx, ?_⟩
  rintro ⟨⟩ y hy q u
  exact and_congr_right fun _ => dia_same hx.2.1 hy.2.1 (hx.2.2.symm.trans hy.2.2) q u

theorem cld_not_lies : ¬ cld.Lies := by
  intro h
  have sm : StrictMono (![0, 2, 3] : Fin 3 → ℕ) := by decide
  obtain ⟨P, c, s, hc, e, -⟩ := h () 3 (![0, 2, 3] : Fin 3 → ℕ) sm
  have m : ∀ i : Fin 3, (![0, 2, 3] : Fin 3 → ℕ) i ∈ List.ofFn c := fun i => List.mem_ofFn.mpr ⟨s i, (congrFun e i).symm⟩
  obtain ⟨Q, a⟩ := (closed_iff _).mpr (cld_closed hc)
  exact apart a ⟨m 0, m 1, m 2⟩

theorem cld_not_types : ¬ cld.Types := by
  intro h
  have sm : StrictMono (![0, 2, 3] : Fin 3 → ℕ) := by decide
  obtain ⟨P, e, hc, -⟩ := h () 3 (![0, 2, 3] : Fin 3 → ℕ) (by decide) sm
  have l := hc.1.2.1
  have e : P.length = 3 := e
  omega

/-- **Open.** Under total F each diagram of a closed set has a pointwise least copy. -/
def CldLeast : Prop := AppDyadicCritical.Leveled → cld.Least ()

end Dse
end LogicUnity.CrossRepo.MainBench
