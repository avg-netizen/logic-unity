import LogicUnity.CrossRepo.RoadCrossRootMainMeasStrName
import LogicUnity.CrossRepo.RoadCrossRootMainMeasStrSeq
import LogicUnity.CrossRepo.RoadCrossRootMainBenchClosSub

/-!
# The arithmetical cores of the level of closed sets

Every theorem in the section "Cores" has the form: for all finite lists and numbers a check by a primitive recursive program succeeds. No linear order X, no infinite set, no θ occurs.
The programs: `cmp` (comparison of names), `nrm` (normal form), `hs` (sorted closure of a list), `typN` (pattern of a list), `Ax` (the list of conditions), `nmC` (the names of the least copy).

* `core_cmp`: the comparison is a linear order of the normal names.
* `core_cov`: the pattern of the closure of a list satisfies the conditions, and the closure contains the list.
* `core_real`: **a pattern that satisfies the conditions is the pattern of its names.**
* `core_mono`: a list with the pattern D is determined, in an increasing way, by the names at the places of seeds and marks. `core_seed`: at the places of seeds it has seeds.
* `core_least`: the names of D are at most those of any list with the pattern D.
* `core_ren`: the pattern does not change when the seeds are renamed in an increasing way.
* `core_rec`: **the names of D follow the recursion on the places**; the search for a minimum in the definition of `nmC` is not needed.
-/

namespace LogicUnity.CrossRepo.MainBench
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt ren norm norm_dec norm_of_dec)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainMeasClos LogicUnity.CrossRepo.MainMeasClax LogicUnity.CrossRepo.MainMeasShe
open LogicUnity.CrossRepo.MainMeasStr

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- The names of the least copy, as a list. -/
def nmL (D : Dat) : List (Tm ℕ) := (minY D).headD []

/-! ### Lists and copies -/

theorem copy_list (w : List (Tm ℕ)) : CopY reg1 unc1 (typN w) (pts reg1 unc1 w.length w) := by
  refine (isY_iff reg1 unc1 (typN w) w).mp fun f hf hc => ?_
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hf
  exact decide_eq_true_iff.symm

theorem list_copy {D : Dat} {w : List (Tm ℕ)} (e : typN w = D) : CopY reg1 unc1 D (pts reg1 unc1 D.1 w) := by subst e; exact copy_list w

theorem typ_of_copy {D : Dat} (C : Canon D) {w : List (Tm ℕ)} (l : w.length = D.1) (H : CopY reg1 unc1 D (pts reg1 unc1 D.1 w)) : typN w = D := by
  have e := canon_eq reg1 unc1 C H
  rw [typN_eq reg1 unc1, ← pts_ptl]
  refine Eq.trans ?_ e.symm
  rw [l]

theorem nm_len {D : Dat} (A : Ax D) : (nmL D).length = D.1 := len_cndY (List.mem_filter.mp (head_mem ((ax_iff D).mp A))).1

theorem nm_least {D : Dat} (A : Ax D) : CopY reg1 unc1 D (pts reg1 unc1 D.1 (nmL D)) ∧ ∀ d, CopY reg1 unc1 D d → pts reg1 unc1 D.1 (nmL D) ≤ d := by
  obtain ⟨c, k1, k2⟩ := least_good reg1 unc1 good_wf A ((occ_lin reg1 unc1 (X := ℕ) A).mpr (by simp))
  have e : c = pts reg1 unc1 D.1 (nmL D) := ref_nat A k1 k2
  exact e ▸ ⟨k1, k2⟩

theorem not_cmp (a b : Tm ℕ) : cmp a b = false ↔ pt reg1 unc1 b ≤ pt reg1 unc1 a := by
  rw [← Bool.not_eq_true, cmp_iff reg1 unc1]; exact not_lt

/-! ### Cores -/

/-- **The comparison is a linear order** of the names up to normal form. -/
theorem core_cmp (a b c : Tm ℕ) : cmp a a = false ∧ (cmp a b = true → cmp b c = true → cmp a c = true) ∧ (cmp a b = true ∨ cmp b a = true ∨ nrm a = nrm b) := by
  simp only [not_cmp, cmp_iff reg1 unc1, ← pt_eq_iff reg1 unc1]
  exact ⟨le_rfl, fun h h' => h.trans h', (lt_trichotomy _ _).imp_right Or.symm⟩

/-- **Closures satisfy the conditions**, and contain the list. -/
theorem core_cov (v : List (Tm ℕ)) : Ax (typN (hs v)) ∧ ∀ K ∈ v, ∃ M ∈ hs v, nrm M = nrm K := by
  refine ⟨(ax_iff _).mpr ((cp_gen _).mpr ⟨v, rfl⟩), fun K hK => ?_⟩
  obtain ⟨i, e⟩ := hx_cover reg1 unc1 hK
  exact ⟨(hs v)[i], List.getElem_mem _, (pt_eq_iff reg1 unc1 _ _).mp e⟩

/-- **Every pattern that satisfies the conditions is the pattern of its names.** -/
theorem core_real (D : Dat) (A : Ax D) : typN (nmL D) = D := typ_of_copy A.1.canon (nm_len A) (nm_least A).1

/-- **The names are the least ones.** -/
theorem core_least (D : Dat) (A : Ax D) (w : List (Tm ℕ)) (e : typN w = D) (p : ℕ) (hp : p < D.1) : cmp (nmA w p) (nmA (nmL D) p) = false :=
  (not_cmp _ _).mpr ((nm_least A).2 _ (list_copy e) ⟨p, hp⟩)

/-- **A list with a given pattern is determined, in an increasing way, by the places of seeds and marks.** -/
theorem core_mono (D : Dat) (A : Ax D) (v w : List (Tm ℕ)) (e : typN v = D) (e' : typN w = D)
    (H : ∀ p : Fin D.1, SdP D p ∨ Tr D (6, p, p, p) → cmp (nmA w p) (nmA v p) = false) (p : Fin D.1) : cmp (nmA w p) (nmA v p) = false := by
  obtain ⟨F, z, o, Q⟩ := A
  have sd (p : Fin D.1) (s : Sd (fsD D) o p) : SdP D p := ⟨s.1, s.2.1, fun e => s.2.2 (Fin.ext (e.trans Q.o1.symm))⟩
  exact (not_cmp _ _).mpr (le_all reg1 unc1 Q (copy_fs reg1 unc1 F.canon F (list_copy e)).2 (copy_fs reg1 unc1 F.canon F (list_copy e')).2
    (fun p s => (not_cmp _ _).mp (H p (.inl (sd p s)))) (fun p s => (not_cmp _ _).mp (H p (.inr s))) p)

/-- At the places of seeds there are seeds. -/
theorem core_seed (D : Dat) (A : Ax D) (v : List (Tm ℕ)) (e : typN v = D) (p : Fin D.1) (s : SdP D p) : ∃ i, nrm (nmA v p) = [(some i, [])] := by
  obtain ⟨F, z, o, Q⟩ := A
  obtain ⟨i, e⟩ := seeds_of reg1 unc1 Q (copy_fs reg1 unc1 F.canon F (list_copy e)).2 (p := p) ⟨s.1, s.2.1, fun e => s.2.2 (by rw [e]; exact Q.o1)⟩
  exact ⟨i, (pt_eq_iff reg1 unc1 _ _).mp e⟩

/-- **Renaming the seeds keeps the pattern.** -/
theorem core_ren {m : ℕ} (e e' : Fin m → ℕ) (he : StrictMono e) (he' : StrictMono e') (w : List (Tm (Fin m))) :
    typN (w.map fun L => L.map (ren e)) = typN (w.map fun L => L.map (ren e')) := by
  have key (e : Fin m → ℕ) (he : StrictMono e) : typN (w.map fun L => L.map (ren e)) = typ reg1 unc1 (ptl reg1 unc1 w) := by
    have H := canon_eq reg1 unc1 (canon_typ reg1 unc1 _) ((shf_copy reg1 unc1 reg1 unc1 he _ _).mpr (typ_copy reg1 unc1 (ptl reg1 unc1 w)))
    rw [typN_eq reg1 unc1]
    refine Eq.trans ?_ H.symm
    have : ∀ {n m : ℕ} (c : n = m) (x : Fin n → (plus reg1 unc1).Iter ℕ) (y : Fin m → (plus reg1 unc1).Iter ℕ), x = y ∘ Fin.cast c → typ reg1 unc1 x = typ reg1 unc1 y := by
      rintro n _ rfl x y rfl; rfl
    refine this (List.length_map _) _ _ (funext fun a => ?_)
    simp only [ptl, Function.comp, Fin.getElem_fin, List.getElem_map]
    exact (shf_pt reg1 unc1 reg1 unc1 he _).symm
  rw [key e he, key e' he']

theorem le_fin {k : ℕ} {f : Fin k → ℕ} (hf : StrictMono f) : ∀ i (hi : i < k), i ≤ f ⟨i, hi⟩
  | 0, _ => Nat.zero_le _
  | i+1, hi => Nat.succ_le_of_lt ((le_fin hf i (by omega)).trans_lt (hf (Fin.lt_def.mpr (Nat.lt_succ_self i))))

/-- **The names by recursion on the places**: 0; 1; the sum of the names at the last cut; the product at the last factoring, with the number of the mark counted by `nu`;
the seeds numbered in order. -/
theorem core_rec (D : Dat) (F : Fmt D) (z o : Fin D.1) (Q : Axs (fsD D) z o) :
    nrm (nmC D z) = [] ∧ nrm (nmC D o) = [(none, [])] ∧
    (∀ a b p, a ≠ z → (fsD D).N a b p → nrm (nmC D p) = nrm (nmC D a ++ nmC D b)) ∧
    (∀ x m p, (fsD D).P x m p → nrm (nmC D p) = nrm (mulN (nu (fsD D) m.1 - 1) (nmC D x))) ∧
    ∃ i0 : {p // Sd (fsD D) o p} → ℕ, StrictMono i0 ∧ (∀ p, ∀ k < i0 p, ∃ q, i0 q = k) ∧ ∀ p, nrm (nmC D p.1) = [(some (i0 p), [])] := by
  classical
  have A : Ax D := ⟨F, z, o, Q⟩
  let j0 : {p // Sd (fsD D) o p} ≃o Fin (Fintype.card {p // Sd (fsD D) o p}) := (Fintype.orderIsoFinOfCardEq _ rfl).symm
  let i0 (p : {p // Sd (fsD D) o p}) : ℕ := (j0 p).1
  have m0 : StrictMono i0 := fun p q l => j0.strictMono l
  let τ (p : Fin D.1) : Option ℕ := if q : Sd (fsD D) o p then some (i0 ⟨p, q⟩) else none
  have val (p) (s : Sd (fsD D) o p) : τ p = some (i0 ⟨p, s⟩) := dif_pos s
  have hτ : SdM (fsD D) o τ := by
    refine ⟨fun p s => ⟨_, val p s⟩, fun p q i j s t l e e' => ?_⟩
    rw [val p s] at e; rw [val q t] at e'
    rw [← Option.some.inj e, ← Option.some.inj e']; exact m0 l
  have cx := copy_of_fs reg1 unc1 F (rx_strict reg1 unc1 Q τ hτ) (rx_fs reg1 unc1 Q τ hτ)
  have lx (d) (hd : CopY reg1 unc1 (I := ℕ) D d) : rx reg1 unc1 (fsD D) z o τ ≤ d := by
    obtain ⟨md, ed⟩ := copy_fs reg1 unc1 F.canon F hd
    refine rx_least reg1 unc1 Q τ hτ (fun f hf p => ⟨_, val p.1 p.2, ?_⟩) md ed
    have := le_fin (hf.comp j0.symm.strictMono) (j0 p).1 (j0 p).2
    simpa using this
  have E (p : Fin D.1) : pt reg1 unc1 (nmC D p) = rx reg1 unc1 (fsD D) z o τ p := (congrFun (ref_nat A cx lx) p).symm
  refine ⟨?_, ?_, fun a b p ne H => ?_, fun x m p H => ?_, i0, m0, fun p k l => ⟨j0.symm ⟨k, l.trans (j0 p).2⟩, ?_⟩, fun p => ?_⟩
  · exact (pt_eq_iff reg1 unc1 _ []).mp ((E z).trans (rx_z reg1 unc1 Q τ))
  · exact (pt_eq_iff reg1 unc1 _ [(none, [])]).mp ((E o).trans (rx_o reg1 unc1 Q τ))
  · refine (pt_eq_iff reg1 unc1 _ _).mp ?_
    rw [E, rx_cut reg1 unc1 Q τ ne H, ← iadd_pt, E, E]
  · refine (pt_eq_iff reg1 unc1 _ _).mp ?_
    rw [E, rx_fac reg1 unc1 Q τ H, ← imul_name, E]
  · simp [i0]
  · exact (pt_eq_iff reg1 unc1 _ [(some (i0 p), [])]).mp ((E p.1).trans (by rw [rx_seed reg1 unc1 Q τ p.2, val p.1 p.2]))

/-- The programs. -/
theorem core_programs : Primrec typN ∧ Primrec (hs : List (Tm ℕ) → List (Tm ℕ)) ∧ PrimrecPred Ax ∧ Primrec minY ∧ Primrec₂ nmC ∧ Primrec cmpT :=
  ⟨typN_primrec, hs_primrec, ax_primrec, minY_primrec, nmC_primrec, cmpT_primrec⟩

end LogicUnity.CrossRepo.MainBench
