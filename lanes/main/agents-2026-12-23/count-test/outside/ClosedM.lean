import StepsM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The hypothesis `Steps` holds in the last model of a chain** (`BetaModels.chains`), so C_k^∞ is well-ordered in the sense of a family of sets that contains any given set P (`ck_wf`). -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open BMSBounds (theory)
open BMSBounds.RealSubmodel (Family model)
open BMSBounds.ColumnDescent (Bits bits part owns)
open BMSBounds.RelativeChains (Code Next field)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str}

/-- The new top is the same in both models. -/
theorem top_abs {A U : Family M} [TA : Tru (model A)] [HA : Th0 (model A)] [TU : Tru (model U)] [HU : Th0 (model U)] (sub : ∀ X, A.belongs X → U.belongs X) {S : Sr (Num M)} (hS : DnS (M := model A) S) (X d : Num M) :
    topS (M := model U) S (Tp (M := model U) S X) d = topS (M := model A) S (Tp (M := model A) S X) d ∧ DnS (M := model A) (topS (M := model A) S (Tp (M := model A) S X) d) := by
  obtain ⟨Z, hZ, -, -⟩ := code_ex hS (f := fun _ x => x) (p := fun _ x => x = x) (fun _ => Dt.last (Cx.nil (model A))) fun _ => by dn
  have s := u3_dS un_Z
  have a := ut_pa; have b := ut_pb; have me := un_me
  have t : Un₂ fun P q x => Tp (dS (member · P.Z)) (pa q) x := by
    have h1 := s.E; have h2 := s.lt; have h4 := s.R2
    have k : ∀ {S : ∀ P : Pt, Num P.M → Sr (Num P.M)}, U3 S → Un₂ fun P q x => Tp (S P q) (pa q) x := by
      intro S h
      have h1 := h.E; have h2 := h.lt; have h4 := h.R2
      unfold Tp; un
    exact k s
  have u := s.top t b
  have e : dS (M := model U) (fun x => member (M := M) x Z.1) = S := ((dS_ab U _).trans (dS_ab A _).symm).trans hZ
  have qa : pa (M := model U) (Ops.pr (α := Num (model A)) X d) = X := ((pa_ab U _).trans (pa_ab A _).symm).trans (pa_pr (M := model A) X d)
  have qb : pb (M := model U) (Ops.pr (α := Num (model A)) X d) = d := ((pb_ab U _).trans (pb_ab A _).symm).trans (pb_pr (M := model A) X d)
  have g1 := fun x => un_abs₂ (A := A) (U := U) u.E Z ⟨Z.1, sub _ Z.2⟩ rfl (Ops.pr (α := Num (model A)) X d) x
  have g2 := fun x y => un_abs₃ (A := A) (U := U) u.lt Z ⟨Z.1, sub _ Z.2⟩ rfl (Ops.pr (α := Num (model A)) X d) x y
  have g3 := fun x y => un_abs₃ (A := A) (U := U) u.R1 Z ⟨Z.1, sub _ Z.2⟩ rfl (Ops.pr (α := Num (model A)) X d) x y
  have g4 := fun x y => un_abs₃ (A := A) (U := U) u.R2 Z ⟨Z.1, sub _ Z.2⟩ rfl (Ops.pr (α := Num (model A)) X d) x y
  have g5 := fun x => un_abs₂ (A := A) (U := U) u.G Z ⟨Z.1, sub _ Z.2⟩ rfl (Ops.pr (α := Num (model A)) X d) x
  have e' : dS (M := model U) (fun x => member (M := model U) x (⟨Z.1, sub _ Z.2⟩ : Real (model U))) = S := e
  simp only [e', hZ, qa, qb, pa_pr, pb_pr] at g1 g2 g3 g4 g5
  have dn := u.dn ⟨model A, TA, HA, Z⟩ (Ops.pr (α := Num (model A)) X d)
  simp only [hZ, pa_pr, pb_pr] at dn
  refine ⟨?_, dn⟩
  exact (sr_ext' (α := Num M) (funext fun x => propext (g1 x)) (funext fun x => funext fun y => propext (g2 x y)) (funext fun x => funext fun y => propext (g3 x y)) (funext fun x => funext fun y => propext (g4 x y))
    (funext fun x => propext (g5 x))).symm

/-- A code, as a member of a larger model. -/
noncomputable def codOf [Th0 M] {A U : Code M} (m : owns (bits U.name) (bits A.name)) : Cod A.sets U.sets := by
  have h : ∀ i : Num M, ∃ X : Real (model A.sets), bits X.1 = BMSBounds.ColumnDescent.part (bits A.name) i := fun i => by
    have k : field A.sets (BMSBounds.ColumnDescent.part (bits A.name) i) := by rw [A.coded]; exact ⟨i, rfl⟩
    obtain ⟨R, r1, r2⟩ := k; exact ⟨⟨R, r1⟩, r2⟩
  have hU : U.sets.belongs A.name := by
    have k : field U.sets (bits A.name) := by rw [U.coded]; exact m
    obtain ⟨R, r1, r2⟩ := k
    exact Th0.ext _ _ (fun x => Iff.of_eq (congrFun r2 x)) ▸ r1
  exact ⟨⟨A.name, hU⟩, fun i => (h i).choose, fun i x => Iff.of_eq (congrFun (h i).choose_spec x), fun X => by
    have k : owns (bits A.name) (bits X.1) := by rw [← A.coded]; exact ⟨X.1, X.2, rfl⟩
    obtain ⟨i, hi⟩ := k
    exact ⟨i, fun x => Iff.of_eq (congrFun ((h i).choose_spec.trans hi) x)⟩⟩

theorem sub_of [Th0 M] {A U : Code M} (m : owns (bits U.name) (bits A.name)) : ∀ X, A.sets.belongs X → U.sets.belongs X := fun X hX => by
  have k : owns (bits A.name) (bits X) := by rw [← A.coded]; exact ⟨X, hX, rfl⟩
  have k := BMSBounds.RelativeChains.Code.subset m k
  rw [← U.coded] at k
  obtain ⟨R, r1, r2⟩ := k
  exact Th0.ext _ _ (fun x => Iff.of_eq (congrFun r2 x)) ▸ r1

instance inst_aca (A : Code M) : Th0 (model A.sets) := ⟨A.aca⟩
instance inst_tru [Tru M] (A : Code M) : Tru (model A.sets) := tru_model _

/-- **The hypothesis for k steps holds in the last model of a chain of k + 2 models.** -/
theorem steps_chain [Tru M] [Th0 M] {k : ℕ} (f : Fin (k + 2) → Code M) (nx : Next f) (sm : ∀ i j, i < j → Chains.Same 2 (f i).sets (f j).sets) : Steps (model (f (Fin.last (k + 1))).sets) k := by
  refine ⟨fun i S => ∃ (h : i < k + 2) (Z : Real (model (f ⟨i, h⟩).sets)), dS (M := model (f ⟨i, h⟩).sets) (member · Z) = S, ⟨by omega, ?_⟩, fun i hi S X => ?_⟩
  · obtain ⟨Z, hZ, -, -⟩ := code_ex (em_dn (M := model (f ⟨0, by omega⟩).sets)) (f := fun _ x => x) (p := fun _ x => x = x) (fun _ => Dt.last (Cx.nil _)) fun _ => by dn
    exact ⟨Z, hZ⟩
  · rintro ⟨h, Z, rfl⟩ st
    have h' : i + 1 < k + 2 := by omega
    let A := f ⟨i, h⟩
    let A' := f ⟨i + 1, h'⟩
    let U := f (Fin.last (k + 1))
    have m : owns (bits A'.name) (bits A.name) := nx ⟨i, h⟩ h'
    have s1 := sub_of m
    have s2 : ∀ X, A'.sets.belongs X → U.sets.belongs X := by
      by_cases e : i + 1 = k + 1
      · have : (⟨i + 1, h'⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext e
        intro X hX; show (f (Fin.last (k + 1))).sets.belongs X; rw [← this]; exact hX
      · exact sub_of (BMSBounds.RelativeChains.Code.transitive nx _ _ (show (⟨i + 1, h'⟩ : Fin (k + 2)) < Fin.last (k + 1) from by show i + 1 < k + 1; omega))
    let K : Cod A.sets A'.sets := codOf m
    obtain ⟨b, hb⟩ := K.sur Z
    obtain rfl : K.C b = Z := Th0.ext _ _ hb
    obtain ⟨c, C, dc⟩ := chm_ex K s1 s2 (sm ⟨i, h⟩ (Fin.last (k + 1)) (by show i < k + 1; omega)) st
    obtain ⟨d, -, hd⟩ := C.fre (zero _)
    obtain ⟨e1, e2⟩ := top_abs s2 dc.lim X d
    obtain ⟨Y, hY, -, -⟩ := code_ex e2 (f := fun _ x => x) (p := fun _ x => x = x) (fun _ => Dt.last (Cx.nil _)) fun _ => by dn
    exact ⟨c, d, C, hd, h', Y, hY.trans e1.symm⟩

/-- **C_k^∞ is well-ordered in the sense of a family of sets that contains any given set.** M is a model of Π¹₂-CA₀ in which true arithmetic holds. -/
theorem ck_wf (hm : Theory.Models M (theory 2)) [Tru M] (k : ℕ) (P : Real M) : ∃ (C : Family M) (_ : Tru (model C)) (_ : Th0 (model C)), C.belongs P ∧ Steps (model C) k ∧
    ∀ V₀ : Num (model C), CkM V₀ → Ops.ln (Ops.cp 1 V₀) = nm (model C) k → ∀ V, Run (emS (model C)) V₀ V → WfM (frS (emS (model C)) V) := by
  have : Th0 M := Th0.of hm
  obtain ⟨f, h1, h2, h3⟩ := Chains.chains (n := 2) (by decide) hm P k
  have st := steps_chain f h2 h3
  refine ⟨(f (Fin.last (k + 1))).sets, inferInstance, inferInstance, ?_, st, fun V₀ c e V r => ck_wf_M st c e r⟩
  have q := BMSBounds.RelativeChains.Code.contains h2 h1 (Fin.last (k + 1))
  rw [← (f (Fin.last (k + 1))).coded] at q
  obtain ⟨R, r1, r2⟩ := q
  exact Th0.ext _ _ (fun x => Iff.of_eq (congrFun r2 x)) ▸ r1

#print axioms steps_chain
#print axioms ck_wf

end QiOutside
