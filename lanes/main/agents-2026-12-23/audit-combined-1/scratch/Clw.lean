import LogicUnity.CrossRepo.RoadCrossRootMainBenchClosDef

/-! Check for the audit: `clos` without the condition "has a copy along ω" in the class of patterns. -/

namespace LogicUnity.CrossRepo.MainMeasClos
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt ren norm norm_dec norm_of_dec)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainBench
set_option autoImplicit false
set_option linter.unusedSectionVars false
universe u v w

/-- `CP` without its last clause. No search for a copy. -/
def WP (k : Bool) (D : Dat) : Prop := Canon D ∧ (∀ b < D.1, ∀ a < b, Tr D (0, a, b, a)) ∧ Sh k D.1 (Tr D)

section
open MainMeasMov (pr_all pr_all_lt pr_ex_lt pr_imp pr_eq pr_lt)
theorem wp_primrec (k : Bool) : PrimrecPred (WP k) := by
  have T {β : Type} [Primcodable β] {D : β → Dat} {e a b c : β → ℕ} (hD : Primrec D) (h1 : Primrec e) (h2 : Primrec a) (h3 : Primrec b) (h4 : Primrec c) :
      PrimrecPred fun x => Tr (D x) (e x, a x, b x, c x) := pr_in ((h1.pair (h2.pair (h3.pair h4))).pair (Primrec.const true)) (Primrec.snd.comp hD)
  have kk {β : Type} [Primcodable β] (i : ℕ) : Primrec fun _ : β => i := Primrec.const i
  -- one place, two places, three places
  have D1 : Primrec fun x : Dat × ℕ => x.1 := Primrec.fst
  have p1 : Primrec fun x : Dat × ℕ => x.2 := Primrec.snd
  have D2 : Primrec fun x : (Dat × ℕ) × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have p2 : Primrec fun x : (Dat × ℕ) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have q2 : Primrec fun x : (Dat × ℕ) × ℕ => x.2 := Primrec.snd
  have D3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.1.1.1 := D2.comp Primrec.fst
  have p3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.1.1.2 := p2.comp Primrec.fst
  have q3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.1.2 := q2.comp Primrec.fst
  have s3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.2 := Primrec.snd
  have n : Primrec fun D : Dat => D.1 := Primrec.fst
  have S0 : PrimrecPred fun D : Dat => Sh0 D.1 (Tr D) :=
    (pr_ex_lt (P := fun (D : Dat) a => Tr D (1, a, a, a)) n (T D1 (kk 1) p1 p1 p1)).and (pr_ex_lt (P := fun (D : Dat) a => Tr D (3, a, a, a)) n (T D1 (kk 3) p1 p1 p1))
  have ST : PrimrecPred fun D : Dat => ShT D.1 (Tr D) := by
    refine S0.and (PrimrecPred.and ?_ ?_)
    · refine pr_all_lt (P := fun (D : Dat) p => Tr D (1, p, p, p) ∨ ∃ a < D.1, ∃ b < D.1, Tr D (4, b, b, b) ∧ Tr D (1, a, b, p)) n ((T D1 (kk 1) p1 p1 p1).or ?_)
      refine pr_ex_lt (P := fun (x : Dat × ℕ) a => ∃ b < x.1.1, Tr x.1 (4, b, b, b) ∧ Tr x.1 (1, a, b, x.2)) (n.comp D1) ?_
      exact pr_ex_lt (P := fun (x : (Dat × ℕ) × ℕ) b => Tr x.1.1 (4, b, b, b) ∧ Tr x.1.1 (1, x.2, b, x.1.2)) (n.comp D2)
        ((T D3 (kk 4) s3 s3 s3).and (T D3 (kk 1) q3 s3 p3))
    · refine pr_all_lt (P := fun (D : Dat) p => Tr D (4, p, p, p) → Tr D (2, p, p, p) ∨ ∃ a < D.1, ∃ b < D.1, Tr D (5, a, b, p)) n
        (pr_imp (T D1 (kk 4) p1 p1 p1) ((T D1 (kk 2) p1 p1 p1).or ?_))
      refine pr_ex_lt (P := fun (x : Dat × ℕ) a => ∃ b < x.1.1, Tr x.1 (5, a, b, x.2)) (n.comp D1) ?_
      exact pr_ex_lt (P := fun (x : (Dat × ℕ) × ℕ) b => Tr x.1.1 (5, x.2, b, x.1.2)) (n.comp D2) (T D3 (kk 5) q3 s3 p3)
  have two (e : ℕ) : PrimrecPred fun x : Dat × ℕ => ∃ a < x.1.1, ∃ b < x.1.1, Tr x.1 (0, a, x.2, a) ∧ Tr x.1 (0, b, x.2, b) ∧ Tr x.1 (e, a, b, x.2) := by
    refine pr_ex_lt (P := fun (x : Dat × ℕ) a => ∃ b < x.1.1, Tr x.1 (0, a, x.2, a) ∧ Tr x.1 (0, b, x.2, b) ∧ Tr x.1 (e, a, b, x.2)) (n.comp D1) ?_
    exact pr_ex_lt (P := fun (x : (Dat × ℕ) × ℕ) b => Tr x.1.1 (0, x.2, x.1.2, x.2) ∧ Tr x.1.1 (0, b, x.1.2, b) ∧ Tr x.1.1 (e, x.2, b, x.1.2)) (n.comp D2)
      ((T D3 (kk 0) q3 p3 q3).and ((T D3 (kk 0) s3 p3 s3).and (T D3 (kk e) q3 s3 p3)))
  have SF : PrimrecPred fun D : Dat => ShF D.1 (Tr D) :=
    S0.and (pr_all_lt (P := fun (D : Dat) p => (Tr D (1, p, p, p) ∨ Tr D (4, p, p, p) ∧ (Tr D (2, p, p, p) ∨ Tr D (6, p, p, p))) ∨
      (∃ a < D.1, ∃ b < D.1, Tr D (0, a, p, a) ∧ Tr D (0, b, p, b) ∧ Tr D (1, a, b, p)) ∨ ∃ a < D.1, ∃ b < D.1, Tr D (0, a, p, a) ∧ Tr D (0, b, p, b) ∧ Tr D (5, a, b, p)) n
      (((T D1 (kk 1) p1 p1 p1).or ((T D1 (kk 4) p1 p1 p1).and ((T D1 (kk 2) p1 p1 p1).or (T D1 (kk 6) p1 p1 p1)))).or ((two 1).or (two 5))))
  have S : PrimrecPred fun D : Dat => Sh k D.1 (Tr D) := by
    cases k
    · exact SF.of_eq fun D => by simp [Sh]
    · exact ST.of_eq fun D => by simp [Sh]
  have C : PrimrecPred Canon := Primrec.eq.comp (Primrec.list_map (g := fun (_ : Dat) f => f.1) Primrec.snd (Primrec.fst.comp Primrec.snd).to₂)
    (codes_primrec.comp (Primrec.const 3) n)
  refine C.and (PrimrecPred.and ?_ S)
  refine pr_all_lt (P := fun (D : Dat) b => ∀ a < b, Tr D (0, a, b, a)) n ?_
  exact pr_all_lt (P := fun (x : Dat × ℕ) a => Tr x.1 (0, a, x.2, a)) p1 (T D2 (kk 0) q2 p2 q2)

end

/-- A pattern of this class with a copy in some world has the last clause. -/
theorem wp_cp {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] [WellFoundedLT I] {k : Bool} {D : Dat} (P : WP k D)
    {y : Fin D.1 → (plus r h).Iter I} (H : CopY r h D y) : CP k D := by
  obtain ⟨x, e⟩ := to_omega r h r h y
  exact ⟨P.1, P.2.1, P.2.2, (occ_iff r h D).mpr ⟨x, fun f hf hc => (e _ hc).trans (H f hf hc)⟩⟩

theorem cp_wp {k : Bool} {D : Dat} (P : CP k D) : WP k D := ⟨P.1, P.2.1, P.2.2.1⟩
end LogicUnity.CrossRepo.MainMeasClos

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainMeasClos
set_option autoImplicit false
universe u v w

instance (k : Bool) : DecidablePred (WP k) := fun D => by unfold WP; infer_instance
abbrev WPat (k : Bool) : Type := {D : Dat // WP k D}
instance (k : Bool) : Primcodable (WPat k) := Primcodable.subtype (wp_primrec k)

set_option linter.checkUnivs false in
noncomputable def clw (k : Bool) : Level.{max (u+1) (v+1), max (u+1) v} where
  Pat := WPat k
  size D := D.1.1
  size_comp := (Primrec.fst.comp Primrec.subtype_val).to_comp
  World := Iterate.{u, v}
  Pt w := (plus w.reg w.unc).Iter w.I
  Copy D w x := CopY w.reg w.unc D.1 x
  Emb w w' g := ∃ σ : w.I → w'.I, StrictMono σ ∧ ∀ L, g (pt w.reg w.unc L) = pt w'.reg w'.unc (L.map (ren σ))

/-- An occurring pattern is one of `clos`. -/
theorem clw_cp {k : Bool} {w : Iterate.{u, v}} {D : WPat k} (H : (clw k).Occurs D w) : CP k D.1 := by
  obtain ⟨x, hx⟩ := H
  exact wp_cp w.reg w.unc D.2 hx

theorem clw_occ (k : Bool) (w : Iterate.{u, v}) : (clw k).Occ w := by
  obtain ⟨d, hd⟩ := lab_occ w
  exact computablePred_of (hd.comp (Primrec.subtype_val (hp := wp_primrec k)).to_comp) fun D => decide_eq_true_iff

theorem clw_uniform (k : Bool) : (clw.{u, v} k).Uniform := by
  have nm : Primrec fun p : WPat k × ℕ => nmC p.1.1 p.2 := nmC_primrec.comp ((Primrec.subtype_val (hp := wp_primrec k)).comp Primrec.fst) Primrec.snd
  refine ⟨fun q => !cmp (nmC q.2.1.1 q.2.2) (nmC q.1.1.1 q.1.2), (Primrec.not.comp (cmp_pr.comp (nm.comp Primrec.snd) (nm.comp Primrec.fst))).to_comp, ?_⟩
  rintro ⟨θ, r, h, J⟩ ⟨D, P'⟩ ⟨E, Q'⟩ ⟨x, hx⟩ ⟨y, hy⟩
  have P := wp_cp r h P' hx
  have Q := wp_cp r h Q' hy
  obtain ⟨c, hc, lc⟩ := least_cp r h P hx
  obtain ⟨d, hd, ld⟩ := least_cp r h Q hy
  refine ⟨c, d, ⟨hc, lc⟩, ⟨hd, ld⟩, fun i j => ?_⟩
  have Mc : Minimal (CopY r h D) c := ⟨hc, fun z hz _ => lc z hz⟩
  have Md : Minimal (CopY r h E) d := ⟨hd, fun z hz _ => ld z hz⟩
  have le_ok (a b : Tm ℕ) : (!cmp b a) = true ↔ pt r h a ≤ pt r h b := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, cmp_iff r h]; exact not_lt
  refine (le_ok _ _).trans ?_
  change _ ↔ (c : Fin D.1 → (plus r h).Iter J) i ≤ (d : Fin E.1 → (plus r h).Iter J) j
  rcases finite_or_infinite J with fi | inf
  · obtain ⟨m, σ, hσ, hm⟩ := exists_begin J
    have e1 := congrFun (name_fin r h hσ hm P Mc) i
    have e2 := congrFun (name_fin r h hσ hm Q Md) j
    rw [← (shf_strict r h r h hσ).le_iff_le]
    exact iff_of_eq (congrArg₂ (· ≤ ·) e1.symm e2.symm)
  · obtain ⟨en, hen⟩ := exists_first (J := J)
    rw [congrFun (name_inf r h hen P Mc) i, congrFun (name_inf r h hen Q Md) j, ← not_lt, ← not_lt, lt_ren r h r h (First.strict hen)]

theorem clw_recover (k : Bool) (w w' : Iterate.{u, v}) : (clw k).Recover w w' := fun g =>
  ⟨fun H => (clos_recover k w w' g).mp fun D x hx => H ⟨D.1, cp_wp D.2⟩ x hx, fun H D x hx => (lab_recover w w' g).mpr H D.1 x hx⟩

/-- **The test does not need the condition "has a copy".** -/
theorem clw_passes (k : Bool) : (clw.{u, v} k).Passes := Level.passes_of (clw_occ k) (clw_uniform k) (clw_recover k)

/-- **Nor do the first four clauses of the representation theorem.** -/
theorem clw_rep (k : Bool) :
    (∀ (w : Iterate.{u, v}) (S : Set ((plus w.reg w.unc).Iter w.I)), S.Finite ∧ Cls w.reg w.unc k S ↔ ∃ D : WPat k, Is w.reg w.unc D.1 S) ∧
    (∀ (w w' : Iterate.{u, v}) (S : Set ((plus w.reg w.unc).Iter w.I)) (S' : Set ((plus w'.reg w'.unc).Iter w'.I)) (D E : WPat k),
      Is w.reg w.unc D.1 S → Is w'.reg w'.unc E.1 S' → (D = E ↔ Iso w.reg w.unc w'.reg w'.unc S S')) ∧
    ∀ (w : Iterate.{u, v}) (D : WPat k) (x : Fin D.1.1 → (plus w.reg w.unc).Iter w.I), (clw k).Copy D w x → StrictMono x := by
  have up (w : Iterate.{u, v}) (S : Set ((plus w.reg w.unc).Iter w.I)) (D : WPat k) (H : Is w.reg w.unc D.1 S) : CP k D.1 := by
    obtain ⟨y, hy, -⟩ := H
    exact wp_cp w.reg w.unc D.2 hy
  obtain ⟨h1, -, h3, h4, -⟩ := clos_rep.{u, v} k
  refine ⟨fun w S => ⟨fun H => ?_, fun ⟨D, H⟩ => (h1 w S).mpr ⟨⟨D.1, up w S D H⟩, H⟩⟩, fun w w' S S' D E H H' => ?_, fun w D x hx => h4 w ⟨D.1, clw_cp ⟨x, hx⟩⟩ x hx⟩
  · obtain ⟨D, H⟩ := (h1 w S).mp H
    exact ⟨⟨D.1, cp_wp D.2⟩, H⟩
  · refine Iff.trans ?_ (h3 w w' S S' ⟨D.1, up w S D H⟩ ⟨E.1, up w' S' E H'⟩ H H')
    exact ⟨fun e => by subst e; rfl, fun e => Subtype.ext (congrArg (fun q => q.1) e)⟩

/-- In a world with infinite index order the pattern occurs iff it has the condition: it is the answer to part 1. -/
theorem clw_occurs (k : Bool) (w : Iterate.{u, v}) [inf : Infinite w.I] (D : WPat k) : (clw k).Occurs D w ↔ minY D.1 ≠ [] :=
  ⟨fun H => (clw_cp H).2.2.2, fun m => (clos_rep.{u, v} k).2.2.2.2 w ⟨D.1, D.2.1, D.2.2.1, D.2.2.2, m⟩ inf⟩

/-- The class is larger than that of `clos`: the pattern with one point for which all 8 facts are called true has no copy (x < x is one of them). -/
def junk : Dat := (1, (codes 3 1).map fun c => (c, true))
theorem junk_wp : WP true junk ∧ WP false junk := by decide
theorem junk_no {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] (x : Fin 1 → (plus r h).Iter I) : ¬ CopY r h junk x := fun H =>
  lt_irrefl _ (((H ((0, 0, 0, 0), true) (by decide) ⟨by decide, by decide, by decide⟩).mpr rfl : _) : x ⟨0, by decide⟩ < x ⟨0, by decide⟩)

end LogicUnity.CrossRepo.MainBench

#print axioms LogicUnity.CrossRepo.MainBench.junk_no
#print axioms LogicUnity.CrossRepo.MainBench.clw_passes
#print axioms LogicUnity.CrossRepo.MainBench.clw_rep
#print axioms LogicUnity.CrossRepo.MainBench.clw_occurs
