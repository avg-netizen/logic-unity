import LogicUnity.CrossRepo.RoadCrossRootMainMeasSdsRep

/-!
# The programs for the patterns with "same seed"

`cps_primrec`: whether D is a pattern is primitive recursive. `nmS_primrec`: so is the name of a place of the least copy, `nS_primrec`: the number of seeds that are needed,
and `patS_primrec`: the pattern of the least closed set around given names. None of these programs searches.
-/

namespace LogicUnity.CrossRepo.MainMeasSds
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf norm)
open LogicUnity.CrossRepo.MainMeasPrd
open LogicUnity.CrossRepo.MainMeasExp (codes codes_primrec)
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasMov (pr_all pr_ex pr_all_lt pr_lt pr_eq)
open LogicUnity.CrossRepo.MainMeasFin (p0 p1 p2 p3 ps)
open LogicUnity.CrossRepo.MainMeasPcl (Tru pr_tru pr_E op op_primrec hs hs_primrec)
open LogicUnity.CrossRepo.MainMeasFrl

set_option autoImplicit false

section
variable {α : Type} [Primcodable α] {A B C : α → Tx ℕ} {k a b c : α → ℕ} {D : α → Dat}

theorem pr_ts7 (hA : Primrec A) (hB : Primrec B) : PrimrecPred fun x => ts7 (A x) (B x) := by
  refine pr_ex (P := fun x t => ∃ t' ∈ (B x).flatten, eqx (A x) [[t]] = true ∧ eqx (B x) [[t']] = true ∧ t.1 = t'.1) (Primrec.list_flatten.comp hA) ?_
  refine pr_ex (P := fun (y : α × Nm ℕ) t' => eqx (A y.1) [[y.2]] = true ∧ eqx (B y.1) [[t']] = true ∧ y.2.1 = t'.1) (Primrec.list_flatten.comp (hB.comp Primrec.fst)) ?_
  have t : Primrec fun y : (α × Nm ℕ) × Nm ℕ => y.1.2 := Primrec.snd.comp Primrec.fst
  exact (pr_eqx (hA.comp (Primrec.fst.comp Primrec.fst)) (pr_one (pr_one t))).and ((pr_eqx (hB.comp (Primrec.fst.comp Primrec.fst)) (pr_one (pr_one Primrec.snd))).and
    (Primrec.eq.comp (Primrec.fst.comp t) (Primrec.fst.comp Primrec.snd)))

theorem pr_tss (hk : Primrec k) (hA : Primrec A) (hB : Primrec B) (hC : Primrec C) : PrimrecPred fun x => tss (k x) (A x) (B x) (C x) :=
  MainMeasPat.pr_if (pr_eq hk (Primrec.const 7)) (pr_ts7 hA hB) (pr_tsf hk hA hB hC)

theorem typS_primrec : Primrec (typS : List (Tx ℕ) → Dat) := by
  refine Primrec.list_length.pair (Primrec.list_map (g := fun (v : List (Tx ℕ)) (c : Cd) => (c, decide (tss c.1 (E v c.2.1) (E v c.2.2.1) (E v c.2.2.2))))
    (codes_primrec.comp (Primrec.const 3) Primrec.list_length) (Primrec.snd.pair (PrimrecPred.decide ?_)))
  have c : Primrec fun x : List (Tx ℕ) × Cd => x.2 := Primrec.snd
  have c2 := Primrec.snd.comp c
  have c3 := Primrec.snd.comp c2
  exact pr_tss (Primrec.fst.comp c) (pr_E Primrec.fst (Primrec.fst.comp c2)) (pr_E Primrec.fst (Primrec.fst.comp c3)) (pr_E Primrec.fst (Primrec.snd.comp c3))

theorem fp_primrec : Primrec fp :=
  Primrec.fst.pair (MainMeasPrd.pr_filter (P := fun (_ : Dat) (f : Cd × Bool) => f.1.1 ≠ 7) Primrec.snd (pr_eq (p0 Primrec.snd) (Primrec.const 7)).not)

/-! ### Classes -/

theorem pr_new (hD : Primrec D) (hb : Primrec b) : PrimrecPred fun x => New (D x) (b x) := by
  refine (pr_let (fp_primrec.comp hD) hb).and (pr_all_lt (P := fun x c => ¬ Tru (D x) (7, c, b x, b x)) hb ?_)
  exact (pr_tru (hD.comp Primrec.fst) (Primrec.const 7) Primrec.snd (hb.comp Primrec.fst) (hb.comp Primrec.fst)).not

theorem num_primrec : Primrec₂ num := by
  refine Primrec.list_length.comp (MainMeasPrd.pr_filter (P := fun (x : Dat × ℕ) b => New x.1 b) (Primrec.list_range.comp Primrec.snd) ?_)
  exact pr_new (Primrec.fst.comp Primrec.fst) Primrec.snd

theorem cls_primrec : Primrec₂ cls := Primrec.nat_sub.comp (num_primrec.comp Primrec.fst (Primrec.succ.comp Primrec.snd)) (Primrec.const 1)

/-- **The number of seeds that a pattern needs.** -/
theorem nS_primrec : Primrec nS := Primrec.nat_sub.comp (num_primrec.comp Primrec.id Primrec.fst) (Primrec.const 1)

/-! ### Exponents -/

section
variable {f : α → Cd × Bool} {v : α → List (List ℕ)}

theorem pr_loA (hD : Primrec D) (hv : Primrec v) (ha : Primrec a) (hb : Primrec b) : Primrec fun x => loA (D x) (v x) (a x) (b x) :=
  Primrec.ite (pr_tru hD (Primrec.const 7) hb ha ha) (Primrec.list_cons.comp (pr_sn (pr_get hv hb) (Primrec.const 0)) (Primrec.const [])) (Primrec.const [])

theorem pr_loB (hD : Primrec D) (hv : Primrec v) (ha : Primrec a) (hf : Primrec f) (hb : Primrec b) : Primrec fun x => loB (D x) (v x) (a x) (f x) (b x) :=
  Primrec.ite (((ps hf).and ((pr_eq (p0 hf) (Primrec.const 6)).and ((pr_eq (p1 hf) ha).and (pr_lt (p2 hf) ha)))).and
      ((pr_tru hD (Primrec.const 7) hb ha ha).and (pr_tru hD (Primrec.const 6) hb (p2 hf) (p3 hf)).not))
    (Primrec.list_cons.comp (pr_sn (pr_get hv hb) (Primrec.list_length.comp (pr_get hv (p2 hf)))) (Primrec.const [])) (Primrec.const [])

end

theorem gS_primrec : Primrec₂ gS := by
  refine pr_get ((recL_primrec (F := gS1) ?_).comp Primrec.fst (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hD : Primrec fun x : Dat × (List (List ℕ) × ℕ) => x.1 := Primrec.fst
  have hv : Primrec fun x : Dat × (List (List ℕ) × ℕ) => x.2.1 := Primrec.fst.comp Primrec.snd
  have ha : Primrec fun x : Dat × (List (List ℕ) × ℕ) => x.2.2 := Primrec.snd.comp Primrec.snd
  have hF := Primrec.snd.comp hD
  refine Primrec.ite (pr_new hD ha) (Primrec.const []) (Primrec.option_getD.comp (Primrec.list_head?.comp ?_) (pr_sn (mx_primrec.comp
    (Primrec.list_append.comp ?_ ?_)) (Primrec.const 0)))
  · exact Primrec.list_flatMap (g := fun (x : Dat × (List (List ℕ) × ℕ)) f => frc x.2.1 x.2.2 f) hF (pr_frc (hv.comp Primrec.fst) (ha.comp Primrec.fst) Primrec.snd)
  · exact Primrec.list_flatMap (g := fun (x : Dat × (List (List ℕ) × ℕ)) b => loA x.1 x.2.1 x.2.2 b) (Primrec.list_range.comp ha)
      (pr_loA (hD.comp Primrec.fst) (hv.comp Primrec.fst) (ha.comp Primrec.fst) Primrec.snd)
  · refine Primrec.list_flatMap (g := fun (x : Dat × (List (List ℕ) × ℕ)) f => (List.range x.2.2).flatMap (loB x.1 x.2.1 x.2.2 f)) hF ?_
    exact Primrec.list_flatMap (g := fun (y : (Dat × (List (List ℕ) × ℕ)) × (Cd × Bool)) b => loB y.1.1 y.1.2.1 y.1.2.2 y.2 b)
      (Primrec.list_range.comp (ha.comp Primrec.fst)) (pr_loB (hD.comp (Primrec.fst.comp Primrec.fst)) (hv.comp (Primrec.fst.comp Primrec.fst))
        (ha.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd)

/-- **The names of the least copy.** -/
theorem nmS_primrec : Primrec₂ nmS := by
  refine Primrec.list_map (g := fun (x : Dat × ℕ) (L : List ℕ) => L.map (tS x.1)) (wd_primrec.comp (fp_primrec.comp Primrec.fst) Primrec.snd) ?_
  refine Primrec.list_map (g := fun (y : (Dat × ℕ) × List ℕ) (b : ℕ) => tS y.1.1 b) Primrec.snd ?_
  have d : Primrec fun z : ((Dat × ℕ) × List ℕ) × ℕ => z.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  exact (op_primrec.comp (cls_primrec.comp d Primrec.snd)).pair (gS_primrec.comp d Primrec.snd)

end

/-- **Whether D is a pattern is primitive recursive.** -/
theorem cps_primrec : PrimrecPred CPs := by
  refine (Primrec.eq.comp Primrec.id (typS_primrec.comp ?_)).and (shF_primrec.comp fp_primrec)
  exact Primrec.list_map (g := fun (D : Dat) a => nmS D a) (Primrec.list_range.comp Primrec.fst) nmS_primrec

/-- **So is the pattern of the least closed set around given names.** -/
theorem patS_primrec : Primrec (patS : List (Tx ℕ) → Dat) := typS_primrec.comp (hs_primrec.comp hulf_primrec)

end LogicUnity.CrossRepo.MainMeasSds
