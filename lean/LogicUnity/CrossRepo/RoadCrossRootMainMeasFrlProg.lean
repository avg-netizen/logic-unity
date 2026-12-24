import LogicUnity.CrossRepo.RoadCrossRootMainMeasFrlRep
import LogicUnity.CrossRepo.RoadCrossRootMainMeasPclProg

/-!
# The programs for the patterns with free letters

`cpf_primrec`: whether D is a pattern is primitive recursive. `nmF_primrec`: so is the name of a place of the least copy, and `patF_primrec`: the pattern of the least
closed set around given names. None of these programs searches.
-/

namespace LogicUnity.CrossRepo.MainMeasFrl
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_primrec norm norm_primrec ltL ltL_primrec)
open LogicUnity.CrossRepo.MainMeasSum (Tm)
open LogicUnity.CrossRepo.MainMeasPrd
open LogicUnity.CrossRepo.MainMeasExp (begs begs_primrec codes codes_primrec)
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasMov (pr_all_lt pr_ex_lt pr_lt pr_eq)
open LogicUnity.CrossRepo.MainMeasFin (p0 p1 p2 p3 ps)
open LogicUnity.CrossRepo.MainMeasPcl hiding Iso Is

set_option autoImplicit false

section
variable {α : Type} [Primcodable α] {A B C : α → Tx ℕ} {k a b c : α → ℕ} {D : α → Dat}

theorem pr_tsf (hk : Primrec k) (hA : Primrec A) (hB : Primrec B) (hC : Primrec C) : PrimrecPred fun x => tsf (k x) (A x) (B x) (C x) :=
  MainMeasPat.pr_if (pr_eq hk (Primrec.const 5)) (pr_eqx hA (Primrec.const _)) (pr_tsx hk hA hB hC)

theorem typF_primrec : Primrec (typF : List (Tx ℕ) → Dat) := by
  refine Primrec.list_length.pair (Primrec.list_map (g := fun (v : List (Tx ℕ)) (c : Cd) => (c, decide (tsf c.1 (E v c.2.1) (E v c.2.2.1) (E v c.2.2.2))))
    (codes_primrec.comp (Primrec.const 2) Primrec.list_length) (Primrec.snd.pair (PrimrecPred.decide ?_)))
  have c : Primrec fun x : List (Tx ℕ) × Cd => x.2 := Primrec.snd
  have c2 := Primrec.snd.comp c
  have c3 := Primrec.snd.comp c2
  exact pr_tsf (Primrec.fst.comp c) (pr_E Primrec.fst (Primrec.fst.comp c2)) (pr_E Primrec.fst (Primrec.fst.comp c3)) (pr_E Primrec.fst (Primrec.snd.comp c3))

/-! ### Words -/

theorem pr_let (hD : Primrec D) (ha : Primrec a) : PrimrecPred fun x => Lt (D x) (a x) :=
  (pr_tru hD (Primrec.const 3) ha ha ha).and (pr_tru hD (Primrec.const 4) ha ha ha)

/-- Recursion over the earlier entries. -/
theorem recL_primrec {β : Type} [Primcodable β] {F : Dat → List β → ℕ → β} (H : Primrec fun x : Dat × (List β × ℕ) => F x.1 x.2.1 x.2.2) :
    Primrec₂ fun D k => recL (F D) k := by
  refine (Primrec.nat_rec (f := fun _ : Dat => ([] : List β)) (g := fun D (x : ℕ × List β) => x.2 ++ [F D x.2 x.1]) (Primrec.const _) ?_).of_eq fun D k => ?_
  · have x1 : Primrec fun y : Dat × (ℕ × List β) => y.2.1 := Primrec.fst.comp Primrec.snd
    have x2 : Primrec fun y : Dat × (ℕ × List β) => y.2.2 := Primrec.snd.comp Primrec.snd
    exact Primrec.list_append.comp x2 (Primrec.list_cons.comp (H.comp (Primrec.fst.pair (x2.pair x1))) (Primrec.const []))
  · induction k with
    | zero => rfl
    | succ k ih => simp only [recL, ← ih]

theorem pr_wrF {f : α → Cd × Bool} {v : α → List Wd} (hD : Primrec D) (hv : Primrec v) (ha : Primrec a) (hf : Primrec f) :
    Primrec fun x => wrF (D x) (v x) (a x) (f x) := by
  have g1 : Primrec fun x => (v x).getD (f x).1.2.1 [] := (Primrec.list_getD ([] : Wd)).comp hv (p1 hf)
  have g2 : Primrec fun x => (v x).getD (f x).1.2.2.1 [] := (Primrec.list_getD ([] : Wd)).comp hv (p2 hf)
  have t (g : α → ℕ) (hg : Primrec g) := pr_tru hD (Primrec.const 3) hg hg hg
  refine Primrec.ite ((ps hf).and ((pr_eq (p3 hf) ha).and ((pr_lt (p1 hf) ha).and (pr_lt (p2 hf) ha)))) (Primrec.ite (pr_eq (p0 hf) (Primrec.const 1)) ?_
    (Primrec.ite ((pr_eq (p0 hf) (Primrec.const 2)).and ((t _ (p1 hf)).and (t _ (p2 hf)))) ?_ (Primrec.const []))) (Primrec.const [])
  · exact pr_one (Primrec.list_append.comp g1 g2)
  · exact pr_one (pr_one (Primrec.list_append.comp (Primrec.list_flatten.comp g1) (Primrec.list_flatten.comp g2)))

theorem wd_primrec : Primrec₂ wd := by
  refine (Primrec.list_getD ([] : Wd)).comp ((recL_primrec (F := wd1) ?_).comp Primrec.fst (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hD : Primrec fun x : Dat × (List Wd × ℕ) => x.1 := Primrec.fst
  have hv : Primrec fun x : Dat × (List Wd × ℕ) => x.2.1 := Primrec.fst.comp Primrec.snd
  have ha : Primrec fun x : Dat × (List Wd × ℕ) => x.2.2 := Primrec.snd.comp Primrec.snd
  have t (i : ℕ) := pr_tru hD (Primrec.const i) ha ha ha
  refine Primrec.ite (t 1) (Primrec.const []) (Primrec.ite ((t 2).and (t 3)) (Primrec.const _) (Primrec.ite (pr_let hD ha) (pr_one (pr_one ha))
    (Primrec.option_getD.comp (Primrec.list_head?.comp ?_) (Primrec.const []))))
  exact Primrec.list_flatMap (g := fun (x : Dat × (List Wd × ℕ)) f => wrF x.1 x.2.1 x.2.2 f) (Primrec.snd.comp hD)
    (pr_wrF (hD.comp Primrec.fst) (hv.comp Primrec.fst) (ha.comp Primrec.fst) Primrec.snd)

/-! ### Exponents -/

theorem mx_primrec : Primrec mx :=
  Primrec.list_foldr (f := fun l => l) (g := fun _ => []) (h := fun (_ : List (List ℕ)) (x : List ℕ × List ℕ) => if ltL x.1 x.2 = true then x.2 else x.1) Primrec.id
    (Primrec.const []) (Primrec.ite (Primrec.eq.comp (ltL_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)) (Primrec.const true))
      (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))

section
variable {f : α → Cd × Bool} {v : α → List (List ℕ)}

theorem pr_get (hv : Primrec v) (ha : Primrec a) : Primrec fun x => (v x).getD (a x) [] := (Primrec.list_getD ([] : List ℕ)).comp hv ha

theorem pr_sn {l : α → List ℕ} (hl : Primrec l) (ha : Primrec a) : Primrec fun x => norm (l x ++ [a x]) :=
  norm_primrec.comp (Primrec.list_append.comp hl (Primrec.list_cons.comp ha (Primrec.const [])))

theorem pr_frc (hv : Primrec v) (ha : Primrec a) (hf : Primrec f) : Primrec fun x => frc (v x) (a x) (f x) :=
  Primrec.ite ((ps hf).and ((pr_eq (p0 hf) (Primrec.const 6)).and ((pr_eq (p3 hf) ha).and ((pr_lt (p1 hf) ha).and (pr_lt (p2 hf) ha)))))
    (Primrec.list_cons.comp (pr_sn (pr_get hv (p1 hf)) (Primrec.list_length.comp (pr_get hv (p2 hf)))) (Primrec.const [])) (Primrec.const [])

theorem pr_lo1 (hD : Primrec D) (hv : Primrec v) (hb : Primrec b) : Primrec fun x => lo1 (D x) (v x) (b x) :=
  Primrec.ite (pr_let hD hb) (Primrec.list_cons.comp (pr_sn (pr_get hv hb) (Primrec.const 0)) (Primrec.const [])) (Primrec.const [])

theorem pr_lo2 (hD : Primrec D) (hv : Primrec v) (ha : Primrec a) (hf : Primrec f) (hb : Primrec b) : Primrec fun x => lo2 (D x) (v x) (a x) (f x) (b x) :=
  Primrec.ite (((ps hf).and ((pr_eq (p0 hf) (Primrec.const 6)).and ((pr_eq (p1 hf) ha).and (pr_lt (p2 hf) ha)))).and
      ((pr_let hD hb).and (pr_tru hD (Primrec.const 6) hb (p2 hf) (p3 hf)).not))
    (Primrec.list_cons.comp (pr_sn (pr_get hv hb) (Primrec.list_length.comp (pr_get hv (p2 hf)))) (Primrec.const [])) (Primrec.const [])

end

theorem gl_primrec : Primrec₂ gl := by
  refine pr_get ((recL_primrec (F := gl1) ?_).comp Primrec.fst (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hD : Primrec fun x : Dat × (List (List ℕ) × ℕ) => x.1 := Primrec.fst
  have hv : Primrec fun x : Dat × (List (List ℕ) × ℕ) => x.2.1 := Primrec.fst.comp Primrec.snd
  have ha : Primrec fun x : Dat × (List (List ℕ) × ℕ) => x.2.2 := Primrec.snd.comp Primrec.snd
  have hF := Primrec.snd.comp hD
  refine Primrec.ite (pr_tru hD (Primrec.const 5) ha ha ha) (Primrec.const []) (Primrec.option_getD.comp (Primrec.list_head?.comp ?_) (pr_sn (mx_primrec.comp
    (Primrec.list_append.comp ?_ ?_)) (Primrec.const 0)))
  · exact Primrec.list_flatMap (g := fun (x : Dat × (List (List ℕ) × ℕ)) f => frc x.2.1 x.2.2 f) hF (pr_frc (hv.comp Primrec.fst) (ha.comp Primrec.fst) Primrec.snd)
  · exact Primrec.list_flatMap (g := fun (x : Dat × (List (List ℕ) × ℕ)) b => lo1 x.1 x.2.1 b) (Primrec.list_range.comp ha)
      (pr_lo1 (hD.comp Primrec.fst) (hv.comp Primrec.fst) Primrec.snd)
  · refine Primrec.list_flatMap (g := fun (x : Dat × (List (List ℕ) × ℕ)) f => (List.range x.2.2).flatMap (lo2 x.1 x.2.1 x.2.2 f)) hF ?_
    exact Primrec.list_flatMap (g := fun (y : (Dat × (List (List ℕ) × ℕ)) × (Cd × Bool)) b => lo2 y.1.1 y.1.2.1 y.1.2.2 y.2 b)
      (Primrec.list_range.comp (ha.comp Primrec.fst)) (pr_lo2 (hD.comp (Primrec.fst.comp Primrec.fst)) (hv.comp (Primrec.fst.comp Primrec.fst))
        (ha.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd)

/-- **The names of the least copy.** -/
theorem nmF_primrec : Primrec₂ (nmF ℕ) := by
  refine Primrec.list_map (g := fun (x : Dat × ℕ) (L : List ℕ) => L.map (tau ℕ x.1)) wd_primrec ?_
  refine Primrec.list_map (g := fun (y : (Dat × ℕ) × List ℕ) (b : ℕ) => tau ℕ y.1.1 b) Primrec.snd ?_
  exact (Primrec.const none).pair (gl_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)

end

/-! ### The patterns -/

theorem shF_primrec : PrimrecPred ShF := by
  have kk {β : Type} [Primcodable β] (i : ℕ) : Primrec fun _ : β => i := Primrec.const i
  have D1 : Primrec fun x : Dat × ℕ => x.1 := Primrec.fst
  have a1 : Primrec fun x : Dat × ℕ => x.2 := Primrec.snd
  have D2 : Primrec fun x : (Dat × ℕ) × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have a2 : Primrec fun x : (Dat × ℕ) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have b2 : Primrec fun x : (Dat × ℕ) × ℕ => x.2 := Primrec.snd
  have D3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.1.1.1 := D2.comp Primrec.fst
  have a3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.1.1.2 := a2.comp Primrec.fst
  have b3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.1.2 := b2.comp Primrec.fst
  have c3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.2 := Primrec.snd
  have n : Primrec fun D : Dat => D.1 := Primrec.fst
  have t1 (i : ℕ) := pr_tru D1 (kk i) a1 a1 a1
  have two {P : Dat → ℕ → ℕ → ℕ → Prop} (H : PrimrecPred fun x : ((Dat × ℕ) × ℕ) × ℕ => P x.1.1.1 x.1.1.2 x.1.2 x.2) :
      PrimrecPred fun x : Dat × ℕ => ∃ b < x.2, ∃ c < x.2, P x.1 x.2 b c :=
    pr_ex_lt (P := fun (x : Dat × ℕ) b => ∃ c < x.2, P x.1 x.2 b c) a1 (pr_ex_lt (P := fun (x : (Dat × ℕ) × ℕ) c => P x.1.1 x.1.2 x.2 c) a2 H)
  refine PrimrecPred.and ?_ (PrimrecPred.and (pr_ex_lt (P := fun (D : Dat) a => Tru D (1, a, a, a)) n (t1 1))
    (PrimrecPred.and (pr_ex_lt (P := fun (D : Dat) a => Tru D (2, a, a, a) ∧ Tru D (3, a, a, a)) n ((t1 2).and (t1 3)))
      (PrimrecPred.and (pr_ex_lt (P := fun (D : Dat) a => Tru D (5, a, a, a)) n (t1 5)) ?_)))
  · refine pr_all_lt (P := fun (D : Dat) a => ∀ b < a, Tru D (0, b, a, b)) n ?_
    exact pr_all_lt (P := fun (x : Dat × ℕ) b => Tru x.1 (0, b, x.2, b)) a1 (pr_tru D2 (kk 0) b2 a2 b2)
  · refine pr_all_lt (P := fun (D : Dat) a => Tru D (1, a, a, a) ∨ (Tru D (2, a, a, a) ∧ Tru D (3, a, a, a)) ∨ Lt D a ∨
      (∃ b < a, ∃ c < a, Tru D (1, b, c, a) ∧ Tru D (3, c, c, c)) ∨
      ∃ b < a, ∃ c < a, Tru D (2, b, c, a) ∧ Tru D (3, b, b, b) ∧ Tru D (3, c, c, c) ∧ Tru D (4, c, c, c)) n ?_
    refine (t1 1).or (((t1 2).and (t1 3)).or ((pr_let D1 a1).or (PrimrecPred.or ?_ ?_)))
    · exact two (P := fun D a b c => Tru D (1, b, c, a) ∧ Tru D (3, c, c, c)) ((pr_tru D3 (kk 1) b3 c3 a3).and (pr_tru D3 (kk 3) c3 c3 c3))
    · exact two (P := fun D a b c => Tru D (2, b, c, a) ∧ Tru D (3, b, b, b) ∧ Tru D (3, c, c, c) ∧ Tru D (4, c, c, c))
        ((pr_tru D3 (kk 2) b3 c3 a3).and ((pr_tru D3 (kk 3) b3 b3 b3).and ((pr_tru D3 (kk 3) c3 c3 c3).and (pr_tru D3 (kk 4) c3 c3 c3))))

/-- **Whether D is a pattern is primitive recursive**, by reading the names and comparing the facts. -/
theorem cpf_primrec : PrimrecPred CPf := by
  refine (Primrec.eq.comp Primrec.id (typF_primrec.comp ?_)).and shF_primrec
  exact Primrec.list_map (g := fun (D : Dat) a => nmF ℕ D a) (Primrec.list_range.comp Primrec.fst) nmF_primrec

/-! ### The pattern of a hull -/

theorem pfL_primrec : Primrec (pfL : Tm ℕ → List (Tx ℕ)) :=
  Primrec.list_append.comp (Primrec.list_map (g := fun (_ : Tm ℕ) K => ([K] : Tx ℕ)) begs_primrec (pr_one Primrec.snd))
    (Primrec.list_map (g := fun (_ : Tm ℕ) t => ([[t]] : Tx ℕ)) Primrec.id (pr_one (pr_one Primrec.snd)))

theorem pf_primrec : Primrec (pf : Tx ℕ → List (Tx ℕ)) :=
  Primrec.list_append.comp (begs_primrec.comp nx_primrec) (Primrec.list_flatMap (g := fun (_ : Tx ℕ) L => pfL L) nx_primrec (pfL_primrec.comp Primrec.snd))

/-- **The least closed set is computed from names.** -/
theorem hulf_primrec : Primrec (hulf : List (Tx ℕ) → List (Tx ℕ)) :=
  Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp (Primrec.const _)
    (Primrec.list_flatMap (g := fun (_ : List (Tx ℕ)) N => pf N) Primrec.id (pf_primrec.comp Primrec.snd))))

/-- **So is its pattern.** -/
theorem patF_primrec : Primrec (patF : List (Tx ℕ) → Dat) := typF_primrec.comp (hs_primrec.comp hulf_primrec)

end LogicUnity.CrossRepo.MainMeasFrl
