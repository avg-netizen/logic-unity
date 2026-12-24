import LogicUnity.CrossRepo.RoadCrossRootMainMeasPclRep

/-!
# The programs for the patterns of closed sets

`cp_primrec`: whether D is a pattern is primitive recursive. `nm_primrec`: so is the name of a place of the least copy, and `pat_primrec`: the pattern of the least
closed set around given names. None of these programs searches.
-/

namespace LogicUnity.CrossRepo.MainMeasPcl
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_primrec norm)
open LogicUnity.CrossRepo.MainMeasSum (Tm nrm cmp put)
open LogicUnity.CrossRepo.MainMeasPrd
open LogicUnity.CrossRepo.MainMeasExp (mj mj_primrec begs begs_primrec codes codes_primrec)
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In nrm_pr cmp_pr)
open LogicUnity.CrossRepo.MainMeasMov (pr_all pr_ex pr_all_lt pr_ex_lt pr_imp pr_lt pr_le pr_eq)
open LogicUnity.CrossRepo.MainMeasFin (pr_in pr_code p0 p1 p2 p3 ps)

set_option autoImplicit false

section
variable {α : Type} [Primcodable α] {A B C : α → Tx ℕ} {k a b c : α → ℕ} {D : α → Dat} {v : α → List (Tx ℕ)}

/-! ### The tests -/

theorem pr_isA (hA : Primrec A) : PrimrecPred fun x => isA (A x) :=
  pr_ex (P := fun x L => eqx (A x) [L] = true) hA (pr_eqx (hA.comp Primrec.fst) (pr_one Primrec.snd))

theorem pr_isM (hA : Primrec A) : PrimrecPred fun x => isM (A x) :=
  (pr_eqx hA (Primrec.const _)).or (pr_ex (P := fun x L => ∃ t ∈ L, eqx (A x) [[t]] = true) hA
    (pr_ex (P := fun (y : α × Tm ℕ) t => eqx (A y.1) [[t]] = true) Primrec.snd (pr_eqx (hA.comp (Primrec.fst.comp Primrec.fst)) (pr_one (pr_one Primrec.snd)))))

theorem pr_ts5 (hA : Primrec A) : PrimrecPred fun x => ts5 (A x) :=
  pr_ex (P := fun x t => eqx (A x) [[t]] = true ∧ (nf t).2 = []) (Primrec.list_flatten.comp hA)
    ((pr_eqx (hA.comp Primrec.fst) (pr_one (pr_one Primrec.snd))).and (Primrec.eq.comp (Primrec.snd.comp (nf_primrec.comp Primrec.snd)) (Primrec.const [])))

theorem pr_ts6 (hA : Primrec A) (hB : Primrec B) (hC : Primrec C) : PrimrecPred fun x => ts6 (A x) (B x) (C x) := by
  have fA := Primrec.list_flatten.comp hA
  have fB := Primrec.list_flatten.comp hB
  have fC := Primrec.list_flatten.comp hC
  have x3 : Primrec fun y : ((α × Nm ℕ) × Nm ℕ) × Nm ℕ => y.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have t3 : Primrec fun y : ((α × Nm ℕ) × Nm ℕ) × Nm ℕ => y.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have u3 : Primrec fun y : ((α × Nm ℕ) × Nm ℕ) × Nm ℕ => y.1.2 := Primrec.snd.comp Primrec.fst
  have w3 : Primrec fun y : ((α × Nm ℕ) × Nm ℕ) × Nm ℕ => y.2 := Primrec.snd
  have len : Primrec fun y : ((α × Nm ℕ) × Nm ℕ) × Nm ℕ => (nf y.1.2).2.length := Primrec.list_length.comp (Primrec.snd.comp (nf_primrec.comp u3))
  refine pr_ex (P := fun x t => ∃ u ∈ (B x).flatten, ∃ w ∈ (C x).flatten, eqx (A x) [[t]] = true ∧ eqx (B x) [[u]] = true ∧ eqx (C x) [[w]] = true ∧
    nf u = fn (nf u).2.length ∧ nf w = mj (nf u).2.length (nf t)) fA ?_
  refine pr_ex (P := fun (y : α × Nm ℕ) u => ∃ w ∈ (C y.1).flatten, eqx (A y.1) [[y.2]] = true ∧ eqx (B y.1) [[u]] = true ∧ eqx (C y.1) [[w]] = true ∧
    nf u = fn (nf u).2.length ∧ nf w = mj (nf u).2.length (nf y.2)) (fB.comp Primrec.fst) ?_
  refine pr_ex (P := fun (y : (α × Nm ℕ) × Nm ℕ) w => eqx (A y.1.1) [[y.1.2]] = true ∧ eqx (B y.1.1) [[y.2]] = true ∧ eqx (C y.1.1) [[w]] = true ∧
    nf y.2 = fn (nf y.2).2.length ∧ nf w = mj (nf y.2).2.length (nf y.1.2)) (fC.comp (Primrec.fst.comp Primrec.fst)) ?_
  exact (pr_eqx (hA.comp x3) (pr_one (pr_one t3))).and ((pr_eqx (hB.comp x3) (pr_one (pr_one u3))).and ((pr_eqx (hC.comp x3) (pr_one (pr_one w3))).and
    ((Primrec.eq.comp (nf_primrec.comp u3) (pr_fn len)).and (Primrec.eq.comp (nf_primrec.comp w3) (mj_primrec.comp len (nf_primrec.comp t3))))))

/-- **The test of the seven relations.** -/
theorem pr_tsx (hk : Primrec k) (hA : Primrec A) (hB : Primrec B) (hC : Primrec C) : PrimrecPred fun x => tsx (k x) (A x) (B x) (C x) := by
  have T : PrimrecPred fun x => tst (tri (A x) (B x) (C x)) (k x, 0, 1, 2) :=
    MainMeasPat.pr_if (pr_eq hk (Primrec.const 0)) (Primrec.eq.comp ((cmpx_primrec Primrec.nat_lt).comp hA hB) (Primrec.const true))
      (MainMeasPat.pr_if (pr_eq hk (Primrec.const 1)) (pr_eqx (addx_primrec.comp hA hB) hC)
        (MainMeasPat.pr_if (pr_eq hk (Primrec.const 2)) (pr_eqx ((mulx_primrec Primrec.nat_lt).comp hA hB) hC)
          (MainMeasPat.pr_if (pr_eq hk (Primrec.const 3)) (pr_isA hA) (pr_isM hA))))
  exact MainMeasPat.pr_if (pr_lt hk (Primrec.const 5)) T (MainMeasPat.pr_if (pr_eq hk (Primrec.const 5)) (pr_ts5 hA) (pr_ts6 hA hB hC))

theorem pr_E (hv : Primrec v) (ha : Primrec a) : Primrec fun x => E (v x) (a x) := (Primrec.list_getD ([] : Tx ℕ)).comp hv ha

theorem typN_primrec : Primrec (typN : List (Tx ℕ) → Dat) := by
  refine Primrec.list_length.pair (Primrec.list_map (g := fun (v : List (Tx ℕ)) (c : Cd) => (c, decide (tsx c.1 (E v c.2.1) (E v c.2.2.1) (E v c.2.2.2))))
    (codes_primrec.comp (Primrec.const 2) Primrec.list_length) (Primrec.snd.pair (PrimrecPred.decide ?_)))
  have c : Primrec fun x : List (Tx ℕ) × Cd => x.2 := Primrec.snd
  have c2 := Primrec.snd.comp c
  have c3 := Primrec.snd.comp c2
  exact pr_tsx (Primrec.fst.comp c) (pr_E Primrec.fst (Primrec.fst.comp c2)) (pr_E Primrec.fst (Primrec.fst.comp c3)) (pr_E Primrec.fst (Primrec.snd.comp c3))

/-! ### Reading the names -/

theorem pr_tru (hD : Primrec D) (hk : Primrec k) (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) : PrimrecPred fun x => Tru (D x) (k x, a x, b x, c x) :=
  pr_in (pr_code hk ha hb hc true) (Primrec.snd.comp hD)

theorem pr_cnt (hD : Primrec D) (ha : Primrec a) : Primrec fun x => cnt (D x) (a x) :=
  Primrec.list_length.comp (pr_filter (P := fun x b => Tru (D x) (5, b, b, b)) (Primrec.list_range.comp ha)
    (pr_tru (hD.comp Primrec.fst) (Primrec.const 5) Primrec.snd Primrec.snd Primrec.snd))

theorem pr_wr {f : α → Cd × Bool} (hD : Primrec D) (hv : Primrec v) (ha : Primrec a) (hf : Primrec f) : Primrec fun x => wr (D x) (v x) (a x) (f x) := by
  have fb := Primrec.list_flatten.comp (pr_E hv (p1 hf))
  have fc := Primrec.list_flatten.comp (pr_E hv (p2 hf))
  have t (g : α → ℕ) (hg : Primrec g) := pr_tru hD (Primrec.const 3) hg hg hg
  refine Primrec.ite ((ps hf).and ((pr_eq (p3 hf) ha).and ((pr_lt (p1 hf) ha).and (pr_lt (p2 hf) ha)))) (Primrec.ite (pr_eq (p0 hf) (Primrec.const 1)) ?_
    (Primrec.ite ((pr_eq (p0 hf) (Primrec.const 2)).and ((t _ (p1 hf)).and (t _ (p2 hf)))) ?_ (Primrec.ite (pr_eq (p0 hf) (Primrec.const 6)) ?_ (Primrec.const []))))
    (Primrec.const [])
  · exact pr_one (Primrec.list_append.comp (pr_E hv (p1 hf)) (pr_E hv (p2 hf)))
  · exact pr_one (pr_one (Primrec.list_append.comp fb fc))
  · refine pr_one (pr_one (pr_one (mj_primrec.comp (Primrec.list_length.comp ?_) (Primrec.option_getD.comp (Primrec.list_head?.comp fb) (Primrec.const _)))))
    exact Primrec.list_flatMap (g := fun (_ : α) (t : Nm ℕ) => t.2) fc (Primrec.snd.comp Primrec.snd)

theorem op_primrec : Primrec op :=
  Primrec.ite (pr_eq Primrec.id (Primrec.const 0)) (Primrec.const none) (Primrec.option_some.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))

theorem pr_rd1 (hD : Primrec D) (hv : Primrec v) (ha : Primrec a) : Primrec fun x => rd1 (D x) (v x) (a x) := by
  have t (i : ℕ) := pr_tru hD (Primrec.const i) ha ha ha
  refine Primrec.ite (t 1) (Primrec.const []) (Primrec.ite (t 5) (pr_one (pr_one ((op_primrec.comp (pr_cnt hD ha)).pair (Primrec.const []))))
    (Primrec.ite ((t 2).and (t 3)) (Primrec.const _) (Primrec.option_getD.comp (Primrec.list_head?.comp ?_) (Primrec.const []))))
  exact Primrec.list_flatMap (g := fun x f => wr (D x) (v x) (a x) f) (Primrec.snd.comp hD)
    (pr_wr (hD.comp Primrec.fst) (hv.comp Primrec.fst) (ha.comp Primrec.fst) Primrec.snd)

theorem rdl_primrec : Primrec₂ rdl := by
  refine (Primrec.nat_rec (f := fun _ : Dat => ([] : List (Tx ℕ))) (g := fun D (x : ℕ × List (Tx ℕ)) => x.2 ++ [rd1 D x.2 x.1]) (Primrec.const _) ?_).of_eq fun D k => ?_
  · have x1 : Primrec fun y : Dat × (ℕ × List (Tx ℕ)) => y.2.1 := Primrec.fst.comp Primrec.snd
    have x2 : Primrec fun y : Dat × (ℕ × List (Tx ℕ)) => y.2.2 := Primrec.snd.comp Primrec.snd
    exact Primrec.list_append.comp x2 (pr_one (pr_rd1 Primrec.fst x2 x1))
  · induction k with
    | zero => rfl
    | succ k ih => simp only [rdl, ← ih]

theorem rdlD : Primrec fun D : Dat => rdl D D.1 := rdl_primrec.comp Primrec.id Primrec.fst

/-- **The names of the least copy.** -/
theorem nm_primrec : Primrec₂ nm := pr_E (rdlD.comp Primrec.fst) Primrec.snd

theorem nc_primrec : Primrec nc := pr_cnt Primrec.id Primrec.fst

end

/-! ### The patterns -/

theorem sh_primrec : PrimrecPred Sh := by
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
    (PrimrecPred.and (pr_ex_lt (P := fun (D : Dat) a => Tru D (2, a, a, a) ∧ Tru D (3, a, a, a)) n ((t1 2).and (t1 3))) ?_))
  · refine pr_all_lt (P := fun (D : Dat) a => ∀ b < a, Tru D (0, b, a, b)) n ?_
    exact pr_all_lt (P := fun (x : Dat × ℕ) b => Tru x.1 (0, b, x.2, b)) a1 (pr_tru D2 (kk 0) b2 a2 b2)
  · refine pr_all_lt (P := fun (D : Dat) a => Tru D (1, a, a, a) ∨ Tru D (5, a, a, a) ∨ (Tru D (2, a, a, a) ∧ Tru D (3, a, a, a)) ∨
      (∃ b < a, ∃ c < a, Tru D (1, b, c, a) ∧ Tru D (3, c, c, c)) ∨
      (∃ b < a, ∃ c < a, Tru D (2, b, c, a) ∧ Tru D (3, b, b, b) ∧ Tru D (3, c, c, c) ∧ Tru D (4, c, c, c)) ∨ ∃ b < a, ∃ c < a, Tru D (6, b, c, a)) n ?_
    refine (t1 1).or ((t1 5).or (((t1 2).and (t1 3)).or (PrimrecPred.or ?_ (PrimrecPred.or ?_ ?_))))
    · exact two (P := fun D a b c => Tru D (1, b, c, a) ∧ Tru D (3, c, c, c)) ((pr_tru D3 (kk 1) b3 c3 a3).and (pr_tru D3 (kk 3) c3 c3 c3))
    · exact two (P := fun D a b c => Tru D (2, b, c, a) ∧ Tru D (3, b, b, b) ∧ Tru D (3, c, c, c) ∧ Tru D (4, c, c, c))
        ((pr_tru D3 (kk 2) b3 c3 a3).and ((pr_tru D3 (kk 3) b3 b3 b3).and ((pr_tru D3 (kk 3) c3 c3 c3).and (pr_tru D3 (kk 4) c3 c3 c3))))
    · exact two (P := fun D a b c => Tru D (6, b, c, a)) (pr_tru D3 (kk 6) b3 c3 a3)

/-- **Whether D is a pattern is primitive recursive**, by reading the names and comparing the facts. -/
theorem cp_primrec : PrimrecPred CP := (Primrec.eq.comp Primrec.id (typN_primrec.comp rdlD)).and sh_primrec

/-! ### The pattern of a hull -/

theorem nx_primrec : Primrec (nx : Tx ℕ → Tx ℕ) :=
  Primrec.list_foldr (f := fun N : Tx ℕ => N.map nrm) (g := fun _ => []) (h := fun (_ : Tx ℕ) (x : Tm ℕ × Tx ℕ) => put cmp x.1 x.2)
    (Primrec.list_map Primrec.id (nrm_pr.comp Primrec.snd).to₂) (Primrec.const [])
    (((MainMeasSum.put_primrec cmp_pr).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)

theorem mks_primrec : Primrec (mks : ℕ → List (Tx ℕ)) :=
  Primrec.list_map (g := fun (_ : ℕ) i => ([[fn i]] : Tx ℕ)) (Primrec.list_range.comp Primrec.succ) (pr_one (pr_one (pr_fn Primrec.snd)))

theorem hlt_primrec : Primrec (hlt : Nm ℕ → List (Tx ℕ)) :=
  Primrec.list_append.comp (Primrec.list_map (g := fun (t : Nm ℕ) l => ([[(t.1, l)]] : Tx ℕ)) (begs_primrec.comp Primrec.snd)
    (pr_one (pr_one ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)))) (Primrec.list_flatMap (g := fun (_ : Nm ℕ) j => mks j) Primrec.snd (mks_primrec.comp Primrec.snd))

theorem hlL_primrec : Primrec (hlL : Tm ℕ → List (Tx ℕ)) :=
  Primrec.list_append.comp (Primrec.list_map (g := fun (_ : Tm ℕ) K => ([K] : Tx ℕ)) begs_primrec (pr_one Primrec.snd))
    (Primrec.list_flatMap (g := fun (_ : Tm ℕ) t => hlt t) Primrec.id (hlt_primrec.comp Primrec.snd))

theorem hl_primrec : Primrec (hl : Tx ℕ → List (Tx ℕ)) :=
  Primrec.list_append.comp (begs_primrec.comp nx_primrec) (Primrec.list_flatMap (g := fun (_ : Tx ℕ) L => hlL L) nx_primrec (hlL_primrec.comp Primrec.snd))

/-- **The least closed set is computed from names.** -/
theorem hull_primrec : Primrec (hull : List (Tx ℕ) → List (Tx ℕ)) :=
  Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp (Primrec.const _)
    (Primrec.list_flatMap (g := fun (_ : List (Tx ℕ)) N => hl N) Primrec.id (hl_primrec.comp Primrec.snd)))

theorem hs_primrec : Primrec (hs : List (Tx ℕ) → List (Tx ℕ)) := by
  have cx {β : Type} [Primcodable β] {A B : β → Tx ℕ} (hA : Primrec A) (hB : Primrec B) : PrimrecPred fun x => cmpx (A x) (B x) = true :=
    Primrec.eq.comp ((cmpx_primrec Primrec.nat_lt).comp hA hB) (Primrec.const true)
  have i : Primrec fun x : Tx ℕ × List (Tx ℕ) => ins x.1 x.2 := by
    refine Primrec.list_append.comp ?_ (Primrec.list_cons.comp Primrec.fst ?_)
    · exact pr_filter (P := fun (x : Tx ℕ × List (Tx ℕ)) K => cmpx K x.1 = true) Primrec.snd (cx Primrec.snd (Primrec.fst.comp Primrec.fst))
    · exact pr_filter (P := fun (x : Tx ℕ × List (Tx ℕ)) K => cmpx x.1 K = true) Primrec.snd (cx (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.list_foldr (f := fun v => v) (g := fun _ => []) (h := fun (_ : List (Tx ℕ)) (x : Tx ℕ × List (Tx ℕ)) => ins x.1 x.2) Primrec.id (Primrec.const [])
    (i.comp Primrec.snd)

/-- **So is its pattern.** -/
theorem pat_primrec : Primrec (pat : List (Tx ℕ) → Dat) := typN_primrec.comp (hs_primrec.comp hull_primrec)

end LogicUnity.CrossRepo.MainMeasPcl
