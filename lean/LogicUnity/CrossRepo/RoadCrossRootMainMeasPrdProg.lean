import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdCopy
import LogicUnity.CrossRepo.RoadCrossRootMainMeasFinProg

/-!
# The patterns, their translation and their least copies are primitive recursive

`good_primrec`, `tr_primrec`; `nmT D a`: the name of the point a of the least copy of D along ω (`nmT_primrec`).
-/

namespace LogicUnity.CrossRepo.MainMeasPrd
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In nmA nmA_primrec pr_iff nrm_pr)
open LogicUnity.CrossRepo.MainMeasSum (Tm nrm)
open LogicUnity.CrossRepo.MainMeasExp (leastOf leastOf_primrec)
open LogicUnity.CrossRepo.MainMeasMov (pr_all pr_ex pr_all_lt pr_ex_lt pr_imp pr_lt pr_le pr_eq)
open LogicUnity.CrossRepo.MainMeasCalc (Nm)
open LogicUnity.CrossRepo.MainMeasFin (Lt pr_in pr_max pr_code p0 p1 p2 p3 ps pr_lts)

set_option autoImplicit false

section
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem pr_filter {f : α → List β} {P : α → β → Prop} [∀ a b, Decidable (P a b)] (hf : Primrec f) (hP : PrimrecPred fun x : α × β => P x.1 x.2) :
    Primrec fun a => (f a).filter fun b => decide (P a b) := by
  refine (Primrec.list_flatMap (g := fun a b => if P a b then [b] else []) hf
    (Primrec.ite hP (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) (Primrec.const []))).of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    by_cases c : P a b <;> simp [c]

theorem pr_rep {f : α → ℕ} {b : β} (hf : Primrec f) : Primrec fun a => List.replicate (f a) b := by
  refine (Primrec.list_map (g := fun (_ : α) (_ : ℕ) => b) (Primrec.list_range.comp hf) (Primrec.const b)).of_eq fun a => ?_
  rw [List.map_const', List.length_range]

theorem pr_one {g : α → β} (hg : Primrec g) : Primrec fun x => [g x] := Primrec.list_cons.comp hg (Primrec.const [])

variable {D : α → Dat} {f : α → Cd × Bool} {a b k : α → ℕ}

theorem pr_lr (hD : Primrec D) (ha : Primrec a) : PrimrecPred fun x => Lr (D x) (a x) :=
  (pr_in (pr_code (Primrec.const 3) ha ha ha true) (Primrec.snd.comp hD)).and (pr_in (pr_code (Primrec.const 4) ha ha ha true) (Primrec.snd.comp hD))

theorem pr_dc (hD : Primrec D) (ha : Primrec a) (hb : Primrec b) : PrimrecPred fun x => Dc (D x) (a x) (b x) :=
  pr_ex (P := fun x (f : Cd × Bool) => f.1.1 = 0 ∧ f.1.2.1 = a x ∧ f.1.2.2.1 = b x) (Primrec.snd.comp hD)
    ((pr_eq (p0 Primrec.snd) (Primrec.const 0)).and ((pr_eq (p1 Primrec.snd) (ha.comp Primrec.fst)).and (pr_eq (p2 Primrec.snd) (hb.comp Primrec.fst))))

theorem pr_mk (hD : Primrec D) (ha : Primrec a) : PrimrecPred fun x => Mk (D x) (a x) :=
  pr_ex (P := fun x (f : Cd × Bool) => f.2 = true ∧ f.1.1 = 6 ∧ f.1.2.2.1 = a x) (Primrec.snd.comp hD)
    ((ps Primrec.snd).and ((pr_eq (p0 Primrec.snd) (Primrec.const 6)).and (pr_eq (p2 Primrec.snd) (ha.comp Primrec.fst))))

/-! ### Words -/

theorem pr_w0 (hD : Primrec D) (ha : Primrec a) : Primrec fun x => w0 (D x) (a x) :=
  Primrec.list_append.comp (Primrec.ite (pr_lr hD ha) (pr_one (pr_one (pr_one ha))) (Primrec.const []))
    (Primrec.list_append.comp (Primrec.ite (pr_in (pr_code (Primrec.const 1) ha ha ha true) (Primrec.snd.comp hD)) (Primrec.const [[]]) (Primrec.const []))
      (Primrec.ite ((pr_in (pr_code (Primrec.const 2) ha ha ha true) (Primrec.snd.comp hD)).and
        (pr_in (pr_code (Primrec.const 3) ha ha ha true) (Primrec.snd.comp hD))) (Primrec.const [[[]]]) (Primrec.const [])))

theorem pr_w1 {v : α → List (List Wd)} (hv : Primrec v) (ha : Primrec a) (hf : Primrec f) : Primrec fun x => w1 (v x) (a x) (f x) := by
  have A : Primrec fun x => (v x).getD (f x).1.2.1 [] := (Primrec.list_getD ([] : List Wd)).comp hv (p1 hf)
  have B : Primrec fun x => (v x).getD (f x).1.2.2.1 [] := (Primrec.list_getD ([] : List Wd)).comp hv (p2 hf)
  have W : Primrec fun y : (α × Wd) × Wd => y.1.2 := Primrec.snd.comp Primrec.fst
  have W' : Primrec fun y : (α × Wd) × Wd => y.2 := Primrec.snd
  refine Primrec.ite ((ps hf).and (pr_eq (p3 hf) ha)) (Primrec.ite (pr_eq (p0 hf) (Primrec.const 1)) ?_ (Primrec.ite (pr_eq (p0 hf) (Primrec.const 2)) ?_
    (Primrec.const []))) (Primrec.const [])
  · exact Primrec.list_flatMap (g := fun x W => ((v x).getD (f x).1.2.2.1 []).map fun W' => W ++ W') A
      (Primrec.list_map (g := fun (y : α × Wd) W' => y.2 ++ W') (B.comp Primrec.fst) (Primrec.list_append.comp W W'))
  · exact Primrec.list_flatMap (g := fun x (W : Wd) => ((v x).getD (f x).1.2.2.1 []).flatMap fun (W' : Wd) =>
      if W.length = 1 ∧ W'.length = 1 then [[W.flatten ++ W'.flatten]] else []) A
      (Primrec.list_flatMap (g := fun (y : α × Wd) (W' : Wd) => if y.2.length = 1 ∧ W'.length = 1 then [[y.2.flatten ++ W'.flatten]] else []) (B.comp Primrec.fst)
        (Primrec.ite ((pr_eq (Primrec.list_length.comp W) (Primrec.const 1)).and (pr_eq (Primrec.list_length.comp W') (Primrec.const 1)))
          (pr_one (pr_one (Primrec.list_append.comp (Primrec.list_flatten.comp W) (Primrec.list_flatten.comp W')))) (Primrec.const [])))

theorem wrd_primrec : Primrec₂ wrd := by
  have st : Primrec fun x : Dat × (ℕ × List (List Wd)) => (List.range x.1.1).map fun a => (w0 x.1 a ++ x.1.2.flatMap (w1 x.2.2 a)).take 1 := by
    have D' : Primrec fun y : (Dat × (ℕ × List (List Wd))) × ℕ => y.1.1 := Primrec.fst.comp Primrec.fst
    have v' : Primrec fun y : (Dat × (ℕ × List (List Wd))) × ℕ => y.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have L : Primrec fun y : (Dat × (ℕ × List (List Wd))) × ℕ => w0 y.1.1 y.2 ++ y.1.1.2.flatMap (w1 y.1.2.2 y.2) :=
      Primrec.list_append.comp (pr_w0 D' Primrec.snd) (Primrec.list_flatMap (g := fun (y : (Dat × (ℕ × List (List Wd))) × ℕ) f => w1 y.1.2.2 y.2 f)
        (Primrec.snd.comp D') (pr_w1 (v'.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd))
    refine Primrec.list_map (g := fun (x : Dat × (ℕ × List (List Wd))) a => (w0 x.1 a ++ x.1.2.flatMap (w1 x.2.2 a)).take 1)
      (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) ?_
    refine (Primrec.option_getD.comp (Primrec.option_map (Primrec.list_head?.comp L) (pr_one (Primrec.snd (α := (Dat × (ℕ × List (List Wd))) × ℕ))).to₂)
      (Primrec.const [])).of_eq fun y => ?_
    exact (MainMeasExp.take_one _).symm
  refine (Primrec.nat_rec (f := fun _ : Dat => ([] : List (List Wd)))
    (g := fun D (x : ℕ × List (List Wd)) => (List.range D.1).map fun a => (w0 D a ++ D.2.flatMap (w1 x.2 a)).take 1) (Primrec.const _) st).of_eq fun D k => ?_
  induction k with
  | zero => rfl
  | succ k ih => simp only [wrd, ← ih]

theorem wrdD : Primrec fun D : Dat => wrd D D.1 := wrd_primrec.comp Primrec.id Primrec.fst

theorem pr_wo (hD : Primrec D) (ha : Primrec a) : Primrec fun x => wo (D x) (a x) := by
  have : Primrec fun x => (((wrd (D x) (D x).1).getD (a x) []).head?).getD [] :=
    Primrec.option_getD.comp (Primrec.list_head?.comp ((Primrec.list_getD ([] : List Wd)).comp (wrdD.comp hD) ha)) (Primrec.const [])
  refine this.of_eq fun x => ?_
  unfold wo
  cases (wrd (D x) (D x).1).getD (a x) [] <;> rfl

/-- **Whether a code is a pattern is primitive recursive.** -/
theorem good_primrec : PrimrecPred Good := by
  have c1 : PrimrecPred fun D : Dat => ∀ a < D.1, (wrd D D.1).getD a [] ≠ [] :=
    pr_all_lt (P := fun (D : Dat) a => (wrd D D.1).getD a [] ≠ []) Primrec.fst
      (PrimrecPred.not (Primrec.eq.comp ((Primrec.list_getD ([] : List Wd)).comp (wrdD.comp Primrec.fst) Primrec.snd) (Primrec.const [])))
  have D' : Primrec fun x : (Dat × ℕ) × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have a' : Primrec fun x : (Dat × ℕ) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have c2 : PrimrecPred fun D : Dat => ∀ a < D.1, ∀ b < D.1, Lr D a → Lr D b → a ≠ b → Dc D a b :=
    pr_all_lt (P := fun (D : Dat) a => ∀ b < D.1, Lr D a → Lr D b → a ≠ b → Dc D a b) Primrec.fst
      (pr_all_lt (P := fun (x : Dat × ℕ) b => Lr x.1 x.2 → Lr x.1 b → x.2 ≠ b → Dc x.1 x.2 b) (Primrec.fst.comp Primrec.fst)
        (pr_imp (pr_lr D' a') (pr_imp (pr_lr D' Primrec.snd) (pr_imp (pr_eq a' Primrec.snd).not (pr_dc D' a' Primrec.snd)))))
  have c3 : PrimrecPred fun D : Dat => ∀ f ∈ D.2, Okx D f := by
    refine pr_all (P := fun D f => Okx D f) Primrec.snd ?_
    have hD : Primrec fun x : Dat × (Cd × Bool) => x.1 := Primrec.fst
    have hf : Primrec fun x : Dat × (Cd × Bool) => x.2 := Primrec.snd
    have n := Primrec.fst.comp hD
    have i : PrimrecPred fun x : Dat × (Cd × Bool) => In x.1.1 x.2.1 := (pr_lt (p1 hf) n).and ((pr_lt (p2 hf) n).and (pr_lt (p3 hf) n))
    exact (pr_lt (p0 hf) (Primrec.const 7)).and (i.and ((pr_imp (pr_eq (p0 hf) (Primrec.const 5)) (pr_lr hD (p1 hf))).and
      (pr_imp (pr_eq (p0 hf) (Primrec.const 6)) (((pr_lr hD (p1 hf)).and ((pr_lr hD (p2 hf)).and (pr_lr hD (p3 hf)))).and ((pr_mk hD (p2 hf)).and
        ((pr_in (Primrec.const _) (Primrec.snd.comp hD)).and (pr_in (Primrec.const _) (Primrec.snd.comp hD))))))))
  exact c1.and (c2.and c3)

/-! ### Static facts -/

theorem pr_rl (hD : Primrec D) (ha : Primrec a) : Primrec fun x => rl (D x) (a x) :=
  Primrec.list_length.comp (pr_filter (P := fun x b => Lr (D x) b ∧ Lt (D x) b (a x)) (Primrec.list_range.comp (Primrec.fst.comp hD))
    ((pr_lr (hD.comp Primrec.fst) Primrec.snd).and (pr_lts (hD.comp Primrec.fst) Primrec.snd (ha.comp Primrec.fst))))

theorem pr_fn (ha : Primrec a) : Primrec fun x => (fn (a x) : Nm ℕ) := (Primrec.const none).pair (pr_rep ha)

theorem pr_sub {t : α → ℕ → Nm ℕ} {W : α → Wd} (ht : Primrec₂ t) (hW : Primrec W) : Primrec fun x => sub (t x) (W x) :=
  Primrec.list_map (g := fun x (L : List ℕ) => L.map (t x)) hW (Primrec.list_map (g := fun (y : α × List ℕ) a => t y.1 a) Primrec.snd
    (ht.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

theorem pr_nw (hD : Primrec D) (ha : Primrec a) : Primrec fun x => nw (D x) (a x) :=
  pr_sub (t := fun x b => fn (rl (D x) b)) (pr_fn (pr_rl (hD.comp Primrec.fst) Primrec.snd)) (pr_wo hD ha)

theorem pr_eqx {N N' : α → Tx ℕ} (h : Primrec N) (h' : Primrec N') : PrimrecPred fun x => eqx (N x) (N' x) = true :=
  Primrec.eq.comp ((eqx_primrec Primrec.nat_lt).comp h h') (Primrec.const true)

theorem stat_primrec : PrimrecPred Stat := by
  have hD : Primrec fun x : Dat × (Cd × Bool) => x.1 := Primrec.fst
  have hf : Primrec fun x : Dat × (Cd × Bool) => x.2 := Primrec.snd
  have na := pr_nw hD (p1 hf)
  have nb := pr_nw hD (p2 hf)
  have nc := pr_nw hD (p3 hf)
  have iA : PrimrecPred (isA : Tx ℕ → Prop) := pr_ex (P := fun (N : Tx ℕ) L => eqx N [L] = true) Primrec.id (pr_eqx Primrec.fst (pr_one Primrec.snd))
  have iM : PrimrecPred (isM : Tx ℕ → Prop) := (pr_eqx Primrec.id (Primrec.const _)).or
    (pr_ex (P := fun (N : Tx ℕ) L => ∃ t ∈ L, eqx N [[t]] = true) Primrec.id
      (pr_ex (P := fun (y : Tx ℕ × Tm ℕ) t => eqx y.1 [[t]] = true) Primrec.snd (pr_eqx (Primrec.fst.comp Primrec.fst) (pr_one (pr_one Primrec.snd)))))
  refine pr_all (P := fun (D : Dat) f => f.1.1 < 5 → (tst (nw D) f.1 ↔ f.2 = true)) Primrec.snd
    (pr_imp (pr_lt (p0 hf) (Primrec.const 5)) (pr_iff ?_ (ps hf)))
  exact MainMeasPat.pr_if (pr_eq (p0 hf) (Primrec.const 0)) (Primrec.eq.comp ((cmpx_primrec Primrec.nat_lt).comp na nb) (Primrec.const true))
    (MainMeasPat.pr_if (pr_eq (p0 hf) (Primrec.const 1)) (pr_eqx (addx_primrec.comp na nb) nc)
      (MainMeasPat.pr_if (pr_eq (p0 hf) (Primrec.const 2)) (pr_eqx ((mulx_primrec Primrec.nat_lt).comp na nb) nc)
        (MainMeasPat.pr_if (pr_eq (p0 hf) (Primrec.const 3)) (iA.comp na) (iM.comp na))))

/-! ### The numbers of the marks -/

theorem pr_eqq (hD : Primrec D) (ha : Primrec a) (hb : Primrec b) : PrimrecPred fun x => Eqq (D x) (a x) (b x) :=
  (pr_lts hD ha hb).not.and (pr_lts hD hb ha).not

theorem pr_nx (hD : Primrec D) (ha : Primrec a) (hb : Primrec b) : PrimrecPred fun x => Nx (D x) (a x) (b x) := by
  have hf : Primrec fun y : α × (Cd × Bool) => y.2 := Primrec.snd
  have hD' := hD.comp (Primrec.fst (α := α) (β := Cd × Bool))
  exact pr_ex (P := fun x (f : Cd × Bool) => f.2 = false ∧ f.1.1 = 6 ∧ Eqq (D x) f.1.2.1 (a x) ∧ Eqq (D x) f.1.2.2.1 0 ∧ Eqq (D x) f.1.2.2.2 (b x))
    (Primrec.snd.comp hD) ((Primrec.eq.comp (Primrec.snd.comp hf) (Primrec.const false)).and ((pr_eq (p0 hf) (Primrec.const 6)).and
      ((pr_eqq hD' (p1 hf) (ha.comp Primrec.fst)).and ((pr_eqq hD' (p2 hf) (Primrec.const 0)).and (pr_eqq hD' (p3 hf) (hb.comp Primrec.fst))))))

theorem pr_wt (hD : Primrec D) (hk : Primrec k) (ha : Primrec a) (hb : Primrec b) : Primrec fun x => wt (D x) (k x) (a x) (b x) :=
  Primrec.ite ((pr_lr hD ha).and (pr_lts hD ha hb)) (Primrec.ite (pr_nx hD ha hb) (Primrec.nat_add.comp hk (Primrec.const 2)) (Primrec.succ.comp hk))
    (Primrec.const 0)

theorem rd_primrec : Primrec₂ rd := by
  have D' : Primrec fun x : ((Dat × List ℕ) × ℕ) × ℕ => x.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have v' : Primrec fun x : ((Dat × List ℕ) × ℕ) × ℕ => x.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have b' : Primrec fun x : ((Dat × List ℕ) × ℕ) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have row : Primrec fun x : (Dat × List ℕ) × ℕ => ((List.range x.1.1.1).map fun a => wt x.1.1 (x.1.2.getD a 0) a x.2).foldr max 0 :=
    pr_max (Primrec.list_map (g := fun (x : (Dat × List ℕ) × ℕ) a => wt x.1.1 (x.1.2.getD a 0) a x.2)
      (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (pr_wt D' ((Primrec.list_getD 0).comp v' Primrec.snd) Primrec.snd b'))
  exact Primrec.list_map (g := fun (x : Dat × List ℕ) b => ((List.range x.1.1).map fun a => wt x.1 (x.2.getD a 0) a b).foldr max 0)
    (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) row

theorem vt_primrec : Primrec₂ vt := by
  refine (Primrec.nat_rec (f := fun _ : Dat => ([] : List ℕ)) (g := fun D (x : ℕ × List ℕ) => rd D x.2) (Primrec.const _)
    (rd_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).of_eq fun D k => ?_
  induction k with
  | zero => rfl
  | succ k ih => simp only [vt, ← ih]

theorem pr_kv (hD : Primrec D) (ha : Primrec a) : Primrec fun x => kv (D x) (a x) :=
  (Primrec.list_getD 0).comp ((vt_primrec.comp Primrec.id Primrec.fst : Primrec fun D : Dat => vt D D.1).comp hD) ha

theorem kp_primrec : Primrec kp :=
  pr_max (Primrec.list_map (g := fun (D : Dat) a => kv D a + 1)
    (pr_filter (P := fun (D : Dat) a => Mk D a) (Primrec.list_range.comp Primrec.fst) (pr_mk Primrec.fst Primrec.snd))
    (Primrec.succ.comp (pr_kv Primrec.fst Primrec.snd)))

theorem pr_un (hD : Primrec D) (ha : Primrec a) : PrimrecPred fun x => Un (D x) (a x) :=
  pr_ex_lt (P := fun x m => Mk (D x) m ∧ ¬ Lt (D x) m (a x)) (Primrec.fst.comp hD)
    ((pr_mk (hD.comp Primrec.fst) Primrec.snd).and (pr_lts (hD.comp Primrec.fst) Primrec.snd (ha.comp Primrec.fst)).not)

/-! ### The translation -/

theorem pr_cds {k a b c : α → ℕ} {s : α → Bool} (hk : Primrec k) (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hs : Primrec s) :
    Primrec fun x => (((k x, a x, b x, c x), s x) : Cd × Bool) := (hk.pair (ha.pair (hb.pair hc))).pair hs

theorem t1_primrec : Primrec₂ t1 :=
  Primrec.ite (pr_lr Primrec.fst Primrec.snd) (pr_one (pr_code (Primrec.const 4) Primrec.snd Primrec.snd Primrec.snd true))
    (pr_one (pr_code (Primrec.const 1) Primrec.snd Primrec.snd Primrec.snd true))

theorem t2_primrec : Primrec₂ t2 := by
  have hD : Primrec fun x : Dat × (Cd × Bool) => x.1 := Primrec.fst
  have hf : Primrec fun x : Dat × (Cd × Bool) => x.2 := Primrec.snd
  have s := Primrec.snd.comp hf
  exact Primrec.ite ((pr_eq (p0 hf) (Primrec.const 0)).and ((pr_lr hD (p1 hf)).and (pr_lr hD (p2 hf))))
    (pr_one (pr_cds (Primrec.const 0) (p1 hf) (p2 hf) (p1 hf) s))
    (Primrec.ite (pr_eq (p0 hf) (Primrec.const 5)) (pr_one (pr_cds (Primrec.const 2) (p1 hf) (p1 hf) (p1 hf) s))
      (Primrec.ite (pr_eq (p0 hf) (Primrec.const 6))
        (pr_one (pr_cds (Primrec.nat_add.comp (Primrec.const 5) (pr_kv hD (p2 hf))) (p1 hf) (p3 hf) (p1 hf) s)) (Primrec.const [])))

theorem t3_primrec : Primrec₂ t3 := by
  have n : Primrec fun x : Dat × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have i : Primrec fun x : Dat × ℕ => x.2 := Primrec.snd
  have ni := Primrec.nat_add.comp n i
  have ni' := Primrec.nat_add.comp n (Primrec.nat_sub.comp i (Primrec.const 1))
  refine Primrec.list_append.comp (Primrec.list_cons.comp (pr_code (Primrec.const 4) ni ni ni true)
    (pr_one (Primrec.ite (pr_eq i (Primrec.const 0)) (pr_code (Primrec.const 3) n n n true) (pr_code (Primrec.const 5) ni' ni ni true)))) ?_
  refine Primrec.list_map (g := fun (x : Dat × ℕ) j => (((0, x.1.1 + x.2, x.1.1 + j, x.1.1 + x.2), decide (x.2 < j)) : Cd × Bool))
    (Primrec.list_range.comp (kp_primrec.comp Primrec.fst)) ?_
  exact pr_cds (Primrec.const 0) (ni.comp Primrec.fst) (Primrec.nat_add.comp (n.comp Primrec.fst) Primrec.snd) (ni.comp Primrec.fst)
    (pr_lt (i.comp Primrec.fst) Primrec.snd).decide

theorem t4_primrec : Primrec fun x : (Dat × ℕ) × ℕ => t4 x.1.1 x.1.2 x.2 := by
  have hD : Primrec fun x : (Dat × ℕ) × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have a : Primrec fun x : (Dat × ℕ) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have i : Primrec fun x : (Dat × ℕ) × ℕ => x.2 := Primrec.snd
  have ni := Primrec.nat_add.comp (Primrec.fst.comp hD) i
  exact Primrec.ite (pr_lr hD a) (Primrec.list_cons.comp
    (pr_cds (Primrec.const 0) a ni a ((pr_un hD a).and (pr_lt (pr_kv hD a) i)).decide)
    (pr_one (pr_cds (Primrec.const 0) ni a a (pr_imp (pr_un hD a) (pr_lt i (pr_kv hD a))).decide))) (Primrec.const [])

/-- **The translation is primitive recursive.** -/
theorem tr_primrec : Primrec tr := by
  have n : Primrec fun D : Dat => D.1 := Primrec.fst
  have rn := Primrec.list_range.comp n
  have rk := Primrec.list_range.comp kp_primrec
  refine (Primrec.nat_add.comp n kp_primrec).pair (Primrec.list_append.comp (Primrec.list_flatMap rn t1_primrec)
    (Primrec.list_append.comp (Primrec.list_flatMap Primrec.snd t2_primrec) (Primrec.list_append.comp (Primrec.list_flatMap rk t3_primrec)
      (Primrec.list_append.comp (Primrec.list_flatMap (g := fun (D : Dat) a => (List.range (kp D)).flatMap (t4 D a)) rn ?_)
        (Primrec.ite stat_primrec (Primrec.const []) (Primrec.const [((0, 0, 0, 0), true)]))))))
  exact Primrec.list_flatMap (g := fun (x : Dat × ℕ) i => t4 x.1 x.2 i) (rk.comp Primrec.fst) t4_primrec

/-! ### Names of least copies -/

/-- The letters of the least copy along ω. -/
def lt' (D : Dat) (a : ℕ) : Nm ℕ := ((nrm (nmA ((leastOf (tr D)).getD []) a)).head?).getD (fn 0)

/-- **The name of a point of the least copy along ω.** -/
def nmT (D : Dat) (a : ℕ) : Tx ℕ := sub (lt' D) (wo D a)

theorem lt'_primrec : Primrec₂ lt' :=
  Primrec.option_getD.comp (Primrec.list_head?.comp (nrm_pr.comp (nmA_primrec
    (Primrec.option_getD.comp (leastOf_primrec.comp (tr_primrec.comp Primrec.fst)) (Primrec.const [])) Primrec.snd))) (Primrec.const (fn 0))

/-- **It is a primitive recursive function of the pattern.** -/
theorem nmT_primrec : Primrec₂ nmT :=
  pr_sub (t := fun (x : Dat × ℕ) a => lt' x.1 a) (lt'_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) (pr_wo Primrec.fst Primrec.snd)

end

end LogicUnity.CrossRepo.MainMeasPrd
