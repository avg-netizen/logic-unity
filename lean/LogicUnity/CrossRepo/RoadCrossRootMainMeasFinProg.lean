import LogicUnity.CrossRepo.RoadCrossRootMainMeasFinPat

/-!
# The conditions for a pattern and the translation are programs

`good_primrec`: whether a code is a pattern is primitive recursive. `tr_primrec`: so is the translation into the old language.
-/

namespace LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp
open LogicUnity.CrossRepo.MainMeasMov (pr_all pr_ex pr_all_lt pr_ex_lt pr_imp pr_lt pr_le pr_eq)

set_option autoImplicit false

section
variable {α β : Type} [Primcodable α] [Primcodable β]

theorem pr_in [DecidableEq β] {f : α → β} {g : α → List β} (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => f a ∈ g a :=
  (pr_ex (P := fun a b => b = f a) hg (Primrec.eq.comp Primrec.snd (hf.comp Primrec.fst))).of_eq fun a => by simp

theorem pr_max {f : α → List ℕ} (hf : Primrec f) : Primrec fun a => (f a).foldr max 0 :=
  Primrec.list_foldr (h := fun (_ : α) (p : ℕ × ℕ) => max p.1 p.2) hf (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

variable {D : α → Dat} {f : α → Cd × Bool} {a b k : α → ℕ}

theorem pr_code {k a b c : α → ℕ} (hk : Primrec k) (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (s : Bool) :
    Primrec fun x => (((k x, a x, b x, c x), s) : Cd × Bool) :=
  (hk.pair (ha.pair (hb.pair hc))).pair (Primrec.const s)

theorem pr_mk (hD : Primrec D) (ha : Primrec a) : PrimrecPred fun x => Mk (D x) (a x) :=
  pr_in (pr_code (Primrec.const 6) ha ha ha true) (Primrec.snd.comp hD)

theorem pr_qs (hD : Primrec D) (ha : Primrec a) : PrimrecPred fun x => Qs (D x) (a x) :=
  (pr_eq ha (Primrec.const 0)).or (pr_mk hD ha)

theorem pr_dn (hD : Primrec D) (ha : Primrec a) (hb : Primrec b) : PrimrecPred fun x => Dn (D x) (a x) (b x) :=
  (pr_in (pr_code (Primrec.const 7) ha hb hb true) (Primrec.snd.comp hD)).or (pr_in (pr_code (Primrec.const 7) ha hb hb false) (Primrec.snd.comp hD))

theorem p0 (hf : Primrec f) : Primrec fun x => (f x).1.1 := Primrec.fst.comp (Primrec.fst.comp hf)
theorem p1 (hf : Primrec f) : Primrec fun x => (f x).1.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hf))
theorem p2 (hf : Primrec f) : Primrec fun x => (f x).1.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp hf)))
theorem p3 (hf : Primrec f) : Primrec fun x => (f x).1.2.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp hf)))
theorem ps (hf : Primrec f) : PrimrecPred fun x => (f x).2 = true := Primrec.eq.comp (Primrec.snd.comp hf) (Primrec.const true)

theorem pr_ok (hD : Primrec D) (hf : Primrec f) : PrimrecPred fun x => Ok (D x) (f x) := by
  have n := Primrec.fst.comp hD
  have i : PrimrecPred fun x => In (D x).1 (f x).1 := (pr_lt (p1 hf) n).and ((pr_lt (p2 hf) n).and (pr_lt (p3 hf) n))
  exact (pr_lt (p0 hf) (Primrec.const 8)).and (i.and ((pr_imp (pr_eq (p0 hf) (Primrec.const 5)) (pr_mk hD (p2 hf))).and
    ((pr_imp (pr_eq (p0 hf) (Primrec.const 6)) (pr_imp (ps hf) ((pr_mk hD (p1 hf)).and
      (pr_in (pr_code (Primrec.const 4) (p1 hf) (p1 hf) (p1 hf) true) (Primrec.snd.comp hD))))).and
      (pr_imp (pr_eq (p0 hf) (Primrec.const 7)) ((pr_qs hD (p1 hf)).and (pr_mk hD (p2 hf)))))))

/-- **Whether a code is a pattern is primitive recursive.** -/
theorem good_primrec : PrimrecPred Good := by
  have c1 : PrimrecPred fun D : Dat => ((3, 0, 0, 0), true) ∈ D.2 := pr_in (Primrec.const _) Primrec.snd
  have c2 : PrimrecPred fun D : Dat => ∀ f ∈ D.2, Ok D f := pr_all (P := fun D f => Ok D f) Primrec.snd (pr_ok Primrec.fst Primrec.snd)
  have D' : Primrec fun x : (Dat × ℕ) × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have a' : Primrec fun x : (Dat × ℕ) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have c3 : PrimrecPred fun D : Dat => ∀ a < D.1, ∀ b < D.1, Qs D a → Mk D b → a ≠ b → Dn D a b :=
    pr_all_lt (P := fun (D : Dat) a => ∀ b < D.1, Qs D a → Mk D b → a ≠ b → Dn D a b) Primrec.fst
      (pr_all_lt (P := fun (x : Dat × ℕ) b => Qs x.1 x.2 → Mk x.1 b → x.2 ≠ b → Dn x.1 x.2 b) (Primrec.fst.comp Primrec.fst)
        (pr_imp (pr_qs D' a') (pr_imp (pr_mk D' Primrec.snd) (pr_imp (pr_eq a' Primrec.snd).not (pr_dn D' a' Primrec.snd)))))
  exact isFull_primrec.and (c1.and (c2.and c3))

theorem pr_lts (hD : Primrec D) (ha : Primrec a) (hb : Primrec b) : PrimrecPred fun x => Lt (D x) (a x) (b x) :=
  pr_ex (P := fun x (f : Cd × Bool) => f.2 = true ∧ f.1.1 = 0 ∧ f.1.2.1 = a x ∧ f.1.2.2.1 = b x) (Primrec.snd.comp hD)
    ((ps Primrec.snd).and ((pr_eq (p0 Primrec.snd) (Primrec.const 0)).and ((pr_eq (p1 Primrec.snd) (ha.comp Primrec.fst)).and
      (pr_eq (p2 Primrec.snd) (hb.comp Primrec.fst)))))

theorem pr_wt (hD : Primrec D) (hk : Primrec k) (ha : Primrec a) (hb : Primrec b) : Primrec fun x => wt (D x) (k x) (a x) (b x) :=
  Primrec.ite (pr_in (pr_code (Primrec.const 7) ha hb hb true) (Primrec.snd.comp hD)) (Primrec.succ.comp hk)
    (Primrec.ite ((pr_in (pr_code (Primrec.const 7) ha hb hb false) (Primrec.snd.comp hD)).and
      ((pr_eq ha (Primrec.const 0)).or (pr_lts hD ha hb))) (Primrec.nat_add.comp hk (Primrec.const 2)) (Primrec.const 0))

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

theorem vt_last : Primrec fun D : Dat => vt D (2 * D.1) := vt_primrec.comp Primrec.id (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)

theorem pr_kv (hD : Primrec D) (ha : Primrec a) : Primrec fun x => kv (D x) (a x) := (Primrec.list_getD 0).comp (vt_last.comp hD) ha

theorem fits_primrec : PrimrecPred Fits := by
  have D' : Primrec fun x : Dat × (Cd × Bool) => x.1 := Primrec.fst
  have f' : Primrec fun x : Dat × (Cd × Bool) => x.2 := Primrec.snd
  refine (pr_eq (pr_kv Primrec.id (Primrec.const 0)) (Primrec.const 0)).and
    (pr_all (P := fun (D : Dat) f => (f.1.1 = 6 → f.2 = true → 1 ≤ kv D f.1.2.1) ∧ (f.1.1 = 7 → (f.2 = true ↔ kv D f.1.2.2.1 = kv D f.1.2.1 + 1)))
      Primrec.snd ((pr_imp (pr_eq (p0 f') (Primrec.const 6)) (pr_imp (ps f') (pr_le (Primrec.const 1) (pr_kv D' (p1 f'))))).and
        (pr_imp (pr_eq (p0 f') (Primrec.const 7)) ?_)))
  have e : PrimrecPred fun x : Dat × (Cd × Bool) => kv x.1 x.2.1.2.2.1 = kv x.1 x.2.1.2.1 + 1 :=
    pr_eq (pr_kv D' (p2 f')) (Primrec.succ.comp (pr_kv D' (p1 f')))
  exact ((pr_imp (ps f') e).and (pr_imp e (ps f'))).of_eq fun x => iff_iff_implies_and_implies.symm

theorem top_primrec : Primrec top := Primrec.succ.comp (pr_max vt_last)

theorem tf_primrec : Primrec₂ tf := by
  have D' : Primrec fun x : Dat × (Cd × Bool) => x.1 := Primrec.fst
  have f' : Primrec fun x : Dat × (Cd × Bool) => x.2 := Primrec.snd
  have num {a : Dat × (Cd × Bool) → ℕ} (ha : Primrec a) : Primrec fun x => 5 + (kv x.1 (a x) - 1) :=
    Primrec.nat_add.comp (Primrec.const 5) (Primrec.nat_sub.comp (pr_kv D' ha) (Primrec.const 1))
  have one {g : Dat × (Cd × Bool) → Cd × Bool} (hg : Primrec g) : Primrec fun x => [g x] := Primrec.list_cons.comp hg (Primrec.const [])
  refine Primrec.ite (pr_lt (p0 f') (Primrec.const 5)) (one f') (Primrec.ite (pr_eq (p0 f') (Primrec.const 5))
    (one (((num (p2 f')).pair ((p1 f').pair ((p3 f').pair (Primrec.const 0)))).pair (Primrec.snd.comp f')))
    (Primrec.ite (pr_eq (p0 f') (Primrec.const 6)) (Primrec.ite (ps f')
      (one (pr_code (num (p1 f')) (Primrec.const 0) (p1 f') (Primrec.const 0) true))
      (Primrec.list_map (g := fun (x : Dat × (Cd × Bool)) j => (((5 + j, 0, x.2.1.2.1, 0), false) : Cd × Bool))
        (Primrec.list_range.comp (top_primrec.comp D'))
        (pr_code (Primrec.nat_add.comp (Primrec.const 5) Primrec.snd) (Primrec.const 0) ((p1 f').comp Primrec.fst) (Primrec.const 0) false)))
      (Primrec.const [])))

/-- **The translation is primitive recursive.** -/
theorem tr_primrec : Primrec tr :=
  Primrec.fst.pair (Primrec.list_append.comp (Primrec.list_flatMap Primrec.snd tf_primrec)
    (Primrec.ite fits_primrec (Primrec.const []) (Primrec.const [((0, 0, 0, 0), true)])))

end

end LogicUnity.CrossRepo.MainMeasFin
