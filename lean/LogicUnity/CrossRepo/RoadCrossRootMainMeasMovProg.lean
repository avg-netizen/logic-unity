import LogicUnity.CrossRepo.RoadCrossRootMainMeasMovNat
import Mathlib.Computability.Primrec.List

/-!
# The programs for patterns with movers are primitive recursive

`occurs_primrec`: whether a pattern occurs along ω. `occursPow_primrec`: whether it occurs along ω^r, with r as input.
`minCopies_primrec`: the list of its minimal copies along ω.
-/

namespace LogicUnity.CrossRepo.MainMeasMov
open Primrec

set_option autoImplicit false

variable {α β : Type*} [Primcodable α] [Primcodable β]

theorem pr_all {f : α → List β} {P : α → β → Prop} (hf : Primrec f)
    (hP : PrimrecPred fun x : α × β => P x.1 x.2) : PrimrecPred fun a => ∀ b ∈ f a, P a b := by
  have h : PrimrecRel fun (b : β) (a : α) => P a b := hP.comp (Primrec.pair Primrec.snd Primrec.fst)
  exact h.forall_mem_list.comp hf Primrec.id

theorem pr_ex {f : α → List β} {P : α → β → Prop} (hf : Primrec f)
    (hP : PrimrecPred fun x : α × β => P x.1 x.2) : PrimrecPred fun a => ∃ b ∈ f a, P a b := by
  have h : PrimrecRel fun (b : β) (a : α) => P a b := hP.comp (Primrec.pair Primrec.snd Primrec.fst)
  exact h.exists_mem_list.comp hf Primrec.id

theorem pr_all_lt {f : α → ℕ} {P : α → ℕ → Prop} (hf : Primrec f)
    (hP : PrimrecPred fun x : α × ℕ => P x.1 x.2) : PrimrecPred fun a => ∀ b < f a, P a b :=
  (pr_all (Primrec.list_range.comp hf) hP).of_eq fun a => by simp

theorem pr_ex_lt {f : α → ℕ} {P : α → ℕ → Prop} (hf : Primrec f)
    (hP : PrimrecPred fun x : α × ℕ => P x.1 x.2) : PrimrecPred fun a => ∃ b < f a, P a b :=
  (pr_ex (Primrec.list_range.comp hf) hP).of_eq fun a => by simp

theorem pr_imp {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred fun a => p a → q a :=
  (hp.not.or hq).of_eq fun _ => imp_iff_not_or.symm

theorem pr_lt {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => f a < g a :=
  Primrec.nat_lt.comp hf hg

theorem pr_le {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => f a ≤ g a :=
  Primrec.nat_le.comp hf hg

theorem pr_eq {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => f a = g a :=
  Primrec.eq.comp hf hg

theorem pr_get {v : α → List ℕ} {f : α → ℕ} (hv : Primrec v) (hf : Primrec f) :
    Primrec fun a => (v a).getD (f a) 0 := (Primrec.list_getD 0).comp hv hf

/-- A test for all pairs of all movers. -/
theorem pr_tests {D : α → Data} {T : α → ℕ × ℕ → ℕ × ℕ → Prop} (hD : Primrec D)
    (hT : PrimrecPred fun x : α × ((ℕ × ℕ) × (ℕ × ℕ)) => T x.1 x.2.1 x.2.2) :
    PrimrecPred fun a => All (D a) (T a) := by
  have l : Primrec fun x : α × List (ℕ × ℕ) => x.2 := Primrec.snd
  have l' : Primrec fun x : (α × List (ℕ × ℕ)) × (ℕ × ℕ) => x.1.2 := Primrec.snd.comp Primrec.fst
  have t : PrimrecPred fun x : ((α × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => T x.1.1.1 x.1.2 x.2 :=
    hT.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  exact pr_all (P := fun a l => ∀ p ∈ l, ∀ q ∈ l, T a p q) (Primrec.snd.comp hD)
    (pr_all (P := fun x p => ∀ q ∈ x.2, T x.1 p q) l
      (pr_all (P := fun x q => T x.1.1 x.2 q) l' t))

section Pair
variable {m : α → ℕ} {p q : α → ℕ × ℕ} (hm : Primrec m) (hp : Primrec p) (hq : Primrec q)
include hm hp hq

theorem pr_bounds {R : α → Prop} (hR : PrimrecPred R) : PrimrecPred fun a =>
    (p a).1 < m a → (p a).2 < m a → (q a).1 < m a → (q a).2 < m a → R a :=
  pr_imp (pr_lt (Primrec.fst.comp hp) hm) (pr_imp (pr_lt (Primrec.snd.comp hp) hm)
    (pr_imp (pr_lt (Primrec.fst.comp hq) hm) (pr_imp (pr_lt (Primrec.snd.comp hq) hm) hR)))

theorem pr_goodPair : PrimrecPred fun a => GoodPair (m a) (p a) (q a) := by
  have p1 := Primrec.fst.comp hp; have p2 := Primrec.snd.comp hp
  have q1 := Primrec.fst.comp hq; have q2 := Primrec.snd.comp hq
  exact pr_bounds hm hp hq ((pr_le p1 p2).and
    ((pr_imp (pr_lt p1 q1) (pr_lt p2 q2)).and (pr_imp (pr_lt p2 q2) (pr_lt p1 q1))))

theorem pr_copyPair {v : α → List ℕ} (hv : Primrec v) :
    PrimrecPred fun a => CopyPair (m a) (v a) (p a) (q a) := by
  have p1 := pr_get hv (Primrec.fst.comp hp); have p2 := pr_get hv (Primrec.snd.comp hp)
  have q1 := pr_get hv (Primrec.fst.comp hq); have q2 := pr_get hv (Primrec.snd.comp hq)
  exact pr_bounds hm hp hq ((pr_le p1 p2).and
    (pr_imp (pr_le p1 q1) (pr_le (Primrec.nat_add.comp p2 (Primrec.nat_sub.comp q1 p1)) q2)))

end Pair

theorem pr_fitAt {e : α → List ℕ} {i j i' j' : α → ℕ} (he : Primrec e) (hi : Primrec i) (hj : Primrec j)
    (hi' : Primrec i') (hj' : Primrec j') :
    PrimrecPred fun a => FitAt (fun k => (e a).getD k 0) (i a) (j a) (i' a) (j' a) := by
  have up {f : α → ℕ} (hf : Primrec f) : Primrec fun x : α × ℕ => f x.1 := hf.comp Primrec.fst
  have up2 {f : α → ℕ} (hf : Primrec f) : Primrec fun x : (α × ℕ) × ℕ => f x.1.1 :=
    hf.comp (Primrec.fst.comp Primrec.fst)
  have t : Primrec fun x : (α × ℕ) × ℕ => x.2 := Primrec.snd
  have s : Primrec fun x : (α × ℕ) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have ee : Primrec fun x : (α × ℕ) × ℕ => e x.1.1 := he.comp (Primrec.fst.comp Primrec.fst)
  have a1 := pr_all_lt (P := fun (x : α × ℕ) t => i x.1 ≤ t → (e x.1).getD t 0 < (e x.1).getD x.2 0) (up hj)
    (pr_imp (pr_le (up2 hi) t) (pr_lt (pr_get ee t) (pr_get ee s)))
  have a2 := pr_all_lt (P := fun (x : α × ℕ) t => i x.1 ≤ t → (e x.1).getD t 0 ≤ (e x.1).getD x.2 0) (up hi')
    (pr_imp (pr_le (up2 hi) t) (pr_le (pr_get ee t) (pr_get ee s)))
  exact (pr_ex_lt (P := fun a s => j a ≤ s ∧ ∀ t < j a, i a ≤ t → (e a).getD t 0 < (e a).getD s 0) hi'
    ((pr_le (up hj) Primrec.snd).and a1)).or
    (pr_ex_lt (P := fun a s => j a ≤ s ∧ i' a ≤ s ∧ ∀ t < i' a, i a ≤ t → (e a).getD t 0 ≤ (e a).getD s 0) hj'
      ((pr_le (up hj) Primrec.snd).and ((pr_le (up hi') Primrec.snd).and a2)))

theorem pr_box : Primrec₂ box := by
  have g : Primrec₂ fun (B : ℕ) (x : ℕ × List (List ℕ)) =>
      x.2.flatMap fun v => (List.range B).map fun y => v ++ [y] := by
    refine Primrec.list_flatMap (f := fun z : ℕ × (ℕ × List (List ℕ)) => z.2.2)
      (g := fun z v => (List.range z.1).map fun y => v ++ [y]) (Primrec.snd.comp Primrec.snd) ?_
    refine Primrec.list_map (f := fun z : (ℕ × (ℕ × List (List ℕ))) × List ℕ => List.range z.1.1)
      (g := fun z y => z.2 ++ [y]) (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) ?_
    exact Primrec.list_append.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
  refine (Primrec.nat_rec (f := fun _ : ℕ => ([[]] : List (List ℕ))) (Primrec.const _) g).of_eq fun B m => ?_
  induction m with
  | zero => rfl
  | succ m ih => simp only [box, ← ih]

theorem pr_two_pow : Primrec fun m : ℕ => 2 ^ m := by
  refine (Primrec.nat_rec₁ (f := fun _ y : ℕ => 2 * y) 1 (Primrec.nat_double.comp Primrec.snd)).of_eq fun m => ?_
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, ← ih, Nat.mul_comm]

/-- **Occurrence along ω is primitive recursive.** -/
theorem occurs_primrec : PrimrecPred Occurs := by
  have m : Primrec fun x : Data × ((ℕ × ℕ) × (ℕ × ℕ)) => x.1.1 := Primrec.fst.comp Primrec.fst
  have p : Primrec fun x : Data × ((ℕ × ℕ) × (ℕ × ℕ)) => x.2.1 := Primrec.fst.comp Primrec.snd
  have q : Primrec fun x : Data × ((ℕ × ℕ) × (ℕ × ℕ)) => x.2.2 := Primrec.snd.comp Primrec.snd
  have p1 := Primrec.fst.comp p; have p2 := Primrec.snd.comp p
  have q1 := Primrec.fst.comp q; have q2 := Primrec.snd.comp q
  exact pr_tests Primrec.id ((pr_goodPair m p q).and
    (pr_bounds m p q (pr_imp (pr_lt p1 q1) (pr_imp (pr_eq q1 q2) (pr_eq p1 p2)))))

/-- **Occurrence along ω^r is primitive recursive**, in r and the pattern. -/
theorem occursPow_primrec : PrimrecRel OccursPow := by
  have g : PrimrecPred fun x : ℕ × Data => All x.2 fun p q => GoodPair x.2.1 p q :=
    pr_tests (T := fun (x : ℕ × Data) p q => GoodPair x.2.1 p q) Primrec.snd
      (pr_goodPair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd))
  have m : Primrec fun x : ((ℕ × Data) × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have e : Primrec fun x : ((ℕ × Data) × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.1.2 := Primrec.snd.comp Primrec.fst
  have p : Primrec fun x : ((ℕ × Data) × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.2.1 := Primrec.fst.comp Primrec.snd
  have q : Primrec fun x : ((ℕ × Data) × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.2.2 := Primrec.snd.comp Primrec.snd
  have p1 := Primrec.fst.comp p; have p2 := Primrec.snd.comp p
  have q1 := Primrec.fst.comp q; have q2 := Primrec.snd.comp q
  have b : Primrec fun x : ℕ × Data => box x.1 (x.2.1 - 1) :=
    pr_box.comp Primrec.fst (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
  exact g.and (pr_ex (P := fun (x : ℕ × Data) e => All x.2 fun p q => p.1 < x.2.1 → p.2 < x.2.1 → q.1 < x.2.1 →
      q.2 < x.2.1 → p.1 < q.1 → p.1 < p.2 → FitAt (fun i => e.getD i 0) p.1 p.2 q.1 q.2) b
    (pr_tests (T := fun (x : (ℕ × Data) × List ℕ) p q => p.1 < x.1.2.1 → p.2 < x.1.2.1 → q.1 < x.1.2.1 →
      q.2 < x.1.2.1 → p.1 < q.1 → p.1 < p.2 → FitAt (fun i => x.2.getD i 0) p.1 p.2 q.1 q.2)
      (Primrec.snd.comp Primrec.fst)
      (pr_bounds m p q (pr_imp (pr_lt p1 q1) (pr_imp (pr_lt p1 p2) (pr_fitAt e p1 p2 q1 q2))))))

theorem pr_isCopy : PrimrecRel IsCopy := by
  have m : Primrec fun x : (Data × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have v : Primrec fun x : (Data × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.1.2 := Primrec.snd.comp Primrec.fst
  have v' : Primrec fun x : (Data × List ℕ) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have i : Primrec fun x : (Data × List ℕ) × ℕ => x.2 := Primrec.snd
  exact (pr_all_lt (P := fun (x : Data × List ℕ) i => i = 0 ∨ x.2.getD (i-1) 0 < x.2.getD i 0)
    (Primrec.fst.comp Primrec.fst) ((pr_eq i (Primrec.const 0)).or
      (pr_lt (pr_get v' (Primrec.nat_sub.comp i (Primrec.const 1))) (pr_get v' i)))).and
    (pr_tests (T := fun (x : Data × List ℕ) p q => CopyPair x.1.1 x.2 p q) Primrec.fst
      (pr_copyPair m (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd) v))

theorem pr_below {m : α → ℕ} {v w : α → List ℕ} (hm : Primrec m) (hv : Primrec v) (hw : Primrec w) :
    PrimrecPred fun a => Below (m a) (v a) (w a) :=
  pr_all_lt (P := fun a i => (v a).getD i 0 ≤ (w a).getD i 0) hm
    (pr_le (pr_get (hv.comp Primrec.fst) Primrec.snd) (pr_get (hw.comp Primrec.fst) Primrec.snd))

/-- **The list of the minimal copies along ω is a primitive recursive function of the pattern.** -/
theorem minCopies_primrec : Primrec minCopies := by
  have b : Primrec fun D : Data => box (2 ^ D.1) D.1 := pr_box.comp (pr_two_pow.comp Primrec.fst) Primrec.fst
  have D : Primrec fun x : (List ℕ × Data) × List ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have v : Primrec fun x : (List ℕ × Data) × List ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have w : Primrec fun x : (List ℕ × Data) × List ℕ => x.2 := Primrec.snd
  have s : PrimrecPred fun x : (List ℕ × Data) × List ℕ => Stays x.1.2 x.1.1 x.2 :=
    pr_imp (pr_isCopy.comp D w) (pr_imp (pr_below (Primrec.fst.comp D) w v) (pr_below (Primrec.fst.comp D) v w))
  have R : PrimrecRel IsLow :=
    (pr_isCopy.comp Primrec.snd Primrec.fst).and
      (pr_all (P := fun (x : List ℕ × Data) w => Stays x.2 x.1 w) (b.comp Primrec.snd) s)
  exact R.listFilter.comp b Primrec.id

end LogicUnity.CrossRepo.MainMeasMov
