import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothFill

/-!
# Closed patterns with movers pass the whole benchmark test

The level `closedMovers`: the patterns are the closed patterns with movers (`Closed`), the worlds are the infinite ordinals α as index orders, and the copies are those of
the level `movers`.

* `closed_primrec`: whether a pattern is closed is decided by a primitive recursive test.
* `closedMovers_passes`: the level passes all five parts of the test. The comparison of names is one program for all worlds.
* `Follows`: the embeddings. A map g between index orders follows the shifts if it is increasing and for every increasing σ and every finite set F of indices there is an
  increasing σ' with σ' (g x) = g (σ x) for x in F. `follows_iff`: these are the maps that carry copies to copies, for all patterns with movers.
  `follows_nat`: from ω to ω these are the increasing maps whose gaps do not decrease.
-/

namespace LogicUnity.CrossRepo.MainMeasBoth
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm put ltG pw_pos sm_lt put_primrec ltG_primrec)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainBench (Level Inf computablePred_of)

set_option autoImplicit false

universe u

/-! ### Programs -/

section
variable {A : Type*} [Primcodable A]

theorem nl_primrec : Primrec₂ nl := Primrec.nat_lt.decide

theorem lnorm_primrec : Primrec lnorm :=
  Primrec.list_foldr (h := fun (_ : List ℕ) (p : ℕ × List ℕ) => put nl p.1 p.2) Primrec.id (Primrec.const [])
    ((put_primrec nl_primrec).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

theorem leB_primrec : Primrec₂ leB :=
  Primrec.not.comp ((ltG_primrec nl_primrec).comp (lnorm_primrec.comp Primrec.snd) (lnorm_primrec.comp Primrec.fst))

theorem pr_mem {B : Type*} [Primcodable B] {f : A → B} {l : A → List B} (hf : Primrec f) (hl : Primrec l) : PrimrecPred fun a => f a ∈ l a :=
  (pr_ex (P := fun a b => b = f a) hl (Primrec.eq.comp Primrec.snd (hf.comp Primrec.fst))).of_eq fun a => by simp

theorem gaps_primrec : PrimrecRel Gaps := by
  have m : Primrec fun x : Data × List ℕ => x.1.1 - 1 := Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1)
  -- the second part
  have two : PrimrecPred fun x : Data × List ℕ => ∀ i < x.1.1 - 1, x.2.getD i 0 = 0 ∨ ∃ l ∈ x.1.2, (i+1, i+1) ∈ l ∧
      ∃ t < i, x.2.getD i 0 = x.2.getD t 0 + 1 ∧ ∃ b < i, b ≤ t ∧ (b, i) ∈ l := by
    refine pr_all_lt (P := fun (x : Data × List ℕ) i => x.2.getD i 0 = 0 ∨ ∃ l ∈ x.1.2, (i+1, i+1) ∈ l ∧
      ∃ t < i, x.2.getD i 0 = x.2.getD t 0 + 1 ∧ ∃ b < i, b ≤ t ∧ (b, i) ∈ l) m ?_
    have e : Primrec fun y : (Data × List ℕ) × ℕ => y.1.2 := Primrec.snd.comp Primrec.fst
    refine (pr_eq (pr_get e Primrec.snd) (Primrec.const 0)).or ?_
    refine pr_ex (P := fun (y : (Data × List ℕ) × ℕ) l => (y.2+1, y.2+1) ∈ l ∧
      ∃ t < y.2, y.1.2.getD y.2 0 = y.1.2.getD t 0 + 1 ∧ ∃ b < y.2, b ≤ t ∧ (b, y.2) ∈ l)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) ?_
    have i : Primrec fun z : ((Data × List ℕ) × ℕ) × List (ℕ × ℕ) => z.1.2 := Primrec.snd.comp Primrec.fst
    refine (pr_mem (Primrec.pair (Primrec.succ.comp i) (Primrec.succ.comp i)) Primrec.snd).and ?_
    refine pr_ex_lt (P := fun (z : ((Data × List ℕ) × ℕ) × List (ℕ × ℕ)) t => z.1.1.2.getD z.1.2 0 = z.1.1.2.getD t 0 + 1 ∧
      ∃ b < z.1.2, b ≤ t ∧ (b, z.1.2) ∈ z.2) i ?_
    have e' : Primrec fun w : (((Data × List ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ => w.1.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have i' : Primrec fun w : (((Data × List ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ => w.1.1.2 := i.comp Primrec.fst
    refine (pr_eq (pr_get e' i') (Primrec.succ.comp (pr_get e' Primrec.snd))).and ?_
    refine pr_ex_lt (P := fun (w : (((Data × List ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ) b => b ≤ w.2 ∧ (b, w.1.1.2) ∈ w.1.2) i' ?_
    exact (pr_le Primrec.snd (Primrec.snd.comp Primrec.fst)).and
      (pr_mem (Primrec.pair Primrec.snd (i'.comp Primrec.fst)) (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have D : Primrec fun x : (Data × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have e : Primrec fun x : (Data × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.1.2 := Primrec.snd.comp Primrec.fst
  have p : Primrec fun x : (Data × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.2.1 := Primrec.fst.comp Primrec.snd
  have q : Primrec fun x : (Data × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.2.2 := Primrec.snd.comp Primrec.snd
  have p1 := Primrec.fst.comp p; have p2 := Primrec.snd.comp p
  have q1 := Primrec.fst.comp q; have q2 := Primrec.snd.comp q
  have tk {f : (Data × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ} (hf : Primrec f) : Primrec fun x : (Data × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.1.2.take (f x) := Primrec.list_take.comp hf e
  have t : PrimrecPred fun x : (Data × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
      leB (x.1.2.take x.2.1.2 ++ seg x.1.2 x.2.1.1 x.2.2.1) (x.1.2.take x.2.2.2) = true :=
    Primrec.eq.comp (leB_primrec.comp (Primrec.list_append.comp (tk p2) (Primrec.list_drop.comp p1 (tk q1))) (tk q2)) (Primrec.const true)
  exact (pr_eq (Primrec.list_length.comp Primrec.snd) m).and (two.and
    (pr_tests (T := fun (x : Data × List ℕ) p q => p.1 < x.1.1 → p.2 < x.1.1 → q.1 < x.1.1 → q.2 < x.1.1 →
      p.1 ≤ p.2 ∧ (p.1 ≤ q.1 → leB (x.2.take p.2 ++ seg x.2 p.1 q.1) (x.2.take q.2) = true)) Primrec.fst
      (pr_bounds D p q ((pr_le p1 p2).and (pr_imp (pr_le p1 q1) t)))))

theorem gbox_primrec : Primrec fun D : Data => box D.1 (D.1 - 1) :=
  pr_box.comp Primrec.fst (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))

/-- **Whether a pattern is closed is decided by a primitive recursive test.** -/
theorem closed_primrec : PrimrecPred Closed := pr_ex (P := fun D e => Gaps D e) gbox_primrec gaps_primrec

open Classical in
/-- The gaps of a closed pattern. -/
noncomputable def gapsOf (D : Data) : List ℕ := ((box D.1 (D.1 - 1)).filter fun e => decide (Gaps D e)).headI

open Classical in
theorem gapsOf_spec {D : Data} (c : Closed D) : Gaps D (gapsOf D) := by
  obtain ⟨e, he, g⟩ := c
  have m : e ∈ (box D.1 (D.1 - 1)).filter fun e => decide (Gaps D e) := List.mem_filter.mpr ⟨he, decide_eq_true g⟩
  unfold gapsOf
  revert m
  cases h : (box D.1 (D.1 - 1)).filter fun e => decide (Gaps D e) with
  | nil => exact fun m => absurd m List.not_mem_nil
  | cons e' l =>
    intro _
    have : e' ∈ (box D.1 (D.1 - 1)).filter fun e => decide (Gaps D e) := by rw [h]; exact List.mem_cons_self
    exact of_decide_eq_true (List.mem_filter.mp this).2

open Classical in
theorem gapsOf_primrec : Primrec gapsOf := by
  have R : PrimrecRel fun (e : List ℕ) (D : Data) => Gaps D e := gaps_primrec.comp Primrec.snd Primrec.fst
  exact Primrec.list_headI.comp ((R.listFilter.comp gbox_primrec Primrec.id).of_eq fun D => by congr)

end

/-! ### The embeddings -/

/-- g follows the shifts. -/
def Follows {I J : Type*} [Preorder I] [Preorder J] (g : I → J) : Prop :=
  StrictMono g ∧ ∀ σ : I → I, StrictMono σ → ∀ F : Finset I, ∃ σ' : J → J, StrictMono σ' ∧ ∀ x ∈ F, σ' (g x) = g (σ x)

/-- Maps that follow the shifts carry copies to copies, for every pattern with movers. -/
theorem Follows.carries {I J : Type*} [LinearOrder I] [LinearOrder J] {g : I → J} (hg : Follows g) (D : Data) {ρ : Fin D.1 → I} (hρ : StrictMono ρ)
    (E : Ext (rel D) ρ) : StrictMono (g ∘ ρ) ∧ Ext (rel D) (g ∘ ρ) := by
  classical
  refine ⟨hg.1.comp hρ, fun a => ?_⟩
  obtain ⟨σ, hσ, H⟩ := E a
  obtain ⟨σ', hσ', K⟩ := hg.2 σ hσ (Finset.univ.image ρ)
  exact ⟨σ', hσ', fun i j h => (K _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans (congrArg g (H i j h))⟩

/-- **The maps that carry the copies of closed patterns to copies are those that follow the shifts.** -/
theorem follows_iff {α β : Ordinal.{u}} (g : Iio α → Iio β) : Follows g ↔
    ∀ (D : Data), Closed D → ∀ ρ : Fin D.1 → Iio α, StrictMono ρ → Ext (rel D) ρ → StrictMono (g ∘ ρ) ∧ Ext (rel D) (g ∘ ρ) := by
  classical
  constructor
  · exact fun hg D _ ρ hρ E => hg.carries D hρ E
  · intro H
    -- the same for all patterns
    have all (D : Data) (ρ : Fin D.1 → Iio α) (hρ : StrictMono ρ) (E : Ext (rel D) ρ) : StrictMono (g ∘ ρ) ∧ Ext (rel D) (g ∘ ρ) := by
      obtain ⟨Q, P, X, cQ, c, h1, h2, h3⟩ := fill D hρ E
      obtain ⟨k1, k2⟩ := H Q cQ X h1 h2
      rw [← h3]
      exact c.copy k1 k2
    constructor
    · intro x y l
      have s : StrictMono (![x, y] : Fin 2 → Iio α) := by
        refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
        fin_cases i; exact l
      have := (all (2, []) ![x, y] s fun a => absurd a.2 List.not_mem_nil).1 (show (0 : Fin 2) < 1 by decide)
      exact this
    · intro σ hσ F
      let S : Finset (Iio α) := F ∪ F.image σ
      let ρ : Fin S.card → Iio α := S.orderEmbOfFin rfl
      have hρ : StrictMono ρ := (S.orderEmbOfFin rfl).strictMono
      have sur {x : Iio α} (hx : x ∈ S) : ∃ i, ρ i = x := by
        have : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
        exact this
      let L : List (ℕ × ℕ) := ((List.finRange S.card).flatMap fun i => ((List.finRange S.card).filter fun j => decide (σ (ρ i) = ρ j)).map fun j =>
        (i.val, j.val))
      have hL (i j : Fin S.card) : (i.val, j.val) ∈ L ↔ σ (ρ i) = ρ j := by
        simp only [L, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Prod.mk.injEq]
        constructor
        · rintro ⟨i', j', h, e1, e2⟩
          rwa [Fin.ext e1, Fin.ext e2] at h
        · exact fun h => ⟨i, j, h, rfl, rfl⟩
      obtain ⟨σ', hσ', K⟩ := (all (S.card, [L]) ρ hρ (by
        rintro ⟨l, hl⟩
        obtain rfl := List.mem_singleton.mp hl
        exact ⟨σ, hσ, fun i j h => (hL i j).mp h⟩)).2 ⟨L, List.mem_singleton.mpr rfl⟩
      refine ⟨σ', hσ', fun x hx => ?_⟩
      obtain ⟨i, rfl⟩ := sur (Finset.mem_union_left _ hx)
      obtain ⟨j, hj⟩ := sur (Finset.mem_union_right _ (Finset.mem_image_of_mem σ hx))
      rw [← hj]
      exact K i j ((hL i j).mpr hj.symm)

/-- **From ω to ω these are the increasing maps whose gaps do not decrease.** -/
theorem follows_nat (g : ℕ → ℕ) : Follows g ↔ StrictMono g ∧ ∀ n, g (n+1) - g n ≤ g (n+2) - g (n+1) := by
  refine and_congr_right fun hg => ⟨fun H n => ?_, fun H σ hσ F => ?_⟩
  · obtain ⟨σ', hσ', K⟩ := H (· + 1) (fun _ _ l => Nat.add_lt_add_right l 1) {n, n+1}
    have h1 := K n (by simp)
    have h2 := K (n+1) (by simp)
    have := hσ'.add_le_nat (g (n+1) - g n) (g n)
    have l1 := hg (Nat.lt_succ_self n)
    have l2 := hg (Nat.lt_succ_self (n+1))
    rw [Nat.sub_add_cancel l1.le, h1, h2] at this
    simp only [Nat.succ_eq_add_one] at *
    have e : n + 1 + 1 = n + 2 := rfl
    rw [e] at this l2
    omega
  · have step : ∀ a k, g (a+1) - g a ≤ g (a+k+1) - g (a+k) := by
      intro a k
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact ih.trans (H (a+k))
    have gap : ∀ d a k, g (a+d) + g (a+k) ≤ g (a+k+d) + g a := by
      intro d
      induction d with
      | zero => intro a k; exact (Nat.add_comm _ _).le
      | succ d ih =>
        intro a k
        have h1 := ih a k
        have h2 := step (a+d) k
        have l1 := hg (Nat.lt_succ_self (a+d))
        have l2 := hg (Nat.lt_succ_self (a+k+d))
        simp only [Nat.succ_eq_add_one] at l1 l2
        rw [show a + d + k = a + k + d by omega] at h2
        have e1 : a + (d+1) = a + d + 1 := rfl
        have e2 : a + k + (d+1) = a + k + d + 1 := rfl
        rw [e1, e2]
        omega
    obtain ⟨σ', hσ', K⟩ := (MainMeasCalc.nat_iff (F.toList.map fun x => (g x, g (σ x)))).mpr fun p hp q hq => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hq
      refine ⟨hg.monotone hσ.le_apply, fun l => ?_⟩
      have l : x ≤ y := hg.le_iff_le.mp l
      have ad := hσ.add_le_nat (y - x) x
      rw [Nat.sub_add_cancel l] at ad
      have ge : x ≤ σ x := hσ.le_apply
      have := gap (y - x) x (σ x - x)
      rw [Nat.add_sub_cancel' l, Nat.add_sub_cancel' ge] at this
      have m : g (σ x + (y - x)) ≤ g (σ y) := hg.monotone (by omega)
      have := hg.monotone l
      dsimp only
      omega
    exact ⟨σ', hσ', fun x hx => K _ (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩)⟩

/-! ### The level -/

open Classical in
/-- The codes of the closed patterns. -/
@[implicit_reducible] noncomputable def closedCode : Primcodable {D : Data // Closed D} := Primcodable.subtype closed_primrec

open Classical in
theorem val_primrec : letI := closedCode; Primrec (Subtype.val : {D : Data // Closed D} → Data) :=
  Primrec.subtype_val (hp := closed_primrec)

/-- **The closed patterns with movers.** -/
noncomputable def closedMovers : Level.{u+1, u+1} where
  Pat := {D : Data // Closed D}
  code := closedCode
  size D := D.1.1
  size_comp := letI := closedCode; (Primrec.fst.comp val_primrec).to_comp
  World := Inf.{u}
  Pt w := Iio w.1
  Copy D _ ρ := StrictMono ρ ∧ Ext (rel D.1) ρ
  Emb _ _ g := Follows g

/-- The least copy of a closed pattern. -/
theorem least_copy (D : closedMovers.{u}.Pat) (w : closedMovers.{u}.World) (o : closedMovers.Occurs D w) :
    ∃ c, closedMovers.LeastCopy D w c ∧ ∀ i, (c i).1 = pl (gapsOf D.1) i.val := by
  obtain ⟨τ, hτ, E⟩ := o
  have g := gapsOf_spec D.2
  obtain ⟨b, h1, h2, -⟩ := closed_least g hτ E
  refine ⟨fun i => ⟨pl (gapsOf D.1) i.val, b i⟩, ⟨⟨h1, h2⟩, fun d hd i => ?_⟩, fun _ => rfl⟩
  obtain ⟨_, _, _, h3⟩ := closed_least g hd.1 hd.2
  exact h3 i

/-- The comparison of names. -/
noncomputable def cmpG (p : (closedMovers.{u}.Pat × ℕ) × (closedMovers.{u}.Pat × ℕ)) : Bool :=
  leB ((gapsOf p.1.1.1).take p.1.2) ((gapsOf p.2.1.1).take p.2.2)

theorem closedMovers_uniform : closedMovers.{u}.Uniform := by
  letI := closedCode
  refine ⟨cmpG, ?_, fun w D D' o o' => ?_⟩
  · have v {f : (closedMovers.{u}.Pat × ℕ) × (closedMovers.{u}.Pat × ℕ) → closedMovers.{u}.Pat × ℕ} (hf : Primrec f) :
        Primrec fun p => (gapsOf (f p).1.1).take (f p).2 :=
      Primrec.list_take.comp (Primrec.snd.comp hf) (gapsOf_primrec.comp (val_primrec.comp (Primrec.fst.comp hf)))
    exact (leB_primrec.comp (v Primrec.fst) (v Primrec.snd)).to_comp
  · obtain ⟨c, hc, ec⟩ := least_copy D w o
    obtain ⟨d, hd, ed⟩ := least_copy D' w o'
    refine ⟨c, d, hc, hd, fun i j => ?_⟩
    change _ ↔ (c i).1 ≤ (d j).1
    rw [ec, ed]
    exact leB_iff cast_strict _ _

theorem sm_val : ∀ l : List ℕ, sm Nat.cast l = MainMeasCalc.val.{u} l
  | [] => rfl
  | a :: l => by rw [sm, MainMeasCalc.val, sm_val l, MainCoitPart.W, opow_natCast]

/-- The test for occurrence along the sum of the powers with the exponents A. -/
def OccA (A : List ℕ) (D : Data) : Prop := (∀ i < D.1, leB ((gapsOf D).take i ++ [0]) A = true) ∧
  ∀ l ∈ D.2, ∀ p ∈ l, p.1 < D.1 → p.2 < D.1 → ∀ t < p.2, p.1 ≤ t → leB ((gapsOf D).take p.1 ++ [(gapsOf D).getD t 0 + 1]) A = true

theorem occA_primrec (A : List ℕ) : PrimrecPred (OccA A) := by
  have le {B : Type} [Primcodable B] {D : B → Data} {i k : B → ℕ} (hD : Primrec D) (hi : Primrec i) (hk : Primrec k) :
      PrimrecPred fun x => leB ((gapsOf (D x)).take (i x) ++ [k x]) A = true :=
    Primrec.eq.comp (leB_primrec.comp (Primrec.list_append.comp (Primrec.list_take.comp hi (gapsOf_primrec.comp hD))
      (Primrec.list_cons.comp hk (Primrec.const []))) (Primrec.const A)) (Primrec.const true)
  refine (pr_all_lt (P := fun (D : Data) i => leB ((gapsOf D).take i ++ [0]) A = true) Primrec.fst (le Primrec.fst Primrec.snd (Primrec.const 0))).and ?_
  refine pr_all (P := fun (D : Data) l => ∀ p ∈ l, p.1 < D.1 → p.2 < D.1 → ∀ t < p.2, p.1 ≤ t →
    leB ((gapsOf D).take p.1 ++ [(gapsOf D).getD t 0 + 1]) A = true) Primrec.snd ?_
  refine pr_all (P := fun (x : Data × List (ℕ × ℕ)) p => p.1 < x.1.1 → p.2 < x.1.1 → ∀ t < p.2, p.1 ≤ t →
    leB ((gapsOf x.1).take p.1 ++ [(gapsOf x.1).getD t 0 + 1]) A = true) Primrec.snd ?_
  have m : Primrec fun y : (Data × List (ℕ × ℕ)) × (ℕ × ℕ) => y.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have p1 : Primrec fun y : (Data × List (ℕ × ℕ)) × (ℕ × ℕ) => y.2.1 := Primrec.fst.comp Primrec.snd
  have p2 : Primrec fun y : (Data × List (ℕ × ℕ)) × (ℕ × ℕ) => y.2.2 := Primrec.snd.comp Primrec.snd
  refine pr_imp (pr_lt p1 m) (pr_imp (pr_lt p2 m) ?_)
  refine pr_all_lt (P := fun (y : (Data × List (ℕ × ℕ)) × (ℕ × ℕ)) t => y.2.1 ≤ t →
    leB ((gapsOf y.1.1).take y.2.1 ++ [(gapsOf y.1.1).getD t 0 + 1]) A = true) p2 ?_
  have D : Primrec fun z : ((Data × List (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => z.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  exact pr_imp (pr_le (p1.comp Primrec.fst) Primrec.snd) (le D (p1.comp Primrec.fst) (Primrec.succ.comp (pr_get (gapsOf_primrec.comp D) Primrec.snd)))

theorem occA_iff {A : List ℕ} {D : Data} (c : Closed D) : OccA A D ↔ Along (sm.{u} Nat.cast A) (rel D) := by
  have g := gapsOf_spec c
  rw [closed_along g]
  have one (i k : ℕ) : leB ((gapsOf D).take i ++ [k]) A = true ↔ pl.{u} (gapsOf D) i + ω ^ (k : Ordinal.{u}) ≤ sm Nat.cast A := by
    rw [leB_iff cast_strict.{u}, sm_app]; simp [sm, plc]
  refine and_congr ⟨fun H i => ?_, fun H i hi => ?_⟩ ⟨fun H a i j h t h1 h2 => ?_, fun H l hl p hp p1 p2 t h1 h2 => ?_⟩
  · have := (one i 0).mp (H i i.2)
    rw [Nat.cast_zero, opow_zero, ← Order.succ_eq_add_one, Order.succ_le_iff] at this
    exact this
  · refine (one i 0).mpr ?_
    rw [Nat.cast_zero, opow_zero, ← Order.succ_eq_add_one, Order.succ_le_iff]
    exact H ⟨i, hi⟩
  · exact (one _ _).mp (H a.1 a.2 _ h i.2 j.2 t h2 h1)
  · exact (one _ _).mpr (H ⟨l, hl⟩ ⟨_, p1⟩ ⟨_, p2⟩ hp t h2 h1)

/-- **Along every infinite index order it is decidable which closed patterns occur.** -/
theorem closedMovers_occ (w : closedMovers.{u}.World) : closedMovers.Occ w := by
  classical
  letI := closedCode
  by_cases h : ω ^ (ω : Ordinal.{u}) ≤ w.1
  · refine computablePred_of (Computable.const true) fun D => iff_of_true rfl ?_
    exact closed_high h D.2
  · obtain ⟨A, hA⟩ := MainMeasCalc.exists_val w.1 (not_le.mp h)
    rw [← sm_val] at hA
    obtain ⟨_, k⟩ := occA_primrec A
    refine computablePred_of (k.comp val_primrec).to_comp fun D => decide_eq_true_iff.trans ((occA_iff.{u} D.2).trans ?_)
    rw [hA]; exact Iff.rfl

/-- **The closed patterns with movers pass the whole test.** -/
theorem closedMovers_passes : closedMovers.{u}.Passes :=
  Level.passes_of closedMovers_occ closedMovers_uniform fun _ _ g =>
    ⟨fun H => (follows_iff g).mpr fun D c _ hρ E => H ⟨D, c⟩ _ ⟨hρ, E⟩, fun H D _ hρ => H.carries D.1 hρ.1 hρ.2⟩

end LogicUnity.CrossRepo.MainMeasBoth

