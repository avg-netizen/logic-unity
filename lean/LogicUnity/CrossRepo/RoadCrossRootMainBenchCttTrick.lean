import LogicUnity.CrossRepo.RoadCrossRootMainBenchCttDef
import LogicUnity.CrossRepo.RoadCrossRootMainMeasMovProg

/-!
# A level without content that meets every condition

The level `blk`: a world is a linear order that begins with ω blocks of type ω, with an increasing map σ into itself. σ is the identity on the blocks 0, 2, 4, … and the next point on the blocks 1, 3, 5, …;
on all other points it is one of the two, at will. A pattern says exactly which of its points σ sends to which. So σ says no more than a colour.

* `blk_passes`, `blk_types`, `blk_few`: the five parts, for all worlds, and both conditions of decision 7.
* `blk_own`, `blk_news`: **conditions 1 and 2 over order alone, in every world.**
* `blk_self`: σ is an embedding of the world into itself, and it moves points. `blk_free`: the order of a world does not determine its σ.

So conditions 1 and 2 are necessary signs of information of its own, and no measure of content.
-/

namespace LogicUnity.CrossRepo.MainBenchCtt
open LogicUnity.CrossRepo.MainBench (Level computablePred_of)
open LogicUnity.CrossRepo.MainMeasMov (pr_all_lt pr_imp pr_lt pr_le pr_eq)

set_option autoImplicit false

universe u

/-- The order of the places (b, n): block b, number n. -/
def Lt (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2

/-- The worlds. -/
structure Blk where
  X : Type u
  [ord : LinearOrder X]
  pl : ℕ × ℕ → X
  lt : ∀ p q, pl p < pl q ↔ Lt p q
  ini : ∀ p x, x ≤ pl p → ∃ q, x = pl q
  σ : X → X
  mono : StrictMono σ
  at_pl : ∀ p, σ (pl p) = pl (p.1, p.2 + p.1 % 2)
  next : ∀ x y, x < y → σ x = y → ∀ z, x < z → y ≤ z
  up : ∀ x, x ≤ σ x

attribute [instance] Blk.ord

/-- The number of points, and the pairs of places. -/
abbrev Bat := ℕ × List (ℕ × ℕ)

/-- The least places of the pattern. -/
def plc (P : Bat) (i : ℕ) : ℕ × ℕ := Nat.rec (if (0, 0) ∈ P.2 then (0, 0) else (1, 0))
  (fun i p => if (i, i) ∈ P.2 ↔ (i+1, i+1) ∈ P.2 then (p.1, if (i, i) ∈ P.2 ∨ (i, i+1) ∈ P.2 then p.2 + 1 else p.2 + 2) else (p.1 + 1, 0)) i

/-- The patterns that occur. -/
def Ok (P : Bat) : Prop := ∀ i < P.1, ∀ j < P.1, (i, j) ∈ P.2 → i = j ∨ (i + 1 = j ∧ (i, i) ∉ P.2 ∧ (j, j) ∉ P.2)

/-- **The level.** -/
def blk : Level.{u+1, u} where
  Pat := Bat
  size P := P.1
  size_comp := Computable.fst
  World := Blk.{u}
  Pt w := w.X
  Copy P w c := StrictMono c ∧ ∀ i j : Fin P.1, (i.val, j.val) ∈ P.2 ↔ w.σ (c i) = c j
  Emb w w' g := StrictMono g ∧ ∀ x y, w.σ x = y ↔ w'.σ (g x) = g y

section
variable {w : Blk.{u}}

theorem pl_strict {p q : ℕ × ℕ} (h : Lt p q) : w.pl p < w.pl q := (w.lt p q).mpr h

theorem pl_le {p q : ℕ × ℕ} : w.pl p ≤ w.pl q ↔ ¬ Lt q p := by rw [← w.lt, not_lt]

theorem pl_inj {p q : ℕ × ℕ} (h : w.pl p = w.pl q) : p = q := by
  have a := (pl_le (w := w)).mp h.le
  have b := (pl_le (w := w)).mp h.ge
  unfold Lt at a b
  exact Prod.ext (by omega) (by omega)

/-- σ fixes the points of the even blocks. -/
theorem fix_pl (p : ℕ × ℕ) : w.σ (w.pl p) = w.pl p ↔ p.1 % 2 = 0 := by
  rw [w.at_pl]
  constructor
  · intro h
    have := congrArg Prod.snd (pl_inj h)
    dsimp only at this; omega
  · intro h; rw [h, add_zero]

theorem plc_succ (P : Bat) (i : ℕ) : plc P (i+1) =
    if (i, i) ∈ P.2 ↔ (i+1, i+1) ∈ P.2 then ((plc P i).1, if (i, i) ∈ P.2 ∨ (i, i+1) ∈ P.2 then (plc P i).2 + 1 else (plc P i).2 + 2) else ((plc P i).1 + 1, 0) := rfl

/-- The parity of the block. -/
theorem plc_par (P : Bat) (i : ℕ) : (plc P i).1 % 2 = 0 ↔ (i, i) ∈ P.2 := by
  induction i with
  | zero => unfold plc; by_cases h : (0, 0) ∈ P.2 <;> simp [h]
  | succ i ih =>
    rw [plc_succ]
    by_cases h : (i, i) ∈ P.2 ↔ (i+1, i+1) ∈ P.2
    · rw [if_pos h]; exact ih.trans h
    · by_cases a : (i, i) ∈ P.2
      · have b : (i+1, i+1) ∉ P.2 := fun b => h (iff_of_true a b)
        rw [if_neg h]
        have := ih.mpr a
        exact iff_of_false (by omega) b
      · have b : (i+1, i+1) ∈ P.2 := by by_contra b; exact h (iff_of_false a b)
        rw [if_neg h]
        have := mt ih.mp a
        exact iff_of_true (by omega) b

theorem plc_lt (P : Bat) (i : ℕ) : Lt (plc P i) (plc P (i+1)) := by
  rw [plc_succ]; unfold Lt
  split_ifs <;> simp

theorem plc_strict (P : Bat) : StrictMono fun i => w.pl (plc P i) := strictMono_nat_of_lt_succ fun i => pl_strict (plc_lt P i)

/-- **The least places are a copy.** -/
theorem plc_copy {P : Bat} (h : Ok P) (w : Blk.{u}) : blk.Copy P w fun i => w.pl (plc P i.val) := by
  refine ⟨(plc_strict P).comp Fin.val_strictMono, fun ⟨i, hi⟩ ⟨j, hj⟩ => ?_⟩
  change (i, j) ∈ P.2 ↔ w.σ (w.pl (plc P i)) = w.pl (plc P j)
  by_cases a : (i, i) ∈ P.2
  · rw [(fix_pl _).mpr ((plc_par P i).mpr a)]
    constructor
    · intro m
      rcases h i hi j hj m with rfl | ⟨-, n, -⟩
      · rfl
      · exact absurd a n
    · intro e
      have : i = j := (plc_strict (w := w) P).injective e
      exact this ▸ a
  · have od : (plc P i).1 % 2 = 1 := by have := mt (plc_par P i).mp a; omega
    rw [w.at_pl, od]
    constructor
    · intro m
      rcases h i hi j hj m with rfl | ⟨rfl, -, n⟩
      · exact absurd m a
      · rw [plc_succ, if_pos (iff_of_false a n), if_pos (.inr m)]
    · intro e
      have e := pl_inj e
      have l : i < j := by
        by_contra k
        have := (plc_strict (w := w) P).monotone (not_lt.mp k)
        have := pl_le.mp this
        rw [← e] at this
        exact this (.inr ⟨rfl, Nat.lt_succ_self _⟩)
      have k : j = i + 1 := by
        by_contra k
        have := (plc_strict (w := w) P) (show i + 1 < j by omega)
        have t := plc_lt P i
        have := (w.lt _ _).mp this
        rw [← e] at this
        unfold Lt at this t
        dsimp only at this
        omega
      subst k
      rw [plc_succ] at e
      by_contra m
      split_ifs at e with h1 h2
      · exact h2.elim a m
      · have := congrArg Prod.snd e; dsimp only at this; omega
      · have := congrArg Prod.fst e; dsimp only at this; omega

/-- A pattern with a copy has the form `Ok`. -/
theorem copy_ok {P : Bat} {c : Fin P.1 → w.X} (h : blk.Copy P w c) : Ok P := by
  intro i hi j hj m
  have e := (h.2 ⟨i, hi⟩ ⟨j, hj⟩).mp m
  have le : i ≤ j := h.1.le_iff_le.mp ((w.up _).trans_eq e)
  rcases le.eq_or_lt with rfl | l
  · exact .inl rfl
  · have l' : c ⟨i, hi⟩ < c ⟨j, hj⟩ := h.1 l
    refine .inr ⟨?_, fun k => ?_, fun k => ?_⟩
    · by_contra n
      have : c ⟨j, hj⟩ ≤ c ⟨i+1, by omega⟩ := w.next _ _ l' e _ (h.1 (Nat.lt_succ_self i))
      have := h.1.le_iff_le.mp this
      change j ≤ i + 1 at this
      omega
    · exact l'.ne (((h.2 ⟨i, hi⟩ ⟨i, hi⟩).mp k).symm.trans e)
    · have k := (h.2 ⟨j, hj⟩ ⟨j, hj⟩).mp k
      exact l'.ne (w.mono.injective (e.trans k.symm))

/-- **They are below every copy.** -/
theorem plc_least {P : Bat} {c : Fin P.1 → w.X} (h : blk.Copy P w c) : ∀ i (hi : i < P.1), w.pl (plc P i) ≤ c ⟨i, hi⟩ := by
  have par {i : ℕ} (hi : i < P.1) {q : ℕ × ℕ} (e : c ⟨i, hi⟩ = w.pl q) : q.1 % 2 = 0 ↔ (i, i) ∈ P.2 := by
    rw [← fix_pl (w := w), ← e]; exact (h.2 ⟨i, hi⟩ ⟨i, hi⟩).symm
  intro i
  induction i with
  | zero =>
    intro hi
    by_contra k
    obtain ⟨q, e⟩ := w.ini _ _ (not_le.mp k).le
    rw [e, not_le, w.lt] at k
    have a := par hi e
    have b := plc_par P 0
    have : (plc P 0).2 = 0 ∧ (plc P 0).1 ≤ 1 := by unfold plc; by_cases h : (0, 0) ∈ P.2 <;> simp [h]
    unfold Lt at k
    have : q.1 % 2 = 0 ↔ (plc P 0).1 % 2 = 0 := a.trans b.symm
    omega
  | succ i ih =>
    intro hi
    by_contra k
    obtain ⟨q, e⟩ := w.ini _ _ (not_le.mp k).le
    have l : c ⟨i, by omega⟩ < c ⟨i+1, hi⟩ := h.1 (Nat.lt_succ_self i)
    obtain ⟨p, e'⟩ := w.ini _ _ (e ▸ l.le)
    have a := par hi e
    have a' := par (by omega) e'
    have b := plc_par P i
    have t := ih (by omega)
    rw [e'] at t l
    rw [e, w.lt] at l
    rw [pl_le] at t
    rw [e, not_le, w.lt, plc_succ] at k
    unfold Lt at k l t
    split_ifs at k with h1 h2
    · dsimp only at k; omega
    · -- then the second point is the image of the first
      dsimp only at k
      push Not at h2
      have od : p.1 % 2 = 1 := by have := mt a'.mp h2.1; omega
      have : q = (p.1, p.2 + 1) := Prod.ext (by dsimp only; omega) (by dsimp only; omega)
      refine h2.2 ((h.2 ⟨i, by omega⟩ ⟨i+1, hi⟩).mpr ?_)
      rw [e, e', w.at_pl, od, this]
    · dsimp only at k
      have : p.1 = q.1 := by omega
      rw [this] at a'
      exact h1 (a'.symm.trans a)

theorem plc_leastCopy {P : Bat} (h : Ok P) (w : Blk.{u}) : blk.LeastCopy P w fun i => w.pl (plc P i.val) :=
  ⟨plc_copy h w, fun _ hd i => plc_least hd i.val i.2⟩

end

/-! ### Programs -/

theorem mem_primrec {A : Type*} [Primcodable A] {f g : A → ℕ} {l : A → List (ℕ × ℕ)} (hf : Primrec f) (hg : Primrec g) (hl : Primrec l) :
    PrimrecPred fun a => (f a, g a) ∈ l a :=
  (MainMeasMov.pr_ex (P := fun a b => b = (f a, g a)) hl (Primrec.eq.comp Primrec.snd ((hf.comp Primrec.fst).pair (hg.comp Primrec.fst)))).of_eq fun a => by simp

theorem ok_primrec : PrimrecPred Ok := by
  refine pr_all_lt (P := fun (P : Bat) i => ∀ j < P.1, (i, j) ∈ P.2 → i = j ∨ (i + 1 = j ∧ (i, i) ∉ P.2 ∧ (j, j) ∉ P.2)) Primrec.fst ?_
  refine pr_all_lt (P := fun (x : Bat × ℕ) j => (x.2, j) ∈ x.1.2 → x.2 = j ∨ (x.2 + 1 = j ∧ (x.2, x.2) ∉ x.1.2 ∧ (j, j) ∉ x.1.2)) (Primrec.fst.comp Primrec.fst) ?_
  have l : Primrec fun y : (Bat × ℕ) × ℕ => y.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have i : Primrec fun y : (Bat × ℕ) × ℕ => y.1.2 := Primrec.snd.comp Primrec.fst
  have j : Primrec fun y : (Bat × ℕ) × ℕ => y.2 := Primrec.snd
  exact pr_imp (mem_primrec i j l) ((pr_eq i j).or ((pr_eq (Primrec.succ.comp i) j).and ((mem_primrec i i l).not.and (mem_primrec j j l).not)))

theorem plc_primrec : Primrec₂ plc := by
  have l : Primrec fun y : Bat × (ℕ × (ℕ × ℕ)) => y.1.2 := Primrec.snd.comp Primrec.fst
  have i : Primrec fun y : Bat × (ℕ × (ℕ × ℕ)) => y.2.1 := Primrec.fst.comp Primrec.snd
  have p1 : Primrec fun y : Bat × (ℕ × (ℕ × ℕ)) => y.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have p2 : Primrec fun y : Bat × (ℕ × (ℕ × ℕ)) => y.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have a := mem_primrec i i l
  have b := mem_primrec (Primrec.succ.comp i) (Primrec.succ.comp i) l
  have c := mem_primrec i (Primrec.succ.comp i) l
  have e := ((pr_imp a b).and (pr_imp b a)).of_eq fun _ => iff_iff_implies_and_implies.symm
  refine Primrec.nat_rec (f := fun P : Bat => if (0, 0) ∈ P.2 then ((0, 0) : ℕ × ℕ) else (1, 0))
    (g := fun (P : Bat) (y : ℕ × (ℕ × ℕ)) => if (y.1, y.1) ∈ P.2 ↔ (y.1+1, y.1+1) ∈ P.2 then (y.2.1, if (y.1, y.1) ∈ P.2 ∨ (y.1, y.1+1) ∈ P.2 then y.2.2 + 1 else y.2.2 + 2)
      else (y.2.1 + 1, 0)) ?_ ?_
  · exact Primrec.ite (mem_primrec (Primrec.const 0) (Primrec.const 0) Primrec.snd) (Primrec.const _) (Primrec.const _)
  · exact Primrec.ite e (p1.pair (Primrec.ite (a.or c) (Primrec.succ.comp p2) (Primrec.succ.comp (Primrec.succ.comp p2)))) ((Primrec.succ.comp p1).pair (Primrec.const 0))

instance (p q : ℕ × ℕ) : Decidable (Lt p q) := inferInstanceAs (Decidable (_ ∨ _))

theorem blk_uniform : blk.{u}.Uniform := by
  refine ⟨fun n => !decide (Lt (plc n.2.1 n.2.2) (plc n.1.1 n.1.2)), ?_, fun w P Q ⟨c, hc⟩ ⟨d, hd⟩ => ?_⟩
  · have a : Primrec fun n : (Bat × ℕ) × (Bat × ℕ) => plc n.2.1 n.2.2 := plc_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
    have b : Primrec fun n : (Bat × ℕ) × (Bat × ℕ) => plc n.1.1 n.1.2 := plc_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
    have a1 := Primrec.fst.comp a; have a2 := Primrec.snd.comp a; have b1 := Primrec.fst.comp b; have b2 := Primrec.snd.comp b
    have h : PrimrecPred fun n : (Bat × ℕ) × (Bat × ℕ) => Lt (plc n.2.1 n.2.2) (plc n.1.1 n.1.2) := (pr_lt a1 b1).or ((pr_eq a1 b1).and (pr_lt a2 b2))
    exact (Primrec.not.comp h.decide).to_comp
  · refine ⟨_, _, plc_leastCopy (copy_ok hc) w, plc_leastCopy (copy_ok hd) w, fun i j => ?_⟩
    change _ ↔ w.pl _ ≤ w.pl _
    rw [pl_le]; simp

/-- The exact pattern of a tuple. -/
theorem exists_pat {w : Blk.{u}} {n : ℕ} {x : Fin n → w.X} (hx : StrictMono x) : ∃ l : List (ℕ × ℕ), blk.Copy (n, l) w x := by
  classical
  let l : List (ℕ × ℕ) := ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => w.σ (x p.1) = x p.2).toList.map fun p => (p.1.val, p.2.val)
  refine ⟨l, hx, fun (i : Fin n) (j : Fin n) => ?_⟩
  change (i.val, j.val) ∈ l ↔ _
  simp only [l, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨i', j', h, e1, e2⟩
    rwa [Fin.ext e1, Fin.ext e2] at h
  · exact fun h => ⟨i, j, h, rfl, rfl⟩

/-- The maps that keep the copies are the embeddings. -/
theorem blk_recover (w w' : Blk.{u}) : blk.Recover w w' := by
  intro g
  constructor
  · intro H
    have hg : StrictMono g := by
      intro x y l
      have m : StrictMono (![x, y] : Fin 2 → w.X) := Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i; exact l
      obtain ⟨L, hL⟩ := exists_pat m
      exact (H _ _ hL).1 (show (0 : Fin 2) < 1 by decide)
    refine ⟨hg, fun x y => ?_⟩
    rcases lt_trichotomy x y with l | rfl | l
    · have m : StrictMono (![x, y] : Fin 2 → w.X) := Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i; exact l
      obtain ⟨L, hL⟩ := exists_pat m
      exact (hL.2 (0 : Fin 2) (1 : Fin 2)).symm.trans ((H _ _ hL).2 (0 : Fin 2) (1 : Fin 2))
    · obtain ⟨L, hL⟩ := exists_pat (x := fun _ : Fin 1 => x) (Subsingleton.strictMono _)
      exact (hL.2 (0 : Fin 1) (0 : Fin 1)).symm.trans ((H _ _ hL).2 (0 : Fin 1) (0 : Fin 1))
    · exact iff_of_false (fun e => absurd (w.up x) (not_le.mpr (e ▸ l))) fun e => absurd (w'.up (g x)) (not_le.mpr (e ▸ hg l))
  · rintro ⟨h1, h2⟩ P c hc
    exact ⟨h1.comp hc.1, fun i j => (hc.2 i j).trans (h2 _ _)⟩

/-- **The level passes the five parts of the test.** -/
theorem blk_passes : blk.{u}.Passes :=
  have ⟨_, k⟩ := ok_primrec
  Level.passes_of (fun w => computablePred_of k.to_comp fun _ => decide_eq_true_iff.trans ⟨fun h => ⟨_, plc_copy h w⟩, fun ⟨_, hc⟩ => copy_ok hc⟩) blk_uniform blk_recover

/-- **Every finite set of points is a copy of a pattern that determines its copies.** -/
theorem blk_types : blk.{u}.Types := by
  intro w n x _ hx
  obtain ⟨l, hl⟩ := exists_pat hx
  refine ⟨(n, l), rfl, hl, fun w' y hy q s => and_congr ?_ ?_⟩
  · exact forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => hx.lt_iff_lt.trans (StrictMono.lt_iff_lt hy.1).symm
  · exact forall_congr' fun i => forall_congr' fun j => iff_congr Iff.rfl ((hl.2 (s i) (s j)).symm.trans (hy.2 (s i) (s j)))

/-- **Finitely many kinds for each size.** -/
theorem blk_few : blk.{u}.Few := by
  intro n
  let f (A : Set (Fin n × Fin n)) (w : blk.{u}.World) : Set (Fin n → blk.Pt w) := {c | StrictMono c ∧ ∀ i j, (i, j) ∈ A ↔ w.σ (c i) = c j}
  refine (Set.finite_range f).subset ?_
  rintro C ⟨⟨m, l⟩, e, rfl⟩
  have e : m = n := e
  subst e
  exact ⟨{p | (p.1.val, p.2.val) ∈ l}, rfl⟩

/-! ### The two conditions -/

/-- **Condition 2 over order alone, in every world**: the first point of block 1 is the first point that σ moves. -/
theorem blk_news (w : Blk.{u}) : News (ordPart blk.{u}) w := by
  have ok : Ok (1, []) := fun _ _ _ _ m => absurd m List.not_mem_nil
  refine ⟨w.pl (1, 0), ⟨(1, []), _, plc_leastCopy ok w, (0 : Fin 1), ?_⟩, fun k => ?_⟩
  · change w.pl (plc (1, []) 0) = _
    simp [plc]
  · obtain ⟨n, h⟩ := named_ord (L := blk.{u}) (v := w) (x := fun n => w.pl (0, n)) (fun a b l => pl_strict (.inr ⟨rfl, l⟩)) k
    have h : w.pl (1, 0) ≤ w.pl (0, n) := h
    exact pl_le.mp h (.inl Nat.zero_lt_one)

/-- Order alone has least copies in these worlds. -/
theorem blk_ord_least (w : Blk.{u}) : (ordOf blk.{u}).Least w := by
  intro (n : ℕ) _
  refine ⟨fun i : Fin n => w.pl (0, i.val), fun a b l => pl_strict (.inr ⟨rfl, l⟩), fun (d : Fin n → w.X) (hd : StrictMono d) (i : Fin n) => ?_⟩
  have : ∀ i (hi : i < n), w.pl (0, i) ≤ d ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi
      by_contra k
      obtain ⟨q, e⟩ := w.ini _ _ (not_le.mp k).le
      rw [e, not_le, w.lt] at k; unfold Lt at k; dsimp only at k; omega
    | succ i ih =>
      intro hi
      by_contra k
      obtain ⟨q, e⟩ := w.ini _ _ (not_le.mp k).le
      have l := (ih (by omega)).trans_lt (hd (show (⟨i, by omega⟩ : Fin n) < ⟨i+1, hi⟩ from Nat.lt_succ_self i))
      rw [e, w.lt] at l
      rw [e, not_le, w.lt] at k; unfold Lt at k l; dsimp only at k l; omega
  exact this i.val i.2

/-- **Condition 1 over order alone, in every world.** -/
theorem blk_own (w : Blk.{u}) : Own (ordPart blk.{u}) w := (blk_news w).own (blk_ord_least w)

/-- σ is an embedding of the world into itself. -/
theorem blk_self (w : Blk.{u}) : blk.Emb w w w.σ ∧ ∃ x, w.σ x ≠ x :=
  ⟨⟨w.mono, fun _ _ => ⟨fun e => congrArg w.σ e, fun e => w.mono.injective e⟩⟩, w.pl (1, 0), fun e => absurd ((fix_pl (1, 0)).mp e) (by decide)⟩

/-- A world with ω blocks and then the numbers; on the numbers σ is the identity or the next number. -/
def tailW (t : ℕ) (ht : t ≤ 1) : Blk.{0} where
  X := (ℕ ×ₗ ℕ) ⊕ₗ ℕ
  pl p := Sum.inlₗ (toLex p)
  lt p q := by rw [Sum.Lex.inl_lt_inl_iff, Prod.Lex.toLex_lt_toLex]; rfl
  ini p x h := by
    rcases x with q | n
    · exact ⟨ofLex q, rfl⟩
    · exact absurd h (Sum.Lex.not_inr_le_inl)
  σ x := match ofLex x with
    | .inl p => Sum.inlₗ (toLex ((ofLex p).1, (ofLex p).2 + (ofLex p).1 % 2))
    | .inr n => Sum.inrₗ (n + t)
  mono := by
    rintro (p | n) (q | m) h
    · have h := Prod.Lex.lt_iff.mp (Sum.Lex.inl_lt_inl_iff.mp h)
      refine Sum.Lex.inl_lt_inl_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr ?_)
      rcases h with h | ⟨h, h'⟩
      · exact .inl h
      · refine .inr ⟨h, ?_⟩; dsimp only; rw [h]; exact Nat.add_lt_add_right h' _
    · exact Sum.Lex.inl_lt_inr _ _
    · exact absurd h.le Sum.Lex.not_inr_le_inl
    · exact Sum.Lex.inr_lt_inr_iff.mpr (Nat.add_lt_add_right (Sum.Lex.inr_lt_inr_iff.mp h) t)
  at_pl _ := rfl
  next := by
    rintro (p | n) y l rfl (q | m) h
    · have h := Prod.Lex.lt_iff.mp (Sum.Lex.inl_lt_inl_iff.mp h)
      refine Sum.Lex.inl_le_inl_iff.mpr (Prod.Lex.toLex_le_toLex.mpr ?_)
      rcases h with h | ⟨h, h'⟩
      · exact .inl h
      · refine .inr ⟨h, ?_⟩; dsimp only; have := Nat.mod_lt (ofLex p).1 two_pos; have h' : (ofLex p).2 < (ofLex q).2 := h'; exact (show (ofLex p).2 + (ofLex p).1 % 2 ≤ (ofLex q).2 by omega)
    · exact (Sum.Lex.inl_lt_inr _ _).le
    · exact absurd h.le Sum.Lex.not_inr_le_inl
    · have h := Sum.Lex.inr_lt_inr_iff.mp h
      exact Sum.Lex.inr_le_inr_iff.mpr (by omega)
  up := by
    rintro (p | n)
    · exact Sum.Lex.inl_le_inl_iff.mpr (Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl, Nat.le_add_right _ _⟩))
    · exact Sum.Lex.inr_le_inr_iff.mpr (Nat.le_add_right _ _)

/-- **The order of a world does not determine σ**: two worlds with the same points and the same order, and the identity is no embedding. -/
theorem blk_free : ∃ (w w' : Blk.{0}) (g : w.X ≃o w'.X), ¬ blk.Emb w w' g :=
  ⟨tailW 0 zero_le_one, tailW 1 le_rfl, OrderIso.refl _, fun h => by
    have := (h.2 (Sum.inrₗ 0) (Sum.inrₗ 0)).mp rfl
    have : (Sum.inrₗ 1 : (ℕ ×ₗ ℕ) ⊕ₗ ℕ) = Sum.inrₗ 0 := this
    exact absurd (Sum.inr_injective this) one_ne_zero⟩

end LogicUnity.CrossRepo.MainBenchCtt
