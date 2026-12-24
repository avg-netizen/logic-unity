import LogicUnity.CrossRepo.RoadCrossRootMainBenchMrpSub

/-!
# How the named maps act

A partial map between points that belongs to a mover belongs to a least one, and this one can be computed: `act x y z` is the largest of z and the numbers y i + (z - x i), x i ≤ z.

* `act_least`: `act x y` is the least mover with x i ↦ y i.
* `scales_act`: **embeddings commute with the least movers.**
* `from_least`: **each copy of a pattern is the image of the least copy under an embedding of ω^ω.**
* `words_known`: so the pattern decides everything about the points that one gets from the points of a copy by any number of applications of the least movers of any partial maps of the pattern.
* `comp_has`: composites of partial maps that belong to movers belong to movers.
* `app_fixed`: **a finite set that is closed under a mover is fixed by it**, point by point. So there are no finite sets closed under the application of a mover that moves one of the points.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb)
open LogicUnity.CrossRepo.MainMeasBoth (pl plc pl_dl plc_succ leB leB_iff cast_strict sm_app sm_val)
open LogicUnity.CrossRepo.MainBench (Level)

set_option autoImplicit false

universe u v w

section
variable {α β : Ordinal.{u}} {κ : Type v} [Fintype κ]

/-- **The least mover** with x k ↦ y k, as a function of all ordinals. -/
noncomputable def act (x y : κ → Ordinal.{u}) (z : Ordinal.{u}) : Ordinal.{u} := z ⊔ Finset.univ.sup fun k => if x k ≤ z then y k + (z - x k) else 0

theorem le_act (x y : κ → Ordinal.{u}) (z : Ordinal.{u}) : z ≤ act x y z := le_sup_left

theorem act_ge (x y : κ → Ordinal.{u}) {z : Ordinal.{u}} {k : κ} (h : x k ≤ z) : y k + (z - x k) ≤ act x y z := by
  have := Finset.le_sup (f := fun k => if x k ≤ z then y k + (z - x k) else 0) (Finset.mem_univ k)
  simp only [h, if_true] at this
  exact this.trans le_sup_right

/-- The value is z or one of the numbers y k + (z - x k). -/
theorem act_cases (x y : κ → Ordinal.{u}) (z : Ordinal.{u}) : act x y z = z ∨ ∃ k, x k ≤ z ∧ act x y z = y k + (z - x k) := by
  classical
  rcases isEmpty_or_nonempty κ with e | ne
  · left; simp [act]
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun k => if x k ≤ z then y k + (z - x k) else 0
    rcases le_total (Finset.univ.sup fun k => if x k ≤ z then y k + (z - x k) else 0) z with l | l
    · left; exact sup_eq_left.mpr l
    · have e : act x y z = _ := (sup_eq_right.mpr l).trans hk
      by_cases h : x k ≤ z
      · right; exact ⟨k, h, by rw [e]; simp only [h, if_true]⟩
      · left; simp only [h, if_false] at hk; rw [hk] at l
        rw [act, hk]; exact sup_eq_left.mpr zero_le

/-- **The least mover.** If the pairs belong to a mover, then `act` is a mover with these pairs, and below all others. -/
theorem act_least {x : κ → Iio α} {y : κ → Ordinal.{u}} (h : ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ ∀ k, σ (x k) = y k) :
    IsLeast {σ : Iio α → Ordinal.{u} | Mover σ ∧ ∀ k, σ (x k) = y k} fun z => act (fun k => (x k : Ordinal.{u})) y z := by
  have H := (move_iff x y).mp h
  have low (σ : Iio α → Ordinal.{u}) (hσ : Mover σ ∧ ∀ k, σ (x k) = y k) (z : Iio α) : act (fun k => (x k : Ordinal.{u})) y z ≤ σ z := by
    rcases act_cases (fun k => (x k : Ordinal.{u})) y z with e | ⟨k, l, e⟩
    · rw [e]; exact mover_ge hσ.1 z
    · rw [e, ← hσ.2 k]; exact mover_gap hσ.1 l
  refine ⟨⟨fun z z' l => ?_, fun k => ?_⟩, fun σ hσ z => low σ hσ z⟩
  · rcases act_cases (fun k => (x k : Ordinal.{u})) y z with e | ⟨k, l', e⟩
    · change act _ _ _ < act _ _ _
      rw [e]; exact (Subtype.coe_lt_coe.mpr l).trans_le (le_act _ _ _)
    · change act _ _ _ < act _ _ _
      rw [e]
      refine lt_of_lt_of_le ?_ (act_ge (fun k => (x k : Ordinal.{u})) y (l'.trans (Subtype.coe_le_coe.mpr l.le)))
      refine (add_lt_add_iff_left _).mpr ?_
      rw [← add_lt_add_iff_left (x k : Ordinal.{u}), Ordinal.add_sub_cancel_of_le l', Ordinal.add_sub_cancel_of_le (l'.trans (Subtype.coe_le_coe.mpr l.le))]
      exact l
  · obtain ⟨σ, hσ⟩ := h
    refine le_antisymm ((low σ hσ (x k)).trans_eq (hσ.2 k)) ?_
    have := act_ge (fun k => (x k : Ordinal.{u})) y (le_refl (x k : Ordinal.{u}))
    rwa [Ordinal.sub_self, add_zero] at this

/-! ### Embeddings -/

theorem scales_strict {g : Iio α → Iio β} (hg : Scales g) : StrictMono g := fun x y l => by
  obtain ⟨D, c, G, hc, sub⟩ := exists_copy (Set.toFinite ({x, y} : Set (Iio α)))
  obtain ⟨i, rfl⟩ := sub (Or.inl rfl)
  obtain ⟨j, rfl⟩ := sub (Or.inr rfl)
  exact (scales_copy hg G hc).1 (hc.1.lt_iff_lt.mp l)

/-- Embeddings keep the comparison of distances. -/
theorem scales_dist {g : Iio α → Iio β} (hg : Scales g) {x x' y y' : Iio α} (h : x ≤ x') (k : y ≤ y') :
    ((x' : Ordinal.{u}) - x ≤ y' - y ↔ (g x' : Ordinal.{u}) - g x ≤ g y' - g y) := by
  obtain ⟨D, c, G, hc, sub⟩ := exists_copy (Set.toFinite ({x, x', y, y'} : Set (Iio α)))
  obtain ⟨i, rfl⟩ := sub (by simp : x ∈ _); obtain ⟨i', rfl⟩ := sub (by simp : x' ∈ _)
  obtain ⟨j, rfl⟩ := sub (by simp : y ∈ _); obtain ⟨j', rfl⟩ := sub (by simp : y' ∈ _)
  have hd := scales_copy hg G hc
  have a := hc.1.le_iff_le.mp h; have b := hc.1.le_iff_le.mp k
  rw [← easier_iff h k, ← hc.2.1 i i' j j' a b, hd.2.1 i i' j j' a b]
  exact easier_iff (hd.1.monotone a) (hd.1.monotone b)

/-- Embeddings keep equal distances. -/
theorem scales_add {g : Iio α → Iio β} (hg : Scales g) {x z y w : Iio α} (h : x ≤ z) (e : (w : Ordinal.{u}) = y + (z - x)) : (g w : Ordinal.{u}) = g y + (g z - g x) := by
  have k : y ≤ w := Subtype.coe_le_coe.mp (by rw [e]; exact le_self_add)
  have d : (w : Ordinal.{u}) - y = z - x := by rw [e, Ordinal.add_sub_cancel]
  have a := (scales_dist hg h k).mp d.symm.le
  have b := (scales_dist hg k h).mp d.le
  rw [le_antisymm a b, Ordinal.add_sub_cancel_of_le ((scales_strict hg).monotone k)]

/-- **Embeddings commute with the least movers.** -/
theorem scales_act {g : Iio α → Iio β} (hg : Scales g) (x y : κ → Iio α) (z w : Iio α) (h : act (fun k => (x k : Ordinal.{u})) (fun k => y k) z = w) :
    act (fun k => (g (x k) : Ordinal.{u})) (fun k => g (y k)) (g z) = g w := by
  have m := scales_strict hg
  refine le_antisymm ?_ ?_
  · rcases act_cases (fun k => (g (x k) : Ordinal.{u})) (fun k => g (y k)) (g z) with e | ⟨k, l, e⟩
    · rw [e]; exact m.monotone (Subtype.coe_le_coe.mp ((le_act _ _ _).trans_eq h))
    · rw [e]
      have l : x k ≤ z := m.le_iff_le.mp l
      have q := (act_ge (fun k => (x k : Ordinal.{u})) (fun k => (y k : Ordinal.{u})) (z := z) (k := k) l).trans_eq h
      have := scales_add hg (w := ⟨_, q.trans_lt w.2⟩) l rfl
      rw [← this]; exact m.monotone q
  · rcases act_cases (fun k => (x k : Ordinal.{u})) (fun k => (y k : Ordinal.{u})) z with e | ⟨k, l, e⟩
    · have : w = z := Subtype.ext (h.symm.trans e)
      rw [this]; exact le_act _ _ _
    · rw [scales_add hg (x := x k) (z := z) (y := y k) l (h.symm.trans e)]
      exact act_ge (fun k => (g (x k) : Ordinal.{u})) (fun k => (g (y k) : Ordinal.{u})) (z := g z) (k := k) (m.monotone l)

/-- If an embedding takes a tuple to a copy, the tuple is a copy. -/
theorem scales_reflect {g : Iio α → Iio β} (hg : Scales g) {D : Dat} {c : Fin D.1 → Iio α} (h : Copy D (g ∘ c)) : Copy D c := by
  obtain ⟨D', d, G, hd, sub⟩ := exists_copy (Set.finite_range c)
  choose s hs using fun i => sub ⟨i, rfl⟩
  obtain rfl : c = d ∘ s := funext fun i => (hs i).symm
  exact copy_same (scales_copy hg G hd) hd s h

end

/-! ### Every copy comes from the least one -/

/-- The exponents of a copy as an increasing function of the numbers of the steps. -/
theorem exists_exponents {D : Dat} {e : List ℕ} (r : Rank D e) {ε : ℕ → Ordinal.{u}} (K : ∀ s < D.1 - 1, ∀ t < D.1 - 1, (ε s ≤ ε t ↔ Stp D s t)) :
    ∃ H : ℕ → Ordinal.{u}, StrictMono H ∧ ∀ t < D.1 - 1, H (e.getD t 0) = ε t := by
  classical
  let E (m : ℕ) : Ordinal.{u} := if h : ∃ s < D.1 - 1, e.getD s 0 = m then ε h.choose else 0
  have hE (t : ℕ) (ht : t < D.1 - 1) : E (e.getD t 0) = ε t := by
    have h : ∃ s < D.1 - 1, e.getD s 0 = e.getD t 0 := ⟨t, ht, rfl⟩
    have e1 : E (e.getD t 0) = ε h.choose := dif_pos h
    obtain ⟨h1, h2⟩ := h.choose_spec
    rw [e1]
    exact le_antisymm ((K _ h1 _ ht).mpr ((r.2.1 _ h1 _ ht).mp h2.le)) ((K _ ht _ h1).mpr ((r.2.1 _ ht _ h1).mp h2.ge))
  let H : ℕ → Ordinal.{u} := fun m => Nat.rec (E 0) (fun m h => max (E (m+1)) (Order.succ h)) m
  have Hs (m : ℕ) : H (m+1) = max (E (m+1)) (Order.succ (H m)) := rfl
  refine ⟨H, strictMono_nat_of_lt_succ fun m => (Order.lt_succ (H m)).trans_le (by rw [Hs]; exact le_max_right _ _), ?_⟩
  have : ∀ m, ∀ t < D.1 - 1, e.getD t 0 = m → H m = ε t := by
    intro m
    induction m with
    | zero => intro t ht q; exact (congrArg E q).symm.trans (hE t ht)
    | succ m ih =>
      intro t ht q
      obtain ⟨s, hs, k⟩ := (r.2.2 t ht).resolve_left (by omega)
      have l : ε s < ε t := by rw [← not_le, K t ht s hs, ← r.2.1 t ht s hs]; omega
      rw [Hs, ih s hs (by omega), ← q, hE t ht]
      exact max_eq_left (Order.succ_le_of_lt l)
  exact fun t ht => this _ t ht rfl

/-- Words of exponents: replacing the exponents by larger ones, in the same order, is an embedding. -/
theorem exists_replace (a : Ordinal.{u}) {H : ℕ → Ordinal.{u}} (hH : StrictMono H) : ∃ (γ : Ordinal.{u}) (g : Iio (ω ^ (ω : Ordinal.{u})) → Iio γ), Scales g ∧
    ∀ (l : List ℕ) (h : sm Nat.cast l < ω ^ (ω : Ordinal.{u})), (g ⟨sm Nat.cast l, h⟩ : Ordinal.{u}) = a + sm H l := by
  have ex (z : Iio (ω ^ (ω : Ordinal.{u}))) : ∃ l : List ℕ, sm Nat.cast l = (z : Ordinal.{u}) := by
    obtain ⟨l, h⟩ := MainMeasCalc.exists_val z.1 z.2; exact ⟨l, by rw [sm_val]; exact h⟩
  choose L hL using ex
  obtain ⟨B, hB⟩ := Ordinal.bddAbove_of_small (s := Set.range fun z : Iio (ω ^ (ω : Ordinal.{u})) => a + sm H (L z))
  have b (z) : a + sm H (L z) < Order.succ B := Order.lt_succ_of_le (hB ⟨z, rfl⟩)
  have same {l l' : List ℕ} (h : sm (Nat.cast : ℕ → Ordinal.{u}) l = sm Nat.cast l') : sm H l = sm H l' :=
    le_antisymm ((leB_iff hH _ _).mp ((leB_iff cast_strict.{u} _ _).mpr h.le)) ((leB_iff hH _ _).mp ((leB_iff cast_strict.{u} _ _).mpr h.ge))
  have val (l : List ℕ) (h : sm Nat.cast l < ω ^ (ω : Ordinal.{u})) : a + sm H (L ⟨_, h⟩) = a + sm H l := by rw [same (hL ⟨_, h⟩)]
  refine ⟨Order.succ B, fun z => ⟨a + sm H (L z), b z⟩, ⟨fun ε => H (sInf {n : ℕ | ε ≤ n}), ?_, ?_⟩, val⟩
  · -- exponents below ω are numbers
    have num {ε : Ordinal.{u}} (h : ω ^ ε < ω ^ (ω : Ordinal.{u})) : ∃ n : ℕ, ε = n := lt_omega0.mp ((opow_lt_opow_iff_right one_lt_omega0).mp h)
    intro ε hε δ hδ l
    obtain ⟨m, rfl⟩ := num hε
    obtain ⟨n, rfl⟩ := num hδ
    have inf (n : ℕ) : sInf {k : ℕ | (n : Ordinal.{u}) ≤ k} = n := by simp only [Nat.cast_le]; exact (isLeast_Ici (a := n)).csInf_eq
    simp only [inf]
    exact hH (Nat.cast_lt.mp l)
  · intro x ε h
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, ε = n := lt_omega0.mp ((opow_lt_opow_iff_right one_lt_omega0).mp (step_small h))
    have inf : sInf {k : ℕ | (n : Ordinal.{u}) ≤ k} = n := by simp only [Nat.cast_le]; exact (isLeast_Ici (a := n)).csInf_eq
    have e : (x : Ordinal.{u}) + ω ^ (n : Ordinal.{u}) = sm Nat.cast (L x ++ [n]) := by rw [sm_app, hL]; simp [sm]
    change a + sm H (L _) = a + sm H (L x) + ω ^ H _
    rw [inf, same ((hL _).trans e), sm_app, add_assoc]
    simp [sm]

/-- **Each copy of a pattern is the image of the least copy under an embedding of ω^ω.** -/
theorem from_least {D : Dat} (G : Good D) {e : List ℕ} (r : Rank D e) {α : Ordinal.{u}} {c : Fin D.1 → Iio α} (hc : Copy D c) :
    ∃ (γ : Ordinal.{u}) (g : Iio (ω ^ (ω : Ordinal.{u})) → Iio γ), Scales g ∧ ∀ i : Fin D.1, (g ⟨pl e i, pl_dl e i⟩ : Ordinal.{u}) = c i := by
  obtain ⟨ε, S, K⟩ := (copy_iff G c).mp hc
  obtain ⟨H, hH, eH⟩ := exists_exponents r K
  rcases Nat.eq_zero_or_pos D.1 with z | p
  · obtain ⟨γ, g, hg, -⟩ := exists_replace 0 hH
    exact ⟨γ, g, hg, fun i => absurd i.2 (by omega)⟩
  obtain ⟨γ, g, hg, val⟩ := exists_replace (c ⟨0, p⟩) hH
  refine ⟨γ, g, hg, fun i => ?_⟩
  have key : ∀ i (hi : i < D.1), (c ⟨0, p⟩ : Ordinal.{u}) + sm H (e.take i) = c ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => intro _; simp [sm]
    | succ i ih =>
      intro hi
      have := plc_succ H e (show i < e.length by have := r.1; omega)
      change sm H (e.take (i+1)) = sm H (e.take i) + _ at this
      rw [this, ← add_assoc, ih (by omega), S i hi, eH i (by omega)]
  exact (val (e.take i) (pl_dl e i)).trans (key i i.2)

/-! ### Words of maps -/

section
variable {α : Ordinal.{u}} {n k : ℕ}

/-- The pairs of a partial map between places. -/
abbrev Prs (R : Fin n → Fin n → Prop) := {p : Fin n × Fin n // R p.1 p.2}

noncomputable instance (R : Fin n → Fin n → Prop) : Fintype (Prs R) := Fintype.ofFinite _

/-- Apply the least mover of R at the points x. -/
noncomputable def actR (R : Fin n → Fin n → Prop) (x : Fin n → Ordinal.{u}) : Ordinal.{u} → Ordinal.{u} := act (fun p : Prs R => x p.1.1) fun p => x p.1.2

/-- Apply the least movers of the maps in the word, the last one first. -/
noncomputable def word (R : Fin k → Fin n → Fin n → Prop) (x : Fin n → Ordinal.{u}) : List (Fin k) → Ordinal.{u} → Ordinal.{u}
  | [], z => z
  | a :: l, z => actR (R a) x (word R x l z)

/-- The words stay below ω^ω. -/
theorem word_low (R : Fin k → Fin n → Fin n → Prop) {x : Fin n → Ordinal.{u}} (hx : ∀ i, x i < ω ^ (ω : Ordinal.{u})) : ∀ (l : List (Fin k)) {z : Ordinal.{u}},
    z < ω ^ (ω : Ordinal.{u}) → word R x l z < ω ^ (ω : Ordinal.{u})
  | [], _, h => h
  | a :: l, z, h => by
    have := word_low R hx l h
    change act _ _ _ < _
    rcases act_cases (fun p : Prs (R a) => x p.1.1) (fun p => x p.1.2) (word R x l z) with e | ⟨p, -, e⟩
    · rw [e]; exact this
    · rw [e]; exact isPrincipal_add_omega0_opow ω (hx _) ((Ordinal.sub_le_self _ _).trans_lt this)

/-- **The pattern decides the action of its maps.** Take any partial maps between the places. The points that one gets from the points of a copy by any words of their least movers are the
images, under one embedding, of those that one gets from the least copy. -/
theorem words_known {D : Dat} (G : Good D) {e : List ℕ} (r : Rank D e) {c : Fin D.1 → Iio α} (hc : Copy D c) (R : Fin k → Fin D.1 → Fin D.1 → Prop) :
    ∃ (γ : Ordinal.{u}) (g : Iio (ω ^ (ω : Ordinal.{u})) → Iio γ), Scales g ∧ ∀ (l : List (Fin k)) (i : Fin D.1),
      word R (fun i => (c i : Ordinal.{u})) l (c i) = g ⟨word R (fun i => pl e i) l (pl e i), word_low R (fun i => pl_dl e i) l (pl_dl e i)⟩ := by
  obtain ⟨γ, g, hg, H⟩ := from_least G r hc
  refine ⟨γ, g, hg, fun l i => ?_⟩
  induction l with
  | nil => exact (H i).symm
  | cons a l ih =>
    have := scales_act hg (fun p : Prs (R a) => ⟨pl e p.1.1, pl_dl e _⟩) (fun p => ⟨pl e p.1.2, pl_dl e _⟩) ⟨_, word_low R (fun i => pl_dl e i) l (pl_dl e i)⟩
      ⟨_, word_low R (fun i => pl_dl e i) (a :: l) (pl_dl e i)⟩ rfl
    simp only [H] at this
    rw [← this, word, ih, actR]

/-- So the order of these points is the same in all copies of the pattern. -/
theorem words_order {D : Dat} (G : Good D) {β : Ordinal.{u}} {c : Fin D.1 → Iio α} {c' : Fin D.1 → Iio β} (hc : Copy D c) (hc' : Copy D c') (R : Fin k → Fin D.1 → Fin D.1 → Prop)
    (l l' : List (Fin k)) (i i' : Fin D.1) :
    word R (fun i => (c i : Ordinal.{u})) l (c i) ≤ word R (fun i => (c i : Ordinal.{u})) l' (c i') ↔
      word R (fun i => (c' i : Ordinal.{u})) l (c' i) ≤ word R (fun i => (c' i : Ordinal.{u})) l' (c' i') := by
  obtain ⟨e, r⟩ := exists_rank G
  obtain ⟨γ, g, hg, H⟩ := words_known G r hc R
  obtain ⟨γ', g', hg', H'⟩ := words_known G r hc' R
  rw [H, H, H', H']
  exact (scales_strict hg).le_iff_le.trans (scales_strict hg').le_iff_le.symm

/-- **Composites of partial maps that belong to movers belong to movers.** -/
theorem comp_has {R R' : Fin n → Fin n → Prop} {ρ : Fin n → Iio α} (h : Has R ρ) (h' : Has R' ρ) : Has (fun i j => ∃ k, R i k ∧ R' k j) ρ := by
  rw [has_iff] at h h' ⊢
  rintro i j ⟨k, a, b⟩
  refine ⟨(h i k a).1.trans (h' k j b).1, ?_⟩
  rintro i' j' ⟨k', a', b'⟩ l
  have h1 := (h i k a).2 i' k' a' l
  have kk : (ρ k : Ordinal.{u}) ≤ ρ k' := le_self_add.trans h1
  have h2 := (h' k j b).2 k' j' b' kk
  refine le_trans (add_le_add_right ?_ _) h2
  rwa [← add_le_add_iff_left (ρ k : Ordinal.{u}), Ordinal.add_sub_cancel_of_le kk]

/-- **A finite set of points that is closed under a mover is fixed by it.** -/
theorem app_fixed {σ : Iio α → Ordinal.{u}} (hσ : Mover σ) {S : Set (Iio α)} (hS : S.Finite) (h : ∀ x ∈ S, ∃ y ∈ S, σ x = y) : ∀ x ∈ S, σ x = x := by
  by_contra q
  push Not at q
  obtain ⟨m, hm, top⟩ := (hS.subset (s := S) (t := {x ∈ S | σ x ≠ x}) fun _ h => h.1).exists_maximal (let ⟨x, h1, h2⟩ := q; ⟨x, h1, h2⟩)
  obtain ⟨y, hy, e⟩ := h m hm.1
  have l : m < y := lt_of_le_of_ne (Subtype.coe_le_coe.mp ((mover_ge hσ m).trans_eq e)) fun k => hm.2 (by rw [e, ← k])
  have fix : σ y = y := by by_contra k; exact absurd (top ⟨hy, k⟩ l.le) (not_le.mpr l)
  exact l.ne (hσ.injective (e.trans fix.symm))

end

end LogicUnity.CrossRepo.MainBenchMrp
