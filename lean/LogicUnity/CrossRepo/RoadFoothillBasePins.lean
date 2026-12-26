import LogicUnity.CrossRepo.RoadFoothillBaseFree

/-!
# Finite sets of ordinals below `ε₀` that are held from below by `≤₁` over the order alone

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

`Cvr S g`: on `S` the map `g` is increasing and positive and keeps `≤₁` over the order alone (`All 0`) in one direction.
* `Cvr.min`: the pointwise minimum of two such maps is one.
* `pin`: each `n` with `0 < n < ε₀` lies in a finite `G` such that `n ≤ g n` for each `g` with `Cvr G g`; the points of `G` are reached from points `≤ n`.
* `pins`: **each finite set of such `n` lies in a finite `N` all of whose points are held in this way**, each by those points of `N` that are `≤ n`
  or reached from points `≤ n`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Pins

open Ordinal
open RoadFoothillsPlaceMod (All eps_ne all_in)
open RoadFoothillsRule (O add_pow pow_mono pow_lt last_exists)
open RoadFoothillsRuleMod (Rel Keeps)

structure Cvr (S : Set O) (g : O → O) : Prop where
  mono : ∀ e ∈ S, ∀ e' ∈ S, e < e' → g e < g e'
  pos : ∀ e ∈ S, 0 < g e
  all : ∀ e ∈ S, ∀ e' ∈ S, All 0 e e' → All 0 (g e) (g e')

variable {S S' : Set O} {g g' : O → O}

theorem Cvr.sub (h : Cvr S g) (l : S' ⊆ S) : Cvr S' g :=
  ⟨fun e he e' he' => h.mono e (l he) e' (l he'), fun e he => h.pos e (l he), fun e he e' he' => h.all e (l he) e' (l he')⟩

theorem all_le {a b : O} (h : All 0 a b) : a ≤ b := h.1
theorem all_trans {a b c : O} (h : All 0 a b) (k : All 0 b c) : All 0 a c := Region.trans Free.all_res h k
theorem all_mid {a b c : O} (h : All 0 a c) (h1 : a ≤ b) (h2 : b ≤ c) : All 0 a b := Free.all_res.mid h h1 h2

theorem Cvr.le (h : Cvr S g) {e e' : O} (he : e ∈ S) (he' : e' ∈ S) (l : e ≤ e') : g e ≤ g e' := by
  rcases l.eq_or_lt with rfl | l
  exacts [le_rfl, (h.mono e he e' he' l).le]

theorem Cvr.id (h : ∀ e ∈ S, 0 < e) : Cvr S id := ⟨fun _ _ _ _ l => l, h, fun _ _ _ _ k => k⟩

/-- **The minimum of two coverings is a covering.** -/
theorem Cvr.min (h : Cvr S g) (h' : Cvr S g') : Cvr S fun e => Min.min (g e) (g' e) := by
  refine ⟨fun e he e' he' l => ?_, fun e he => lt_min (h.pos e he) (h'.pos e he), fun e he e' he' k => ?_⟩
  · exact lt_min ((min_le_left _ _).trans_lt (h.mono e he e' he' l)) ((min_le_right _ _).trans_lt (h'.mono e he e' he' l))
  · have l : Min.min (g e) (g' e) ≤ Min.min (g e') (g' e') := min_le_min (h.le he he' k.1) (h'.le he he' k.1)
    rcases min_choice (g e) (g' e) with q | q
    · rw [q] at l ⊢; exact all_mid (h.all e he e' he' k) l (min_le_left _ _)
    · rw [q] at l ⊢; exact all_mid (h'.all e he e' he' k) l (min_le_right _ _)

theorem all_small {a b : O} (ha : a < ε₀) (hb : b < ε₀) (a0 : a ≠ 0) : All 0 a b ↔ Rel 0 a b := by
  simpa using all_in (s := 0) (ν := 0) ha hb a0

/-- A point below `ε₀` reaches only points below `ε₀`. -/
theorem all_eps {a b : O} (ha : a < ε₀) (a0 : a ≠ 0) (h : All 0 a b) : b < ε₀ := by
  rcases h.2 with e | e | e
  · exact e ▸ ha
  · rw [mod_eq_of_lt ha] at e; exact absurd e.2 a0
  · have := e.2.1
    rw [div_eq_zero_of_lt ha] at this
    have := (lt_mul_iff_div_lt eps_ne (a := ε₀) (b := 1) (c := b)).2 (by rw [← this]; exact zero_lt_one)
    rwa [mul_one] at this

/-- **Each point below `ε₀` is held by a finite set.** -/
theorem pin (n : O) : 0 < n → n < ε₀ → ∃ G : Finset O, n ∈ G ∧ (∀ e ∈ G, 0 < e ∧ e < ε₀) ∧ (∀ e ∈ G, ∃ m ∈ G, m ≤ n ∧ All 0 m e) ∧
    ∀ g, Cvr (G : Set O) g → n ≤ g n := by
  classical
  induction n using WellFoundedLT.induction with
  | ind n ih =>
  intro n0 hn
  obtain ⟨θ, l, hl⟩ := last_exists n n0.ne'
  have lε : l < ε₀ := RoadFoothillsRule.last_lt hl hn
  obtain ⟨W, w1, w2, w3, w4⟩ := RoadFoothillsRuleMod.witness (s := 0) lε n
  have rr : RoadFoothillsRuleMod.r 0 l = RoadFoothillsRuleMod.ρ 0 l := by simp [RoadFoothillsRuleMod.r]
  have θn : θ < n := by rw [hl]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  have top : n + RoadFoothillsRuleMod.ρ 0 l < ε₀ := by
    have := (RoadFoothillsRuleMod.closedM (s := 0) (a := ε₀) hl (by rwa [omega0_opow_epsilon]) hn).2
    rwa [omega0_opow_epsilon, rr] at this
  have wA : ∀ e ∈ W, All 0 n e := fun e he => (all_small hn ((w3 e he).2.trans_lt top) n0.ne').2
    ((RoadFoothillsRuleMod.rel_iff hl).2 ⟨(w3 e he).1, by rw [rr]; exact (w3 e he).2⟩)
  -- the points before
  obtain ⟨G, g1, g2, g3⟩ : ∃ G : Finset O, (∀ e ∈ G, 0 < e ∧ e < ε₀) ∧ (∀ e ∈ G, ∃ m ∈ G, m ≤ n ∧ All 0 m e) ∧
      (θ ≠ 0 → θ ∈ G ∧ ∀ g, Cvr (G : Set O) g → θ ≤ g θ) := by
    by_cases t0 : θ = 0
    · exact ⟨∅, by simp, by simp, fun q => absurd t0 q⟩
    · obtain ⟨G, a1, a2, a3, a4⟩ := ih θ θn (pos_iff_ne_zero.2 t0) (θn.trans hn)
      exact ⟨G, a2, fun e he => by obtain ⟨m, m1, m2, m3⟩ := a3 e he; exact ⟨m, m1, m2.trans θn.le, m3⟩, fun _ => ⟨a1, a4⟩⟩
  have T : ∀ e ∈ G ∪ W, ∃ m ∈ G ∪ W, m ≤ n ∧ All 0 m e := fun e he => by
    rcases Finset.mem_union.1 he with q | q
    · obtain ⟨m, m1, m2, m3⟩ := g2 e q; exact ⟨m, Finset.mem_union_left _ m1, m2, m3⟩
    · exact ⟨n, Finset.mem_union_right _ w1, le_rfl, wA e q⟩
  have pos : ∀ e ∈ G ∪ W, 0 < e ∧ e < ε₀ := fun e he => by
    rcases Finset.mem_union.1 he with q | q
    · exact g1 e q
    · exact ⟨n0.trans_le (w3 e q).1, (w3 e q).2.trans_lt top⟩
  have nm : n ∈ G ∪ W := Finset.mem_union_right _ w1
  refine ⟨G ∪ W, nm, pos, T, fun g hg => ?_⟩
  rcases lt_or_ge (g n) ε₀ with gn | gn
  swap
  · exact hn.le.trans gn
  have ge : ∀ e ∈ G ∪ W, g e < ε₀ := fun e he => by
    obtain ⟨m, m1, m2, m3⟩ := T e he
    exact all_eps ((hg.le (by exact_mod_cast m1) (by exact_mod_cast nm) m2).trans_lt gn) (hg.pos m (by exact_mod_cast m1)).ne' (hg.all m (by exact_mod_cast m1) e (by exact_mod_cast he) m3)
  let f : O → O := fun e => if e = 0 then 0 else g e
  have f0 : f 0 = 0 := if_pos rfl
  have f1 : ∀ e ∈ G ∪ W, f e = g e := fun e he => if_neg (pos e he).1.ne'
  have K : Keeps 0 (insert 0 (G ∪ W)) f := by
    refine ⟨fun a ha b hb l => ?_, fun a _ => by simp, fun a ha b hb k => ?_, fun a ha => ?_⟩
    · have hb' := (Finset.mem_insert.1 hb).resolve_left (zero_le.trans_lt l).ne'
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rw [f0, f1 b hb']; exact hg.pos b (by exact_mod_cast hb')
      · rw [f1 a ha, f1 b hb']; exact hg.mono a (by exact_mod_cast ha) b (by exact_mod_cast hb') l
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · have : b = 0 := by by_contra q; exact RoadFoothillsRuleMod.not_rel_zero q k
        subst this; exact .inl rfl
      · have hb' := (Finset.mem_insert.1 hb).resolve_left ((pos a ha).1.trans_le k.le).ne'
        rw [f1 a ha, f1 b hb']
        exact (all_small (ge a ha) (ge b hb') (hg.pos a (by exact_mod_cast ha)).ne').1 (hg.all a (by exact_mod_cast ha) b (by exact_mod_cast hb') ((all_small (pos a ha).2 (pos b hb').2 (pos a ha).1.ne').2 k))
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · rw [f0]; exact epsilon_pos 0
      · rw [f1 a ha]; exact ge a ha
  have θm : θ ∈ insert 0 (G ∪ W) := by
    by_cases t0 : θ = 0
    · rw [t0]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (g3 t0).1)
  have θf : θ ≤ f θ := by
    by_cases t0 : θ = 0
    · rw [t0]; exact zero_le
    · rw [f1 θ (Finset.mem_union_left _ (g3 t0).1)]
      exact (g3 t0).2 g (hg.sub (by intro x hx; simp only [Finset.coe_union, Set.mem_union]; exact .inl hx))
  have wK := w4 f (K.sub fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))
  have := RoadFoothillsRuleMod.step lε K θm (by rw [← hl]; exact Finset.mem_insert_of_mem nm)
    (by rw [← hl, rr]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ w2)) (by rw [← hl, rr]; exact wK)
  rw [← hl, f1 n nm] at this
  calc n = θ + ω ^ l := hl
    _ ≤ f θ + ω ^ l := add_le_add_left θf _
    _ ≤ g n := this

theorem all_shift {X a b : O} (hX : X % ε₀ = 0) (a0 : a ≠ 0) : All 0 (X + a) (X + b) ↔ All 0 a b := by
  obtain ⟨ν, rfl⟩ : ∃ ν, X = ε₀ * ν := dvd_iff_mod_eq_zero.2 hX
  have n0 : ε₀ * ν + a ≠ 0 := fun e => a0 (le_antisymm (le_add_self.trans e.le) zero_le)
  simp only [All, mul_add_mod_self, mul_add_div _ eps_ne, add_le_add_iff_left, add_right_inj, ne_eq, n0, a0, not_false_iff, true_and]

/-- The part of `N` that holds `n`. -/
def Up (N : Set O) (n : O) : Set O := {e | e ∈ N ∧ (e ≤ n ∨ ∃ m ∈ N, m ≤ n ∧ All 0 m e)}

/-- **Finite sets all of whose points are held.** -/
theorem pins (Z : Finset O) (hZ : ∀ n ∈ Z, 0 < n ∧ n < ε₀) : ∃ N : Finset O, Z ⊆ N ∧ (∀ n ∈ N, 0 < n ∧ n < ε₀) ∧
    ∀ n ∈ N, ∀ g, Cvr (Up N n) g → n ≤ g n := by
  classical
  have ex : ∀ n, ∃ G : Finset O, n ∈ Z → n ∈ G ∧ (∀ e ∈ G, 0 < e ∧ e < ε₀) ∧ ∀ g, Cvr (G : Set O) g → n ≤ g n := fun n => by
    by_cases q : n ∈ Z
    · obtain ⟨G, a1, a2, -, a4⟩ := pin n (hZ n q).1 (hZ n q).2; exact ⟨G, fun _ => ⟨a1, a2, a4⟩⟩
    · exact ⟨∅, fun q' => absurd q' q⟩
  choose G hG using ex
  let N₀ : Finset O := Z.biUnion G
  have n₀ : ∀ e ∈ N₀, 0 < e ∧ e < ε₀ := fun e he => by
    obtain ⟨n, h1, h2⟩ := Finset.mem_biUnion.1 he; exact (hG n h1).2.1 e h2
  have hid : Cvr (N₀ : Set O) id := Cvr.id fun e he => (n₀ e (by exact_mod_cast he)).1
  -- a least covering
  let ρ : (O → O) → (N₀ → O) := fun f x => f x
  obtain ⟨f, hf, hmin⟩ := (InvImage.wf ρ (wellFounded_lt (α := N₀ → O))).has_min {f | Cvr (N₀ : Set O) f} ⟨id, hid⟩
  have hf : Cvr (N₀ : Set O) f := hf
  have least : ∀ g, Cvr (N₀ : Set O) g → ∀ e ∈ N₀, f e ≤ g e := fun g hg e he => by
    by_contra q
    refine hmin _ (hf.min hg) (Pi.lt_def.2 ⟨fun x => min_le_left _ _, ⟨e, he⟩, ?_⟩)
    exact (min_le_right _ _).trans_lt (not_le.1 q)
  have fle : ∀ e ∈ N₀, f e ≤ e := least id hid
  refine ⟨N₀.image f, fun n hn => ?_, fun n hn => ?_, fun n hn g hg => ?_⟩
  · have m : n ∈ N₀ := Finset.mem_biUnion.2 ⟨n, hn, (hG n hn).1⟩
    refine Finset.mem_image.2 ⟨n, m, le_antisymm (fle n m) ((hG n hn).2.2 f (hf.sub fun x hx => ?_))⟩
    exact_mod_cast Finset.mem_biUnion.2 ⟨n, hn, by exact_mod_cast hx⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hn
    exact ⟨hf.pos e (by exact_mod_cast he), (fle e he).trans_lt (n₀ e he).2⟩
  · obtain ⟨n', hn', rfl⟩ := Finset.mem_image.1 hn
    set U := Up (N₀.image f : Finset O) (f n') with hU
    have mem : ∀ e ∈ N₀, f e ∈ ((N₀.image f : Finset O) : Set O) := fun e he => by exact_mod_cast Finset.mem_image_of_mem f he
    have up1 : ∀ a ∈ U, ∀ b ∈ ((N₀.image f : Finset O) : Set O), All 0 a b → b ∈ U := fun a ha b hb k => by
      refine ⟨hb, .inr ?_⟩
      rcases ha.2 with q | ⟨m, m1, m2, m3⟩
      exacts [⟨a, ha.1, q, k⟩, ⟨m, m1, m2, all_trans m3 k⟩]
    have up2 : ∀ b ∈ U, ∀ a ∈ ((N₀.image f : Finset O) : Set O), a ≤ b → a ∈ U := fun b hb a ha k => by
      refine ⟨ha, ?_⟩
      rcases hb.2 with q | ⟨m, m1, m2, m3⟩
      · exact .inl (k.trans q)
      · rcases le_total a (f n') with q | q
        exacts [.inl q, .inr ⟨m, m1, m2, all_mid m3 (m2.trans q) k⟩]
    obtain ⟨M, hM⟩ := (N₀.image fun e => g (f e)).bddAbove
    have hM : ∀ e ∈ N₀, g (f e) ≤ M := fun e he => hM (by exact_mod_cast Finset.mem_image_of_mem _ he)
    let X : O := ε₀ * (M + 1)
    have X0 : X % ε₀ = 0 := by simp [X]
    have XM : M < X := (lt_add_one M).trans_le (le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.2 (epsilon_pos 0)))
    let h : O → O := fun e => if e ∈ U then g e else X + e
    have h1 : ∀ e ∈ U, h e = g e := fun e he => if_pos he
    have h2 : ∀ e, e ∉ U → h e = X + e := fun e he => if_neg he
    have C : Cvr (N₀ : Set O) fun e => h (f e) := by
      refine ⟨fun a ha b hb l => ?_, fun a ha => ?_, fun a ha b hb k => ?_⟩
      · have l' := hf.mono a ha b hb l
        by_cases qb : f b ∈ U
        · have qa := up2 _ qb _ (mem a (by exact_mod_cast ha)) l'.le
          rw [h1 _ qa, h1 _ qb]; exact hg.mono _ qa _ qb l'
        · rw [h2 _ qb]
          by_cases qa : f a ∈ U
          · rw [h1 _ qa]; exact ((hM a (by exact_mod_cast ha)).trans_lt XM).trans_le le_self_add
          · rw [h2 _ qa]; exact (add_lt_add_iff_left _).2 l'
      · by_cases qa : f a ∈ U
        · rw [h1 _ qa]; exact hg.pos _ qa
        · rw [h2 _ qa]; exact (hf.pos a ha).trans_le le_add_self
      · have k' := hf.all a ha b hb k
        by_cases qa : f a ∈ U
        · have qb := up1 _ qa _ (mem b (by exact_mod_cast hb)) k'
          rw [h1 _ qa, h1 _ qb]; exact hg.all _ qa _ qb k'
        · have qb : f b ∉ U := fun qb => qa (up2 _ qb _ (mem a (by exact_mod_cast ha)) k'.1)
          rw [h2 _ qa, h2 _ qb]; exact (all_shift X0 (hf.pos a ha).ne').2 k'
    have := least _ C n' hn'
    rwa [h1 _ ⟨mem n' hn', .inl le_rfl⟩] at this

end LogicUnity.CrossRepo.RoadFoothillBase.Pins
