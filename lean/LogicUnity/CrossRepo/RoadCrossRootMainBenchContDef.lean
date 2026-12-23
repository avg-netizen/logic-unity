import LogicUnity.CrossRepo.RoadCrossRootMainBenchSumLang

/-!
# Conditions against names as patterns

`Level.Passes` is met by levels whose patterns name their points (`trail_passes`, `filled_passes`, audit 26). Here are conditions on patterns
and copies that do not speak of names, and what they do.

* `Level.Same`: two tuples, perhaps in different worlds, are copies of the same patterns, also after a choice of places.
* `Level.Types` (B): every finite set of points is a copy of a pattern with as many points, and all copies of this pattern are `Same`.
* `Level.Few` (F): for each n there are only finitely many patterns with n points, up to having the same copies in all worlds.
* `Level.Omit` (C): leaving out points of a pattern gives a pattern. `Level.Lies` (W): every finite set of points lies in a copy of a pattern of which
  all copies are `Same`.

Together B and F say that the patterns are the finite substructures of the worlds, for finitely many relations at each number of points.

* `many_copies`: **with B and F, in an infinite world some pattern with n points has infinitely many copies**, for every n > 0. So the patterns cannot all
  be names (`names_out`).
* `zero_types`, `zero_few`, `zero_omit`: stage 0 meets B, F and C. `sums_types`, `sums_few`: so does order and addition, B and F (it fails `Least`).
* `Types.reflect`: with B, embeddings also reflect the patterns. `order_not_few`, `order_not_types`: the order calculus meets neither F nor B.
* `trail_few`, `trail_lies`, `trail_not_types`, `trail_not_omit`: the trail meets F and W, not B and not C.
* `tups_passes`, `tups_types`, `tups_omit`, `tups_not_few`: finite lists of constants pass, meet B and C, not F. **So neither of B and F is enough alone.**
* `line_passes`, `line_types`, `line_few`: **B and F do not say that a level has content.** Order alone passes with both, on every linear order that begins with
  ω, also if it is not a well-order.

These are proposals. `Level.Passes` is not changed.
-/

namespace LogicUnity.CrossRepo.MainBench

set_option autoImplicit false

universe a b u v

namespace Level
variable (L : Level.{a, b})

/-- The tuples x and y are copies of the same patterns, also after a choice u of places. -/
def Same {w w' : L.World} {n : ℕ} (x : Fin n → L.Pt w) (y : Fin n → L.Pt w') : Prop :=
  ∀ q (u : Fin (L.size q) → Fin n), L.Copy q w (x ∘ u) ↔ L.Copy q w' (y ∘ u)

/-- **Condition B**: every finite set of points is a copy of a pattern with as many points, and the pattern determines what its copies look like. -/
def Types : Prop := ∀ w n (x : Fin n → L.Pt w), 0 < n → StrictMono x →
  ∃ p, ∃ e : L.size p = n, L.Copy p w (x ∘ Fin.cast e) ∧ ∀ w' (y : Fin n → L.Pt w'), L.Copy p w' (y ∘ Fin.cast e) → L.Same x y

/-- The families of copies of the patterns with n points, in all worlds. -/
def copyFam (n : ℕ) : Set (∀ w : L.World, Set (Fin n → L.Pt w)) :=
  {C | ∃ p, ∃ e : L.size p = n, C = fun w => {c | L.Copy p w (c ∘ Fin.cast e)}}

/-- **Condition F**: for each n only finitely many patterns with n points, up to having the same copies everywhere. -/
def Few : Prop := ∀ n, (L.copyFam n).Finite

/-- Condition C: leaving out points of a pattern gives a pattern. -/
def Omit : Prop := ∀ p k (s : Fin k → Fin (L.size p)), 0 < k → StrictMono s →
  ∃ q, ∃ e : L.size q = k, ∀ w c, L.Copy p w c → L.Copy q w (c ∘ s ∘ Fin.cast e)

/-- Condition W: every finite set of points lies in a copy of a pattern, and the pattern determines what its copies look like. -/
def Lies : Prop := ∀ w n (x : Fin n → L.Pt w), StrictMono x →
  ∃ p c, ∃ s : Fin n → Fin (L.size p), L.Copy p w c ∧ x = c ∘ s ∧ ∀ w' y, L.Copy p w' y → L.Same c y

variable {L}

/-- One world is enough to see that F fails. -/
theorem Few.world (h : L.Few) (w : L.World) (n : ℕ) : (L.copySets w n).Finite := by
  refine ((h n).image fun C => C w).subset ?_
  rintro C ⟨p, e, rfl⟩
  exact ⟨_, ⟨p, e, rfl⟩, rfl⟩

/-- **With B, a map that keeps copies also reflects them**: an increasing tuple and its image are copies of the same patterns. So the embeddings of such a
level keep what is true and what is false of the points. -/
theorem Types.reflect (h : L.Types) {w w' : L.World} {g : L.Pt w → L.Pt w'} (hg : L.Carries w w' g) {n : ℕ} (hn : 0 < n) {x : Fin n → L.Pt w}
    (hx : StrictMono x) : L.Same x (g ∘ x) := by
  obtain ⟨p, e, hp, H⟩ := h w n x hn hx
  exact H w' (g ∘ x) (hg p _ hp)

/-- **A level of a finite language meets F.** -/
theorem OfLang.few {S : Lang} (h : L.OfLang S) : L.Few := by
  intro n
  obtain ⟨R, ok, pos, neg, H⟩ := h
  let F := ∀ s, (Fin (S.ar s) → Fin n) → Prop
  let f (q : Prop × F × F) (w : L.World) : Set (Fin n → L.Pt w) :=
    {c | q.1 ∧ ∀ s x, (q.2.1 s x → R w s (c ∘ x)) ∧ (q.2.2 s x → ¬ R w s (c ∘ x))}
  refine (Set.finite_range f).subset ?_
  rintro C ⟨p, e, rfl⟩
  subst e
  exact ⟨(ok p, pos p, neg p), funext fun w => Set.ext fun c => (H p w c).symm⟩

/-- Infinitely many constants exclude F. -/
theorem not_few (L : Level.{a, b}) (w : L.World) (p : ℕ → L.Pat) (one : ∀ m, L.size (p m) = 1) (x : ℕ → L.Pt w)
    (inj : Function.Injective x) (H : ∀ m c, L.Copy (p m) w c ↔ c = fun _ => x m) : ¬ L.Few := by
  intro h
  refine Set.infinite_of_injective_forall_mem (f := fun m => {c : Fin 1 → L.Pt w | c = fun _ => x m}) (fun m k e => inj ?_) (fun m => ?_) (h.world w 1)
  · have : (fun _ => x m) ∈ {c : Fin 1 → L.Pt w | c = fun _ => x k} := by
      rw [← show {c : Fin 1 → L.Pt w | c = fun _ => x m} = {c | c = fun _ => x k} from e]; exact rfl
    exact congrFun this 0
  · refine ⟨p m, one m, Set.ext fun c => Iff.trans ?_ (H m _).symm⟩
    constructor
    · rintro rfl; rfl
    · intro e
      funext i
      simpa using congrFun e (Fin.cast (one m).symm i)

/-- **With B and F, in an infinite world some pattern with n points has infinitely many copies**, for every n > 0. -/
theorem many_copies (hB : L.Types) (hF : L.Few) (w : L.World) [Infinite (L.Pt w)] {n : ℕ} (hn : 0 < n) :
    ∃ p, ∃ e : L.size p = n, {c : Fin n → L.Pt w | L.Copy p w (c ∘ Fin.cast e)}.Infinite := by
  classical
  by_contra H
  push Not at H
  -- then there are only finitely many increasing tuples
  have T : {x : Fin n → L.Pt w | StrictMono x}.Finite := by
    refine ((hF.world w n).biUnion (t := id) ?_).subset fun x hx => ?_
    · rintro C ⟨p, e, rfl⟩; exact H p e
    · obtain ⟨p, e, hp, -⟩ := hB w n x hn hx
      exact Set.mem_biUnion ⟨p, e, rfl⟩ hp
  -- and every point is in one of them
  refine Set.infinite_univ (α := L.Pt w) ((T.biUnion (t := fun x => Set.range x) fun x _ => Set.finite_range x).subset fun q _ => ?_)
  obtain ⟨s, hs, k⟩ := Infinite.exists_superset_card_eq {q} n (by rw [Finset.card_singleton]; exact hn)
  exact Set.mem_biUnion (s.orderEmbOfFin k).strictMono (by rw [Finset.range_orderEmbOfFin]; exact hs (by simp))

/-- **The patterns cannot all be names**: if every pattern has only finitely many copies in the world, the world is finite. -/
theorem names_out (hB : L.Types) (hF : L.Few) (w : L.World) (H : ∀ p, {c | L.Copy p w c}.Finite) : Finite (L.Pt w) := by
  by_contra k
  have := not_finite_iff_infinite.mp k
  obtain ⟨p, e, h⟩ := many_copies hB hF w one_pos
  refine h (((H p).preimage (f := fun c : Fin 1 → L.Pt w => c ∘ Fin.cast e) fun c _ d _ k => funext fun i => ?_).subset fun _ hc => hc)
  simpa using congrFun k (Fin.cast e.symm i)

end Level

/-! ### Stage 0 -/

section
open OriginalProblems.Patterns Alexander313.Carlson Alexander313.Carlson.Finite

/-- A code with given relations. -/
theorem code_of (n : ℕ) (S : ℕ → ℕ → ℕ → Prop) : ∃ c, size c = n ∧ ∀ k i j, k ≠ 0 → k ≤ 2 → i < n → j < n → (rel c k i j ↔ S k i j) := by
  classical
  let f (t : Fin (Nat.pair 3 (Nat.pair n n))) : Bool := decide (S (Nat.unpair t).1 (Nat.unpair (Nat.unpair t).2).1 (Nat.unpair (Nat.unpair t).2).2)
  refine ⟨Nat.pair n (Nat.ofBits f), by rw [size, Nat.unpair_pair], fun k i j h0 hk hi hj => ?_⟩
  have l : Nat.pair k (Nat.pair i j) < Nat.pair 3 (Nat.pair n n) :=
    (Nat.pair_lt_pair_left _ (by omega : k < 3)).trans (Nat.pair_lt_pair_right _ ((Nat.pair_lt_pair_left _ hi).trans (Nat.pair_lt_pair_right _ hj)))
  rw [rel, if_neg h0, Nat.unpair_pair, Nat.testBit_ofBits_lt f _ l]
  simp [f]

/-- The relations of a tuple in a hierarchy are a pattern. -/
theorem exact_code {w : Hier.{u}} {n : ℕ} (hn : 0 < n) {x : Fin n → w.β} (hx : StrictMono x) :
    ∃ c, ∃ e : size c = n, pattern 2 c ∧ Exact w.B c (x ∘ Fin.cast e) := by
  let S (k i j : ℕ) : Prop := ∃ (hi : i < n) (hj : j < n), if k = 1 then w.B.r₁ (x ⟨i, hi⟩) (x ⟨j, hj⟩) else w.B.r₂ (x ⟨i, hi⟩) (x ⟨j, hj⟩)
  obtain ⟨c, e, H⟩ := code_of n S
  have r1 {i j : ℕ} (hi : i < n) (hj : j < n) : rel c 1 i j ↔ w.B.r₁ (x ⟨i, hi⟩) (x ⟨j, hj⟩) :=
    (H 1 i j one_ne_zero (by omega) hi hj).trans (by simp [S, hi, hj])
  have r2 {i j : ℕ} (hi : i < n) (hj : j < n) : rel c 2 i j ↔ w.B.r₂ (x ⟨i, hi⟩) (x ⟨j, hj⟩) :=
    (H 2 i j two_ne_zero le_rfl hi hj).trans (by simp [S, hi, hj])
  have r0 {i j : ℕ} (hi : i < n) (hj : j < n) : rel c 0 i j ↔ x ⟨i, hi⟩ ≤ x ⟨j, hj⟩ := by
    rw [rel, if_pos rfl]; exact (hx.le_iff_le (a := ⟨i, hi⟩) (b := ⟨j, hj⟩)).symm
  refine ⟨c, e, ⟨by omega, fun k hk i hi j hj l hl => ?_⟩, hx.comp (Fin.cast_strictMono e), fun i j => ⟨r1 _ _, r2 _ _⟩⟩
  rw [e] at hi hj hl
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · simp only [zero_add, r0 hi hj, r0 hj hl, r1 hi hi, r1 hi hj, r1 hj hl, r1 hi hl]
    exact ⟨w.B.refl₁ _, w.B.le₁, w.B.trans₁, w.B.convex₁⟩
  · simp only [one_add_one_eq_two, r1 hi hj, r1 hj hl, r2 hi hi, r2 hi hj, r2 hj hl, r2 hi hl]
    exact ⟨w.B.refl₂ _, w.B.sub₂, w.B.trans₂, w.B.respect₂⟩

/-- **Stage 0 meets B.** -/
theorem zero_types : (zero.{u}).Types := by
  intro w n x hn hx
  obtain ⟨c, e, hc, E⟩ := exact_code hn hx
  refine ⟨c, e, ⟨hc, E⟩, fun w' y ⟨_, E'⟩ q s => ?_⟩
  subst e
  have m (i j : Fin (size c)) : x i < x j ↔ y i < y j := hx.lt_iff_lt.trans (E'.1.lt_iff_lt (a := i) (b := j)).symm
  have r (i j : Fin (size c)) : (w.B.r₁ (x i) (x j) ↔ w'.B.r₁ (y i) (y j)) ∧ (w.B.r₂ (x i) (x j) ↔ w'.B.r₂ (y i) (y j)) :=
    ⟨(E.2 i j).1.symm.trans (E'.2 i j).1, (E.2 i j).2.symm.trans (E'.2 i j).2⟩
  refine and_congr_right fun _ => and_congr ?_ ?_
  · exact forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => m _ _
  · exact forall_congr' fun i => forall_congr' fun j =>
      and_congr (iff_congr Iff.rfl (r _ _).1) (iff_congr Iff.rfl (r _ _).2)

/-- **Stage 0 meets F.** -/
theorem zero_few : (zero.{u}).Few := zero_lang.few

/-- In an infinite hierarchy there is, for every n > 0, a pattern with n points and infinitely many copies. -/
theorem zero_many (w : Hier.{u}) [i : Infinite w.β] {n : ℕ} (hn : 0 < n) : ∃ c, ∃ e : size c = n, {f : Fin n → w.β | zero.Copy c w (f ∘ Fin.cast e)}.Infinite :=
  haveI : Infinite (zero.Pt w) := i
  Level.many_copies zero_types zero_few w hn

/-- **Stage 0 meets C.** -/
theorem zero_omit : (zero.{u}).Omit := by
  intro p k s hk hs
  by_cases hp : pattern 2 p
  · obtain ⟨c, e, H⟩ := code_of k fun m i j => ∃ (hi : i < k) (hj : j < k), rel p m (s ⟨i, hi⟩) (s ⟨j, hj⟩)
    have r {m i j : ℕ} (hm : m ≤ 2) (hi : i < k) (hj : j < k) : rel c m i j ↔ rel p m (s ⟨i, hi⟩) (s ⟨j, hj⟩) := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · rw [rel, rel, if_pos rfl, if_pos rfl]; exact (hs.le_iff_le (a := ⟨i, hi⟩) (b := ⟨j, hj⟩)).symm
      · exact (H m i j h.ne' hm hi hj).trans (by simp [hi, hj])
    refine ⟨c, e, fun w f ⟨_, hf, E⟩ => ⟨⟨hk.trans_eq e.symm, fun m hm i hi j hj l hl => ?_⟩, hf.comp (hs.comp (Fin.cast_strictMono e)), fun i j => ?_⟩⟩
    · rw [e] at hi hj hl
      rw [r (by omega) hi hi, r (by omega) hi hj, r (by omega) hi hj, r (by omega) hj hl, r (by omega) hj hl, r (by omega) hi hl]
      exact hp.2 m hm _ (s _).2 _ (s _).2 _ (s _).2
    · have h1 := r (m := 1) (by omega) (i.2.trans_eq e) (j.2.trans_eq e)
      have h2 := r (m := 2) le_rfl (i.2.trans_eq e) (j.2.trans_eq e)
      exact ⟨h1.trans (E _ _).1, h2.trans (E _ _).2⟩
  · obtain ⟨c, e, -⟩ := code_of k fun _ _ _ => True
    exact ⟨c, e, fun w f h => absurd h.1 hp⟩

end

/-! ### Order and addition -/

section
open LogicUnity.CrossRepo.MainMeasPat Cardinal

/-- The fact at other places. -/
def mvFt {n m : ℕ} (s : Fin n → Fin m) : Ft n → Ft m
  | .lt a b => .lt (s a) (s b)
  | .sum a b c => .sum (s a) (s b) (s c)
  | .closed a => .closed (s a)
  | .one a => .one (s a)

theorem ft_list (n : ℕ) : ∃ l : List (Ft n), ∀ f, f ∈ l := by
  let f : (Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n) ⊕ Fin n ⊕ Fin n → Ft n
    | .inl (a, b) => .lt a b
    | .inr (.inl (a, b, c)) => .sum a b c
    | .inr (.inr (.inl a)) => .closed a
    | .inr (.inr (.inr a)) => .one a
  refine ⟨Finset.univ.toList.map f, fun g => List.mem_map.mpr ?_⟩
  rcases g with ⟨a, b⟩ | ⟨a, b, c⟩ | a | a
  · exact ⟨.inl (a, b), by simp, rfl⟩
  · exact ⟨.inr (.inl (a, b, c)), by simp, rfl⟩
  · exact ⟨.inr (.inr (.inl a)), by simp, rfl⟩
  · exact ⟨.inr (.inr (.inr a)), by simp, rfl⟩

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- **Order and addition meets B.** -/
theorem sums_types : (sums r h).Types := by
  classical
  intro w n x _ _
  obtain ⟨l, hl⟩ := ft_list n
  let P : List (Ft n × Bool) := l.map fun f => (f, decide (MainMeasPat.holds r h x f))
  have e : pat (n, P.map fun f => (code f.1, f.2)) = P := pat_code P
  refine ⟨(n, P.map fun f => (code f.1, f.2)), rfl, ?_, fun w' y hy q s => ?_⟩
  · refine (iff_of_eq (congrArg (fun P => MainMeasPat.Copy r h P x) e)).mpr fun f hf => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hf
    exact decide_eq_true_iff.symm
  · have hy := (iff_of_eq (congrArg (fun P => MainMeasPat.Copy r h P y) e)).mp hy
    have key (f : Ft n) : MainMeasPat.holds r h x f ↔ MainMeasPat.holds r h y f :=
      decide_eq_true_iff.symm.trans (hy (f, _) (List.mem_map.mpr ⟨f, hl f, rfl⟩)).symm
    refine forall_congr' fun f => imp_congr_right fun _ => iff_congr ?_ Iff.rfl
    have := key (mvFt s f.1)
    rcases f with ⟨⟨a, b⟩ | ⟨a, b, c⟩ | a | a, t⟩ <;> exact this

theorem sums_few : (sums r h).Few := (sums_lang r h).few

end

/-! ### The order calculus -/

/-- There are worlds of iterates. -/
theorem iterate_nonempty : Nonempty Iterate.{u, v} :=
  ⟨⟨Order.succ Cardinal.aleph0, Cardinal.isRegular_succ le_rfl, Order.lt_succ _, PUnit⟩⟩

open LogicUnity.CrossRepo.MainMeasCalc in
/-- **The order calculus does not meet F**: its names without a seed are infinitely many constants. The proof is that of `order_not_lang`. -/
theorem order_not_few : ¬ (order.{u, v}).Few := by
  obtain ⟨w⟩ := iterate_nonempty.{u, v}
  refine Level.not_few order w (fun m => (0, [(none, [m])])) (fun _ => rfl) (fun m => pv w (none, [m])) (fun m k e => ?_)
    (fun m c => (copy_iff _ w c).trans ?_)
  · have := (ev_eq_iff w.unc (none, [m]) (none, [k])).mp (congrArg Subtype.val e)
    have n (j : ℕ) : MainMeasCalc.norm [j] = [j] := norm_of_dec (List.pairwise_singleton _ _)
    simpa [nf, n] using this
  · have e (σ : Fin 0 → w.I) : (fun x : Fin 1 => pv w (ren σ (fit 0 ([((none, [m]) : Nm ℕ)].get x)))) = fun _ => pv w (none, [m]) := by
      funext x; fin_cases x; rfl
    constructor
    · rintro ⟨σ, -, rfl⟩; exact e σ
    · intro h; exact ⟨Fin.elim0, fun i => i.elim0, h.trans (e _).symm⟩

open LogicUnity.CrossRepo.MainMeasCalc in
/-- **The order calculus does not meet B**, for a small reason: a pattern may have seeds that no point uses, so a finite index order can be seen from
its points. The pattern "seed 0 of two seeds" is not a copy of the only index of an order with one element, but it is after an embedding. -/
theorem order_not_types : ¬ (order.{u, v}).Types := by
  intro H
  let w : Iterate.{u, v} := ⟨Order.succ Cardinal.aleph0, Cardinal.isRegular_succ le_rfl, Order.lt_succ _, PUnit⟩
  let w' : Iterate.{u, v} := ⟨Order.succ Cardinal.aleph0, Cardinal.isRegular_succ le_rfl, Order.lt_succ _, ULift.{v} (Fin 2)⟩
  let σ : w.I → w'.I := fun _ => ⟨0⟩
  have hσ : StrictMono σ := Subsingleton.strictMono (α := PUnit) _
  obtain ⟨g, hg⟩ : ∃ g : NPt w → NPt w', ∀ t, g (pv w t) = pv w' (ren σ t) := by
    refine ⟨fun p => pv w' (ren σ p.2.choose), fun t => Subtype.ext ?_⟩
    have : ev w.unc (pv w t).2.choose = ev w.unc t := (pv w t).2.choose_spec
    exact (ev_eq_iff w'.unc _ _).mpr ((nf_ren (K := w'.I) hσ.injective _ _).mpr ((ev_eq_iff w.unc _ _).mp this))
  have S := H.reflect ((order_recover w w' g).mpr ⟨σ, hσ, hg⟩) one_pos (x := fun _ => pv w (some PUnit.unit, [])) (Subsingleton.strictMono _)
    (2, [(some 0, [])]) id
  have no : ¬ order.Occurs (2, [(some 0, [])]) w := by
    rw [order_occurs]
    change ¬ ((2 : ℕ) : Cardinal) ≤ Cardinal.mk PUnit
    rw [Cardinal.mk_punit]; norm_num
  refine no ⟨_, S.mpr ((copy_iff _ w' _).mpr ⟨fun i => ⟨i⟩, fun i j l => l, funext fun i => ?_⟩)⟩
  have k : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst k
  exact hg _

/-! ### Constants and the trail -/

section
variable {X : Type b} [LinearOrder X] {x : ℕ → X}

theorem consts_not_few (inj : Function.Injective x) : ¬ (consts x).Few :=
  Level.not_few _ () (fun m => m) (fun _ => rfl) x inj fun _ _ => Iff.rfl

/-- Constants with one point do not meet B as soon as there are two points. -/
theorem consts_not_types [Nontrivial X] : ¬ (consts x).Types := by
  intro h
  obtain ⟨y, z, l⟩ := exists_pair_lt X
  obtain ⟨p, e, -⟩ := h () 2 ![y, z] two_pos (by intro i j k; fin_cases i <;> fin_cases j <;> simp_all)
  exact absurd (show 1 = 2 from e) (by decide)

theorem trail_few : (trail x).Few := (trail_lang x).few

/-- **The trail does not meet B**: the point x 1 alone is not a copy. -/
theorem trail_not_types (inj : Function.Injective x) : ¬ (trail x).Types := by
  intro h
  obtain ⟨p, e, hp, -⟩ := h () 1 (fun _ => x 1) one_pos (Subsingleton.strictMono _)
  have := congrFun ((trail_copy inj p _).mp hp) 0
  exact one_ne_zero (inj this)

/-- The trail does not meet C. -/
theorem trail_not_omit (inj : Function.Injective x) : ¬ (trail x).Omit := by
  intro h
  obtain ⟨q, e, H⟩ := h 1 1 (fun _ => (1 : Fin 2)) one_pos (Subsingleton.strictMono _)
  have := congrFun ((trail_copy inj q _).mp (H () _ ((trail_copy inj 1 _).mpr rfl))) 0
  exact one_ne_zero (inj this)

/-- **The trail meets W**, if every point has a number: "lies in a copy" is not enough, also if the pattern determines its copies. -/
theorem trail_lies (inj : Function.Injective x) (sur : Function.Surjective x) : (trail x).Lies := by
  intro w n y _
  choose f hf using fun i => sur (y i)
  let m := Finset.univ.sup f
  refine ⟨m, fun i => x i.val, fun i => ⟨f i, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩, (trail_copy inj m _).mpr rfl,
    funext fun i => (hf i).symm, fun w' z hz q s => ?_⟩
  rw [(trail_copy inj m z).mp hz]

/-! ### Lists of constants -/

variable (x) in
/-- Finite lists of constants: the pattern [m₀, …, m_k] has one copy, x m₀, …, x m_k. -/
abbrev tups : Level.{0, b} where
  Pat := List ℕ
  size l := l.length
  size_comp := Computable.list_length
  World := Unit
  Pt _ := X
  Copy l _ c := c = fun i => x (l.get i)
  Emb _ _ g := ∀ m, g (x m) = x m

/-- **Every computable order of points x 0, x 1, … passes with lists of constants.** -/
theorem tups_passes (H : ∃ t : ℕ × ℕ → Bool, Computable t ∧ ∀ m k, t (m, k) = true ↔ x m ≤ x k) : (tups x).Passes := by
  obtain ⟨t, ht, H⟩ := H
  have least (l : List ℕ) : (tups x).LeastCopy l () fun i => x (l.get i) := ⟨rfl, fun d hd => hd.ge⟩
  have g : Computable fun p : List ℕ × ℕ => p.1.getD p.2 0 := (Primrec.list_getD 0).to_comp
  refine Level.passes_of (fun _ => computablePred_of (Computable.const true) fun l => iff_of_true rfl ⟨_, (least l).1⟩)
    ⟨fun n => t (n.1.1.getD n.1.2 0, n.2.1.getD n.2.2 0), ht.comp ((g.comp Computable.fst).pair (g.comp Computable.snd)),
      fun _ l k _ _ => ⟨_, _, least l, least k, fun i j => ?_⟩⟩ fun _ _ g => ⟨fun G m => ?_, ?_⟩
  · simpa using H (l.get i) (k.get j)
  · exact congrFun (G [m] _ rfl) (0 : Fin 1)
  · rintro G l _ rfl
    exact funext fun i => G _

/-- **Lists of constants meet B**, if every point has a number. -/
theorem tups_types (sur : Function.Surjective x) : (tups x).Types := by
  intro w n y _ _
  choose f hf using fun i => sur (y i)
  have c : y ∘ Fin.cast (List.length_ofFn (f := f)) = fun i => x ((List.ofFn f).get i) := by
    funext i; simp only [Function.comp, List.get_ofFn, hf]
  refine ⟨List.ofFn f, List.length_ofFn, c, fun w' z hz q s => ?_⟩
  have : y = z := by
    funext i
    exact congrFun (c.trans hz.symm) (Fin.cast (List.length_ofFn (f := f)).symm i)
  subst this; exact Iff.rfl

theorem tups_omit : (tups x).Omit := by
  intro p k s _ _
  refine ⟨List.ofFn fun i => p.get (s i), List.length_ofFn, ?_⟩
  rintro w _ rfl
  funext i; simp only [Function.comp, List.get_ofFn]

/-- Lists of constants do not meet F. -/
theorem tups_not_few (inj : Function.Injective x) : ¬ (tups x).Few :=
  Level.not_few _ () (fun m => [m]) (fun _ => rfl) x inj fun m c =>
    ⟨fun h => h.trans (funext fun i => by fin_cases i; rfl), fun h => h.trans (funext fun i => by fin_cases i; rfl)⟩

end

/-! ### Order alone -/

/-- Order alone, on a linear order X: the pattern n is an increasing tuple with n points. -/
abbrev line (X : Type b) [LinearOrder X] : Level.{0, b} where
  Pat := ℕ
  size n := n
  size_comp := Computable.id
  World := Unit
  Pt _ := X
  Copy _ _ c := StrictMono c
  Emb _ _ g := StrictMono g

section
variable {X : Type b} [LinearOrder X]

/-- **Order alone passes on every linear order that begins with ω.** -/
theorem line_passes {x : ℕ → X} (m : StrictMono x) (ini : ∀ n y, y ≤ x n → ∃ k, y = x k) : (line X).Passes := by
  have below {n : ℕ} {d : Fin n → X} (hd : StrictMono d) : ∀ i (hi : i < n), x i ≤ d ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi
      by_contra k
      obtain ⟨j, e⟩ := ini 0 _ (not_le.mp k).le
      exact k (e ▸ m.monotone (Nat.zero_le j))
    | succ i ih =>
      intro hi
      by_contra k
      obtain ⟨j, e⟩ := ini _ _ (not_le.mp k).le
      have l1 := (ih (by omega)).trans_lt (hd (show (⟨i, by omega⟩ : Fin n) < ⟨i+1, hi⟩ from Nat.lt_succ_self i))
      rw [e] at l1 k
      exact k (m.monotone (m.lt_iff_lt.mp l1))
  have least (n : ℕ) : (line X).LeastCopy n () fun i => x i.val := ⟨m.comp Fin.val_strictMono, fun d hd i => below hd i.val i.2⟩
  refine Level.passes_of (fun _ => computablePred_of (Computable.const true) fun n => iff_of_true rfl ⟨_, (least n).1⟩)
    ⟨fun n => decide (n.1.2 ≤ n.2.2), ?_, fun _ p q _ _ => ⟨_, _, least p, least q, fun i j => decide_eq_true_iff.trans m.le_iff_le.symm⟩⟩
    fun _ _ g => ⟨fun G y z l => ?_, fun G n c hc => G.comp hc⟩
  · exact (Primrec.nat_le.decide.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).to_comp
  · exact G 2 (![y, z] : Fin 2 → X) (by intro i j k; fin_cases i <;> fin_cases j <;> simp_all) (show (0 : Fin 2) < 1 by decide)

theorem line_types : (line X).Types := by
  intro w n x _ hx
  refine ⟨n, rfl, hx, fun w' y hy q s => ?_⟩
  exact forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => hx.lt_iff_lt.trans (StrictMono.lt_iff_lt hy).symm

theorem line_few : (line X).Few := by
  intro n
  refine (Set.finite_singleton fun _ => {c : Fin n → X | StrictMono c}).subset ?_
  rintro C ⟨p, e, rfl⟩
  have e : p = n := e
  subst e; rfl

end

/-- **B and F do not say that the points are a well-order**: order alone on ω followed by the rationals. -/
theorem line_rat : (line (ℕ ⊕ₗ ℚ)).Passes ∧ (line (ℕ ⊕ₗ ℚ)).Types ∧ (line (ℕ ⊕ₗ ℚ)).Few ∧ ¬ WellFoundedLT (ℕ ⊕ₗ ℚ) := by
  refine ⟨line_passes (x := fun n => Sum.inlₗ n) (fun i j l => Sum.Lex.inl_lt_inl_iff.mpr l) (fun n y h => ?_), line_types, line_few, fun h => ?_⟩
  · rcases y with k | q
    · exact ⟨k, rfl⟩
    · exact absurd h (Sum.Lex.not_inr_le_inl)
  · have := h.wf.has_min (Set.range fun q : ℚ => (Sum.inrₗ q : ℕ ⊕ₗ ℚ)) ⟨_, 0, rfl⟩
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := this
    exact hq _ ⟨q - 1, rfl⟩ (Sum.Lex.inr_lt_inr_iff.mpr (by linarith))

end LogicUnity.CrossRepo.MainBench

#print axioms LogicUnity.CrossRepo.MainBench.Level.many_copies
#print axioms LogicUnity.CrossRepo.MainBench.Level.names_out
#print axioms LogicUnity.CrossRepo.MainBench.zero_types
#print axioms LogicUnity.CrossRepo.MainBench.zero_few
#print axioms LogicUnity.CrossRepo.MainBench.zero_omit
#print axioms LogicUnity.CrossRepo.MainBench.sums_types
#print axioms LogicUnity.CrossRepo.MainBench.order_not_few
#print axioms LogicUnity.CrossRepo.MainBench.order_not_types
#print axioms LogicUnity.CrossRepo.MainBench.Level.Types.reflect
#print axioms LogicUnity.CrossRepo.MainBench.zero_many
#print axioms LogicUnity.CrossRepo.MainBench.trail_lies
#print axioms LogicUnity.CrossRepo.MainBench.trail_not_types
#print axioms LogicUnity.CrossRepo.MainBench.tups_passes
#print axioms LogicUnity.CrossRepo.MainBench.tups_types
#print axioms LogicUnity.CrossRepo.MainBench.tups_not_few
#print axioms LogicUnity.CrossRepo.MainBench.line_rat
