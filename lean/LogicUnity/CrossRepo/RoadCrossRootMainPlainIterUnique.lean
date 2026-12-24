import LogicUnity.CrossRepo.RoadCrossRootMainPlainIter
import LogicUnity.CrossRepo.RoadCrossRootMainPlainMeasBase

/-!
# Uniqueness of iterates along every linear order

Everything here is for an arbitrary structure S₀. `iterates_unique_all`: two iterates along the same linear order are isomorphic by exactly one isomorphism that respects the maps
and the points; `iterations_unique_all`: the same for systems. `IsIterateAt.iso`: isomorphic structures. `constant_old`, `trivial_iterate`: along the rationals the clauses of
`IsIteration` allow the constant system, for every S₀. `not_itself`: the new definition does not, if no one-element set is large.
`IsIteration.transport`: a system that is isomorphic to an iteration is an iteration.
-/

namespace LogicUnity.CrossRepo.PlainMeas

set_option autoImplicit false

universe u v w

/-! ### The constant system along the rationals -/

theorem constant_old : ConstantOld.{v, w} := by
  intro S₀ K₀ W _ _ _
  refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun a h => (not_isMin a h).elim, fun h => (not_covBy h).elim, ?_, ?_, ?_, ?_⟩
  · intro b hb z
    obtain ⟨a, ha⟩ := not_isMin_iff.mp hb.1
    exact ⟨a, ha, z, rfl⟩
  · exact fun b _ a h x y => ⟨fun e => ⟨a, le_rfl, h, e⟩, fun ⟨_, _, _, e⟩ => e⟩
  · exact fun b _ a h x y => ⟨fun e => ⟨a, le_rfl, h, e⟩, fun ⟨_, _, _, e⟩ => e⟩
  · exact fun b _ a h x => ⟨fun e => ⟨a, le_rfl, h, e⟩, fun ⟨_, _, _, e⟩ => e⟩

/-- **By the clauses of `IsIteration` each structure is an iterate of itself along the rationals.** -/
theorem trivial_iterate (S₀ : Str.{v}) (K₀ : S₀.M) : IsIterate K₀ ℚ S₀ (fun x => x) :=
  ⟨constant S₀ (WithTop ℚ), constant_old S₀ K₀ (WithTop ℚ),
    fun x => x, ⟨Function.bijective_id, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩, fun _ => rfl⟩

/-! ### Values under isomorphisms -/

section Iso
variable {S T : Str.{v}} {i : S.M → T.M} (h : IsIso i)
include h

theorem IsIso.pair (p x y : S.M) : T.Pair (i p) (i x) (i y) ↔ S.Pair p x y := by
  have inj {a b : S.M} : i a = i b ↔ a = b := h.bij.1.eq_iff
  unfold Str.Pair
  rw [h.bij.2.exists]
  refine exists_congr fun a => ?_
  rw [h.bij.2.exists]
  refine exists_congr fun b => ?_
  rw [h.bij.2.forall, h.bij.2.forall, h.bij.2.forall]
  simp only [← h.mem, inj]

theorem IsIso.val (f x y : S.M) : T.Val (i f) (i x) (i y) ↔ S.Val f x y := by
  unfold Str.Val
  rw [h.bij.2.exists]
  exact exists_congr fun p => and_congr (h.mem _ _).symm (h.pair p x y)

theorem IsIso.valN {n : ℕ} (f : S.M) (x : Fin n → S.M) (y : S.M) : T.ValN (i f) (fun l => i (x l)) (i y) ↔ S.ValN f x y := by
  induction n generalizing y with
  | zero => exact h.bij.1.eq_iff
  | succ n ih =>
    change (∃ g, T.ValN (i f) (fun l : Fin n => i (x l.castSucc)) g ∧ _) ↔ ∃ g, _
    rw [h.bij.2.exists]
    exact exists_congr fun g => and_congr (ih _ g) (h.val g _ y)
end Iso

section Along
variable {S₀ : Str.{v}} {K₀ : S₀.M} {W : Type w} [LinearOrder W] {N N' : Str.{v}} {j : S₀.M → N.M} {j' : S₀.M → N'.M} {k : W → N.M} {k' : W → N'.M}

/-- An isomorphic structure is an iterate too. -/
theorem IsIterateAt.iso (h : IsIterateAt K₀ W N j k) {i : N.M → N'.M} (hi : IsIso i) : IsIterateAt K₀ W N' (fun x => i (j x)) fun a => i (k a) where
  value n f b hf := by
    obtain ⟨y, hy⟩ := h.value n f b hf
    exact ⟨i y, (hi.valN _ _ _).mpr hy⟩
  onto y := by
    obtain ⟨y, rfl⟩ := hi.bij.2 y
    obtain ⟨n, f, b, hf, hy⟩ := h.onto y
    exact ⟨n, f, b, hf, (hi.valN _ _ _).mpr hy⟩
  ident := by
    obtain ⟨f, h1, h2, h3⟩ := h.ident
    exact ⟨f, h1, h2, fun a => (hi.val _ _ _).mpr (h3 a)⟩
  eq n p q a d e f g y z ha hf hg hy hz := by
    obtain ⟨y, rfl⟩ := hi.bij.2 y
    obtain ⟨z, rfl⟩ := hi.bij.2 z
    exact hi.bij.1.eq_iff.trans (h.eq n p q a d e f g y z ha hf hg ((hi.valN _ _ _).mp hy) ((hi.valN _ _ _).mp hz))
  mem n p q a d e f g y z ha hf hg hy hz := by
    obtain ⟨y, rfl⟩ := hi.bij.2 y
    obtain ⟨z, rfl⟩ := hi.bij.2 z
    exact (hi.mem _ _).symm.trans (h.mem n p q a d e f g y z ha hf hg ((hi.valN _ _ _).mp hy) ((hi.valN _ _ _).mp hz))
  pred n p a d f y ha hf hy := by
    obtain ⟨y, rfl⟩ := hi.bij.2 y
    exact (hi.pred _).symm.trans (h.pred n p a d f y ha hf ((hi.valN _ _ _).mp hy))

/-- Two tuples in a common increasing one. -/
theorem common_tuple {p q : ℕ} (b : Fin p → W) (b' : Fin q → W) : ∃ (n : ℕ) (a : Fin n → W) (d : Fin p → Fin n) (e : Fin q → Fin n), StrictMono a ∧ b = (fun i => a (d i)) ∧
    b' = fun i => a (e i) := by
  classical
  let A := Finset.univ.image b ∪ Finset.univ.image b'
  let a := A.orderEmbOfFin rfl
  have ex {x : W} (hx : x ∈ A) : ∃ l, a l = x := by
    have : x ∈ Set.range a := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  choose d hd using fun i => ex (Finset.mem_union_left _ (Finset.mem_image_of_mem b (Finset.mem_univ i)))
  choose e he using fun i => ex (Finset.mem_union_right _ (Finset.mem_image_of_mem b' (Finset.mem_univ i)))
  exact ⟨_, a, d, e, a.strictMono, funext fun i => (hd i).symm, funext fun i => (he i).symm⟩

/-- A function has one value at given points. -/
theorem IsIterateAt.one (h : IsIterateAt K₀ W N j k) {n : ℕ} {f : S₀.M} {b : Fin n → W} (hf : S₀.FunN n f K₀) {y z : N.M}
    (hy : N.ValN (j f) (fun i => k (b i)) y) (hz : N.ValN (j f) (fun i => k (b i)) z) : y = z := by
  obtain ⟨m, a, d, -, ha, rfl, -⟩ := common_tuple b b
  exact (h.eq m n n a d d f f y z ha hf hf hy hz).mpr ((h.eq m n n a d d f f y y ha hf hf hy hy).mp rfl)

theorem Str.Large.congr {S : Str.{v}} {K : S.M} {R R' : S.M → Prop} (e : ∀ x, S.E x K → (R x ↔ R' x)) (h : S.Large K R) : S.Large K R' := by
  obtain ⟨u, h1, h2⟩ := h
  exact ⟨u, fun x => (h1 x).trans (and_congr_right (e x)), h2⟩

theorem funN_one {S : Str.{v}} {f K : S.M} (h : S.Fun f K) : S.FunN 1 f K := ⟨trivial, fun _ _ g e => by
  have e : f = g := e
  exact e ▸ h⟩

theorem valN_one {S : Str.{v}} {f y : S.M} {x : Fin 1 → S.M} : S.ValN f x y ↔ S.Val f (x 0) y :=
  ⟨fun ⟨g, e, h⟩ => by have e : f = g := e; exact e ▸ h, fun h => ⟨f, rfl, h⟩⟩

/-- Each function that is the identity on K has the value κ_a at κ_a. -/
theorem IsIterateAt.ident_all (h : IsIterateAt K₀ W N j k) {g : S₀.M} (hg : S₀.Fun g K₀) (eg : ∀ x, S₀.E x K₀ → S₀.Val g x x) (a : W) : N.Val (j g) (k a) (k a) := by
  obtain ⟨f, hf, ef, kf⟩ := h.ident
  obtain ⟨y, hy⟩ := h.value 1 g (fun _ => a) (funN_one hg)
  have mono : StrictMono (fun _ : Fin 1 => a) := fun i j l => absurd l (by omega)
  have kf' : N.ValN (j f) (fun _ : Fin 1 => k a) (k a) := valN_one.mpr (kf a)
  have q := (h.eq 1 1 1 (fun _ => a) id id f f _ _ mono (funN_one hf) (funN_one hf) kf' kf').mp rfl
  have : k a = y := (h.eq 1 1 1 (fun _ => a) id id f g _ _ mono (funN_one hf) (funN_one hg) kf' hy).mpr (Str.Large.congr (fun x hx => ?_) q)
  · rw [← this] at hy; exact valN_one.mp hy
  · have s : (Fin.snoc (Fin.elim0 : Fin 0 → S₀.M) x : Fin 1 → S₀.M) 0 = x := rfl
    simp only [valN_one, id, s]
    exact ⟨fun _ => ⟨x, x, ef x hx, eg x hx, rfl⟩, fun _ => ⟨x, x, ef x hx, ef x hx, rfl⟩⟩

variable (h : IsIterateAt K₀ W N j k) (h' : IsIterateAt K₀ W N' j' k')

/-- y and y' are the values of the same function at the same points. -/
def SameName (K₀ : S₀.M) (j : S₀.M → N.M) (j' : S₀.M → N'.M) (k : W → N.M) (k' : W → N'.M) (y : N.M) (y' : N'.M) : Prop :=
  ∃ (n : ℕ) (f : S₀.M) (b : Fin n → W), S₀.FunN n f K₀ ∧ N.ValN (j f) (fun i => k (b i)) y ∧ N'.ValN (j' f) (fun i => k' (b i)) y'

include h h' in
theorem SameName.cong {y z : N.M} {y' z' : N'.M} (r : SameName K₀ j j' k k' y y') (s : SameName K₀ j j' k k' z z') :
    (y = z ↔ y' = z') ∧ (N.E y z ↔ N'.E y' z') ∧ (N.P y ↔ N'.P y') := by
  obtain ⟨p, f, b, hf, h1, h2⟩ := r
  obtain ⟨q, g, b', hg, h3, h4⟩ := s
  obtain ⟨n, a, d, e, ha, rfl, rfl⟩ := common_tuple b b'
  exact ⟨(h.eq n p q a d e f g y z ha hf hg h1 h3).trans (h'.eq n p q a d e f g y' z' ha hf hg h2 h4).symm,
    (h.mem n p q a d e f g y z ha hf hg h1 h3).trans (h'.mem n p q a d e f g y' z' ha hf hg h2 h4).symm,
    (h.pred n p a d f y ha hf h1).trans (h'.pred n p a d f y' ha hf h2).symm⟩

include h h' in
/-- **The isomorphism**: it sends each value of a function to the value of the same function at the points of the same names. -/
theorem IsIterateAt.exists_iso : ∃ i : N.M → N'.M, IsIso i ∧ (∀ x, i (j x) = j' x) ∧ (∀ a, i (k a) = k' a) ∧ ∀ y y', SameName K₀ j j' k k' y y' → i y = y' := by
  have tot (y : N.M) : ∃ y', SameName K₀ j j' k k' y y' := by
    obtain ⟨n, f, b, hf, hy⟩ := h.onto y
    obtain ⟨y', hy'⟩ := h'.value n f b hf
    exact ⟨y', n, f, b, hf, hy, hy'⟩
  choose i hi using tot
  have fn (y y') (r : SameName K₀ j j' k k' y y') : i y = y' := (SameName.cong h h' (hi y) r).1.mp rfl
  refine ⟨i, ⟨⟨fun y z e => (SameName.cong h h' (hi y) (hi z)).1.mpr e, fun y' => ?_⟩, fun y z => (SameName.cong h h' (hi y) (hi z)).2.1,
    fun y => (SameName.cong h h' (hi y) (hi y)).2.2⟩, fun x => fn _ _ ⟨0, x, Fin.elim0, trivial, rfl, rfl⟩, fun a => ?_, fn⟩
  · obtain ⟨n, f, b, hf, hy'⟩ := h'.onto y'
    obtain ⟨y, hy⟩ := h.value n f b hf
    exact ⟨y, fn _ _ ⟨n, f, b, hf, hy, hy'⟩⟩
  · obtain ⟨f, hf, ef, kf⟩ := h.ident
    exact fn _ _ ⟨1, f, fun _ => a, funN_one hf, valN_one.mpr (kf a), valN_one.mpr (h'.ident_all hf ef a)⟩

end Along

/-- **Uniqueness**, for every structure and every linear order. -/
theorem iterates_unique_all : IteratesUniqueAll.{v, w} := by
  intro S₀ K₀ W _ N N' j j' k k' h h'
  obtain ⟨i, h1, h2, h3, -⟩ := h.exists_iso h'
  refine ⟨i, ⟨h1, h2, h3⟩, fun r ⟨r1, r2, r3⟩ => funext fun y => ?_⟩
  obtain ⟨n, f, b, hf, hy⟩ := h.onto y
  have q {r : N.M → N'.M} (r1 : IsIso r) (r2 : ∀ x, r (j x) = j' x) (r3 : ∀ a, r (k a) = k' a) : N'.ValN (j' f) (fun l => k' (b l)) (r y) := by
    have := (r1.valN _ _ _).mpr hy
    simpa only [r2, r3] using this
  exact h'.one hf (q r1 r2 r3) (q h1 h2 h3)

/-- **S₀ is not an iterate of itself**, if no one-element subset of K₀ is large. -/
theorem not_itself {S₀ : Str.{v}} {K₀ : S₀.M} (one : ∀ x, ¬ S₀.Large K₀ fun t => t = x) {W : Type w} [LinearOrder W] [Nonempty W] (k : W → S₀.M) :
    ¬ IsIterateAt K₀ W S₀ (fun x => x) k := fun h => by
  obtain ⟨a⟩ := ‹Nonempty W›
  obtain ⟨f, hf, ef, kf⟩ := h.ident
  have q := (h.eq 1 1 0 (fun _ => a) id Fin.elim0 f (k a) (k a) (k a) (fun i j l => absurd l (by omega)) (funN_one hf) trivial (valN_one.mpr (kf a)) rfl).mp rfl
  refine one (k a) (Str.Large.congr (fun x hx => ?_) q)
  have s : (Fin.snoc (Fin.elim0 : Fin 0 → S₀.M) x : Fin 1 → S₀.M) 0 = x := rfl
  simp only [valN_one, id, s]
  constructor
  · rintro ⟨y, z, h1, h2, rfl⟩
    have h2 : k a = y := h2
    exact h2 ▸ (hf.1 x hx).unique (ef x hx) h1
  · rintro rfl
    exact ⟨k a, k a, ef _ hx, rfl, rfl⟩

/-! ### Systems -/

section Sys
variable {S₀ : Str.{v}} {K₀ : S₀.M} {W : Type w} [LinearOrder W]

/-- An ultrapower under isomorphisms. -/
theorem IsUltrapower.transport {S S' T T' : Str.{v}} {K : S.M} {j ev : S.M → T.M} {l : T.M} (h : IsUltrapower S K T j ev l) {r : S.M → S'.M} (hr : IsIso r) {t : T.M → T'.M}
    (ht : IsIso t) {j' : S'.M → T'.M} (e : ∀ x, j' (r x) = t (j x)) : ∃ ev', IsUltrapower S' (r K) T' j' ev' (t l) := by
  let r' := (Equiv.ofBijective r hr.bij).symm
  have rr (x) : r' (r x) = x := (Equiv.ofBijective r hr.bij).symm_apply_apply x
  have fn (f) : S'.Fun (r f) (r K) ↔ S.Fun f K := by
    unfold Str.Fun
    rw [hr.bij.2.forall, hr.bij.2.forall]
    refine and_congr (forall_congr' fun x => imp_congr (hr.mem _ _).symm ?_) (forall_congr' fun p => imp_congr (hr.mem _ _).symm ?_)
    · unfold ExistsUnique
      rw [hr.bij.2.exists]
      refine exists_congr fun y => and_congr (hr.val _ _ _) ?_
      change (∀ y', _) ↔ ∀ y', _
      rw [hr.bij.2.forall]
      exact forall_congr' fun y' => imp_congr (hr.val _ _ _) hr.bij.1.eq_iff
    · rw [hr.bij.2.exists]
      refine exists_congr fun x => and_congr (hr.mem _ _).symm ?_
      rw [hr.bij.2.exists]
      exact exists_congr fun y => hr.pair _ _ _
  have lg {R : S.M → Prop} {R' : S'.M → Prop} (q : ∀ x, R' (r x) ↔ R x) : S'.Large (r K) R' ↔ S.Large K R := by
    unfold Str.Large
    rw [hr.bij.2.exists]
    refine exists_congr fun u => and_congr ?_ (hr.pred _).symm
    rw [hr.bij.2.forall]
    exact forall_congr' fun x => iff_congr (hr.mem _ _).symm (and_congr (hr.mem _ _).symm (q x))
  refine ⟨fun f => t (ev (r' f)), ⟨fun y => ?_, fun f g hf hg => ?_, fun f g hf hg => ?_, fun f hf => ?_, fun a => ?_, ?_⟩⟩
  · obtain ⟨y, rfl⟩ := ht.bij.2 y
    obtain ⟨f, hf, rfl⟩ := h.onto y
    exact ⟨r f, (fn f).mpr hf, by rw [rr]⟩
  · obtain ⟨f, rfl⟩ := hr.bij.2 f; obtain ⟨g, rfl⟩ := hr.bij.2 g
    rw [rr, rr, ht.bij.1.eq_iff, h.eq f g ((fn f).mp hf) ((fn g).mp hg)]
    refine (lg fun x => ?_).symm
    rw [hr.bij.2.exists]; exact exists_congr fun y => and_congr (hr.val _ _ _) (hr.val _ _ _)
  · obtain ⟨f, rfl⟩ := hr.bij.2 f; obtain ⟨g, rfl⟩ := hr.bij.2 g
    rw [rr, rr, ← ht.mem, h.mem f g ((fn f).mp hf) ((fn g).mp hg)]
    refine (lg fun x => ?_).symm
    rw [hr.bij.2.exists]; refine exists_congr fun y => ?_
    rw [hr.bij.2.exists]; exact exists_congr fun z => and_congr (hr.val _ _ _) (and_congr (hr.val _ _ _) (hr.mem _ _).symm)
  · obtain ⟨f, rfl⟩ := hr.bij.2 f
    rw [rr, ← ht.pred, h.pred f ((fn f).mp hf)]
    refine (lg fun x => ?_).symm
    rw [hr.bij.2.exists]; exact exists_congr fun y => and_congr (hr.val _ _ _) (hr.pred _).symm
  · obtain ⟨a, rfl⟩ := hr.bij.2 a
    obtain ⟨f, h1, h2, h3⟩ := h.const a
    refine ⟨r f, (fn f).mpr h1, ?_, by rw [rr, h3, e]⟩
    rw [hr.bij.2.forall]; exact fun x hx => (hr.val _ _ _).mpr (h2 x ((hr.mem _ _).mpr hx))
  · obtain ⟨f, h1, h2, h3⟩ := h.ident
    refine ⟨r f, (fn f).mpr h1, ?_, by rw [rr, h3]⟩
    rw [hr.bij.2.forall]; exact fun x hx => (hr.val _ _ _).mpr (h2 x ((hr.mem _ _).mpr hx))

/-- **A system that is isomorphic to an iteration is an iteration.** -/
theorem IsIteration.transport {D D' : System S₀ W} (h : IsIteration K₀ D) {r : ∀ a, (D.S a).M → (D'.S a).M} (hr : ∀ a, IsIso (r a))
    (rs : ∀ a x, r a (D.start a x) = D'.start a x) (rm : ∀ (a b : W) (l : a ≤ b) x, r b (D.map l x) = D'.map l (r a x)) : IsIteration K₀ D' where
  map_refl a x := by obtain ⟨x, rfl⟩ := (hr a).bij.2 x; rw [← rm, h.map_refl]
  map_trans {a b d} l l' x := by obtain ⟨x, rfl⟩ := (hr a).bij.2 x; rw [← rm, ← rm, ← rm, h.map_trans]
  map_start l x := by rw [← rs, ← rs, ← rm, h.map_start]
  zero a m := by
    have := (h.zero a m).trans (hr a)
    simpa only [rs] using this
  succ {a b} l := by
    obtain ⟨ev, x, u⟩ := h.succ l
    obtain ⟨ev', u'⟩ := u.transport (hr a) (hr b) (j' := D'.map l.le) fun x => (rm a b l.le x).symm
    rw [rs] at u'
    exact ⟨ev', _, u'⟩
  lim_onto b m z := by
    obtain ⟨z, rfl⟩ := (hr b).bij.2 z
    obtain ⟨a, l, x, rfl⟩ := h.lim_onto b m z
    exact ⟨a, l, r a x, (rm _ _ _ _).symm⟩
  lim_eq b m a l x y := by
    obtain ⟨x, rfl⟩ := (hr a).bij.2 x; obtain ⟨y, rfl⟩ := (hr a).bij.2 y
    rw [← rm, ← rm, (hr b).bij.1.eq_iff, h.lim_eq b m a l]
    refine exists_congr fun d => exists_congr fun l1 => and_congr_right fun _ => ?_
    rw [← rm, ← rm, (hr d).bij.1.eq_iff]
  lim_mem b m a l x y := by
    obtain ⟨x, rfl⟩ := (hr a).bij.2 x; obtain ⟨y, rfl⟩ := (hr a).bij.2 y
    rw [← rm, ← rm, ← (hr b).mem, h.lim_mem b m a l]
    refine exists_congr fun d => exists_congr fun l1 => and_congr_right fun _ => ?_
    rw [← rm, ← rm, ← (hr d).mem]
  lim_pred b m a l x := by
    obtain ⟨x, rfl⟩ := (hr a).bij.2 x
    rw [← rm, ← (hr b).pred, h.lim_pred b m a l]
    refine exists_congr fun d => exists_congr fun l1 => and_congr_right fun _ => ?_
    rw [← rm, ← (hr d).pred]

/-- The maps of a system with points commute with isomorphisms to another one. -/
theorem IsIterationAt.transport {D D' : System S₀ W} {k : ∀ b, Set.Iio b → (D.S b).M} {k' : ∀ b, Set.Iio b → (D'.S b).M} (h : IsIterationAt K₀ D k) (h' : IsIterationAt K₀ D' k') :
    ∃ r : ∀ a, (D.S a).M → (D'.S a).M, (∀ a, IsIso (r a)) ∧ (∀ a x, r a (D.start a x) = D'.start a x) ∧ (∀ a i, r a (k a i) = k' a i) ∧
      ∀ (a b : W) (l : a ≤ b) x, r b (D.map l x) = D'.map l (r a x) := by
  choose r h1 h2 h3 h4 using fun a => (h.at_ a).exists_iso (h'.at_ a)
  refine ⟨r, h1, h2, h3, fun a b l x => h4 b _ _ ?_⟩
  obtain ⟨n, f, c, hf, hx⟩ := (h.at_ a).onto x
  refine ⟨n, f, _, hf, h.maps a b l n f c x hf hx, h'.maps a b l n f c _ hf ?_⟩
  have := ((h1 a).valN _ _ _).mpr hx
  simpa only [h2, h3] using this

/-- Points on an isomorphic system. -/
theorem IsIterationAt.of_iso {D D' : System S₀ W} {k : ∀ b, Set.Iio b → (D.S b).M} (h : IsIterationAt K₀ D k) {r : ∀ a, (D.S a).M → (D'.S a).M} (hr : ∀ a, IsIso (r a))
    (rs : ∀ a x, r a (D.start a x) = D'.start a x) (rm : ∀ (a b : W) (l : a ≤ b) x, r b (D.map l x) = D'.map l (r a x)) : IsIterationAt K₀ D' fun a i => r a (k a i) where
  at_ b := by
    have := (h.at_ b).iso (hr b)
    simpa only [rs] using this
  maps a b l n f c y hf hy := by
    obtain ⟨y, rfl⟩ := (hr a).bij.2 y
    rw [← rs] at hy ⊢
    rw [← rm]
    exact ((hr b).valN _ _ _).mpr (h.maps a b l n f c y hf (((hr a).valN _ _ _).mp hy))
end Sys

/-- **Uniqueness of the systems**, for every structure and every linear order. -/
theorem iterations_unique_all : IterationsUniqueAll.{v, w} := by
  intro S₀ K₀ W _ D D' k k' h h'
  obtain ⟨r, r1, r2, r3, r4⟩ := h.transport h'
  refine ⟨r, fun b => ⟨r1 b, r2 b, r3 b, fun a l x => r4 a b l x⟩, fun i hi => funext fun b => ?_⟩
  exact (iterates_unique_all S₀ K₀ (Set.Iio b) _ _ _ _ _ _ (h.at_ b) (h'.at_ b)).unique ⟨(hi b).1, (hi b).2.1, (hi b).2.2.1⟩ ⟨r1 b, r2 b, r3 b⟩

end LogicUnity.CrossRepo.PlainMeas
