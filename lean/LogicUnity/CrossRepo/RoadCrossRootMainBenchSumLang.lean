import LogicUnity.CrossRepo.RoadCrossRootMainBenchSum
import LogicUnity.CrossRepo.RoadCrossRootMainBenchOrder
import LogicUnity.CrossRepo.RoadCrossRootMainBenchZero

/-!
# Levels of a finite language, and constants as patterns

`Level.Passes` does not look at which copies a level uses. With constants as patterns (one point, one copy) every computable
presentation of a linear order passes (audit 26). Here is a condition that excludes this, and what it does not do.

* `Level.OfLang S`: each world interprets a finite relational language S, and a copy of p is a tuple with the signed facts of p.
* `few_copies`: then in each world the patterns with n points have only finitely many different sets of copies.
* `consts_not_lang`: so constants with infinitely many values are not a level of a finite language.
* `zero_lang`, `sums_lang`: stage 0 is one, and so is the level of order and addition.
* `order_not_lang`: **the order calculus of one measure is not one**. Its patterns without seeds are constants themselves.
* `trail_passes`, `trail_lang`: **the condition does not stop the trick**. If the points are v 0, v 1, …, the language with
  "x = v 0" and "x = v m, y = v (m+1) for some m" names every point by a finite pattern, and every computable order passes.
  `trail_dual`: an example without least elements.

So `OfLang` is a property of some levels, not a repair of `Passes`.
-/

namespace LogicUnity.CrossRepo.MainBench

set_option autoImplicit false

universe a b u v

/-- A finite relational language: the relation symbols and their numbers of places. -/
structure Lang where
  Sym : Type
  [fin : Finite Sym]
  ar : Sym → ℕ

attribute [instance] Lang.fin

/-- **The level is one of the language S**: every world interprets S, and a copy of p is a tuple of which the facts `pos p`
are true and the facts `neg p` are false. `ok p`: p is the code of a pattern. Exact copies are the case in which every
fact is in one of the two lists. -/
def Level.OfLang (L : Level.{a, b}) (S : Lang) : Prop :=
  ∃ (R : ∀ w : L.World, ∀ s, (Fin (S.ar s) → L.Pt w) → Prop) (ok : L.Pat → Prop)
    (pos neg : ∀ p : L.Pat, ∀ s, (Fin (S.ar s) → Fin (L.size p)) → Prop),
    ∀ p w c, L.Copy p w c ↔ ok p ∧ ∀ s x, (pos p s x → R w s (c ∘ x)) ∧ (neg p s x → ¬ R w s (c ∘ x))

/-- The sets of copies of the patterns with n points. -/
def Level.copySets (L : Level.{a, b}) (w : L.World) (n : ℕ) : Set (Set (Fin n → L.Pt w)) :=
  {C | ∃ p, ∃ e : L.size p = n, C = {c | L.Copy p w (c ∘ Fin.cast e)}}

/-- **In a finite language, n points have only finitely many sets of copies.** -/
theorem Level.OfLang.few_copies {L : Level.{a, b}} {S : Lang} (h : L.OfLang S) (w : L.World) (n : ℕ) :
    (L.copySets w n).Finite := by
  obtain ⟨R, ok, pos, neg, H⟩ := h
  let F := ∀ s, (Fin (S.ar s) → Fin n) → Prop
  let f (q : Prop × F × F) : Set (Fin n → L.Pt w) :=
    {c | q.1 ∧ ∀ s x, (q.2.1 s x → R w s (c ∘ x)) ∧ (q.2.2 s x → ¬ R w s (c ∘ x))}
  refine (Set.finite_range f).subset ?_
  rintro C ⟨p, e, rfl⟩
  subst e
  exact ⟨(ok p, pos p, neg p), Set.ext fun c => (H p w c).symm⟩

/-- Infinitely many patterns with one point and one copy, with different copies, exclude a finite language. -/
theorem Level.not_lang (L : Level.{a, b}) (w : L.World) (p : ℕ → L.Pat) (one : ∀ m, L.size (p m) = 1) (x : ℕ → L.Pt w)
    (inj : Function.Injective x) (H : ∀ m c, L.Copy (p m) w c ↔ c = fun _ => x m) (S : Lang) : ¬ L.OfLang S := by
  intro h
  let C (m : ℕ) : Set (Fin 1 → L.Pt w) := {c | c = fun _ => x m}
  have inC (m : ℕ) : C m ∈ L.copySets w 1 := by
    refine ⟨p m, one m, Set.ext fun c => Iff.trans ?_ (H m _).symm⟩
    constructor
    · rintro rfl; rfl
    · intro e
      funext i
      have := congrFun e (Fin.cast (one m).symm i)
      simpa using this
  have injC : Function.Injective C := fun m k e => inj (by
    have : (fun _ => x m) ∈ C k := e ▸ (rfl : (fun _ : Fin 1 => x m) = fun _ => x m)
    exact congrFun this 0)
  exact Set.infinite_of_injective_forall_mem injC inC (h.few_copies w 1)

/-! ### Constants -/

/-- Constants as patterns, in one world: the pattern m has one point and one copy, the value v m. -/
abbrev consts {X : Type b} [LinearOrder X] (x : ℕ → X) : Level.{0, b} where
  Pat := ℕ
  size _ := 1
  size_comp := Computable.const 1
  World := Unit
  Pt _ := X
  Copy m _ c := c = fun _ => x m
  Emb _ _ g := ∀ m, g (x m) = x m

/-- **Constants with infinitely many values are not a level of a finite language.** -/
theorem consts_not_lang {X : Type b} [LinearOrder X] {x : ℕ → X} (inj : Function.Injective x) (S : Lang) :
    ¬ (consts x).OfLang S :=
  Level.not_lang _ () (fun m => m) (fun _ => rfl) x inj (fun _ _ => Iff.rfl) S

/-! ### Stage 0 and addition are levels of a finite language -/

/-- The order and the two relations of stage 0. -/
abbrev zeroLang : Lang := ⟨Fin 3, fun _ => 2⟩

open OriginalProblems.Patterns Alexander313.Carlson Alexander313.Carlson.Finite in
/-- **Stage 0 is a level of a finite language**, with exact copies. -/
theorem zero_lang : (zero.{u}).OfLang zeroLang := by
  let fact (c : ℕ) (s : Fin 3) (x : Fin 2 → Fin (size c)) : Prop :=
    match s with
    | 0 => x 0 < x 1
    | 1 => rel c 1 (x 0) (x 1)
    | 2 => rel c 2 (x 0) (x 1)
  let R (w : Hier.{u}) (s : Fin 3) (y : Fin 2 → w.β) : Prop :=
    match s with
    | 0 => y 0 < y 1
    | 1 => w.B.r₁ (y 0) (y 1)
    | 2 => w.B.r₂ (y 0) (y 1)
  refine ⟨R, fun c => pattern 2 c, fact, fun c s x => ¬ fact c s x, fun c w f => and_congr_right fun _ => ?_⟩
  constructor
  · rintro ⟨m, h⟩ (s : Fin 3) (x : Fin 2 → Fin (size c))
    have := h (x 0) (x 1)
    fin_cases s
    · exact ⟨fun l => m l, fun l k => l (m.lt_iff_lt.mp k)⟩
    · exact ⟨this.1.mp, fun l k => l (this.1.mpr k)⟩
    · exact ⟨this.2.mp, fun l k => l (this.2.mpr k)⟩
  · intro h
    refine ⟨fun i j l => (h (0 : Fin 3) (![i, j] : Fin 2 → Fin (size c))).1 l, fun i j => ⟨?_, ?_⟩⟩
    · have := h (1 : Fin 3) (![i, j] : Fin 2 → Fin (size c))
      exact ⟨this.1, not_imp_not.mp this.2⟩
    · have := h (2 : Fin 3) (![i, j] : Fin 2 → Fin (size c))
      exact ⟨this.1, not_imp_not.mp this.2⟩

/-- Order, sum, closed, 1. -/
inductive SumSym
  | lt | sum | closed | one
  deriving Fintype

def sumLang : Lang := ⟨SumSym, fun | .lt => 2 | .sum => 3 | .closed => 1 | .one => 1⟩

/-- The fact of a symbol at given places. -/
def sumFact {n : ℕ} : (s : SumSym) → (Fin (sumLang.ar s) → Fin n) → MainMeasPat.Ft n
  | .lt, x => .lt (x (0 : Fin 2)) (x (1 : Fin 2))
  | .sum, x => .sum (x (0 : Fin 3)) (x (1 : Fin 3)) (x (2 : Fin 3))
  | .closed, x => .closed (x (0 : Fin 1))
  | .one, x => .one (x (0 : Fin 1))

/-- **Order and addition is a level of a finite language**, with signed facts. -/
theorem sums_lang {θ : Cardinal.{u}} (r : θ.IsRegular) (h : Cardinal.aleph0 < θ) : (sums r h).OfLang sumLang := by
  refine ⟨fun w s y => MainMeasPat.holds r h y (sumFact s id), fun _ => True, fun D s x => (sumFact s x, true) ∈ MainMeasPat.pat D,
    fun D s x => (sumFact s x, false) ∈ MainMeasPat.pat D, fun D w c => ?_⟩
  have key (s : SumSym) (x : Fin (sumLang.ar s) → Fin D.1) :
      MainMeasPat.holds r h (c ∘ x) (sumFact s id) ↔ MainMeasPat.holds r h c (sumFact s x) := by cases s <;> exact Iff.rfl
  constructor
  · intro H
    exact ⟨trivial, fun s x => ⟨fun m => (key s x).mpr ((H _ m).mpr rfl), fun m k => Bool.false_ne_true ((H _ m).mp ((key s x).mp k))⟩⟩
  · rintro ⟨-, H⟩ ⟨f, t⟩ hf
    obtain ⟨s, x, rfl⟩ : ∃ s x, f = sumFact s x := by
      rcases f with ⟨i, j⟩ | ⟨i, j, k⟩ | i | i
      · exact ⟨.lt, (![i, j] : Fin 2 → _), rfl⟩
      · exact ⟨.sum, (![i, j, k] : Fin 3 → _), rfl⟩
      · exact ⟨.closed, (![i] : Fin 1 → _), rfl⟩
      · exact ⟨.one, (![i] : Fin 1 → _), rfl⟩
    have q := H s x
    cases t
    · exact iff_of_false (fun k => q.2 hf ((key s x).mpr k)) Bool.false_ne_true
    · exact iff_of_true ((key s x).mp (q.1 hf)) rfl

/-! ### The order calculus is not -/

open LogicUnity.CrossRepo.MainMeasCalc in
/-- **The order calculus is not a level of a finite language**, in any world: the names without a seed are infinitely many
constants. -/
theorem order_not_lang (w : Iterate.{u, v}) (S : Lang) : ¬ (order.{u, v}).OfLang S := by
  refine Level.not_lang order w (fun m => (0, [(none, [m])])) (fun _ => rfl) (fun m => pv w (none, [m])) (fun m k e => ?_)
    (fun m c => (copy_iff _ w c).trans ?_) S
  · have := (ev_eq_iff w.unc (none, [m]) (none, [k])).mp (congrArg Subtype.val e)
    have n (j : ℕ) : MainMeasCalc.norm [j] = [j] := norm_of_dec (List.pairwise_singleton _ _)
    simpa [nf, n] using this
  · have e (σ : Fin 0 → w.I) : (fun x : Fin 1 => pv w (ren σ (fit 0 ([((none, [m]) : Nm ℕ)].get x)))) = fun _ => pv w (none, [m]) := by
      funext x; fin_cases x; rfl
    constructor
    · rintro ⟨σ, -, rfl⟩; exact e σ
    · intro h; exact ⟨Fin.elim0, fun i => i.elim0, h.trans (e _).symm⟩

/-! ### The trick in a finite language -/

section
variable {X : Type b} [LinearOrder X] (x : ℕ → X)

/-- The pattern m has m + 1 points: the first is x 0, and each is followed by the next in the numbering. -/
abbrev trail : Level.{0, b} where
  Pat := ℕ
  size m := m + 1
  size_comp := Computable.succ
  World := Unit
  Pt _ := X
  Copy m _ c := (∀ i : Fin (m+1), i.val = 0 → c i = x 0) ∧
    ∀ i j : Fin (m+1), i.val + 1 = j.val → ∃ k, c i = x k ∧ c j = x (k+1)
  Emb _ _ g := ∀ m, g (x m) = x m

variable {x}

theorem trail_copy (inj : Function.Injective x) (m : ℕ) (c : Fin (m+1) → X) :
    (trail x).Copy m () c ↔ c = fun i => x i.val := by
  constructor
  · rintro ⟨h0, h⟩
    have key : ∀ n (l : n < m + 1), c ⟨n, l⟩ = x n := by
      intro n
      induction n with
      | zero => exact fun l => h0 _ rfl
      | succ n ih =>
        intro l
        obtain ⟨k, e, e'⟩ := h ⟨n, by omega⟩ ⟨n+1, l⟩ rfl
        rw [ih] at e
        rw [e', inj e]
    exact funext fun i => key i.val i.2
  · rintro rfl
    exact ⟨fun i e => congrArg x e, fun i j e => ⟨i.val, rfl, congrArg x e.symm⟩⟩

theorem trail_least (inj : Function.Injective x) (m : ℕ) : (trail x).LeastCopy m () fun i => x i.val :=
  ⟨(trail_copy inj m _).mpr rfl, fun d hd => by rw [(trail_copy inj m d).mp hd]⟩

/-- **Every computable order of points x 0, x 1, … passes**, with two relations that follow the numbering. Every point has
a name: x m is the last point of the pattern m. -/
theorem trail_passes (inj : Function.Injective x)
    (H : ∃ t : ℕ × ℕ → Bool, Computable t ∧ ∀ m k, t (m, k) = true ↔ x m ≤ x k) : (trail x).Passes := by
  obtain ⟨t, ht, H⟩ := H
  refine Level.passes_of (fun _ => computablePred_of (Computable.const true) fun m => iff_of_true rfl ⟨_, (trail_least inj m).1⟩)
    ⟨fun n => t (n.1.2, n.2.2), ht.comp ((Computable.snd.comp Computable.fst).pair (Computable.snd.comp Computable.snd)),
      fun _ m k _ _ => ⟨_, _, trail_least inj m, trail_least inj k, fun i j => H i.val j.val⟩⟩ fun _ _ g => ⟨fun G m => ?_, ?_⟩
  · have := (trail_copy inj m _).mp (G m _ (trail_least inj m).1)
    exact congrFun this (Fin.last m)
  · intro G m c hc
    rw [(trail_copy inj m c).mp hc]
    exact (trail_copy inj m _).mpr (funext fun i => G i.val)

/-- "x is the first" and "y is the next after x". -/
def trailLang : Lang := ⟨Bool, fun s => if s then 2 else 1⟩

/-- **The trail is a level of a finite language.** -/
theorem trail_lang (x : ℕ → X) : (trail x).OfLang trailLang := by
  refine ⟨fun _ s => match s with
      | false => fun y : Fin 1 → X => y 0 = x 0
      | true => fun y : Fin 2 → X => ∃ k, y 0 = x k ∧ y 1 = x (k+1), fun _ => True,
    fun m s => match s with
      | false => fun i : Fin 1 → Fin (m+1) => (i 0).val = 0
      | true => fun i : Fin 2 → Fin (m+1) => (i 0).val + 1 = (i 1).val, fun _ _ _ => False, fun m w c => ?_⟩
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨trivial, fun s y => ⟨?_, False.elim⟩⟩
    cases s
    · exact fun e => h0 _ e
    · exact fun e => h _ _ e
  · rintro ⟨-, h⟩
    exact ⟨fun i e => (h false (fun _ : Fin 1 => i)).1 e, fun i j e => (h true (![i, j] : Fin 2 → Fin (m+1))).1 e⟩

end

/-- The natural numbers in the reverse order: a level of a finite language that passes, on an order that is not a
well-order. -/
theorem trail_dual : (trail (X := ℕᵒᵈ) OrderDual.toDual).Passes ∧ (trail (X := ℕᵒᵈ) OrderDual.toDual).OfLang trailLang ∧
    ¬ WellFoundedLT ℕᵒᵈ := by
  refine ⟨trail_passes OrderDual.toDual.injective ⟨fun n => decide (n.2 ≤ n.1), ?_, fun m k => decide_eq_true_iff⟩,
    trail_lang _, fun h => ?_⟩
  · exact (Primrec.nat_le.comp Primrec.snd Primrec.fst).decide.to_comp
  · obtain ⟨m, -, hm⟩ := h.wf.has_min (Set.univ : Set ℕᵒᵈ) ⟨OrderDual.toDual 0, trivial⟩
    exact hm (OrderDual.toDual (OrderDual.ofDual m + 1)) trivial (OrderDual.toDual_lt_toDual.mpr (Nat.lt_succ_self _))

end LogicUnity.CrossRepo.MainBench

#print axioms LogicUnity.CrossRepo.MainBench.Level.OfLang.few_copies
#print axioms LogicUnity.CrossRepo.MainBench.consts_not_lang
#print axioms LogicUnity.CrossRepo.MainBench.zero_lang
#print axioms LogicUnity.CrossRepo.MainBench.sums_lang
#print axioms LogicUnity.CrossRepo.MainBench.order_not_lang
#print axioms LogicUnity.CrossRepo.MainBench.trail_passes
#print axioms LogicUnity.CrossRepo.MainBench.trail_lang
#print axioms LogicUnity.CrossRepo.MainBench.trail_dual
