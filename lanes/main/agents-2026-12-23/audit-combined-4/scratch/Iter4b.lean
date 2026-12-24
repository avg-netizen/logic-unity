import LogicUnity.CrossRepo.RoadCrossRootMainPlainIterProof
/-! Checks on `IsIterateAt`: a structure S₀ with four elements
that has an iterate in the new sense along each order, and none in the old sense along one point. -/
namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal
set_option autoImplicit false
universe u v w

/-! ### Four elements: 0 ∈ 1 ∈ 2 ∈ 3, and P = {1}. So 2 is the pair (0, 0) and 3 is the identity on {0}. -/

abbrev S4 : Str.{0} := ⟨Fin 4, fun x y => x.1 + 1 = y.1, fun x => x = 1⟩

theorem s4_val (f x y : Fin 4) : S4.Val f x y ↔ f = 3 ∧ x = 0 ∧ y = 0 := by
  constructor
  · rintro ⟨p, h, a, b, h1, h2, h3⟩
    have h : p.1 + 1 = f.1 := h
    have e1 : a.1 + 1 = p.1 := (h1 a).mpr (.inl rfl)
    have e2 : x.1 + 1 = a.1 := (h2 x).mpr rfl
    have e3 : x.1 + 1 = b.1 := (h3 x).mpr (.inl rfl)
    have e4 : y.1 + 1 = b.1 := (h3 y).mpr (.inr rfl)
    have := f.2
    exact ⟨Fin.ext (by change f.1 = 3; omega), Fin.ext (by change x.1 = 0; omega), Fin.ext (by change y.1 = 0; omega)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have z (c : Fin 4) (z : Fin 4) (n : ℕ) (hn : c.1 = n) (e : z.1 + 1 = n + 1) : z = c := Fin.ext (by omega)
    refine ⟨(2 : Fin 4), rfl, (1 : Fin 4), (1 : Fin 4), fun t => ⟨fun e => .inl (z _ t 1 rfl e), ?_⟩, fun t => ⟨fun e => z _ t 0 rfl e, ?_⟩, fun t => ⟨fun e => .inl (z _ t 0 rfl e), ?_⟩⟩
    · rintro (rfl | rfl) <;> rfl
    · rintro rfl; rfl
    · rintro (rfl | rfl) <;> rfl
theorem s4_K {x : Fin 4} (h : S4.E x (1 : Fin 4)) : x = 0 := Fin.ext (by have : x.1 + 1 = 1 := h; change x.1 = 0; omega)
theorem s4_fun (f : Fin 4) : S4.Fun f (1 : Fin 4) ↔ f = 3 := by
  constructor
  · intro h
    obtain ⟨y, hy, -⟩ := h.1 (0 : Fin 4) rfl
    exact ((s4_val _ _ _).mp hy).1
  · rintro rfl
    refine ⟨fun x hx => ⟨(0 : Fin 4), (s4_val _ _ _).mpr ⟨rfl, s4_K hx, rfl⟩, fun y hy => ((s4_val _ _ _).mp hy).2.2⟩, fun p hp => ?_⟩
    obtain ⟨p', e, q⟩ := (s4_val 3 0 0).mpr ⟨rfl, rfl, rfl⟩
    have : p = p' := Fin.ext (by have e1 : p.1 + 1 = 3 := hp; have e2 : p'.1 + 1 = 3 := e; omega)
    exact ⟨(0 : Fin 4), rfl, (0 : Fin 4), this ▸ q⟩
theorem s4_large (R : Fin 4 → Prop) : S4.Large (1 : Fin 4) R ↔ R 0 := by
  constructor
  · rintro ⟨u, h, e⟩; cases e; exact ((h 0).mp rfl).2
  · intro h
    refine ⟨(1 : Fin 4), fun x => ⟨fun e => ⟨e, ?_⟩, And.left⟩, rfl⟩
    have : x = (0 : Fin 4) := Fin.ext (by have : x.1 + 1 = 1 := e; omega)
    exact this ▸ h
theorem s4_largeN : ∀ (n : ℕ) (R : (Fin n → Fin 4) → Prop), S4.LargeN (1 : Fin 4) n R ↔ R fun _ => 0
  | 0, R => iff_of_eq (congrArg R (funext fun i => i.elim0))
  | n+1, R => by
    refine (s4_largeN n _).trans ((s4_large _).trans (iff_of_eq (congrArg R (funext fun i => ?_))))
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
theorem s4_ex : ∀ (n : ℕ) (f : Fin 4), S4.FunN n f (1 : Fin 4) → ∃! y, S4.ValN f (fun _ : Fin n => (0 : Fin 4)) y
  | 0, f, _ => ⟨f, rfl, fun _ h => h.symm⟩
  | n+1, f, h => by
    obtain ⟨g, hg, u⟩ := s4_ex n f h.1
    have e := (s4_fun g).mp (h.2 _ (fun _ => rfl) g hg)
    subst e
    exact ⟨(0 : Fin 4), ⟨_, hg, (s4_val _ _ _).mpr ⟨rfl, rfl, rfl⟩⟩, fun y ⟨g, _, k⟩ => ((s4_val _ _ _).mp k).2.2⟩

/-- An iterate in the new sense, along each order: S4 itself. The predicate is the principal measure at 0. -/
theorem s4_new (W : Type w) [LinearOrder W] : IsIterateAt (S₀ := S4) (1 : Fin 4) W S4 (fun x => x) fun _ => (0 : Fin 4) where
  value n f b h := (s4_ex n f h).exists
  onto y := ⟨0, y, Fin.elim0, trivial, rfl⟩
  ident := ⟨(3 : Fin 4), (s4_fun _).mpr rfl, fun x hx => (s4_val _ _ _).mpr ⟨rfl, s4_K hx, s4_K hx⟩,
    fun _ => (s4_val _ _ _).mpr ⟨rfl, rfl, rfl⟩⟩
  eq n p q a d e f g y z _ hf hg hy hz := by
    refine Iff.trans ⟨fun k => ⟨y, z, hy, hz, k⟩, ?_⟩ (s4_largeN n _).symm
    rintro ⟨y', z', h1, h2, k⟩
    rw [(s4_ex p f hf).unique hy h1, (s4_ex q g hg).unique hz h2, k]
  mem n p q a d e f g y z _ hf hg hy hz := by
    refine Iff.trans ⟨fun k => ⟨y, z, hy, hz, k⟩, ?_⟩ (s4_largeN n _).symm
    rintro ⟨y', z', h1, h2, k⟩
    rw [(s4_ex p f hf).unique hy h1, (s4_ex q g hg).unique hz h2]; exact k
  pred n p a d f y _ hf hy := by
    refine Iff.trans ⟨fun k => ⟨y, hy, k⟩, ?_⟩ (s4_largeN n _).symm
    rintro ⟨y', h1, k⟩
    rw [(s4_ex p f hf).unique hy h1]; exact k

/-- No iterate in the old sense, already along one point: the constant functions are missing. -/
theorem s4_old (N : Str.{0}) (j : Fin 4 → N.M) : ¬ IsIterate (S₀ := S4) (1 : Fin 4) PUnit.{w+1} N j := by
  rintro ⟨D, h, -⟩
  let a : WithTop PUnit.{w+1} := ((PUnit.unit : PUnit.{w+1}) : WithTop PUnit.{w+1})
  have m : IsMin a := fun b _ => by cases b with | top => exact le_top | coe b => cases b; exact le_rfl
  have c : a ⋖ ⊤ := ⟨WithTop.coe_lt_top _, fun b h1 h2 => by cases b with | top => exact lt_irrefl _ h2 | coe b => cases b; exact lt_irrefl _ h1⟩
  have i := h.zero a m
  obtain ⟨ev, k, U⟩ := h.succ c
  obtain ⟨f, -, hf, -⟩ := U.const (D.start a (1 : Fin 4))
  obtain ⟨g, rfl⟩ := i.bij.2 f
  have := hf (D.start a (0 : Fin 4)) ((i.mem _ _).mp rfl)
  rw [IsIso.val i] at this
  exact absurd ((s4_val _ _ _).mp this).2.2 (by decide)

end LogicUnity.CrossRepo.PlainMeas
#print axioms LogicUnity.CrossRepo.PlainMeas.s4_new
#print axioms LogicUnity.CrossRepo.PlainMeas.s4_old
