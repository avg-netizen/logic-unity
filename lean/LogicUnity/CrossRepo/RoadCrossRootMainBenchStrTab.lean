import LogicUnity.CrossRepo.RoadCrossRootMainBenchStrCore

/-!
# Which parts of the level hold for which orders

* `every_order`: representation, uniqueness, occurrence and recovery hold along every linear order.
* `good_order`: least copies, comparison by one program, and agreement hold along the good orders, and least copies only there.
* `well_order`: that N(X) is a well-order, and that sets of copies have minimal elements, hold exactly for well-orders.
* The three classes are different: `good_not_wf` (ω + ω* is good and no well-order), `int_not_good` (ℤ is not good).
* `no_least`: a nonempty set of copies need not have a least element, not even along ω.
-/

namespace LogicUnity.CrossRepo.MainBench
open Set
open LogicUnity.CrossRepo.MainMeasStr LogicUnity.CrossRepo.MainMeasClos
open LogicUnity.CrossRepo.MainMeasFin LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainMeasOt (Nor)

set_option autoImplicit false

universe v

/-- **Along every linear order.** -/
theorem every_order (X Y : Type v) [LinearOrder X] [LinearOrder Y] :
    (∀ S : Set (Nor X), S.Finite ∧ ClN S ↔ ∃ D, Ax D ∧ ∃ x, CopN D x ∧ range x = S) ∧
    (∀ D E, Ax D → Ax E → ∀ (x : Fin D.1 → Nor X) (y : Fin E.1 → Nor X), CopN D x → CopN E y → range x = range y → D = E) ∧
    (∀ D, Ax D → ((∃ x : Fin D.1 → Nor X, CopN D x) ↔ (sdN D : ℕ∞) ≤ ENat.card X)) ∧
    ∀ g : Nor X → Nor Y, (∀ D, Ax D → ∀ x : Fin D.1 → Nor X, CopN D x → CopN D (g ∘ x)) ↔ ∃ σ : X → Y, StrictMono σ ∧ ∀ L, g L = Nor.map σ L :=
  ⟨rep_nor, fun _ _ A B _ _ hx hy e => uniq_nor A B hx hy e, fun _ A => occ_nor A, rec_nor⟩

/-- **Along the good orders.** -/
theorem good_order : (∀ (X : Type v) [LinearOrder X], (∀ D, Ax D → (∃ x : Fin D.1 → Nor X, CopN D x) → ∃ c : Fin D.1 → Nor X, LeaN D c) ↔ Good X) ∧
    ∃ t : (Dat × ℕ) × (Dat × ℕ) → Bool, Primrec t ∧ ∀ (X : Type v) [LinearOrder X], Good X → ∀ D E, Ax D → Ax E → ∀ (c : Fin D.1 → Nor X) (d : Fin E.1 → Nor X),
      LeaN D c → LeaN E d → ∀ i j, t ((D, i.1), (E, j.1)) = true ↔ c i ≤ d j :=
  ⟨fun _ _ => least_nor, cmpT, cmpT_primrec, fun _ _ G _ _ A B _ _ hc hd i j => cmp_nor_good G A B hc hd i j⟩

/-- **Along the well-orders.** -/
theorem well_order (X : Type v) [LinearOrder X] : (WellFoundedLT (Nor X) ↔ WellFoundedLT X) ∧
    ((∀ D, Ax D → ∀ C : Set (Fin D.1 → Nor X), C.Nonempty → (∀ x ∈ C, CopN D x) → ∃ c, Minimal (· ∈ C) c) ↔ WellFoundedLT X) := ⟨wo_nor, minimal_nor⟩

/-- ω + ω* is good, and it is not a well-order. -/
theorem good_not_wf : Good (ℕ ⊕ₗ ℕᵒᵈ) ∧ ¬ WellFoundedLT (ℕ ⊕ₗ ℕᵒᵈ) := by
  constructor
  · refine good_iff.mpr (.inr ⟨fun n => Sum.inlₗ n, Sum.Lex.inl_strictMono, fun x k l => ?_⟩)
    rcases h : ofLex x with a | b
    · exact ⟨a, congrArg toLex h.symm⟩
    · have e : x = Sum.inrₗ b := congrArg toLex h
      rw [e] at l
      exact absurd l (not_lt.mpr (Sum.Lex.inl_lt_inr k b).le)
  · intro H
    obtain ⟨_, ⟨n, rfl⟩, m⟩ := H.wf.has_min (range fun n : ℕ => (Sum.inrₗ (OrderDual.toDual n) : ℕ ⊕ₗ ℕᵒᵈ)) ⟨_, 0, rfl⟩
    exact m _ ⟨n+1, rfl⟩ (Sum.Lex.inr_strictMono (OrderDual.toDual_lt_toDual.mpr (Nat.lt_succ_self n)))

/-- ℤ is not good. -/
theorem int_not_good : ¬ Good ℤ := by
  intro G
  obtain ⟨e, -, l⟩ := G 1 ⟨fun _ => 0, fun a b k => absurd k (by rw [Subsingleton.elim a b]; exact lt_irrefl _)⟩
  have := l (fun _ => e 0 - 1) (fun a b k => absurd k (by rw [Subsingleton.elim a b]; exact lt_irrefl _)) 0
  simp only at this
  omega

/-- **A set of copies need not have a least element**, not even along ω: two copies of a pattern with two seeds. -/
theorem no_least : ∃ D, Ax D ∧ ∃ x y : Fin D.1 → Nor ℕ, CopN D x ∧ CopN D y ∧ ¬ x ≤ y ∧ ¬ y ≤ x := by
  obtain ⟨D, A, H⟩ := tup_pat.{0, 0} reg1 unc1 2
  obtain ⟨F, hF⟩ := H ℕ
  have h1 : StrictMono (![0, 3] : Fin 2 → ℕ) := by decide
  have h2 : StrictMono (![1, 2] : Fin 2 → ℕ) := by decide
  have p {f g} (hf hg) := hF f g hf hg
  have key (f g : Fin 2 → ℕ) (hf : StrictMono f) (hg : StrictMono g) : (it reg1 unc1).symm ∘ F f ≤ (it reg1 unc1).symm ∘ F g ↔ f ≤ g :=
    Iff.trans ⟨fun k a => (it reg1 unc1).symm.le_iff_le.mp (k a), fun k a => (it reg1 unc1).symm.le_iff_le.mpr (k a)⟩ (hF f g hf hg).2
  have cop (f : Fin 2 → ℕ) (hf : StrictMono f) : CopN D ((it reg1 unc1).symm ∘ F f) := (copy_names reg1 unc1 A.1 _).mp (by rw [MainMeasStr.pull]; exact (hF f f hf hf).1)
  exact ⟨D, A, _, _, cop _ h1, cop _ h2, fun k => absurd ((key _ _ h1 h2).mp k 1) (by decide), fun k => absurd ((key _ _ h2 h1).mp k 0) (by decide)⟩

end LogicUnity.CrossRepo.MainBench
