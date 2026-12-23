import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevAmple

/-!
# One formula for all levels

`Dt N d` of `CoitLevCalc` says that a relation is definable over one level (d, <, T, N), with parameters. Here a family of levels
(d ξ, <, T, N ξ) is given, and `Ut N d n Q` says that one formula without parameters defines Q ξ in each level ξ. The closure
lemmas are the same. They are needed to move a relation from a structure to its iterate.

`ulim`, `UFn.pi1`, `UFn.pi2`: right at all limit levels. `UFn.pr`: at all closed levels. `uclosed`: "closed" is given by one formula
at all limit levels.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section Uniform
variable {ι : Type w} (N : ι → Set (Set Ordinal.{u})) (d : ι → Ordinal.{u})

/-- **Defined by one formula at all levels of a family.** -/
def Ut (n : ℕ) (Q : ∀ ξ, (Fin n → Iio (d ξ)) → Prop) : Prop :=
  ∃ χ : Lset.BoundedFormula Empty n, ∀ ξ v, Q ξ v ↔ SatBelow (In (N ξ)) (fun x => T (N ξ) x ∈ N ξ) (d ξ) χ v

/-- A function of tuples whose graph is defined by one formula. -/
def UFn (n : ℕ) (f : ∀ ξ, (Fin n → Iio (d ξ)) → Ordinal.{u}) : Prop :=
  (∀ ξ v, f ξ v < d ξ) ∧ Ut N d (n+1) fun ξ v => (v (Fin.last n)).1 = f ξ (Fin.init v)

variable {N d} {n : ℕ} {Q R : ∀ ξ, (Fin n → Iio (d ξ)) → Prop}

theorem Ut.congr (h : Ut N d n Q) (e : ∀ ξ v, R ξ v ↔ Q ξ v) : Ut N d n R := by
  obtain ⟨χ, k⟩ := h
  exact ⟨χ, fun ξ v => (e ξ v).trans (k ξ v)⟩
theorem Ut.of (χ : Lset.BoundedFormula Empty n) :
    Ut N d n fun ξ v => SatBelow (In (N ξ)) (fun x => T (N ξ) x ∈ N ξ) (d ξ) χ v := ⟨χ, fun _ _ => Iff.rfl⟩
theorem Ut.rename (h : Ut N d n Q) {k : ℕ} (ρ : Fin n → Fin k) : Ut N d k fun ξ v => Q ξ (v ∘ ρ) := by
  obtain ⟨χ, e⟩ := h
  obtain ⟨ψ, h⟩ := exists_rename.{u+1} χ ρ
  exact ⟨ψ, fun ξ v => (e ξ _).trans (h _ _).symm⟩
theorem Ut.imp (h : Ut N d n Q) (k : Ut N d n R) : Ut N d n fun ξ v => Q ξ v → R ξ v := by
  obtain ⟨χ, e⟩ := h
  obtain ⟨χ', e'⟩ := k
  exact ⟨χ.imp χ', fun ξ v => imp_congr (e ξ v) (e' ξ v)⟩
theorem Ut.false : Ut N d n fun _ _ => False := ⟨.falsum, fun _ _ => Iff.rfl⟩
theorem Ut.not (h : Ut N d n Q) : Ut N d n fun ξ v => ¬ Q ξ v := h.imp .false
theorem Ut.true : Ut N d n fun _ _ => True := Ut.false.not.congr fun _ _ => by simp
theorem Ut.and (h : Ut N d n Q) (k : Ut N d n R) : Ut N d n fun ξ v => Q ξ v ∧ R ξ v :=
  (h.imp k.not).not.congr fun ξ v => by tauto
theorem Ut.or (h : Ut N d n Q) (k : Ut N d n R) : Ut N d n fun ξ v => Q ξ v ∨ R ξ v :=
  (h.not.imp k).congr fun _ _ => by tauto
theorem Ut.iff (h : Ut N d n Q) (k : Ut N d n R) : Ut N d n fun ξ v => (Q ξ v ↔ R ξ v) :=
  ((h.imp k).and (k.imp h)).congr fun ξ v => by tauto
theorem Ut.all {Q : ∀ ξ, (Fin n → Iio (d ξ)) → Iio (d ξ) → Prop} (h : Ut N d (n+1) fun ξ v => Q ξ (Fin.init v) (v (Fin.last n))) :
    Ut N d n fun ξ v => ∀ x, Q ξ v x := by
  obtain ⟨χ, e⟩ := h
  refine ⟨.all χ, fun ξ v => forall_congr' fun x => ?_⟩
  have := e ξ (Fin.snoc v x)
  simp only [Fin.init_snoc, Fin.snoc_last] at this
  exact this
theorem Ut.ex {Q : ∀ ξ, (Fin n → Iio (d ξ)) → Iio (d ξ) → Prop} (h : Ut N d (n+1) fun ξ v => Q ξ (Fin.init v) (v (Fin.last n))) :
    Ut N d n fun ξ v => ∃ x, Q ξ v x :=
  (Ut.all (Q := fun ξ v x => ¬ Q ξ v x) h.not).not.congr fun _ _ => by simp
theorem Ut.same (i j : Fin n) : Ut N d n fun ξ v => (v i).1 = (v j).1 :=
  (Ut.of (.equal (.var (.inr i)) (.var (.inr j)))).congr fun _ _ => Subtype.ext_iff.symm

variable {f g h : ∀ ξ, (Fin n → Iio (d ξ)) → Ordinal.{u}}

theorem UFn.proj (i : Fin n) (e : ∀ ξ v, f ξ v = (v i).1) : UFn N d n f :=
  ⟨fun ξ v => (e ξ v).trans_lt (v i).2, (Ut.same (Fin.last n) i.castSucc).congr fun ξ v => by rw [e]; rfl⟩

theorem UFn.init (hf : UFn N d n f) : UFn N d (n+1) fun ξ v => f ξ (Fin.init v) := by
  refine ⟨fun ξ v => hf.1 _ _, (hf.2.rename (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n+1)))).congr fun ξ v => ?_⟩
  have e : Fin.init (v ∘ (Fin.snoc (fun i : Fin n => i.castSucc.castSucc) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2))) =
      Fin.init (Fin.init v) := by
    funext i; simp [Fin.init]
  simp [e]

/-- Substitution of definable functions. The relation may depend on the level. -/
theorem Ut.sub1 {R : ι → Ordinal.{u} → Prop} (hR : Ut N d 1 fun ξ v => R ξ (v 0).1) (hf : UFn N d n f) :
    Ut N d n fun ξ v => R ξ (f ξ v) := by
  refine (Ut.ex (Q := fun ξ v x => x.1 = f ξ v ∧ R ξ x.1) (hf.2.and (hR.rename fun _ => Fin.last n))).congr fun ξ v => ?_
  exact ⟨fun k => ⟨⟨f ξ v, hf.1 ξ v⟩, rfl, k⟩, fun ⟨x, e, k⟩ => e ▸ k⟩

theorem Ut.sub2 {R : ι → Ordinal.{u} → Ordinal.{u} → Prop} (hR : Ut N d 2 fun ξ v => R ξ (v 0).1 (v 1).1) (hf : UFn N d n f)
    (hg : UFn N d n g) : Ut N d n fun ξ v => R ξ (f ξ v) (g ξ v) := by
  refine (Ut.ex (Q := fun ξ v x => x.1 = f ξ v ∧ R ξ x.1 (g ξ v)) (hf.2.and ?_)).congr fun ξ v => ?_
  · refine (Ut.ex (Q := fun ξ v y => y.1 = g ξ (Fin.init v) ∧ R ξ (v (Fin.last n)).1 y.1)
      (hg.init.2.and (hR.rename ![(Fin.last n).castSucc, Fin.last (n+1)]))).congr fun ξ v => ?_
    exact ⟨fun k => ⟨⟨g _ _, hg.1 _ _⟩, rfl, k⟩, fun ⟨x, e, k⟩ => e ▸ k⟩
  · exact ⟨fun k => ⟨⟨f _ v, hf.1 _ v⟩, rfl, k⟩, fun ⟨x, e, k⟩ => e ▸ k⟩

theorem Ut.sub3 {R : ι → Ordinal.{u} → Ordinal.{u} → Ordinal.{u} → Prop}
    (hR : Ut N d 3 fun ξ v => R ξ (v 0).1 (v 1).1 (v 2).1) (hf : UFn N d n f)
    (hg : UFn N d n g) (hh : UFn N d n h) : Ut N d n fun ξ v => R ξ (f ξ v) (g ξ v) (h ξ v) := by
  refine (Ut.ex (Q := fun ξ v x => x.1 = f ξ v ∧ R ξ x.1 (g ξ v) (h ξ v)) (hf.2.and ?_)).congr fun ξ v => ?_
  · refine (Ut.ex (Q := fun ξ v y => y.1 = g ξ (Fin.init v) ∧ R ξ (v (Fin.last n)).1 y.1 (h ξ (Fin.init v)))
      (hg.init.2.and ?_)).congr fun ξ v => ?_
    · refine (Ut.ex (Q := fun ξ v z => z.1 = h ξ (Fin.init (Fin.init v)) ∧ R ξ (Fin.init v (Fin.last n)).1
        (v (Fin.last (n+1))).1 z.1) (hh.init.init.2.and
          (hR.rename ![(Fin.last n).castSucc.castSucc, (Fin.last (n+1)).castSucc, Fin.last (n+2)]))).congr fun ξ v => ?_
      exact ⟨fun k => ⟨⟨h _ _, hh.1 _ _⟩, rfl, k⟩, fun ⟨x, e, k⟩ => e ▸ k⟩
    · exact ⟨fun k => ⟨⟨g _ _, hg.1 _ _⟩, rfl, k⟩, fun ⟨x, e, k⟩ => e ▸ k⟩
  · exact ⟨fun k => ⟨⟨f _ v, hf.1 _ v⟩, rfl, k⟩, fun ⟨x, e, k⟩ => e ▸ k⟩

theorem UFn.app1 {F : Ordinal.{u} → Ordinal.{u}} (hF : Ut N d 2 fun _ v => (v 0).1 = F (v 1).1) (b : ∀ ξ, ∀ x < d ξ, F x < d ξ)
    (hf : UFn N d n f) : UFn N d n fun ξ v => F (f ξ v) :=
  ⟨fun ξ v => b _ _ (hf.1 ξ v), Ut.sub2 (R := fun _ x y => x = F y) hF (.proj (Fin.last n) fun _ _ => rfl) hf.init⟩

theorem UFn.app2 {F : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    (hF : Ut N d 3 fun _ v => (v 0).1 = F (v 1).1 (v 2).1) (b : ∀ ξ, ∀ x < d ξ, ∀ y < d ξ, F x y < d ξ)
    (hf : UFn N d n f) (hg : UFn N d n g) : UFn N d n fun ξ v => F (f ξ v) (g ξ v) :=
  ⟨fun ξ v => b _ _ (hf.1 ξ v) _ (hg.1 ξ v),
    Ut.sub3 (R := fun _ x y z => x = F y z) hF (.proj (Fin.last n) fun _ _ => rfl) hf.init hg.init⟩

/-! Atoms -/

theorem Ut.eq (hf : UFn N d n f) (hg : UFn N d n g) : Ut N d n fun ξ v => f ξ v = g ξ v :=
  Ut.sub2 (R := fun _ x y => x = y) (Ut.same (0 : Fin 2) 1) hf hg
theorem Ut.lt (hf : UFn N d n f) (hg : UFn N d n g) : Ut N d n fun ξ v => f ξ v < g ξ v :=
  Ut.sub2 (R := fun _ x y => x < y) ((Ut.of (ltF (0 : Fin 2) 1)).congr fun _ _ => Iff.rfl) hf hg
theorem Ut.mem (hf : UFn N d n f) (hg : UFn N d n g) : Ut N d n fun ξ v => f ξ v ∈ T (N ξ) (g ξ v) :=
  Ut.sub2 (R := fun ξ x y => x ∈ T (N ξ) y) ((Ut.of (memF (0 : Fin 2) 1)).congr fun _ _ => Iff.rfl) hf hg
theorem Ut.big (hf : UFn N d n f) : Ut N d n fun ξ v => T (N ξ) (f ξ v) ∈ N ξ :=
  Ut.sub1 (R := fun ξ x => T (N ξ) x ∈ N ξ) ((Ut.of (bigF (0 : Fin 1))).congr fun _ _ => Iff.rfl) hf

/-! Bounded quantifiers over the ordinals -/

theorem Ut.allB {Q : ∀ ξ, (Fin n → Iio (d ξ)) → Ordinal.{u} → Prop} (hf : UFn N d n f)
    (h : Ut N d (n+1) fun ξ v => Q ξ (Fin.init v) (v (Fin.last n)).1) : Ut N d n fun ξ v => ∀ x, x < f ξ v → Q ξ v x := by
  refine (Ut.all (Q := fun ξ v x => x.1 < f ξ v → Q ξ v x.1)
    ((Ut.lt (.proj (Fin.last n) fun _ _ => rfl) hf.init).imp h)).congr fun ξ v => ?_
  exact ⟨fun k x => k x.1, fun k x hx => k ⟨x, hx.trans (hf.1 ξ v)⟩ hx⟩

theorem Ut.exB {Q : ∀ ξ, (Fin n → Iio (d ξ)) → Ordinal.{u} → Prop} (hf : UFn N d n f)
    (h : Ut N d (n+1) fun ξ v => Q ξ (Fin.init v) (v (Fin.last n)).1) : Ut N d n fun ξ v => ∃ x, x < f ξ v ∧ Q ξ v x := by
  refine (Ut.ex (Q := fun ξ v x => x.1 < f ξ v ∧ Q ξ v x.1)
    ((Ut.lt (.proj (Fin.last n) fun _ _ => rfl) hf.init).and h)).congr fun ξ v => ?_
  exact ⟨fun ⟨x, hx, k⟩ => ⟨⟨x, hx.trans (hf.1 ξ v)⟩, hx, k⟩, fun ⟨x, hx, k⟩ => ⟨x.1, hx, k⟩⟩

theorem Ut.allD {Q : ∀ ξ, (Fin n → Iio (d ξ)) → Ordinal.{u} → Prop}
    (h : Ut N d (n+1) fun ξ v => Q ξ (Fin.init v) (v (Fin.last n)).1) : Ut N d n fun ξ v => ∀ x, x < d ξ → Q ξ v x :=
  (Ut.all (Q := fun ξ v x => Q ξ v x.1) h).congr fun _ _ => ⟨fun k x => k x.1 x.2, fun k x hx => k ⟨x, hx⟩⟩

theorem Ut.exD {Q : ∀ ξ, (Fin n → Iio (d ξ)) → Ordinal.{u} → Prop}
    (h : Ut N d (n+1) fun ξ v => Q ξ (Fin.init v) (v (Fin.last n)).1) : Ut N d n fun ξ v => ∃ x, x < d ξ ∧ Q ξ v x :=
  (Ut.ex (Q := fun ξ v x => Q ξ v x.1) h).congr fun _ _ => ⟨fun ⟨x, hx, k⟩ => ⟨⟨x, hx⟩, k⟩, fun ⟨x, k⟩ => ⟨x.1, x.2, k⟩⟩

theorem Ut.allFin : ∀ {k : ℕ} {R : Fin k → ∀ ξ, (Fin n → Iio (d ξ)) → Prop}, (∀ i, Ut N d n (R i)) → Ut N d n fun ξ v => ∀ i, R i ξ v
  | 0, _, _ => Ut.true.congr fun _ _ => iff_true_intro fun i => i.elim0
  | _+1, _, h => ((Ut.allFin fun i => h i.castSucc).and (h (Fin.last _))).congr fun _ _ => Fin.forall_fin_succ'

/-! ### Limits, successors, pairs -/

theorem UFn.zero (h0 : ∀ ξ, 0 < d ξ) : UFn N d n fun _ _ => 0 := by
  refine ⟨fun ξ _ => h0 ξ, (Ut.exB (Q := fun _ _ _ => True) (.proj (Fin.last n) fun _ _ => rfl) Ut.true).not.congr fun ξ v => ?_⟩
  constructor
  · rintro e ⟨x, hx, -⟩
    rw [e] at hx; exact absurd hx not_lt_zero
  · intro k
    by_contra no
    exact k ⟨0, pos_iff_ne_zero.mpr no, trivial⟩

theorem lim_iff' (l : Ordinal.{u}) : Lim l ↔ 0 < l ∧ ∀ y, y < l → ∃ z, z < l ∧ y < z := by
  change Der 1 _ ↔ _
  simp only [Der]
  constructor
  · rintro ⟨⟨y, hy⟩, k⟩
    exact ⟨pos_of_gt hy, fun y hy => let ⟨z, h1, h2, _⟩ := k y hy; ⟨z, h1, h2⟩⟩
  · rintro ⟨h, k⟩
    exact ⟨⟨0, h⟩, fun y hy => let ⟨z, h1, h2⟩ := k y hy; ⟨z, h1, h2, y, h2⟩⟩

/-- "Limit" is given by one formula at all levels. -/
theorem ulim (h0 : ∀ ξ, 0 < d ξ) (hf : UFn N d n f) : Ut N d n fun ξ v => Lim (f ξ v) := by
  refine Ut.sub1 (R := fun _ x => Lim x) ?_ hf
  exact (Ut.and (Ut.lt (.zero h0) (.proj 0 fun _ _ => rfl)) (Ut.allB (Q := fun _ v y => ∃ z, z < (v 0).1 ∧ y < z)
    (.proj 0 fun _ _ => rfl) (Ut.exB (Q := fun _ v z => (v 1).1 < z) (.proj 0 fun _ _ => rfl)
    (Ut.lt (.proj 1 fun _ _ => rfl) (.proj (Fin.last 2) fun _ _ => rfl))))).congr fun ξ v => lim_iff' _

section Limit
variable (hl : ∀ ξ, Lim (d ξ))
include hl

theorem lim_pos (ξ : ι) : 0 < d ξ := ((lim_iff' _).mp (hl ξ)).1

theorem UFn.succ (hf : UFn N d n f) : UFn N d n fun ξ v => f ξ v + 1 := by
  refine UFn.app1 (F := fun x => x + 1) ?_ (fun ξ x hx => by simpa using lim_add (hl ξ) hx 1) hf
  refine (Ut.and (Ut.lt (.proj 1 fun _ _ => rfl) (.proj 0 fun _ _ => rfl)) (Ut.not (Ut.exB (Q := fun _ v x => (v 1).1 < x)
    (.proj 0 fun _ _ => rfl) (Ut.lt (.proj 1 fun _ _ => rfl) (.proj (Fin.last 2) fun _ _ => rfl))))).congr fun ξ v => ?_
  rw [← Order.succ_eq_add_one]
  constructor
  · intro e
    rw [e]
    exact ⟨Order.lt_succ _, fun ⟨x, h1, h2⟩ => absurd (Order.lt_succ_iff.mp h1) (not_le.mpr h2)⟩
  · rintro ⟨h1, h2⟩
    refine le_antisymm (not_lt.mp fun c => h2 ⟨_, c, Order.lt_succ _⟩) (Order.succ_le_of_lt h1)

theorem UFn.nat : ∀ k : ℕ, UFn N d n fun _ _ => (k : Ordinal.{u})
  | 0 => by simpa only [Nat.cast_zero] using UFn.zero (lim_pos hl)
  | k+1 => by simpa only [Nat.cast_succ] using UFn.succ hl (UFn.nat k)

theorem uentry (i : ℕ) {F : Ordinal.{u} → Ordinal.{u}} (h1 : ∀ ξ p, Lim p → T (N ξ) (p + i) = Iio (F p))
    (h2 : ∀ p, ¬ Lim p → F p = 0)
    (hp : UFn N d 2 fun _ v => (v 1).1 + i) : Ut N d 2 fun _ v => (v 0).1 = F (v 1).1 := by
  refine (Ut.or (Ut.and (ulim (lim_pos hl) (.proj 1 fun _ _ => rfl)) (Ut.allD (Q := fun ξ v y => y < (v 0).1 ↔ y ∈ T (N ξ) ((v 1).1 + i))
    (Ut.iff (Ut.lt (.proj (Fin.last 2) fun _ _ => rfl) (.proj 0 fun _ _ => rfl)) (Ut.mem (.proj (Fin.last 2) fun _ _ => rfl)
      hp.init)))) (Ut.and (Ut.not (ulim (lim_pos hl) (.proj 1 fun _ _ => rfl)))
        (Ut.eq (.proj 0 fun _ _ => rfl) (.zero (lim_pos hl))))).congr fun ξ v => ?_
  by_cases l : Lim (v 1).1
  · simp only [l, true_and, not_true_eq_false, false_and, or_false, h1 ξ _ l, mem_Iio]
    constructor
    · intro e x _; rw [e]
    · intro k
      refine le_antisymm (not_lt.mp fun c => ?_) (not_lt.mp fun c => ?_)
      · exact lt_irrefl _ ((k _ (c.trans (v 0).2)).mp c)
      · exact lt_irrefl _ ((k _ (v 0).2).mpr c)
  · simp only [l, false_and, not_false_eq_true, true_and, false_or, h2 _ l]

theorem UFn.pi1 (hf : UFn N d n f) : UFn N d n fun ξ v => pi1 (f ξ v) := by
  refine UFn.app1 (uentry hl 2 (fun ξ p l => ?_) (fun p l => ?_) ?_) (fun ξ x hx => (pi1_le x).trans_lt hx) hf
  · rw [(good p l).1, MainCoitPart.pi1, if_pos l]
  · rw [MainCoitPart.pi1, if_neg l]
  · have := UFn.succ hl (UFn.succ hl (.proj (N := N) (d := d) (1 : Fin 2) fun _ _ => rfl))
    convert this using 3
    rw [add_assoc, one_add_one_eq_two]; rfl

theorem UFn.pi2 (hf : UFn N d n f) : UFn N d n fun ξ v => pi2 (f ξ v) := by
  refine UFn.app1 (uentry hl 3 (fun ξ p l => ?_) (fun p l => ?_) ?_) (fun ξ x hx => (pi2_le x).trans_lt hx) hf
  · rw [(good p l).2, MainCoitPart.pi2, if_pos l]
  · rw [MainCoitPart.pi2, if_neg l]
  · have := UFn.succ hl (UFn.succ hl (UFn.succ hl (.proj (N := N) (d := d) (1 : Fin 2) fun _ _ => rfl)))
    convert this using 3
    rw [add_assoc, add_assoc, one_add_one_eq_two]
    norm_num

/-- The relation p = pr a b. -/
theorem upr (hf : UFn N d n f) (hg : UFn N d n g) (hh : UFn N d n h) : Ut N d n fun ξ v => f ξ v = pr (g ξ v) (h ξ v) :=
  (Ut.and (ulim (lim_pos hl) hf) (Ut.and (Ut.eq (UFn.pi1 hl hf) hg) (Ut.eq (UFn.pi2 hl hf) hh))).congr fun ξ v =>
    ⟨fun e => by rw [e]; exact ⟨lim_pr _ _, pi1_pr _ _, pi2_pr _ _⟩, fun ⟨h1, h2, h3⟩ => pr_unique h1 h2 h3⟩

omit hl in
theorem closed_iff (c : Ordinal.{u}) : Closed c ↔ Lim c ∧ ∀ a, a < c → ∀ b, b < c → ∃ p, p < c ∧ p = pr a b := by
  constructor
  · exact fun h => ⟨h.1, fun a ha b hb => ⟨_, h.pr ha hb, rfl⟩⟩
  · rintro ⟨h, k⟩
    refine ⟨h, fun a ha b hb => ?_⟩
    obtain ⟨p, hp, rfl⟩ := k a ha b hb
    have l := lim_pr a b
    have e1 := pi1_pr a b
    have e2 := pi2_pr a b
    rw [MainCoitPart.pi1, if_pos l] at e1
    rw [MainCoitPart.pi2, if_pos l] at e2
    exact ⟨_, hp, l, Prod.ext e1 e2⟩

/-- **"Closed" is given by one formula at all limit levels.** -/
theorem uclosed (hf : UFn N d n f) : Ut N d n fun ξ v => Closed (f ξ v) := by
  refine Ut.sub1 (R := fun _ x => Closed x) ?_ hf
  refine ((ulim (lim_pos hl) (.proj 0 fun _ _ => rfl)).and (Ut.allB (Q := fun _ v a => ∀ b, b < (v 0).1 → ∃ p, p < (v 0).1 ∧ p = pr a b)
    (.proj 0 fun _ _ => rfl) (Ut.allB (Q := fun _ v b => ∃ p, p < (v 0).1 ∧ p = pr (v 1).1 b) (.proj 0 fun _ _ => rfl)
      (Ut.exB (Q := fun _ v p => p = pr (v 1).1 (v 2).1) (.proj 0 fun _ _ => rfl) (upr hl (.proj (Fin.last 3) fun _ _ => rfl)
        (.proj 1 fun _ _ => rfl) (.proj 2 fun _ _ => rfl)))))).congr fun ξ v => closed_iff _

/-- "Closed limit of closed ordinals". -/
theorem ulimC (hf : UFn N d n f) : Ut N d n fun ξ v => LimC (f ξ v) := by
  refine Ut.sub1 (R := fun _ x => LimC x) ?_ hf
  exact ((uclosed hl (.proj 0 fun _ _ => rfl)).and (Ut.allB (Q := fun _ v x => ∃ c, c < (v 0).1 ∧ x < c ∧ Closed c)
    (.proj 0 fun _ _ => rfl) (Ut.exB (Q := fun _ v c => (v 1).1 < c ∧ Closed c) (.proj 0 fun _ _ => rfl)
      ((Ut.lt (.proj 1 fun _ _ => rfl) (.proj (Fin.last 2) fun _ _ => rfl)).and (uclosed hl (.proj (Fin.last 2) fun _ _ => rfl)))))).congr
    fun ξ v => and_congr Iff.rfl (forall_congr' fun x => imp_congr_right fun _ => exists_congr fun c => by tauto)

end Limit

theorem UFn.max (hf : UFn N d n f) (hh : UFn N d n h) : UFn N d n fun ξ v => max (f ξ v) (h ξ v) := by
  refine UFn.app2 (F := fun x y => Max.max x y) ?_ (fun _ _ hx _ hy => max_lt hx hy) hf hh
  refine (Ut.or (Ut.and (Ut.lt (.proj 1 fun _ _ => rfl) (.proj 2 fun _ _ => rfl)) (Ut.eq (.proj 0 fun _ _ => rfl)
    (.proj 2 fun _ _ => rfl))) (Ut.and (Ut.not (Ut.lt (.proj 1 fun _ _ => rfl) (.proj 2 fun _ _ => rfl)))
    (Ut.eq (.proj 0 fun _ _ => rfl) (.proj 1 fun _ _ => rfl)))).congr fun ξ v => ?_
  rcases lt_or_ge (v 1).1 (v 2).1 with c | c
  · simp [max_eq_right c.le, c]
  · simp [max_eq_left c, not_lt.mpr c]

theorem UFn.pr (hd : ∀ ξ, Closed (d ξ)) (hf : UFn N d n f) (hh : UFn N d n h) : UFn N d n fun ξ v => pr (f ξ v) (h ξ v) :=
  UFn.app2 (F := MainCoitPart.pr) (upr (fun ξ => (hd ξ).1) (.proj 0 fun _ _ => rfl) (.proj 1 fun _ _ => rfl) (.proj 2 fun _ _ => rfl))
    (fun ξ x hx y hy => (hd ξ).pr hx hy) hf hh

theorem lims (hd : ∀ ξ, Closed (d ξ)) (ξ : ι) : Lim (d ξ) := (hd ξ).1
theorem UFn.k0 (hd : ∀ ξ, Closed (d ξ)) : UFn N d n fun _ _ => 0 := .zero fun ξ => (hd ξ).zero
theorem UFn.k1 (hd : ∀ ξ, Closed (d ξ)) : UFn N d n fun _ _ => 1 := by simpa using UFn.nat (N := N) (n := n) (fun ξ => (hd ξ).1) 1
theorem UFn.k2 (hd : ∀ ξ, Closed (d ξ)) : UFn N d n fun _ _ => 2 := by simpa using UFn.nat (N := N) (n := n) (fun ξ => (hd ξ).1) 2
theorem UFn.k3 (hd : ∀ ξ, Closed (d ξ)) : UFn N d n fun _ _ => 3 := by simpa using UFn.nat (N := N) (n := n) (fun ξ => (hd ξ).1) 3
theorem UFn.k4 (hd : ∀ ξ, Closed (d ξ)) : UFn N d n fun _ _ => 4 := by simpa using UFn.nat (N := N) (n := n) (fun ξ => (hd ξ).1) 4
theorem UFn.k5 (hd : ∀ ξ, Closed (d ξ)) : UFn N d n fun _ _ => 5 := by simpa using UFn.nat (N := N) (n := n) (fun ξ => (hd ξ).1) 5
theorem UFn.k6 (hd : ∀ ξ, Closed (d ξ)) : UFn N d n fun _ _ => 6 := by simpa using UFn.nat (N := N) (n := n) (fun ξ => (hd ξ).1) 6
theorem UFn.k7 (hd : ∀ ξ, Closed (d ξ)) : UFn N d n fun _ _ => 7 := by simpa using UFn.nat (N := N) (n := n) (fun ξ => (hd ξ).1) 7
theorem UFn.k8 (hd : ∀ ξ, Closed (d ξ)) : UFn N d n fun _ _ => 8 := by simpa using UFn.nat (N := N) (n := n) (fun ξ => (hd ξ).1) 8

end Uniform

/-- Proves that a relation with bounded quantifiers is given by one formula at all levels of a family of closed levels. -/
macro "ufn " hd:term : tactic => `(tactic| repeat' first
  | assumption
  | with_reducible exact Ut.true
  | with_reducible exact Ut.false
  | with_reducible apply Ut.iff
  | with_reducible apply Ut.and
  | with_reducible apply Ut.or
  | with_reducible apply Ut.not
  | with_reducible apply Ut.allD
  | with_reducible apply Ut.exD
  | with_reducible apply Ut.allB
  | with_reducible apply Ut.exB
  | with_reducible apply Ut.imp
  | with_reducible apply Ut.eq
  | with_reducible apply Ut.lt
  | with_reducible apply Ut.mem
  | with_reducible apply Ut.big
  | with_reducible apply ulimC (lims $hd)
  | with_reducible apply uclosed (lims $hd)
  | with_reducible apply UFn.pi1 (lims $hd)
  | with_reducible apply UFn.pi2 (lims $hd)
  | with_reducible apply UFn.pr $hd
  | with_reducible apply UFn.max
  | with_reducible exact UFn.k0 $hd
  | with_reducible exact UFn.k1 $hd
  | with_reducible exact UFn.k2 $hd
  | with_reducible exact UFn.k3 $hd
  | with_reducible exact UFn.k4 $hd
  | with_reducible exact UFn.k5 $hd
  | with_reducible exact UFn.k6 $hd
  | with_reducible exact UFn.k7 $hd
  | with_reducible exact UFn.k8 $hd
  | exact UFn.proj _ fun _ _ => rfl)

example {ι : Type w} {N : ι → Set (Set Ordinal.{u})} {d : ι → Ordinal.{u}} (hd : ∀ ξ, Closed (d ξ)) : Ut N d 2 fun ξ v =>
    ∀ x, x < d ξ → (∃ y, y < pi1 x ∧ pr y (v 0).1 ∈ T (N ξ) (v 1).1) → ¬ max x (v 1).1 = 5 := by
  ufn hd

end LogicUnity.CrossRepo.MainCoitPart
