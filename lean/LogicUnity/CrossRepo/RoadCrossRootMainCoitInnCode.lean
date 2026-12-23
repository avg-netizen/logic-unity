import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevAmple

/-!
# Tuples, least values and finite substitutions in the levels of T

`cod w`: the number of a tuple of ordinals. `Dt.sub`: substitution of definable functions into a definable relation of any
arity. `exists_least`: the least value of a definable relation is a definable function.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### Numbers of tuples -/

/-- The number of a tuple. -/
noncomputable def cod : ∀ {n : ℕ}, (Fin n → Ordinal.{u}) → Ordinal.{u}
  | 0, _ => 0
  | _+1, w => pr (cod (Fin.init w)) (w (Fin.last _))

theorem cod_snoc {n : ℕ} (w : Fin n → Ordinal.{u}) (x : Ordinal.{u}) :
    cod (Fin.snoc w x : Fin (n+1) → Ordinal.{u}) = pr (cod w) x := by
  rw [cod, Fin.init_snoc, Fin.snoc_last]

theorem dec_cod : ∀ {n : ℕ} (w : Fin n → Ordinal.{u}), dec n (cod w) = w
  | 0, w => funext fun i => i.elim0
  | n+1, w => by rw [cod, dec, pi1_pr, pi2_pr, dec_cod, Fin.snoc_init_self]

theorem cod_inj {n : ℕ} {w w' : Fin n → Ordinal.{u}} (h : cod w = cod w') : w = w' := by
  rw [← dec_cod w, h, dec_cod]

theorem cod_lt {d : Ordinal.{u}} (hd : Closed d) : ∀ {n : ℕ} (w : Fin n → Ordinal.{u}), (∀ i, w i < d) → cod w < d
  | 0, _, _ => hd.zero
  | _+1, _, h => hd.pr (cod_lt hd _ fun i => h i.castSucc) (h _)

variable {N : Set (Set Ordinal.{u})} {d : Ordinal.{u}} {n : ℕ}

/-- A tuple of definable functions has a definable number. -/
theorem Fnc.cod (hd : Closed d) : ∀ {k : ℕ} {f : Fin k → (Fin n → Iio d) → Ordinal.{u}}, (∀ i, Fnc N d n (f i)) →
    Fnc N d n fun v => cod fun i => f i v
  | 0, _, _ => .const hd.zero
  | _+1, _, h => Fnc.pr hd (Fnc.cod hd fun i => h i.castSucc) (h _)

/-- The entries of a tuple are definable from its number. -/
theorem Fnc.dec (hd : Closed d) : ∀ {k : ℕ} {f : (Fin n → Iio d) → Ordinal.{u}}, Fnc N d n f → ∀ i : Fin k,
    Fnc N d n fun v => dec k (f v) i
  | 0, _, _, i => i.elim0
  | k+1, f, h, i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [MainCoitPart.dec, Fin.snoc_last] using Fnc.pi2 hd h
    · simpa only [MainCoitPart.dec, Fin.snoc_castSucc] using Fnc.dec hd (Fnc.pi1 hd h) i

/-! ### Substitution -/

theorem Dt.exN : ∀ {k : ℕ} {R : (Fin (n+k) → Iio d) → Prop}, Dt N d (n+k) R →
    Dt N d n fun v => ∃ x : Fin k → Iio d, R (Fin.append v x)
  | 0, R, h => by
    refine Dt.congr h fun v => ?_
    have e (x : Fin 0 → Iio d) : Fin.append v x = v := by
      rw [Subsingleton.elim x Fin.elim0]; exact Fin.append_elim0 v
    exact ⟨fun ⟨x, hx⟩ => e x ▸ hx, fun hv => ⟨Fin.elim0, by rw [e]; exact hv⟩⟩
  | k+1, R, h => by
    have h' : Dt N d (n+k) fun v => ∃ y : Iio d, R (Fin.snoc v y) :=
      Dt.ex (n := n+k) (Q := fun v y => R (Fin.snoc v y)) (h.congr fun v => iff_of_eq (congrArg R (Fin.snoc_init_self (n := n+k) v)))
    refine (Dt.exN h').congr fun v => ?_
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨Fin.init x, x (Fin.last k), ?_⟩
      rw [← append_last, Fin.snoc_init_self]; exact hx
    · rintro ⟨x, y, hx⟩
      exact ⟨Fin.snoc x y, by rw [append_last]; exact hx⟩

theorem Dt.allFin : ∀ {k : ℕ} {R : Fin k → (Fin n → Iio d) → Prop}, (∀ i, Dt N d n (R i)) → Dt N d n fun v => ∀ i, R i v
  | 0, _, _ => (Dt.const True).congr fun _ => iff_true_intro fun i => i.elim0
  | _+1, _, h => ((Dt.allFin fun i => h i.castSucc).and (h (Fin.last _))).congr fun _ => Fin.forall_fin_succ'

/-- **Substitution of definable functions.** -/
theorem Dt.sub {k : ℕ} {Q : (Fin k → Iio d) → Prop} (hQ : Dt N d k Q) {f : Fin k → (Fin n → Iio d) → Ordinal.{u}}
    (hf : ∀ i, Fnc N d n (f i)) : Dt N d n fun v => Q fun i => ⟨f i v, (hf i).1 v⟩ := by
  have h : Dt N d (n+k) fun v => (∀ i, (v (Fin.natAdd n i)).1 = f i fun j => v (Fin.castAdd k j)) ∧
      Q fun i => v (Fin.natAdd n i) := by
    refine (Dt.allFin fun i => ?_).and (hQ.rename (Fin.natAdd n))
    refine ((hf i).2.rename (Fin.snoc (Fin.castAdd k) (Fin.natAdd n i) : Fin (n+1) → Fin (n+k))).congr fun v => ?_
    have e : Fin.init (v ∘ (Fin.snoc (Fin.castAdd k) (Fin.natAdd n i) : Fin (n+1) → Fin (n+k))) =
        fun j => v (Fin.castAdd k j) := by
      funext j; simp [Fin.init]
    rw [e]; simp
  refine (Dt.exN h).congr fun v => ?_
  simp only [Fin.append_right, Fin.append_left]
  constructor
  · intro q
    exact ⟨_, fun i => rfl, q⟩
  · rintro ⟨x, e, q⟩
    have : x = fun i => ⟨f i v, (hf i).1 v⟩ := funext fun i => Subtype.ext (e i)
    exact this ▸ q

theorem Fnc.sub {k : ℕ} {F : (Fin k → Iio d) → Ordinal.{u}} (hF : Fnc N d k F) {f : Fin k → (Fin n → Iio d) → Ordinal.{u}}
    (hf : ∀ i, Fnc N d n (f i)) : Fnc N d n fun v => F fun i => ⟨f i v, (hf i).1 v⟩ := by
  refine ⟨fun v => hF.1 _, ?_⟩
  have h : ∀ i : Fin (k+1), Fnc N d (n+1)
      (Fin.snoc (α := fun _ => (Fin (n+1) → Iio d) → Ordinal.{u}) (fun i v => f i (Fin.init v)) (fun v => (v (Fin.last n)).1) i) := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]; exact .proj _ fun _ => rfl
    · rw [Fin.snoc_castSucc]; exact (hf i).init
  refine (Dt.sub hF.2 h).congr fun v => ?_
  refine iff_of_eq (congr (congrArg Eq ?_) (congrArg F ?_))
  · simp
  · funext i; exact Subtype.ext (by simp [Fin.init])

/-! ### Least values -/

/-- **The least value of a definable relation is a definable function**, with the value 0 if there is none. -/
theorem exists_least (hd : Closed d) {G : (Fin n → Iio d) → Ordinal.{u} → Prop}
    (h : Dt N d (n+1) fun v => G (Fin.init v) (v (Fin.last n)).1) :
    ∃ F, Fnc N d n F ∧ ∀ v, ((∃ y < d, G v y) → G v (F v) ∧ ∀ y < d, G v y → F v ≤ y) ∧
      ((¬ ∃ y < d, G v y) → F v = 0) := by
  classical
  let F (v : Fin n → Iio d) : Ordinal.{u} := sInf {y | y < d ∧ G v y}
  have f0 (v) (no : ¬ ∃ y < d, G v y) : F v = 0 := by
    have : {y | y < d ∧ G v y} = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => no ⟨y, hy⟩
    simp only [F, this, sInf_empty]
  have f1 (v) (ex : ∃ y < d, G v y) : F v < d ∧ G v (F v) := csInf_mem (s := {y | y < d ∧ G v y}) ex
  have f2 (v) (y) (hy : y < d) (g : G v y) : F v ≤ y := csInf_le' ⟨hy, g⟩
  refine ⟨F, ⟨fun v => ?_, ?_⟩, fun v => ⟨fun ex => ⟨(f1 v ex).2, f2 v⟩, f0 v⟩⟩
  · by_cases ex : ∃ y < d, G v y
    · exact (f1 v ex).1
    · rw [f0 v ex]; exact hd.zero
  · have h' : Dt N d (n+2) fun v => G (Fin.init (Fin.init v)) (v (Fin.last (n+1))).1 := by
      refine (h.rename (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2))).congr fun v => ?_
      have e : Fin.init (v ∘ (Fin.snoc (fun i : Fin n => i.castSucc.castSucc) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2))) =
          Fin.init (Fin.init v) := by
        funext i; simp [Fin.init]
      simp [e]
    refine (Dt.or (Dt.and h (Dt.allB (Q := fun v z => ¬ G (Fin.init v) z) (.proj (Fin.last n) fun _ => rfl) h'.not))
      (Dt.and (Dt.allD (Q := fun v z => ¬ G (Fin.init v) z) h'.not)
        (Dt.eq (.proj (Fin.last n) fun _ => rfl) (.const hd.zero)))).congr fun v => ?_
    by_cases ex : ∃ y < d, G (Fin.init v) y
    · have no : ¬ ∀ z, z < d → ¬ G (Fin.init v) z := fun k => let ⟨y, hy, g⟩ := ex; k y hy g
      simp only [no, false_and, or_false]
      constructor
      · intro e
        rw [e]
        exact ⟨(f1 _ ex).2, fun z hz g => absurd (f2 _ z (hz.trans (f1 _ ex).1) g) (not_le.mpr hz)⟩
      · rintro ⟨g, k⟩
        refine le_antisymm (not_lt.mp fun l => k _ l (f1 _ ex).2) (f2 _ _ (v (Fin.last n)).2 g)
    · have no : ∀ z, z < d → ¬ G (Fin.init v) z := fun z hz g => ex ⟨z, hz, g⟩
      rw [f0 _ ex]
      constructor
      · exact fun e => .inr ⟨no, e⟩
      · rintro (⟨g, -⟩ | ⟨-, e⟩)
        · exact absurd g (no _ (v (Fin.last n)).2)
        · exact e

end LogicUnity.CrossRepo.MainCoitPart
