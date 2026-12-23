import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigPair

/-!
# A hierarchy with one set for each step that is closed under definability

`pairRule`: one formula for `hier`, over any predicate N. Each limit l > 0 is followed by finitely many steps. The
sets with the numbers l + 2 and l + 3 are the ordinals below the first and the second entry of the pair g(l). The later
ones apply a fixed finite list of operations to the sets whose numbers are these entries. The set with the number
l is l itself. The enumeration of pairs is not a parameter: the rule computes it from the earlier sets.

`T_rule`, `T_op`: what the sets are, with quantifiers over the ordinals. The next module evaluates the operations and
proves that all definable subsets of a closed level appear before the next closed level.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Cardinal Ordinal Set

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

local postfix:max "↟" => Fin.castSucc

/-! ### The operations in any structure -/

section Semantic
variable {A : Type v} [LinearOrder A] (C : A → A → Prop) (P : A → Prop)

/-- m is the j-th element after l. -/
def Aft : ℕ → A → A → Prop
  | 0, l, m => l = m
  | j+1, l, m => ∃ s, s < m ∧ (¬ ∃ z, z < m ∧ s < z) ∧ Aft j l s

/-- x is the entry of p that the set i steps after p codes; 0 if p is not a limit. -/
def Ent (i : ℕ) (m p x : A) : Prop :=
  (Der 1 p ∧ ∃ s, s < m ∧ Aft i p s ∧ ∀ y, y < m → (y < x ↔ C y s)) ∨ (¬ Der 1 p ∧ ¬ ∃ y, y < m ∧ y < x)

/-- The pair (a,b) has a number below l. -/
def Enum (m l a b : A) : Prop := ∃ p, p < l ∧ Der 1 p ∧ Ent C 2 m p a ∧ Ent C 3 m p b

/-- (a,b) is the first pair without a number below l. -/
def Least (m l a b : A) : Prop :=
  ¬ Enum C m l a b ∧ ∀ c, c < m → ∀ d, d < m → Ged c d a b → Enum C m l c d

/-- c and y are related by the set w. -/
def Rel' (m l c y w : A) : Prop := ∃ p, p < l ∧ Ent C 2 m p c ∧ Ent C 3 m p y ∧ C p w

/-- A statement about the two entries of x. -/
def Two (m x : A) (F : A → A → Prop) : Prop :=
  ∃ a, a < m ∧ ∃ b, b < m ∧ Ent C 2 m x a ∧ Ent C 3 m x b ∧ F a b

/-- The operations. -/
def Op : ℕ → A → A → A → Prop
  | 1, x, m, l => ∃ a, a < m ∧ ∃ b, b < m ∧ Least C m l a b ∧ x < a
  | 2, x, m, l => ∃ a, a < m ∧ ∃ b, b < m ∧ Least C m l a b ∧ x < b
  | 4, x, m, l => Two C m l fun a b => C x a ∧ ¬ C x b
  | 5, x, m, l => x < l ∧ Two C m x fun a b => a < b
  | 6, x, m, l => x < l ∧ Two C m x fun a b => C a b
  | 7, x, _, l => x < l ∧ P x
  | 8, x, m, l => x < l ∧ Two C m x fun a b => Ent C 2 m a b
  | 9, x, m, l => x < l ∧ Two C m x fun a b => Ent C 3 m a b
  | 10, x, m, l => x < l ∧ Two C m l fun a b => Two C m x fun c z =>
      ∃ y, y < l ∧ Rel' C m l c y a ∧ Rel' C m l y z b
  | 11, x, m, l => x < l ∧ Two C m l fun a b => Two C m x fun c w => Two C m w fun y z =>
      Rel' C m l c y a ∧ Rel' C m l c z b
  | 12, x, m, l => x < l ∧ Two C m l fun a b => ∃ w, w < l ∧ Rel' C m l x w a ∧ C w b
  | 13, x, m, l => x < l ∧ Two C m l fun a _ => ∃ p, p < l ∧ Ent C 2 m p x ∧ C p a
  | 14, x, m, l => x < l ∧ Two C m l fun a b => Rel' C m l a x b
  | _, _, _, _ => False

end Semantic

/-! ### The formulas -/

section Formulas
variable {n : ℕ}

def aftF : ℕ → ∀ {n : ℕ}, Fin n → Fin n → Lset.BoundedFormula Empty n
  | 0, _, l, m => eqF l m
  | j+1, _, l, m => exB m fun s => andF (notF (exB m↟ fun z => ltF s↟ z)) (aftF j l↟ s)

def entF (i : ℕ) (m p x : Fin n) : Lset.BoundedFormula Empty n :=
  orF (andF (derF 1 p) (exB m fun s => andF (aftF i p↟ s) (allB m↟ fun y => iffF (ltF y x↟↟) (memF y s↟))))
    (andF (notF (derF 1 p)) (notF (exB m fun y => ltF y x↟)))

def enumF (m l a b : Fin n) : Lset.BoundedFormula Empty n :=
  exB l fun p => andF (derF 1 p) (andF (entF 2 m↟ p a↟) (entF 3 m↟ p b↟))

def mlF (a b c d : Fin n) : Lset.BoundedFormula Empty n :=
  andF (orF (ltF a c) (ltF a d)) (orF (ltF b c) (ltF b d))

def gedF (a b c d : Fin n) : Lset.BoundedFormula Empty n :=
  orF (mlF a b c d) (andF (notF (mlF c d a b)) (orF (ltF a c) (andF (eqF a c) (ltF b d))))

def leastF (m l a b : Fin n) : Lset.BoundedFormula Empty n :=
  andF (notF (enumF m l a b)) (allB m fun c => allB m↟ fun d =>
    .imp (gedF c↟ d a↟↟ b↟↟) (enumF m↟↟ l↟↟ c↟ d))

def relF (m l c y w : Fin n) : Lset.BoundedFormula Empty n :=
  exB l fun p => andF (entF 2 m↟ p c↟) (andF (entF 3 m↟ p y↟) (memF p w↟))

def twoF (m x : Fin n) (φ : Fin (n+2) → Fin (n+2) → Lset.BoundedFormula Empty (n+2)) :
    Lset.BoundedFormula Empty n :=
  exB m fun a => exB m↟ fun b => andF (entF 2 m↟↟ x↟↟ a↟) (andF (entF 3 m↟↟ x↟↟ b) (φ a↟ b))

def opF : ℕ → Fin n → Fin n → Fin n → Lset.BoundedFormula Empty n
  | 1, x, m, l => exB m fun a => exB m↟ fun b => andF (leastF m↟↟ l↟↟ a↟ b) (ltF x↟↟ a↟)
  | 2, x, m, l => exB m fun a => exB m↟ fun b => andF (leastF m↟↟ l↟↟ a↟ b) (ltF x↟↟ b)
  | 4, x, m, l => twoF m l fun a b => andF (memF x↟↟ a) (notF (memF x↟↟ b))
  | 5, x, m, l => andF (ltF x l) (twoF m x fun a b => ltF a b)
  | 6, x, m, l => andF (ltF x l) (twoF m x fun a b => memF a b)
  | 7, x, _, l => andF (ltF x l) (bigF x)
  | 8, x, m, l => andF (ltF x l) (twoF m x fun a b => entF 2 m↟↟ a b)
  | 9, x, m, l => andF (ltF x l) (twoF m x fun a b => entF 3 m↟↟ a b)
  | 10, x, m, l => andF (ltF x l) (twoF m l fun a b => twoF m↟↟ x↟↟ fun c z =>
      exB l↟↟↟↟ fun y => andF (relF m↟↟↟↟↟ l↟↟↟↟↟ c↟ y a↟↟↟) (relF m↟↟↟↟↟ l↟↟↟↟↟ y z↟ b↟↟↟))
  | 11, x, m, l => andF (ltF x l) (twoF m l fun a b => twoF m↟↟ x↟↟ fun c w => twoF m↟↟↟↟ w fun y z =>
      andF (relF m↟↟↟↟↟↟ l↟↟↟↟↟↟ c↟↟ y a↟↟↟↟) (relF m↟↟↟↟↟↟ l↟↟↟↟↟↟ c↟↟ z b↟↟↟↟))
  | 12, x, m, l => andF (ltF x l) (twoF m l fun a b => exB l↟↟ fun w =>
      andF (relF m↟↟↟ l↟↟↟ x↟↟↟ w a↟) (memF w b↟))
  | 13, x, m, l => andF (ltF x l) (twoF m l fun a _ => exB l↟↟ fun p => andF (entF 2 m↟↟↟ p x↟↟↟) (memF p a↟))
  | 14, x, m, l => andF (ltF x l) (twoF m l fun a b => relF m↟↟ l↟↟ a x↟↟ b)
  | _, _, _, _ => .falsum

variable {A : Type v} [LinearOrder A] (C : A → A → Prop) (P : A → Prop)

theorem sat_aftF : ∀ (j : ℕ) {n : ℕ} (l m : Fin n) (v : Fin n → A), Sat C P (aftF j l m) v ↔ Aft j (v l) (v m)
  | 0, _, l, m, v => Iff.rfl
  | j+1, _, l, m, v => by
    simp only [aftF, sat_exB, sat_andF, sat_notF, sat_lt, sat_aftF j, Fin.snoc_last, Fin.snoc_castSucc, Aft]

variable (v : Fin n → A)

theorem sat_entF (i : ℕ) (m p x : Fin n) : Sat C P (entF i m p x) v ↔ Ent C i (v m) (v p) (v x) := by
  simp only [entF, sat_exB, sat_allB, sat_andF, sat_orF, sat_iffF, sat_notF, sat_lt, sat_mem, sat_derF, sat_aftF,
    Fin.snoc_last, Fin.snoc_castSucc, Ent]

theorem sat_enumF (m l a b : Fin n) : Sat C P (enumF m l a b) v ↔ Enum C (v m) (v l) (v a) (v b) := by
  simp only [enumF, sat_exB, sat_andF, sat_derF, sat_entF, Fin.snoc_last, Fin.snoc_castSucc, Enum]

theorem sat_gedF (a b c d : Fin n) : Sat C P (gedF a b c d) v ↔ Ged (v a) (v b) (v c) (v d) := by
  simp only [gedF, mlF, sat_andF, sat_orF, sat_notF, sat_lt, sat_eq, Ged, ML]

theorem sat_leastF (m l a b : Fin n) : Sat C P (leastF m l a b) v ↔ Least C (v m) (v l) (v a) (v b) := by
  simp only [leastF, sat_allB, sat_andF, sat_notF, sat_imp, sat_gedF, sat_enumF, Fin.snoc_last, Fin.snoc_castSucc,
    Least]

theorem sat_relF (m l c y w : Fin n) : Sat C P (relF m l c y w) v ↔ Rel' C (v m) (v l) (v c) (v y) (v w) := by
  simp only [relF, sat_exB, sat_andF, sat_entF, sat_mem, Fin.snoc_last, Fin.snoc_castSucc, Rel']

theorem sat_twoF (m x : Fin n) (φ : Fin (n+2) → Fin (n+2) → Lset.BoundedFormula Empty (n+2)) :
    Sat C P (twoF m x φ) v ↔ Two C (v m) (v x) fun a b =>
      Sat C P (φ (Fin.last n)↟ (Fin.last (n+1))) (Fin.snoc (Fin.snoc v a : Fin (n+1) → A) b) := by
  simp only [twoF, sat_exB, sat_andF, sat_entF, Fin.snoc_last, Fin.snoc_castSucc, Two]

theorem sat_opF (j : ℕ) (x m l : Fin n) : Sat C P (opF j x m l) v ↔ Op C P j (v x) (v m) (v l) := by
  unfold opF Op
  split <;> simp only [sat_exB, sat_andF, sat_notF, sat_lt, sat_mem, sat_big, sat_bot, sat_leastF, sat_twoF,
    sat_relF, sat_entF, Fin.snoc_last, Fin.snoc_castSucc]

theorem aftF_bdd : ∀ (j : ℕ) {n : ℕ} (l m : Fin n), Bdd (aftF j l m)
  | 0, _, l, m => .eq l m
  | j+1, _, l, m => Bdd.ex m (φ := fun s => andF (notF (exB m↟ fun z => ltF s↟ z)) (aftF j l↟ s))
      ((Bdd.ex m↟ (φ := fun z => ltF (Fin.last _)↟ z) (.lt _ _)).not.and (aftF_bdd j _ _))

theorem entF_bdd (i : ℕ) (m p x : Fin n) : Bdd (entF i m p x) := by
  refine .or (.and (derF_bdd _ _) (.ex _ (.and (aftF_bdd _ _ _) (.all _ (.iff (.lt _ _) (.mem _ _))))))
    (.and (derF_bdd _ _).not (Bdd.not (.ex _ (.lt _ _))))

theorem enumF_bdd (m l a b : Fin n) : Bdd (enumF m l a b) :=
  .ex _ (.and (derF_bdd _ _) (.and (entF_bdd _ _ _ _) (entF_bdd _ _ _ _)))

theorem mlF_bdd (a b c d : Fin n) : Bdd (mlF a b c d) := .and (.or (.lt _ _) (.lt _ _)) (.or (.lt _ _) (.lt _ _))

theorem gedF_bdd (a b c d : Fin n) : Bdd (gedF a b c d) :=
  .or (mlF_bdd _ _ _ _) (.and (mlF_bdd _ _ _ _).not (.or (.lt _ _) (.and (.eq _ _) (.lt _ _))))

theorem leastF_bdd (m l a b : Fin n) : Bdd (leastF m l a b) :=
  .and (enumF_bdd _ _ _ _).not (.all _ (.all _ (.imp (gedF_bdd _ _ _ _) (enumF_bdd _ _ _ _))))

theorem relF_bdd (m l c y w : Fin n) : Bdd (relF m l c y w) :=
  .ex _ (.and (entF_bdd _ _ _ _) (.and (entF_bdd _ _ _ _) (.mem _ _)))

theorem twoF_bdd (m x : Fin n) {φ : Fin (n+2) → Fin (n+2) → Lset.BoundedFormula Empty (n+2)}
    (h : ∀ a b, Bdd (φ a b)) : Bdd (twoF m x φ) :=
  .ex _ (.ex _ (.and (entF_bdd _ _ _ _) (.and (entF_bdd _ _ _ _) (h _ _))))

theorem opF_bdd (j : ℕ) (x m l : Fin n) : Bdd (opF j x m l) := by
  unfold opF
  split
  · exact .ex _ (.ex _ (.and (leastF_bdd _ _ _ _) (.lt _ _)))
  · exact .ex _ (.ex _ (.and (leastF_bdd _ _ _ _) (.lt _ _)))
  · exact twoF_bdd _ _ fun a b => .and (.mem _ _) (Bdd.mem _ _).not
  · exact .and (.lt _ _) (twoF_bdd _ _ fun a b => .lt _ _)
  · exact .and (.lt _ _) (twoF_bdd _ _ fun a b => .mem _ _)
  · exact .and (.lt _ _) (.big _)
  · exact .and (.lt _ _) (twoF_bdd _ _ fun a b => entF_bdd _ _ _ _)
  · exact .and (.lt _ _) (twoF_bdd _ _ fun a b => entF_bdd _ _ _ _)
  · exact .and (.lt _ _) (twoF_bdd _ _ fun a b => twoF_bdd _ _ fun c z =>
      .ex _ (.and (relF_bdd _ _ _ _ _) (relF_bdd _ _ _ _ _)))
  · exact .and (.lt _ _) (twoF_bdd _ _ fun a b => twoF_bdd _ _ fun c w => twoF_bdd _ _ fun y z =>
      .and (relF_bdd _ _ _ _ _) (relF_bdd _ _ _ _ _))
  · exact .and (.lt _ _) (twoF_bdd _ _ fun a b => .ex _ (.and (relF_bdd _ _ _ _ _) (.mem _ _)))
  · exact .and (.lt _ _) (twoF_bdd _ _ fun a b => .ex _ (.and (entF_bdd _ _ _ _) (.mem _ _)))
  · exact .and (.lt _ _) (twoF_bdd _ _ fun a b => relF_bdd _ _ _ _ _)
  · exact .bot

/-- One of the operations with a number up to k, at the right distance. -/
def someF (x m l : Fin n) : ℕ → Lset.BoundedFormula Empty n
  | 0 => .falsum
  | k+1 => orF (someF x m l k) (andF (aftF (k+1) l m) (opF (k+1) x m l))

theorem sat_someF (x m l : Fin n) : ∀ k, Sat C P (someF x m l k) v ↔
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ Aft j (v l) (v m) ∧ Op C P j (v x) (v m) (v l)
  | 0 => by simp only [someF, sat_bot, false_iff]; rintro ⟨j, h, h', -⟩; omega
  | k+1 => by
    rw [someF, sat_orF, sat_someF x m l k, sat_andF, sat_aftF, sat_opF]
    constructor
    · rintro (⟨j, h, h', a⟩ | a)
      exacts [⟨j, h, h'.trans (Nat.le_succ k), a⟩, ⟨k+1, Nat.succ_le_succ (Nat.zero_le k), le_rfl, a⟩]
    · rintro ⟨j, h, h', a⟩
      rcases Nat.le_succ_iff.mp h' with h' | rfl
      exacts [.inl ⟨j, h, h', a⟩, .inr a]

theorem someF_bdd (x m l : Fin n) : ∀ k, Bdd (someF x m l k)
  | 0 => .bot
  | k+1 => .or (someF_bdd x m l k) (.and (aftF_bdd _ _ _) (opF_bdd _ _ _ _))

/-- **The rule.** m is the last element, if there is one, and l the last limit. -/
def pairRule : Lset.BoundedFormula Empty 1 :=
  .imp (exA fun m => notF (exA fun z => ltF m↟ z))
    (exA fun m => andF (notF (exA fun z => ltF m↟ z)) (exA fun l => andF (derF 1 l) (someF (0 : Fin 1)↟↟ m↟ l 14)))

theorem sat_pairRule (w : Fin 1 → A) : Sat C P pairRule w ↔ ((∃ m : A, ¬ ∃ z, m < z) → ∃ m : A, (¬ ∃ z, m < z) ∧ ∃ l,
    Sat C P (andF (derF 1 (Fin.last 2)) (someF (0 : Fin 1)↟↟ (Fin.last 1)↟ (Fin.last 2) 14))
      (Fin.snoc (Fin.snoc w m : Fin 2 → A) l)) := by
  rw [pairRule, sat_imp, sat_exA, sat_exA]
  refine imp_congr (exists_congr fun m => ?_) (exists_congr fun m => ?_)
  · simp only [sat_notF, sat_exA, sat_lt, Fin.snoc_last, Fin.snoc_castSucc]
  · rw [sat_andF, sat_exA]
    refine and_congr ?_ Iff.rfl
    simp only [sat_notF, sat_exA, sat_lt, Fin.snoc_last, Fin.snoc_castSucc]

end Formulas

/-! ### The hierarchy -/

section Hierarchy
variable (N : Set (Set Ordinal.{u}))

/-- **The hierarchy of `pairRule` over N.** -/
def T (b : Ordinal.{u}) : Set Ordinal.{u} := hier pairRule N b

variable {N}

theorem aft_iff : ∀ (j : ℕ) (l m : Ordinal.{u}), Aft j l m ↔ m = l + j
  | 0, l, m => by simp [Aft, eq_comm]
  | j+1, l, m => by
    simp only [Aft, aft_iff j]
    have e : l + (j+1 : ℕ) = Order.succ (l + (j : Ordinal.{u})) := by
      rw [Order.succ_eq_add_one, add_assoc]; push_cast; rfl
    rw [e]
    constructor
    · rintro ⟨s, h, no, rfl⟩
      refine le_antisymm (not_lt.mp fun c => ?_) (Order.succ_le_of_lt h)
      exact no ⟨_, c, Order.lt_succ _⟩
    · rintro rfl
      exact ⟨_, Order.lt_succ _, fun ⟨z, h1, h2⟩ => absurd (Order.lt_succ_iff.mp h1) (not_le.mpr h2), rfl⟩

/-- The rule for the hierarchy, with quantifiers over all ordinals. -/
theorem T_rule (x b : Ordinal.{u}) : x ∈ T N b ↔ x < b ∧ ∀ m, b = Order.succ m → ∃ l, Lim l ∧
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 14 ∧ m = l + j ∧ Op (fun x y => x ∈ T N y) (fun x => T N x ∈ N) j x m l := by
  rw [T, hier_eq]
  have top (m : Iio b) : (¬ ∃ z : Iio b, m < z) ↔ b = Order.succ m.1 := by
    constructor
    · intro no
      refine le_antisymm (not_lt.mp fun c => no ⟨⟨_, c⟩, Order.lt_succ m.1⟩) (Order.succ_le_of_lt m.2)
    · rintro e ⟨z, hz⟩
      have := z.2.trans_eq e
      exact absurd (Order.lt_succ_iff.mp this) (not_le.mpr hz)
  have inner (h : x < b) (m l : Iio b) :
      Sat (A := Iio b) (fun x y => x.1 ∈ hier pairRule N y.1) (fun x => hier pairRule N x.1 ∈ N)
        (andF (derF 1 (Fin.last 2)) (someF (0 : Fin 1)↟↟ (Fin.last 1)↟ (Fin.last 2) 14))
        (Fin.snoc (Fin.snoc (fun _ => (⟨x, h⟩ : Iio b)) m : Fin 2 → Iio b) l) ↔
      Lim l.1 ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ 14 ∧ m.1 = l.1 + j ∧
        Op (fun x y => x ∈ T N y) (fun x => T N x ∈ N) j x m.1 l.1 := by
    refine (bdd_below (C := fun x y => x ∈ hier pairRule N y) (P := fun x => hier pairRule N x ∈ N)
      (.and (derF_bdd _ _) (someF_bdd _ _ _ _)) _).trans ?_
    have e : (fun k => ((Fin.snoc (Fin.snoc (fun _ => (⟨x, h⟩ : Iio b)) m : Fin 2 → Iio b) l : Fin 3 → Iio b) k).1) =
        (Fin.snoc (Fin.snoc (fun _ => x) m.1 : Fin 2 → Ordinal.{u}) l.1 : Fin 3 → Ordinal.{u}) := by
      funext k
      refine Fin.lastCases (by rw [Fin.snoc_last, Fin.snoc_last]) (fun k => ?_) k
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      refine Fin.lastCases (by rw [Fin.snoc_last, Fin.snoc_last]) (fun k => ?_) k
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [e]
    simp only [sat_andF, sat_derF, sat_someF, Fin.snoc_last, Fin.snoc_castSucc, aft_iff]
    rfl
  have e (h : x < b) : SatBelow (fun x y => x ∈ hier pairRule N y) (fun x => hier pairRule N x ∈ N) b pairRule
      (fun _ => ⟨x, h⟩) ↔ ((∃ m : Iio b, b = Order.succ m.1) → ∃ m : Iio b, b = Order.succ m.1 ∧ ∃ l : Iio b, Lim l.1 ∧
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ 14 ∧ m.1 = l.1 + j ∧ Op (fun x y => x ∈ T N y) (fun x => T N x ∈ N) j x m.1 l.1) := by
    refine (sat_pairRule _ _ _).trans ?_
    simp only [top, inner h]
  constructor
  · rintro ⟨h, s⟩
    refine ⟨h, fun m hm => ?_⟩
    obtain ⟨m', e', l, x⟩ := (e h).mp s ⟨⟨m, hm ▸ Order.lt_succ m⟩, hm⟩
    obtain rfl : m = m'.1 := Order.succ_injective (hm.symm.trans e')
    exact ⟨l.1, x⟩
  · rintro ⟨h, s⟩
    refine ⟨h, (e h).mpr ?_⟩
    rintro ⟨m, hm⟩
    obtain ⟨l, ll, j, j1, j2, ej, o⟩ := s m.1 hm
    exact ⟨m, hm, ⟨l, lt_of_le_of_lt (ej ▸ le_self_add) m.2⟩, ll, j, j1, j2, ej, o⟩

theorem T_sub (b : Ordinal.{u}) : T N b ⊆ Iio b := fun _ h => ((T_rule _ _).mp h).1

/-- At a limit the set is everything below. -/
theorem T_lim {l : Ordinal.{u}} (h : Lim l) : T N l = Iio l := by
  refine subset_antisymm (T_sub l) fun x hx => (T_rule _ _).mpr ⟨hx, fun m e => ?_⟩
  exfalso
  refine not_lim_add m 0 ?_
  have : m + (0 + 1 : ℕ) = Order.succ m := by simp [Order.succ_eq_add_one]
  rw [this, ← e]; exact h

/-- After a limit an operation applies. -/
theorem T_op {l : Ordinal.{u}} (h : Lim l) {j : ℕ} (j1 : 1 ≤ j) (j2 : j ≤ 14) (x : Ordinal.{u}) :
    x ∈ T N (l + (j+1 : ℕ)) ↔ x < l + (j+1 : ℕ) ∧
      Op (fun x y => x ∈ T N y) (fun x => T N x ∈ N) j x (l + j) l := by
  have e : l + (j+1 : ℕ) = Order.succ (l + (j : Ordinal.{u})) := by
    rw [Order.succ_eq_add_one, add_assoc]; push_cast; rfl
  rw [T_rule]
  refine and_congr_right fun _ => ?_
  constructor
  · intro a
    obtain ⟨l', ll, j', -, -, ej, o⟩ := a _ e
    obtain ⟨rfl, rfl⟩ := lim_unique h ll ej
    exact o
  · intro o m hm
    obtain rfl := Order.succ_injective (hm.symm.trans e)
    exact ⟨l, h, j, j1, j2, rfl, o⟩

end Hierarchy
end LogicUnity.CrossRepo.MainCoitPart
