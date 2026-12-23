import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepFm
import Mathlib.Computability.Halting
import Mathlib.Computability.PartrecBasis

/-!
# Computable functions in bounded formulas about sets

`num n`: the numeral n = {0, …, n-1}. `Hf`: the sets obtained from ∅ by adding one element at a time.

`Repd R`, for a relation R between tuples of numbers and numbers: there is a bounded formula Q(v, y, d) such that R(v, m) holds iff
Q(v, m, d) holds for some d; d can be taken in `Hf`; and Q(v, y, d) is wrong for all sets y that are not a numeral m with R(v, m).
`repd_partrec`: the graph of every partial recursive function is of this kind. `exists_fm`: so for every r.e. set K of numbers there is
one bounded formula φ(x, d), in membership and equality only, with n ∈ K iff φ(num n, d) for some set d; and d can be taken in `Hf`.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set

set_option autoImplicit false

universe u v

/-! ### Numerals and hereditarily finite sets -/

/-- The numeral n. -/
noncomputable def num : ℕ → ZFSet.{u}
  | 0 => ∅
  | n+1 => insert (num n) (num n)

theorem mem_num {z : ZFSet.{u}} : ∀ {n : ℕ}, z ∈ num n ↔ ∃ m < n, z = num m
  | 0 => by simp [num, ZFSet.notMem_empty]
  | n+1 => by
    rw [num, ZFSet.mem_insert_iff, mem_num]
    constructor
    · rintro (rfl | ⟨m, h, rfl⟩)
      · exact ⟨n, n.lt_succ_self, rfl⟩
      · exact ⟨m, h.trans n.lt_succ_self, rfl⟩
    · rintro ⟨m, h, rfl⟩
      rcases (Nat.lt_succ_iff_lt_or_eq.mp h) with h | rfl
      · exact .inr ⟨m, h, rfl⟩
      · exact .inl rfl

theorem num_inj {n m : ℕ} (h : (num n : ZFSet.{u}) = num m) : n = m := by
  rcases lt_trichotomy n m with l | l | l
  · have k : (num n : ZFSet.{u}) ∈ num m := mem_num.mpr ⟨n, l, rfl⟩
    rw [h] at k; exact absurd k (ZFSet.mem_irrefl _)
  · exact l
  · have k : (num m : ZFSet.{u}) ∈ num n := mem_num.mpr ⟨m, l, rfl⟩
    rw [h] at k; exact absurd k (ZFSet.mem_irrefl _)

/-- Sets obtained from ∅ by adding one element at a time. -/
inductive Hf : ZFSet.{u} → Prop
  | empty : Hf ∅
  | insert {a b : ZFSet.{u}} : Hf a → Hf b → Hf (insert a b)

theorem hf_num : ∀ n, Hf (num n : ZFSet.{u})
  | 0 => .empty
  | n+1 => .insert (hf_num n) (hf_num n)

theorem Hf.union {a b : ZFSet.{u}} (h : Hf a) (k : Hf b) : Hf (a ∪ b) := by
  induction h with
  | empty => have : (∅ : ZFSet.{u}) ∪ b = b := by ext z; simp
             rwa [this]
  | @insert x y hx _ _ ih =>
    have : (Insert.insert x y : ZFSet.{u}) ∪ b = Insert.insert x (y ∪ b) := by ext z; simp [or_assoc]
    rw [this]; exact .insert hx ih

theorem hf_pair {a b : ZFSet.{u}} (h : Hf a) (k : Hf b) : Hf (ZFSet.pair a b) := by
  have s {x : ZFSet.{u}} (h : Hf x) : Hf ({x} : ZFSet.{u}) := by
    have : ({x} : ZFSet.{u}) = insert x ∅ := by ext z; simp
    rw [this]; exact .insert h .empty
  exact .insert (s h) (s (.insert h (s k)))

/-! ### Formulas -/

section Formulas
variable {n k : ℕ}

theorem Vr.up {f : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (h : Vr n f) : Vr (n+1) fun S x => f S (Fin.init x) := by
  obtain ⟨i, hi⟩ := h; exact ⟨i.castSucc, fun S x => hi S _⟩
theorem Vr.last : Vr.{v} (n+1) fun _ x => x (Fin.last n) := ⟨_, fun _ _ => rfl⟩

/-- Finite conjunctions. -/
theorem Bd.fin {R : Fin k → ∀ S : Str.{v}, (Fin n → S.M) → Prop} (h : ∀ i, Bd n (R i)) : Bd n fun S x => ∀ i, R i S x := by
  induction k with
  | zero => exact (Bd.false.not).congr fun S x => ⟨fun _ h => h, fun _ i => i.elim0⟩
  | succ k ih => exact ((h 0).and (ih fun i => h i.succ)).congr fun S x => Fin.forall_fin_succ

/-- Finitely many bounded quantifiers. -/
theorem Bd.exs (k : ℕ) : ∀ {n : ℕ} {f : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (_ : Vr n f) {R : ∀ S : Str.{v}, (Fin n → S.M) → (Fin k → S.M) → Prop}
    (_ : ∀ (l : ℕ) (ρ : Fin n → Fin l) (g : Fin k → ∀ S : Str.{v}, (Fin l → S.M) → S.M), (∀ i, Vr l (g i)) →
      Bd l fun S x => R S (x ∘ ρ) fun i => g i S x),
    Bd n fun S x => ∃ w : Fin k → S.M, (∀ i, S.E (w i) (f S x)) ∧ R S x w := by
  induction k with
  | zero =>
    intro n f hf R h
    refine (h n id (fun i => i.elim0) fun i => i.elim0).congr fun S x => ⟨fun ⟨w, _, r⟩ => ?_, fun r => ⟨_, fun i => i.elim0, r⟩⟩
    exact (iff_of_eq (congrArg (R S x) (funext fun i => i.elim0))).mp r
  | succ k ih =>
    intro n f hf R h
    have := Bd.ex (Q := fun S x y => ∃ w : Fin k → S.M, (∀ i, S.E (w i) (f S x)) ∧ R S x (Matrix.vecCons y w)) hf
      (ih (f := fun S x => f S (Fin.init x)) hf.up (R := fun S x w => R S (Fin.init x) (Matrix.vecCons (x (Fin.last n)) w))
        fun l ρ g hg => (h l (ρ ∘ Fin.castSucc) (Matrix.vecCons (fun S x => x (ρ (Fin.last n))) g)
          (Fin.cases ⟨_, fun _ _ => rfl⟩ hg)).congr fun S x => iff_of_eq (congrArg (R S _) (funext (Fin.cases rfl fun i => rfl))))
    refine this.congr fun S x => ⟨fun ⟨w, h1, r⟩ => ⟨w 0, h1 0, fun i => w i.succ, fun i => h1 i.succ, ?_⟩,
      fun ⟨y, hy, w, h1, r⟩ => ⟨_, Fin.cases hy h1, r⟩⟩
    convert r using 1; exact funext (Fin.cases rfl fun i => rfl)

end Formulas

/-- x is empty. -/
def Str.Emp (S : Str.{v}) (x : S.M) : Prop := ∀ z, S.E z x → False
/-- y = x ∪ {x}. -/
def Str.Suc (S : Str.{v}) (x y : S.M) : Prop := S.E x y ∧ (∀ z, S.E z x → S.E z y) ∧ ∀ z, S.E z y → S.E z x ∨ z = x
/-- y is a numeral (in a well-founded universe). -/
def Str.Nm (S : Str.{v}) (y : S.M) : Prop := (S.Emp y ∨ ∃ j, S.E j y ∧ S.Suc j y) ∧
  ∀ i, S.E i y → (S.Emp i ∨ ∃ j, S.E j i ∧ S.Suc j i) ∧ ∀ j, S.E j i → S.E j y

section Basic
variable {n : ℕ} {f g : ∀ S : Str.{v}, (Fin n → S.M) → S.M}

theorem bd_emp (hf : Vr n f) : Bd n fun S x => S.Emp (f S x) := Bd.all hf .false
theorem bd_suc (hf : Vr n f) (hg : Vr n g) : Bd n fun S x => S.Suc (f S x) (g S x) :=
  (Bd.mem hf hg).and ((Bd.all (Q := fun S x z => S.E z (g S x)) hf (.mem .last hg.up)).and
    (Bd.all (Q := fun S x z => S.E z (f S x) ∨ z = f S x) hg ((Bd.mem .last hf.up).or (.eq .last hf.up))))
theorem bd_nm (hf : Vr n f) : Bd n fun S x => S.Nm (f S x) := by
  have key {n : ℕ} {f : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (hf : Vr n f) : Bd n fun S x => S.Emp (f S x) ∨ ∃ j, S.E j (f S x) ∧ S.Suc j (f S x) :=
    (bd_emp hf).or (Bd.ex (Q := fun S x j => S.Suc j (f S x)) hf (bd_suc .last hf.up))
  exact (key hf).and (Bd.all (Q := fun S x i => (S.Emp i ∨ ∃ j, S.E j i ∧ S.Suc j i) ∧ ∀ j, S.E j i → S.E j (f S x)) hf
    ((key .last).and (Bd.all (Q := fun S x j => S.E j (f S (Fin.init x))) .last (.mem .last hf.up.up))))

variable {V : Set ZFSet.{u}}
theorem empZ {x : ZFSet.{u}} : (ZV V).Emp x ↔ x = num 0 := (ZFSet.eq_empty x).symm
theorem sucZ {x y : ZFSet.{u}} : (ZV V).Suc x y ↔ y = insert x x := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ZFSet.ext fun z => ?_
    rw [ZFSet.mem_insert_iff]
    exact ⟨fun h => (h3 z h).symm, fun h => h.elim (fun e => e ▸ h1) (h2 z)⟩
  · rintro rfl
    exact ⟨ZFSet.mem_insert_iff.mpr (.inl rfl), fun z h => ZFSet.mem_insert_iff.mpr (.inr h), fun z h => (ZFSet.mem_insert_iff.mp h).symm⟩
theorem nmZ {y : ZFSet.{u}} : (ZV V).Nm y ↔ ∃ n, y = num n := by
  constructor
  · rintro ⟨h1, h2⟩
    have key (i : ZFSet.{u}) : i ∈ y → ∃ n, i = num n := by
      induction i using ZFSet.inductionOn with
      | _ i ih =>
        intro hi
        obtain ⟨h | ⟨j, hj, e⟩, k⟩ := h2 i hi
        · exact ⟨0, empZ.mp h⟩
        · obtain ⟨n, rfl⟩ := ih j hj (k j hj)
          exact ⟨n+1, sucZ.mp e⟩
    rcases h1 with h | ⟨j, hj, e⟩
    · exact ⟨0, empZ.mp h⟩
    · obtain ⟨n, rfl⟩ := key j hj
      exact ⟨n+1, sucZ.mp e⟩
  · rintro ⟨n, rfl⟩
    have z (n : ℕ) : (ZV V).Emp (num n) ∨ ∃ j, (ZV V).E j (num n) ∧ (ZV V).Suc j (num n) := by
      cases n with
      | zero => exact .inl (empZ.mpr rfl)
      | succ n => exact .inr ⟨num n, mem_num.mpr ⟨n, n.lt_succ_self, rfl⟩, sucZ.mpr rfl⟩
    refine ⟨z n, fun i hi => ?_⟩
    obtain ⟨m, hm, rfl⟩ := mem_num.mp hi
    refine ⟨z m, fun j hj => ?_⟩
    obtain ⟨l, hl, rfl⟩ := mem_num.mp hj
    exact mem_num.mpr ⟨l, hl.trans hm, rfl⟩
end Basic

/-! ### Representable relations -/

/-- A tuple of numerals. -/
noncomputable def nums {n : ℕ} (v : List.Vector ℕ n) : Fin n → ZFSet.{u} := fun i => num (v.get i)

theorem nums_cons {n : ℕ} (a : ℕ) (v : List.Vector ℕ n) : nums.{u} (a ::ᵥ v) = Matrix.vecCons (num a) (nums v) :=
  funext (Fin.cases rfl fun i => by simp [nums])

/-- **R is given by a bounded formula with one witness.** The formula does not depend on the predicate V. -/
structure RepBy {n : ℕ} (R : List.Vector ℕ n → ℕ → Prop) (Q : ∀ S : Str.{u+1}, (Fin n → S.M) → S.M → S.M → Prop) : Prop where
  bd : ∀ {k : ℕ} {f : Fin n → ∀ S : Str.{u+1}, (Fin k → S.M) → S.M} {g h : ∀ S : Str.{u+1}, (Fin k → S.M) → S.M},
    (∀ i, Vr k (f i)) → Vr k g → Vr k h → Bd k fun S x => Q S (fun i => f i S x) (g S x) (h S x)
  mono : ∀ (V : Set ZFSet.{u}) (x : Fin n → ZFSet.{u}) (y d d' : ZFSet.{u}), d ⊆ d' → Q (ZV V) x y d → Q (ZV V) x y d'
  sound : ∀ (V : Set ZFSet.{u}) (v : List.Vector ℕ n) (y d : ZFSet.{u}), Q (ZV V) (nums v) y d → ∃ m, R v m ∧ y = num m
  full : ∀ (v : List.Vector ℕ n) (m : ℕ), R v m → ∃ d : ZFSet.{u}, Hf d ∧ ∀ V, Q (ZV V) (nums v) (num m) d

def Repd {n : ℕ} (R : List.Vector ℕ n → ℕ → Prop) : Prop := ∃ Q, RepBy.{u} R Q

/-- Finitely many witnesses in one. -/
theorem hf_common {P : ℕ → ZFSet.{u} → Prop} (mono : ∀ i d d', d ⊆ d' → P i d → P i d') (N : ℕ) (h : ∀ i < N, ∃ d, Hf d ∧ P i d) :
    ∃ d, Hf d ∧ ∀ i < N, P i d := by
  induction N with
  | zero => exact ⟨∅, .empty, fun i hi => absurd hi i.not_lt_zero⟩
  | succ N ih =>
    obtain ⟨d, hd, k⟩ := ih fun i hi => h i (hi.trans N.lt_succ_self)
    obtain ⟨d', hd', k'⟩ := h N N.lt_succ_self
    refine ⟨d ∪ d', hd.union hd', fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact mono i _ _ (fun z hz => ZFSet.mem_union.mpr (.inl hz)) (k i hi)
    · exact mono i _ _ (fun z hz => ZFSet.mem_union.mpr (.inr hz)) k'

theorem sub_insert (a d : ZFSet.{u}) : d ⊆ insert a d := fun _ h => ZFSet.mem_insert_iff.mpr (.inr h)
theorem mem_ins (a d : ZFSet.{u}) : a ∈ insert a d := ZFSet.mem_insert_iff.mpr (.inl rfl)

theorem repd_zero : Repd.{u} (n := 0) fun _ m => m = 0 := ⟨fun S _ y _ => S.Emp y,
  fun _ hg _ => bd_emp hg, fun _ _ _ _ _ _ h => h, fun _ _ _ _ h => ⟨0, rfl, empZ.mp h⟩, fun _ _ h => ⟨∅, .empty, fun _ => empZ.mpr (by rw [h])⟩⟩

theorem repd_succ : Repd.{u} (n := 1) fun v m => m = v.head.succ := ⟨fun S x y _ => S.Suc (x 0) y,
  fun hf hg _ => bd_suc (hf 0) hg, fun _ _ _ _ _ _ h => h,
  fun _ v _ _ h => ⟨_, rfl, (sucZ.mp h).trans (by rw [num, nums, List.Vector.get_zero])⟩,
  fun v _ h => ⟨∅, .empty, fun _ => sucZ.mpr (by rw [h, num, nums, List.Vector.get_zero])⟩⟩

theorem repd_get {n : ℕ} (i : Fin n) : Repd.{u} fun (v : List.Vector ℕ n) m => m = v.get i := ⟨fun _ x y _ => y = x i,
  fun hf hg _ => .eq hg (hf i), fun _ _ _ _ _ _ h => h, fun _ _ _ _ h => ⟨_, rfl, h⟩, fun _ _ h => ⟨∅, .empty, fun _ => by rw [h]; rfl⟩⟩

theorem repd_comp {n m : ℕ} {R : List.Vector ℕ n → ℕ → Prop} {T : Fin n → List.Vector ℕ m → ℕ → Prop} (hR : Repd.{u} R) (hT : ∀ i, Repd.{u} (T i)) :
    Repd.{u} fun v a => ∃ w : List.Vector ℕ n, (∀ i, T i v (w.get i)) ∧ R w a := by
  obtain ⟨Q, q⟩ := hR
  choose P p using hT
  refine ⟨fun S x y d => ∃ w : Fin n → S.M, (∀ i, S.E (w i) d) ∧ (∀ i, P i S x (w i) d) ∧ Q S w y d, fun {k f g h} hf hg hh => ?_, ?_, ?_, ?_⟩
  · refine Bd.exs n hh (R := fun S x w => (∀ i, P i S (fun i => f i S x) (w i) (h S x)) ∧ Q S w (g S x) (h S x)) fun l ρ e he => ?_
    have r {f : ∀ S : Str.{u+1}, (Fin k → S.M) → S.M} (hf : Vr k f) : Vr l fun S x => f S (x ∘ ρ) := by
      obtain ⟨i, hi⟩ := hf; exact ⟨ρ i, fun S x => hi S _⟩
    exact (Bd.fin fun i => (p i).bd (f := fun i S x => f i S (x ∘ ρ)) (fun i => r (hf i)) (he i) (r hh)).and (q.bd he (r hg) (r hh))
  · rintro V x y d d' s ⟨w, h1, h2, h3⟩
    exact ⟨w, fun i => s (h1 i), fun i => (p i).mono V _ _ _ _ s (h2 i), q.mono V _ _ _ _ s h3⟩
  · rintro V v y d ⟨w, -, h2, h3⟩
    choose a ha e using fun i => (p i).sound V v (w i) d (h2 i)
    have ew : w = nums (List.Vector.ofFn a) := funext fun i => by rw [e, nums, List.Vector.get_ofFn]
    rw [ew] at h3
    obtain ⟨b, hb, eb⟩ := q.sound V _ y d h3
    exact ⟨b, ⟨_, fun i => by rw [List.Vector.get_ofFn]; exact ha i, hb⟩, eb⟩
  · rintro v a ⟨w, h1, h2⟩
    obtain ⟨d, hd, k⟩ := q.full w a h2
    obtain ⟨d', hd', k'⟩ := hf_common (P := fun i d => ∀ hi : i < n, num (w.get ⟨i, hi⟩) ∈ d ∧ ∀ V, P ⟨i, hi⟩ (ZV V) (nums v) (num (w.get ⟨i, hi⟩)) d)
      (fun i d d' s h hi => ⟨s (h hi).1, fun V => (p _).mono V _ _ _ _ s ((h hi).2 V)⟩) n fun i hi => by
        obtain ⟨d, hd, k⟩ := (p ⟨i, hi⟩).full v _ (h1 ⟨i, hi⟩)
        exact ⟨insert (num (w.get ⟨i, hi⟩)) d, .insert (hf_num _) hd, fun _ => ⟨mem_ins _ _, fun V => (p _).mono V _ _ _ _ (sub_insert _ _) (k V)⟩⟩
    refine ⟨d ∪ d', hd.union hd', fun V => ⟨nums w, fun i => ZFSet.mem_union.mpr (.inr (k' i i.2 i.2).1), fun i => ?_, ?_⟩⟩
    · exact (p i).mono V _ _ _ _ (fun z hz => ZFSet.mem_union.mpr (.inr hz)) ((k' i i.2 i.2).2 V)
    · exact q.mono V _ _ _ _ (fun z hz => ZFSet.mem_union.mpr (.inl hz)) (k V)

theorem repd_prec {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ} (hf : Repd.{u} fun v m => m = f v) (hg : Repd.{u} fun v m => m = g v) :
    Repd.{u} fun (v : List.Vector ℕ (n+1)) m => m = v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail) := by
  obtain ⟨P, p⟩ := hf
  obtain ⟨Q, q⟩ := hg
  have nc (V : Set ZFSet.{u}) (a b : ℕ) (v : List.Vector ℕ n) (z d : ZFSet.{u}) :
      Q (ZV V) (Matrix.vecCons (num a : ZFSet.{u}) (Matrix.vecCons (num b : ZFSet.{u}) (nums v))) z d ↔ Q (ZV V) (nums (a ::ᵥ b ::ᵥ v)) z d := by
    rw [nums_cons, nums_cons]; exact Iff.rfl
  -- one justified step: r is the value at i, from values in s
  let St (S : Str.{u+1}) (x : Fin n → S.M) (s i r d : S.M) : Prop := (S.Emp i ∧ P S x r d) ∨
    ∃ j, S.E j i ∧ (S.Suc j i ∧ ∃ r', S.E r' d ∧ ((∃ p, S.E p s ∧ S.Pr p j r') ∧ Q S (Matrix.vecCons j (Matrix.vecCons r' x)) r d))
  have stm (V) (x : Fin n → ZFSet.{u}) (s i r d d' : ZFSet.{u}) (l : d ⊆ d') : St (ZV V) x s i r d → St (ZV V) x s i r d' := by
    rintro (⟨h1, h2⟩ | ⟨j, hj, e, r', hr, h3, h4⟩)
    · exact .inl ⟨h1, p.mono V _ _ _ _ l h2⟩
    · exact .inr ⟨j, hj, e, r', l hr, h3, q.mono V _ _ _ _ l h4⟩
  refine ⟨fun S x y d => ∃ s, S.E s d ∧ ((∃ p, S.E p s ∧ S.Pr p (x 0) y) ∧
      ∀ p, S.E p s → ∃ i, S.E i d ∧ ∃ r, S.E r d ∧ (S.Pr p i r ∧ St S (fun k => x k.succ) s i r d)), fun {k f g h} hf hg hh => ?_, ?_, ?_, ?_⟩
  · have cons {l : ℕ} {a b : ∀ S : Str.{u+1}, (Fin l → S.M) → S.M} {e : Fin n → ∀ S : Str.{u+1}, (Fin l → S.M) → S.M} {y d : ∀ S : Str.{u+1}, (Fin l → S.M) → S.M}
        (ha : Vr l a) (hb : Vr l b) (he : ∀ i, Vr l (e i)) (hy : Vr l y) (hd : Vr l d) :
        Bd l fun S x => Q S (Matrix.vecCons (a S x) (Matrix.vecCons (b S x) fun i => e i S x)) (y S x) (d S x) :=
      (q.bd (f := Matrix.vecCons a (Matrix.vecCons b e)) (Fin.cases ha (Fin.cases hb he)) hy hd).congr fun S x =>
        iff_of_eq (congrArg (fun t => Q S t _ _) (funext (Fin.cases rfl (Fin.cases rfl fun i => rfl))))
    refine Bd.ex (Q := fun S x s => (∃ p, S.E p s ∧ S.Pr p (f 0 S x) (g S x)) ∧ ∀ p, S.E p s → ∃ i, S.E i (h S x) ∧ ∃ r, S.E r (h S x) ∧
      (S.Pr p i r ∧ St S (fun k => f k.succ S x) s i r (h S x))) hh (Bd.and ?_ ?_)
    · exact Bd.ex (Q := fun S x p => S.Pr p (f 0 S (Fin.init x)) (g S (Fin.init x))) .last (bd_pr .last (hf 0).up.up hg.up.up)
    · refine Bd.all (Q := fun S x p => ∃ i, S.E i (h S (Fin.init x)) ∧ ∃ r, S.E r (h S (Fin.init x)) ∧
        (S.Pr p i r ∧ St S (fun k => f k.succ S (Fin.init x)) (x (Fin.last _)) i r (h S (Fin.init x)))) .last ?_
      refine Bd.ex (Q := fun S x i => ∃ r, S.E r (h S (Fin.init (Fin.init x))) ∧
        (S.Pr (x (Fin.last _)) i r ∧ St S (fun k => f k.succ S (Fin.init (Fin.init x))) (Fin.init x (Fin.last _)) i r (h S (Fin.init (Fin.init x))))) hh.up.up ?_
      refine Bd.ex (Q := fun S x r => S.Pr (Fin.init x (Fin.last _)) (x (Fin.last _)) r ∧ St S (fun k => f k.succ S (Fin.init (Fin.init (Fin.init x))))
        (Fin.init (Fin.init x) (Fin.last _)) (x (Fin.last _)) r (h S (Fin.init (Fin.init (Fin.init x))))) hh.up.up.up (Bd.and ?_ ?_)
      · exact bd_pr Vr.last.up.up Vr.last.up .last
      · refine Bd.or ((bd_emp Vr.last.up).and (p.bd (fun k => (hf k.succ).up.up.up.up) .last hh.up.up.up.up)) ?_
        refine Bd.ex (Q := fun S x j => S.Suc j (Fin.init x (Fin.last _)) ∧ ∃ r', S.E r' (h S (Fin.init (Fin.init (Fin.init (Fin.init x))))) ∧
          ((∃ p, S.E p (Fin.init (Fin.init (Fin.init x)) (Fin.last _)) ∧ S.Pr p j r') ∧
            Q S (Matrix.vecCons j (Matrix.vecCons r' fun k => f k.succ S (Fin.init (Fin.init (Fin.init (Fin.init x)))))) (x (Fin.last _))
              (h S (Fin.init (Fin.init (Fin.init (Fin.init x))))))) Vr.last.up ((bd_suc .last Vr.last.up.up).and ?_)
        refine Bd.ex (Q := fun S x r' => (∃ p, S.E p (Fin.init (Fin.init (Fin.init (Fin.init x))) (Fin.last _)) ∧ S.Pr p (x (Fin.last _)) r') ∧
            Q S (Matrix.vecCons (x (Fin.last _)) (Matrix.vecCons r' fun k => f k.succ S (Fin.init (Fin.init (Fin.init (Fin.init (Fin.init x)))))))
              (Fin.init x (Fin.last _)) (h S (Fin.init (Fin.init (Fin.init (Fin.init (Fin.init x))))))) hh.up.up.up.up.up (Bd.and ?_ ?_)
        · exact Bd.ex (Q := fun S x p => S.Pr p (Fin.init x (Fin.last _)) (x (Fin.last _))) Vr.last.up.up.up.up.up (bd_pr .last Vr.last.up.up Vr.last.up)
        · exact cons Vr.last.up .last (fun k => (hf k.succ).up.up.up.up.up.up) Vr.last.up.up hh.up.up.up.up.up.up
  · rintro V x y d d' l ⟨s, hs, h1, h2⟩
    refine ⟨s, l hs, h1, fun p hp => ?_⟩
    obtain ⟨i, hi, r, hr, e, k⟩ := h2 p hp
    exact ⟨i, l hi, r, l hr, e, stm V _ _ _ _ _ _ l k⟩
  · rintro V v y d ⟨s, -, ⟨p0, hp0, e0⟩, h2⟩
    have tl : (fun k : Fin n => nums.{u} v k.succ) = nums v.tail := funext fun k => by rw [nums, nums, List.Vector.get_tail_succ]
    have key (a : ℕ) : ∀ r : ZFSet.{u}, ZFSet.pair (num a) r ∈ (show ZFSet.{u} from s) → r = num (a.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail)) := by
      induction a with
      | zero =>
        intro r hr
        obtain ⟨i, -, r1, -, e, k⟩ := h2 _ hr
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (prZ.mp e)
        rcases k with ⟨-, k⟩ | ⟨j, hj, -⟩
        · rw [tl] at k
          obtain ⟨m, hm, e⟩ := p.sound V v.tail _ _ k
          exact e.trans (congrArg num hm)
        · obtain ⟨_, h, _⟩ := mem_num.mp (show (show ZFSet.{u} from j) ∈ num 0 from hj)
          omega
      | succ a ih =>
        intro r hr
        obtain ⟨i, -, r1, -, e, k⟩ := h2 _ hr
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (prZ.mp e)
        rcases k with ⟨k, -⟩ | ⟨j, hj, ej, r', -, ⟨p1, hp1, e1⟩, k⟩
        · exact absurd (num_inj (empZ.mp k)) a.succ_ne_zero
        · obtain ⟨b, hb, rfl⟩ := mem_num.mp hj
          have : a + 1 = b + 1 := num_inj (sucZ.mp ej)
          obtain rfl : a = b := by omega
          rw [prZ.mp e1] at hp1
          rw [ih r' hp1, tl] at k
          obtain ⟨m, hm, e⟩ := q.sound V _ _ _ ((nc V _ _ _ _ _).mp k)
          exact e.trans (congrArg num hm)
    rw [prZ.mp e0] at hp0
    refine ⟨_, rfl, ?_⟩
    have := key v.head y (by rw [← List.Vector.get_zero]; exact hp0)
    exact this
  · rintro v m rfl
    have tl : (fun k : Fin n => nums.{u} v k.succ) = nums v.tail := funext fun k => by rw [nums, nums, List.Vector.get_tail_succ]
    let F (a : ℕ) : ℕ := a.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail)
    obtain ⟨s, hs, es⟩ : ∃ s : ZFSet.{u}, Hf s ∧ ∀ p, p ∈ s ↔ ∃ a < v.head + 1, p = ZFSet.pair (num a) (num (F a)) := by
      generalize v.head + 1 = N
      induction N with
      | zero => exact ⟨∅, .empty, fun p => by simp [ZFSet.notMem_empty]⟩
      | succ N ih =>
        obtain ⟨s, hs, e⟩ := ih
        refine ⟨insert (ZFSet.pair (num N) (num (F N))) s, .insert (hf_pair (hf_num _) (hf_num _)) hs, fun p => ?_⟩
        rw [ZFSet.mem_insert_iff, e]
        constructor
        · rintro (rfl | ⟨a, ha, rfl⟩)
          · exact ⟨N, N.lt_succ_self, rfl⟩
          · exact ⟨a, ha.trans N.lt_succ_self, rfl⟩
        · rintro ⟨a, ha, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
          · exact .inr ⟨a, ha, rfl⟩
          · exact .inl rfl
    obtain ⟨d, hd, k⟩ := hf_common (P := fun a d => num a ∈ d ∧ num (F a) ∈ d ∧ (a < v.head + 1 → ∀ V, St (ZV V) (nums v.tail) s (num a) (num (F a)) d))
      (fun a d d' l h => ⟨l h.1, l h.2.1, fun ha V => stm V _ _ _ _ _ _ l (h.2.2 ha V)⟩) (v.head + 1) fun a ha => by
        cases a with
        | zero =>
          obtain ⟨d, hd, k⟩ := p.full v.tail _ rfl
          refine ⟨insert (num 0) (insert (num (F 0)) d), .insert (hf_num _) (.insert (hf_num _) hd), mem_ins _ _, sub_insert _ _ (mem_ins _ _), fun _ V => .inl ⟨empZ.mpr rfl, ?_⟩⟩
          exact p.mono V _ _ _ _ (fun z hz => sub_insert _ _ (sub_insert _ _ hz)) (k V)
        | succ a =>
          obtain ⟨d, hd, k⟩ := q.full (a ::ᵥ F a ::ᵥ v.tail) _ rfl
          refine ⟨insert (num (a+1)) (insert (num (F (a+1))) (insert (num (F a)) d)), .insert (hf_num _) (.insert (hf_num _) (.insert (hf_num _) hd)),
            mem_ins _ _, sub_insert _ _ (mem_ins _ _), fun _ V => .inr ⟨num a, mem_num.mpr ⟨a, a.lt_succ_self, rfl⟩, sucZ.mpr rfl, num (F a),
              sub_insert _ _ (sub_insert _ _ (mem_ins _ _)), ⟨_, (es _).mpr ⟨a, by omega, rfl⟩, prZ.mpr rfl⟩, ?_⟩⟩
          have := q.mono V _ _ _ _ (fun z hz => sub_insert (num (a+1)) _ (sub_insert (num (F (a+1))) _ (sub_insert (num (F a)) _ hz))) (k V)
          rw [nums_cons, nums_cons] at this
          exact this
    refine ⟨insert s d, .insert hs hd, fun V => ⟨s, mem_ins _ _, ⟨_, (es _).mpr ⟨v.head, v.head.lt_succ_self, rfl⟩, prZ.mpr ?_⟩, fun p hp => ?_⟩⟩
    · rw [nums, List.Vector.get_zero]
    · obtain ⟨a, ha, rfl⟩ := (es p).mp hp
      obtain ⟨k1, k2, k3⟩ := k a ha
      refine ⟨num a, sub_insert _ _ k1, num (F a), sub_insert _ _ k2, prZ.mpr rfl, ?_⟩
      rw [tl]; exact stm V _ _ _ _ _ _ (sub_insert _ _) (k3 ha V)

theorem repd_find {n : ℕ} {f : List.Vector ℕ (n+1) → ℕ} (hf : Repd.{u} fun v m => m = f v) :
    Repd.{u} fun (v : List.Vector ℕ n) m => f (m ::ᵥ v) = 0 ∧ ∀ i < m, f (i ::ᵥ v) ≠ 0 := by
  obtain ⟨P, p⟩ := hf
  have nc (V : Set ZFSet.{u}) (a : ℕ) (v : List.Vector ℕ n) (z d : ZFSet.{u}) :
      P (ZV V) (Matrix.vecCons (num a : ZFSet.{u}) (nums v)) z d ↔ P (ZV V) (nums (a ::ᵥ v)) z d := by
    rw [nums_cons]; exact Iff.rfl
  refine ⟨fun S x y d => S.Nm y ∧ ((∃ z, S.E z d ∧ (S.Emp z ∧ P S (Matrix.vecCons y x) z d)) ∧
    ∀ i, S.E i y → ∃ r, S.E r d ∧ (¬ S.Emp r ∧ P S (Matrix.vecCons i x) r d)), fun {k f g h} hf hg hh => ?_, ?_, ?_, ?_⟩
  · have cons {l : ℕ} {a : ∀ S : Str.{u+1}, (Fin l → S.M) → S.M} {e : Fin n → ∀ S : Str.{u+1}, (Fin l → S.M) → S.M} {y d : ∀ S : Str.{u+1}, (Fin l → S.M) → S.M}
        (ha : Vr l a) (he : ∀ i, Vr l (e i)) (hy : Vr l y) (hd : Vr l d) :
        Bd l fun S x => P S (Matrix.vecCons (a S x) fun i => e i S x) (y S x) (d S x) :=
      (p.bd (f := Matrix.vecCons a e) (Fin.cases ha he) hy hd).congr fun S x => iff_of_eq (congrArg (fun t => P S t _ _) (funext (Fin.cases rfl fun i => rfl)))
    refine (bd_nm hg).and (Bd.and ?_ ?_)
    · exact Bd.ex (Q := fun S x z => S.Emp z ∧ P S (Matrix.vecCons (g S x) fun i => f i S x) z (h S x)) hh
        ((bd_emp .last).and (cons hg.up (fun i => (hf i).up) .last hh.up))
    · refine Bd.all (Q := fun S x i => ∃ r, S.E r (h S x) ∧ (¬ S.Emp r ∧ P S (Matrix.vecCons i fun i => f i S x) r (h S x))) hg ?_
      exact Bd.ex (Q := fun S x r => ¬ S.Emp r ∧ P S (Matrix.vecCons (x (Fin.last _)) fun i => f i S (Fin.init x)) r (h S (Fin.init x))) hh.up
        ((bd_emp .last).not.and (cons Vr.last.up (fun i => (hf i).up.up) .last hh.up.up))
  · rintro V x y d d' l ⟨h1, ⟨z, hz, e, k⟩, h3⟩
    refine ⟨h1, ⟨z, l hz, e, p.mono V _ _ _ _ l k⟩, fun i hi => ?_⟩
    obtain ⟨r, hr, e, k⟩ := h3 i hi
    exact ⟨r, l hr, e, p.mono V _ _ _ _ l k⟩
  · rintro V v y d ⟨h1, ⟨z, -, e, k⟩, h3⟩
    obtain ⟨m, rfl⟩ := nmZ.mp h1
    refine ⟨m, ⟨?_, fun i hi e' => ?_⟩, rfl⟩
    · obtain ⟨b, hb, eb⟩ := p.sound V _ _ _ ((nc V _ _ _ _).mp k)
      rw [← hb]; exact num_inj (eb.symm.trans (empZ.mp e))
    · obtain ⟨r, -, ne, k⟩ := h3 (num i) (mem_num.mpr ⟨i, hi, rfl⟩)
      obtain ⟨b, hb, eb⟩ := p.sound V _ _ _ ((nc V _ _ _ _).mp k)
      exact ne (empZ.mpr (by rw [eb, hb, e']))
  · rintro v m ⟨h1, h2⟩
    obtain ⟨d, hd, k⟩ := p.full (m ::ᵥ v) 0 h1.symm
    obtain ⟨d', hd', k'⟩ := hf_common (P := fun i d => num (f (i ::ᵥ v)) ∈ d ∧ ∀ V, P (ZV V) (Matrix.vecCons (num i) (nums v)) (num (f (i ::ᵥ v))) d)
      (fun i d d' l h => ⟨l h.1, fun V => p.mono V _ _ _ _ l (h.2 V)⟩) m fun i _ => by
        obtain ⟨d, hd, k⟩ := p.full (i ::ᵥ v) _ rfl
        refine ⟨insert (num (f (i ::ᵥ v))) d, .insert (hf_num _) hd, mem_ins _ _, fun V => (nc V _ _ _ _).mpr ?_⟩
        exact p.mono V _ _ _ _ (sub_insert _ _) (k V)
    have s1 : d ⊆ insert (num 0) (d ∪ d') := fun z hz => sub_insert _ _ (ZFSet.mem_union.mpr (.inl hz))
    have s2 : d' ⊆ insert (num 0) (d ∪ d') := fun z hz => sub_insert _ _ (ZFSet.mem_union.mpr (.inr hz))
    refine ⟨_, .insert (hf_num 0) (hd.union hd'), fun V => ⟨nmZ.mpr ⟨m, rfl⟩, ⟨num 0, mem_ins _ _, empZ.mpr rfl, ?_⟩, fun i hi => ?_⟩⟩
    · exact (nc V _ _ _ _).mpr (p.mono V _ _ _ _ s1 (k V))
    · obtain ⟨i, hi', rfl⟩ := mem_num.mp hi
      exact ⟨_, s2 (k' i hi').1, fun e => h2 i hi' (num_inj (empZ.mp e)), p.mono V _ _ _ _ s2 ((k' i hi').2 V)⟩

theorem Repd.congr {n : ℕ} {R R' : List.Vector ℕ n → ℕ → Prop} (h : Repd.{u} R) (e : ∀ v m, R v m ↔ R' v m) : Repd.{u} R' := by
  obtain rfl : R = R' := funext fun v => funext fun m => propext (e v m); exact h

/-- **Primitive recursive functions.** -/
theorem repd_primrec {n : ℕ} {f : List.Vector ℕ n → ℕ} (h : Nat.Primrec' f) : Repd.{u} fun v m => m = f v := by
  induction h with
  | zero => exact repd_zero
  | succ => exact repd_succ
  | get i => exact repd_get i
  | comp g _ _ h1 h2 =>
    refine (repd_comp h1 h2).congr fun v m => ⟨fun ⟨w, h, e⟩ => ?_, fun e => ⟨_, fun i => List.Vector.get_ofFn _ _, e⟩⟩
    rw [e]; exact congrArg _ (List.Vector.ext fun i => by rw [h i, List.Vector.get_ofFn])
  | prec _ _ h1 h2 => exact repd_prec h1 h2

theorem mem_mOfFn {n : ℕ} {g : Fin n → _root_.Part ℕ} {w : List.Vector ℕ n} : w ∈ List.Vector.mOfFn g ↔ ∀ i, w.get i ∈ g i := by
  induction n with
  | zero => simp only [List.Vector.mOfFn, Part.pure_eq_some, Part.mem_some_iff]
            exact ⟨fun _ i => i.elim0, fun _ => List.Vector.eq_nil _⟩
  | succ n ih =>
    simp only [List.Vector.mOfFn, Part.bind_eq_bind, Part.mem_bind_iff, Part.pure_eq_some, Part.mem_some_iff]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact Fin.cases (by simpa using ha) fun i => by simpa using ih.mp hb i
    · intro h
      refine ⟨w.head, by simpa using h 0, w.tail, ih.mpr fun i => (congrArg (· ∈ g i.succ) (List.Vector.get_tail_succ w i)).mpr (h i.succ), (List.Vector.cons_head_tail w).symm⟩

/-- **Partial recursive functions.** -/
theorem repd_partrec {n : ℕ} {f : List.Vector ℕ n →. ℕ} (h : Nat.Partrec' f) : Repd.{u} fun v m => m ∈ f v := by
  induction h with
  | prim h => exact (repd_primrec h).congr fun v m => by simp
  | comp g _ _ h1 h2 =>
    refine (repd_comp h1 h2).congr fun v m => ?_
    simp only [Part.bind_eq_bind, Part.mem_bind_iff, mem_mOfFn]
  | @rfind n f _ h =>
    have h' : Repd.{u} fun v m => m = f v := h.congr fun v m => by simp
    refine (repd_find h').congr fun v m => ?_
    simp [Nat.mem_rfind, eq_comm]

/-- **One formula for an r.e. set of numbers.** Membership and equality are enough: the formula does not depend on V. -/
theorem exists_fm {K : ℕ → Prop} (h : REPred K) : ∃ φ : Fm 2, ∀ n, (∀ V d, φ.Sat (ZV V) ![num.{u} n, d] → K n) ∧
    (K n → ∃ d : ZFSet.{u}, Hf d ∧ ∀ V, φ.Sat (ZV V) ![num n, d]) := by
  have c : Partrec fun v : List.Vector ℕ 1 => (Part.assert (K v.head) fun _ => Part.some ()).map fun _ => 0 :=
    (Partrec.comp (f := fun a => Part.assert (K a) fun _ => Part.some ()) h (Primrec.vector_head.to_comp)).map (Computable.const 0).to₂
  obtain ⟨Q, q⟩ := repd_partrec.{u} (Nat.Partrec'.of_part c)
  have b : Bd.{u+1} 2 fun S x => ∃ y, S.E y (x 1) ∧ Q S (fun _ => x 0) y (x 1) :=
    Bd.ex (Q := fun S x y => Q S (fun _ => x 0) y (x 1)) ⟨1, fun _ _ => rfl⟩
      (q.bd (fun _ => ⟨Fin.castSucc 0, fun _ _ => rfl⟩) .last ⟨Fin.castSucc 1, fun _ _ => rfl⟩)
  obtain ⟨φ, e⟩ := b
  have nn (n : ℕ) : nums.{u} (n ::ᵥ List.Vector.nil) = fun _ => num n := funext fun i => by
    rw [Subsingleton.elim i 0]; rfl
  refine ⟨φ, fun n => ⟨fun V d hd => ?_, fun k => ?_⟩⟩
  · obtain ⟨y, -, hy⟩ := (e _ _).mpr hd
    obtain ⟨m, hm, -⟩ := q.sound V (n ::ᵥ List.Vector.nil) y d (by rw [nn]; exact hy)
    simp only [Part.mem_map_iff, Part.mem_assert_iff] at hm
    obtain ⟨_, ⟨k, _⟩, _⟩ := hm
    exact k
  · obtain ⟨d, hd, k⟩ := q.full (n ::ᵥ List.Vector.nil) 0 (by
      simp only [Part.mem_map_iff, Part.mem_assert_iff]
      exact ⟨(), ⟨k, Part.mem_some _⟩, trivial⟩)
    refine ⟨insert (num 0) d, .insert (hf_num 0) hd, fun V => (e _ _).mp ⟨num 0, mem_ins _ _, ?_⟩⟩
    have := q.mono V _ _ _ _ (sub_insert (num 0) d) (k V)
    rw [nn] at this; exact this

end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.exists_fm
