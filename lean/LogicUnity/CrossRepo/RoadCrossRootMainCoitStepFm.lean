import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitSet

/-!
# Bounded formulas of set theory with one predicate, and "function" inside a structure

`Str`: a structure (M, E, P) with a binary relation E, read as membership, and a predicate P. `Fm n`: the bounded formulas with n free
variables. Each quantifier runs over the E-members of a variable. `Bd Q`: the relation Q on all structures is given by one bounded formula.

`Str.Pr`, `Str.Vl`, `Str.Fn`: "p is the ordered pair of x and y", "f(x) = y", "f is a function with domain K", all said inside the structure.
`Str.Fn` is a bounded formula; `prZ`, `vlZ`, `fnZ`: in the universe of sets they have the usual meaning.
`Fm.dl`: a bounded formula is definable over each level.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-- A structure (M, E, P). -/
structure Str where
  M : Type v
  E : M → M → Prop
  P : M → Prop

/-- Bounded formulas. -/
inductive Fm : ℕ → Type
  | bot {n : ℕ} : Fm n
  | mem {n : ℕ} (i j : Fin n) : Fm n
  | eq {n : ℕ} (i j : Fin n) : Fm n
  | big {n : ℕ} (i : Fin n) : Fm n
  | imp {n : ℕ} (φ ψ : Fm n) : Fm n
  | all {n : ℕ} (j : Fin n) (φ : Fm (n+1)) : Fm n

/-- Truth in a structure. -/
def Fm.Sat (S : Str.{v}) : ∀ {n : ℕ}, Fm n → (Fin n → S.M) → Prop
  | _, .bot, _ => False
  | _, .mem i j, x => S.E (x i) (x j)
  | _, .eq i j, x => x i = x j
  | _, .big i, x => S.P (x i)
  | _, .imp φ ψ, x => φ.Sat S x → ψ.Sat S x
  | _, .all j φ, x => ∀ y, S.E y (x j) → φ.Sat S (Fin.snoc x y)

/-- Another tuple of variables. -/
def Fm.ren : ∀ {n k : ℕ}, (Fin n → Fin k) → Fm n → Fm k
  | _, _, _, .bot => .bot
  | _, _, ρ, .mem i j => .mem (ρ i) (ρ j)
  | _, _, ρ, .eq i j => .eq (ρ i) (ρ j)
  | _, _, ρ, .big i => .big (ρ i)
  | _, _, ρ, .imp φ ψ => .imp (φ.ren ρ) (ψ.ren ρ)
  | _, k, ρ, .all j φ => .all (ρ j) (φ.ren (Fin.snoc (fun i => (ρ i).castSucc) (Fin.last k) : Fin (_+1) → Fin (k+1)))

theorem Fm.sat_ren (S : Str.{v}) {n : ℕ} (φ : Fm n) : ∀ {k : ℕ} (ρ : Fin n → Fin k) (x : Fin k → S.M),
    (φ.ren ρ).Sat S x ↔ φ.Sat S (x ∘ ρ) := by
  induction φ with
  | bot => intros; exact Iff.rfl
  | mem i j => intros; exact Iff.rfl
  | eq i j => intros; exact Iff.rfl
  | big i => intros; exact Iff.rfl
  | imp φ ψ h h' => intro k ρ x; exact imp_congr (h ρ x) (h' ρ x)
  | all j φ h =>
    intro k ρ x
    refine forall_congr' fun y => imp_congr_right fun _ => (h _ _).trans (iff_of_eq (congrArg _ ?_))
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- **Given by one bounded formula in all structures.** -/
def Bd (n : ℕ) (Q : ∀ S : Str.{v}, (Fin n → S.M) → Prop) : Prop := ∃ φ : Fm n, ∀ S x, Q S x ↔ φ.Sat S x

/-- A variable. -/
def Vr (n : ℕ) (f : ∀ S : Str.{v}, (Fin n → S.M) → S.M) : Prop := ∃ i, ∀ S x, f S x = x i

section Closure
variable {n : ℕ} {Q R : ∀ S : Str.{v}, (Fin n → S.M) → Prop} {f g : ∀ S : Str.{v}, (Fin n → S.M) → S.M}

theorem Bd.congr (h : Bd n Q) (e : ∀ S x, R S x ↔ Q S x) : Bd n R := by
  obtain ⟨φ, k⟩ := h; exact ⟨φ, fun S x => (e S x).trans (k S x)⟩
theorem Bd.rename (h : Bd n Q) {k : ℕ} (ρ : Fin n → Fin k) : Bd k fun S x => Q S (x ∘ ρ) := by
  obtain ⟨φ, k⟩ := h; exact ⟨φ.ren ρ, fun S x => (k S _).trans (φ.sat_ren S ρ x).symm⟩
theorem Bd.sub (h : Bd n Q) {k : ℕ} {f : Fin n → ∀ S : Str.{v}, (Fin k → S.M) → S.M} (hf : ∀ i, Vr k (f i)) :
    Bd k fun S x => Q S fun i => f i S x := by
  choose ρ e using hf
  exact (h.rename ρ).congr fun S x => iff_of_eq (congrArg _ (funext fun i => e i S x))
theorem Bd.sub_snoc {Q : ∀ S : Str.{v}, (Fin (n+1) → S.M) → Prop} (h : Bd (n+1) Q) {k : ℕ} {f : Fin n → ∀ S : Str.{v}, (Fin k → S.M) → S.M}
    (hf : ∀ i, Vr k (f i)) {g : ∀ S : Str.{v}, (Fin k → S.M) → S.M} (hg : Vr k g) :
    Bd k fun S x => Q S (Fin.snoc (fun i => f i S x) (g S x)) := by
  choose ρ e using hf
  obtain ⟨j, hj⟩ := hg
  refine (h.rename (Fin.snoc ρ j)).congr fun S x => iff_of_eq (congrArg _ (funext fun i => ?_))
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last, Function.comp_apply, hj]
  · simp only [Fin.snoc_castSucc, Function.comp_apply, e]
theorem Bd.false : Bd.{v} n fun _ _ => False := ⟨.bot, fun _ _ => Iff.rfl⟩
theorem Bd.mem (hf : Vr n f) (hg : Vr n g) : Bd n fun S x => S.E (f S x) (g S x) := by
  obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg
  exact ⟨.mem i j, fun S x => by simp only [hi, hj]; exact Iff.rfl⟩
theorem Bd.eq (hf : Vr n f) (hg : Vr n g) : Bd n fun S x => f S x = g S x := by
  obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg
  exact ⟨.eq i j, fun S x => by simp only [hi, hj]; exact Iff.rfl⟩
theorem Bd.big (hf : Vr n f) : Bd n fun S x => S.P (f S x) := by
  obtain ⟨i, hi⟩ := hf
  exact ⟨.big i, fun S x => by simp only [hi]; exact Iff.rfl⟩
theorem Bd.imp (h : Bd n Q) (k : Bd n R) : Bd n fun S x => Q S x → R S x := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, k⟩ := k
  exact ⟨.imp φ ψ, fun S x => imp_congr (h S x) (k S x)⟩
theorem Bd.not (h : Bd n Q) : Bd n fun S x => ¬ Q S x := h.imp .false
theorem Bd.and (h : Bd n Q) (k : Bd n R) : Bd n fun S x => Q S x ∧ R S x := (h.imp k.not).not.congr fun _ _ => by tauto
theorem Bd.or (h : Bd n Q) (k : Bd n R) : Bd n fun S x => Q S x ∨ R S x := (h.not.imp k).congr fun _ _ => by tauto
theorem Bd.iff (h : Bd n Q) (k : Bd n R) : Bd n fun S x => (Q S x ↔ R S x) :=
  ((h.imp k).and (k.imp h)).congr fun _ _ => by tauto
theorem Bd.all {Q : ∀ S : Str.{v}, (Fin n → S.M) → S.M → Prop} (hf : Vr n f)
    (h : Bd (n+1) fun S x => Q S (Fin.init x) (x (Fin.last n))) : Bd n fun S x => ∀ y, S.E y (f S x) → Q S x y := by
  obtain ⟨j, hj⟩ := hf; obtain ⟨φ, k⟩ := h
  refine ⟨.all j φ, fun S x => ?_⟩
  simp only [hj]
  refine forall_congr' fun y => imp_congr_right fun _ => ?_
  have := k S (Fin.snoc x y)
  simpa only [Fin.init_snoc, Fin.snoc_last] using this
theorem Bd.ex {Q : ∀ S : Str.{v}, (Fin n → S.M) → S.M → Prop} (hf : Vr n f)
    (h : Bd (n+1) fun S x => Q S (Fin.init x) (x (Fin.last n))) : Bd n fun S x => ∃ y, S.E y (f S x) ∧ Q S x y :=
  (Bd.all (Q := fun S x y => ¬ Q S x y) hf h.not).not.congr fun _ _ => by simp
end Closure

/-- Proves that a relation is given by a bounded formula. -/
macro "bdf" : tactic => `(tactic| repeat' first
  | assumption
  | with_reducible exact Bd.false
  | with_reducible apply Bd.iff
  | with_reducible apply Bd.and
  | with_reducible apply Bd.or
  | with_reducible apply Bd.not
  | with_reducible apply Bd.all
  | with_reducible apply Bd.ex
  | with_reducible apply Bd.imp
  | with_reducible apply Bd.eq
  | with_reducible apply Bd.mem
  | with_reducible apply Bd.big
  | exact ⟨_, fun _ _ => rfl⟩)

/-! ### Functions inside a structure -/

namespace Str
variable (S : Str.{v})

/-- **p is the ordered pair {{x}, {x, y}}**, inside S. -/
def Pr (p x y : S.M) : Prop := ∃ a, S.E a p ∧ ∃ b, S.E b p ∧ (∀ z, S.E z p → z = a ∨ z = b) ∧
  (S.E x a ∧ ∀ z, S.E z a → z = x) ∧ S.E x b ∧ S.E y b ∧ ∀ z, S.E z b → z = x ∨ z = y

/-- **f(x) = y**, inside S: some element of f is the pair of x and y. -/
def Vl (f x y : S.M) : Prop := ∃ p, S.E p f ∧ S.Pr p x y

/-- The same with bounded quantifiers only. -/
def Vb (f x : S.M) (R : S.M → Prop) : Prop := ∃ p, S.E p f ∧ ∃ b, S.E b p ∧ ∃ y, S.E y b ∧ S.Pr p x y ∧ R y

variable {S} in
theorem vb_iff {f x : S.M} {R : S.M → Prop} : S.Vb f x R ↔ ∃ y, S.Vl f x y ∧ R y := by
  constructor
  · rintro ⟨p, hp, _, _, y, _, k, r⟩; exact ⟨y, ⟨p, hp, k⟩, r⟩
  · rintro ⟨y, ⟨p, hp, k⟩, r⟩
    obtain ⟨a, ha, b, hb, _, _, _, hy, _⟩ := id k
    exact ⟨p, hp, b, hb, y, hy, k, r⟩

/-- **f is a function with domain K**, inside S: f has exactly one value at each member of K, and all members of f are pairs of a member of K
and a value. -/
def Fn (f K : S.M) : Prop := (∀ x, S.E x K → ∃ y, S.Vl f x y ∧ ∀ y', S.Vl f x y' → y' = y) ∧
  ∀ p, S.E p f → ∃ x, S.E x K ∧ ∃ y, S.Pr p x y

end Str

theorem bd_pr {n : ℕ} {f g h : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (hf : Vr n f) (hg : Vr n g) (hh : Vr n h) :
    Bd n fun S x => S.Pr (f S x) (g S x) (h S x) := by
  obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg; obtain ⟨k, hk⟩ := hh
  have : Bd.{v} 3 fun S x => S.Pr (x 0) (x 1) (x 2) := by unfold Str.Pr; bdf
  exact (this.rename ![i, j, k]).congr fun S x => by rw [hi, hj, hk]; exact Iff.rfl

theorem bd_vb {n : ℕ} {f g : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (hf : Vr n f) (hg : Vr n g) {R : ∀ S : Str.{v}, (Fin n → S.M) → S.M → Prop}
    (hR : Bd (n+3) fun S x => R S (Fin.init (Fin.init (Fin.init x))) (x (Fin.last _))) :
    Bd n fun S x => S.Vb (f S x) (g S x) (R S x) := by
  obtain ⟨j, hj⟩ := id hg
  unfold Str.Vb
  refine Bd.ex hf (Bd.ex ⟨_, fun _ _ => rfl⟩ (Bd.ex ⟨_, fun _ _ => rfl⟩ (Bd.and (bd_pr ⟨(Fin.last n).castSucc.castSucc, fun _ _ => rfl⟩
    ⟨j.castSucc.castSucc.castSucc, fun S x => hj S _⟩ ⟨_, fun _ _ => rfl⟩) hR)))

theorem bd_fn : Bd.{v} 2 fun S x => S.Fn (x 0) (x 1) := by
  have h1 : Bd.{v} 2 fun S x => ∀ a, S.E a (x 1) → S.Vb (x 0) a fun y => ∀ p, S.E p (x 0) → ∀ b, S.E b p → ∀ y', S.E y' b →
      S.Pr p a y' → y' = y := by
    refine Bd.all ⟨_, fun _ _ => rfl⟩ (bd_vb ⟨0, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ?_)
    refine Bd.all ⟨0, fun _ _ => rfl⟩ (Bd.all ⟨_, fun _ _ => rfl⟩ (Bd.all ⟨_, fun _ _ => rfl⟩ (Bd.imp (bd_pr ⟨6, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩
      ⟨8, fun _ _ => rfl⟩) (Bd.eq ⟨8, fun _ _ => rfl⟩ ⟨5, fun _ _ => rfl⟩))))
  have h2 : Bd.{v} 2 fun S x => ∀ p, S.E p (x 0) → ∃ a, S.E a (x 1) ∧ ∃ b, S.E b p ∧ ∃ y, S.E y b ∧ S.Pr p a y :=
    Bd.all ⟨0, fun _ _ => rfl⟩ (Bd.ex ⟨1, fun _ _ => rfl⟩ (Bd.ex ⟨2, fun _ _ => rfl⟩ (Bd.ex ⟨4, fun _ _ => rfl⟩
      (bd_pr ⟨2, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨5, fun _ _ => rfl⟩))))
  have pb (S : Str.{v}) {p x y : S.M} (k : S.Pr p x y) : ∃ b, S.E b p ∧ S.E y b := by
    obtain ⟨a, _, b, hb, _, _, _, hy, _⟩ := k; exact ⟨b, hb, hy⟩
  refine (h1.and h2).congr fun S x => and_congr ?_ ?_
  · refine forall_congr' fun a => imp_congr_right fun _ => ?_
    rw [Str.vb_iff]
    refine exists_congr fun y => and_congr_right fun _ => ⟨fun k p hp b _ y' _ q => k y' ⟨p, hp, q⟩, fun k y' ⟨p, hp, q⟩ => ?_⟩
    obtain ⟨b, hb, hy⟩ := pb S q
    exact k p hp b hb y' hy q
  · refine forall_congr' fun p => imp_congr_right fun _ => exists_congr fun a => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨y, q⟩; obtain ⟨b, hb, hy⟩ := pb S q; exact ⟨b, hb, y, hy, q⟩
    · rintro ⟨_, _, y, _, q⟩; exact ⟨y, q⟩

/-! ### The universe of sets -/

/-- The sets, with membership and the predicate V. -/
def ZV (V : Set ZFSet.{u}) : Str.{u+1} := ⟨ZFSet.{u}, fun x y => x ∈ y, fun x => x ∈ V⟩

section Universe
variable {V : Set ZFSet.{u}}

theorem prZ {p x y : ZFSet.{u}} : (ZV V).Pr p x y ↔ p = ZFSet.pair x y := by
  constructor
  · rintro ⟨a, ha, b, hb, h1, ⟨h2, h3⟩, h4, h5, h6⟩
    have ea : @Eq ZFSet.{u} a {x} := by ext z; rw [ZFSet.mem_singleton]; exact ⟨h3 z, fun e => e ▸ h2⟩
    have eb : @Eq ZFSet.{u} b {x, y} := by
      ext z; rw [ZFSet.mem_pair]; exact ⟨h6 z, fun e => by rcases e with rfl | rfl <;> assumption⟩
    ext z
    rw [ZFSet.pair, ZFSet.mem_pair, ← ea, ← eb]
    exact ⟨h1 z, fun e => by rcases e with rfl | rfl <;> assumption⟩
  · rintro rfl
    refine ⟨({x} : ZFSet.{u}), ?_, ({x, y} : ZFSet.{u}), ?_, fun z hz => ?_, ⟨?_, fun z hz => ?_⟩, ?_, ?_, fun z hz => ?_⟩
    · change _ ∈ ZFSet.pair x y; rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl
    · change _ ∈ ZFSet.pair x y; rw [ZFSet.pair, ZFSet.mem_pair]; exact .inr rfl
    · change _ ∈ ZFSet.pair x y at hz; rwa [ZFSet.pair, ZFSet.mem_pair] at hz
    · exact ZFSet.mem_singleton.mpr rfl
    · exact ZFSet.mem_singleton.mp hz
    · exact ZFSet.mem_pair.mpr (.inl rfl)
    · exact ZFSet.mem_pair.mpr (.inr rfl)
    · exact ZFSet.mem_pair.mp hz

theorem vlZ {f x y : ZFSet.{u}} : (ZV V).Vl f x y ↔ ZFSet.pair x y ∈ f :=
  ⟨fun ⟨_, hp, k⟩ => prZ.mp k ▸ hp, fun h => ⟨_, h, prZ.mpr rfl⟩⟩

theorem fnZ {f K : ZFSet.{u}} : (ZV V).Fn f K ↔ (∀ x ∈ K, ∃! y, ZFSet.pair x y ∈ f) ∧ ∀ p ∈ f, ∃ x ∈ K, ∃ y, p = ZFSet.pair x y := by
  refine and_congr ?_ ?_
  · refine forall_congr' fun x => imp_congr_right fun _ => exists_congr fun y => and_congr vlZ ?_
    exact forall_congr' fun y' => imp_congr_left vlZ
  · exact forall_congr' fun _ => imp_congr_right fun _ => exists_congr fun x => and_congr_right fun _ => exists_congr fun y => prZ

/-- **Bounded formulas are definable over each level.** -/
theorem Fm.dl (b : Ordinal.{u}) {n : ℕ} (φ : Fm n) : Dl V (Lev V b) n fun x => φ.Sat (ZV V) fun i => (x i).1 := by
  have t := lev_transitive (V := V) b
  induction φ with
  | bot => exact Df.false
  | mem i j => exact Dl.mem i j
  | eq i j => exact Dl.eq i j
  | big i => exact Dl.big i
  | imp φ ψ h h' => exact h.imp h'
  | @all n j φ h =>
    refine (Df.all (Q := fun (x : Fin n → Lev V b) (y : Lev V b) => y.1 ∈ (x j).1 → φ.Sat (ZV V) (Fin.snoc (fun i => (x i).1) y.1))
      (Df.imp (Dl.mem (Fin.last n) j.castSucc) (h.congr fun x => iff_of_eq (congrArg _ ?_)))).congr fun x => ?_
    · funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]; rfl
    · exact ⟨fun k y hy => k y.1 hy, fun k y hy => k ⟨y, t _ (x j).2 _ hy⟩ hy⟩

theorem Bd.dl {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin n → S.M) → Prop} (h : Bd n Q) (b : Ordinal.{u}) :
    Dl V (Lev V b) n fun x => Q (ZV V) fun i => (x i).1 := by
  obtain ⟨φ, e⟩ := h
  exact (φ.dl b).congr fun x => e _ _

end Universe
end LogicUnity.CrossRepo.MainCoitPart
