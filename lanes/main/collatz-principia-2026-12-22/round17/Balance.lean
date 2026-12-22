import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.List.Basic
import Mathlib.Data.Real.Basic

/-! Finite obstructions for the pure ternary return map of Principia Round 17. -/
namespace TernaryReturn

abbrev Word := List (Fin 3)

/-- Long division, with a final extra trit 2 when a carry remains. -/
def scan (c : Fin 2) : Word → Word
  | [] => if c = 0 then [] else [2]
  | d :: u =>
    let m := 3 * c.val + d.val
    ⟨m / 2, by omega⟩ :: scan ⟨m % 2, by omega⟩ u

/-- Round 17, equation (3). -/
def R : Word → Word
  | [] => []
  | d :: u =>
    if d = 0 then scan 1 u
    else scan 0 (scan (if d = 1 then 0 else 1) u)

def Descends {A : Type*} [LT A] (f : Word → A) : Prop :=
  ∀ w, w ≠ [] → f (R w) < f w

/-- A necessary condition on any rank with a monotone first slot. -/
theorem opposite {A : Type*} [Preorder A] {f : Word → A} (h : Descends f) :
    f [1,1,1,1] < f [0,1,1,1] ∧ f [0,0,0,1] < f [1,0,0,1] := by
  have a := h [0,1,1,1] (by decide)
  have b := h [2,0,2] (by decide)
  have c := h [0,2,2,2] (by decide)
  have d := h [2,2,2,2] (by decide)
  have e := h [1,0,0,1] (by decide)
  change f [2,0,2] < _ at a
  change f [0,2,2,2] < _ at b
  change f [2,2,2,2] < _ at c
  change f [1,1,1,1] < _ at d
  change f [0,0,0,1] < _ at e
  exact ⟨d.trans (c.trans (b.trans a)), e⟩

theorem no_mono_head {A B : Type*} [Preorder A] [LinearOrder B]
    (f : Word → A) (v : Fin 3 → B) (F : Word → B → A)
    (factor : ∀ (d : Fin 3) (u : Word), u.length = 3 → f (d :: u) = F u (v d))
    (mono : ∀ u, u.length = 3 → Monotone (F u)) : ¬ Descends f := by
  intro h
  obtain ⟨h1,h2⟩ := opposite h
  rcases le_total (v 0) (v 1) with a|a
  · rw [factor 1 _ rfl, factor 0 _ rfl] at h1
    exact h1.not_ge (mono _ rfl a)
  · rw [factor 0 _ rfl, factor 1 _ rfl] at h2
    exact h2.not_ge (mono _ rfl a)

structure Edge where
  src : Word
  dst : Word
  steps : ℕ
  weight : ℕ

def path (b : Word) : ℕ → Word → Bool
  | 0, a => a == b
  | j + 1, a => !a.isEmpty && path b j (R a)

def valid (k : ℕ) (e : Edge) : Bool :=
  e.src.length == k && e.dst.length == k && e.weight != 0 && e.steps != 0 &&
  path e.dst e.steps e.src

theorem path_lt {A : Type*} [Preorder A] {f : Word → A} (h : Descends f)
    {a b : Word} {t : ℕ} (ht : t ≠ 0) (hp : path b t a = true) : f b < f a := by
  induction t generalizing a with
  | zero => contradiction
  | succ n ih =>
    simp only [path, Bool.and_eq_true, Bool.not_eq_true'] at hp
    have step := h a (by intro H; simp [H] at hp)
    by_cases hn : n = 0
    · have he := hp.2
      rw [hn, path, beq_iff_eq] at he
      rw [← he]
      exact step
    · exact lt_trans (ih hn hp.2) step

/-- A histogram with implicit zeros after its last bin. -/
def bump (v : ℕ) : ℕ → List ℕ → List ℕ
  | 0, [] => [v]
  | 0, x :: xs => (v+x) :: xs
  | i+1, [] => 0 :: bump v i []
  | i+1, x :: xs => x :: bump v i xs

abbrev Key := Word → ℕ

def bins (side : Edge → Word) (p : Key) : List Edge → List ℕ
  | [] => []
  | e :: es => bump e.weight (p (side e)) (bins side p es)

def checkBins (es : List Edge) (ks : List Key) : Bool :=
  ks.all fun p => bins Edge.src p es == bins Edge.dst p es

variable {A : Type*} [AddCommMonoid A]

def value (a : ℕ → A) : List ℕ → A
  | [] => 0
  | v :: vs => v • a 0 + value (fun i => a (i+1)) vs

theorem value_bump (a : ℕ → A) (v i : ℕ) (xs : List ℕ) :
    value a (bump v i xs) = v • a i + value a xs := by
  induction i generalizing a xs with
  | zero =>
    cases xs <;> simp [bump, value, add_nsmul, add_assoc]
  | succ i ih =>
    cases xs <;> simp [bump, value, ih, add_left_comm]

def cost (side : Edge → Word) (f : Word → A) : List Edge → A
  | [] => 0
  | e :: es => e.weight • f (side e) + cost side f es

theorem cost_table (side : Edge → Word) (p : Key) (a : ℕ → A) (es : List Edge) :
    cost side (fun w => a (p w)) es = value a (bins side p es) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [cost, bins, value_bump, ih]

theorem cost_add (side : Edge → Word) (f g : Word → A) (es : List Edge) :
    cost side (fun w => f w + g w) es = cost side f es + cost side g es := by
  induction es with
  | nil => simp [cost]
  | cons e es ih => simp only [cost, ih, nsmul_add]; ac_rfl

/-- Arbitrary finite sums of tables on the listed observations. -/
inductive Score (ks : List Key) : (Word → A) → Prop where
  | const (x : A) : Score ks (fun _ => x)
  | table (p : Key) (hp : p ∈ ks) (a : ℕ → A) : Score ks (fun w => a (p w))
  | add {f g} : Score ks f → Score ks g → Score ks (fun w => f w + g w)

theorem cost_eq {ks : List Key} {es : List Edge} (hc : checkBins es ks = true)
    {f : Word → A} (hf : Score ks f) : cost Edge.src f es = cost Edge.dst f es := by
  unfold checkBins at hc
  induction hf with
  | const x =>
    clear hc
    induction es with
    | nil => rfl
    | cons e es ih => simp only [cost, ih]
  | table p hp a =>
    rw [cost_table, cost_table, beq_iff_eq.mp (List.all_eq_true.mp hc p hp)]
  | add _ _ ih1 ih2 => rw [cost_add, cost_add, ih1, ih2]

variable [LinearOrder A] [IsOrderedCancelAddMonoid A]

theorem strict_cost {f g : Word → A} {k : ℕ} (hf : Descends f)
    (hg : ∀ w : Word, w.length = k → f w = g w)
    {es : List Edge} (ne : es ≠ []) (ok : es.all (valid k) = true) :
    cost Edge.dst g es < cost Edge.src g es := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have he := ok.1
    simp only [valid, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at he
    obtain ⟨⟨⟨⟨ha,hb⟩,hw⟩,ht⟩,hp⟩ := he
    have step := path_lt hf ht hp
    rw [hg _ ha, hg _ hb] at step
    have z := nsmul_lt_nsmul_right hw step
    rw [cost, cost]
    by_cases hm : es = []
    · simpa [hm, cost] using z
    · exact add_lt_add z (ih hm ok.2)

/-- Only the endpoint length is constrained. Intermediate lengths are unrestricted. -/
theorem obstruction {ks : List Key} {es : List Edge} {k : ℕ}
    (ne : es ≠ []) (ok : es.all (valid k) = true) (hc : checkBins es ks = true)
    {f g : Word → A} (hg : Score ks g) (hfg : ∀ w : Word, w.length = k → f w = g w) :
    ¬ Descends f := by
  intro h
  exact (strict_cost h hfg ne ok).ne (cost_eq hc hg).symm

/-- One table can read any three distinct trits in increasing order. -/
def triples (k : ℕ) : List Key :=
  (List.range k).flatMap fun l => (List.range l).flatMap fun j =>
    (List.range j).map fun i w =>
      9 * (w.getD i 0).val + 3 * (w.getD j 0).val + (w.getD l 0).val

/-- The last two bits of each prefix, with the leading trit 1 implicit. -/
def registers (p : ℕ) : Word → List ℕ
  | [] => []
  | d :: u =>
    let q := (3*p + d.val) % 4
    q :: registers q u

def views (w : Word) : List ℕ := w.map Fin.val ++ registers 1 w

/-- Pairs may mix raw trits and two-bit registers. -/
def pairs (k : ℕ) : List Key :=
  (List.range (2*k)).flatMap fun j => (List.range j).map fun i w =>
    4 * (views w).getD i 0 + (views w).getD j 0

end TernaryReturn
