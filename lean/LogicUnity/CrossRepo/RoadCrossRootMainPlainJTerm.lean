import LogicUnity.CrossRepo.RoadCrossRootMainPlainJ
import LogicUnity.CrossRepo.RoadCrossRootMainPlainMeasProof

/-!
# Terms for the rudimentary functions

`Tm`: terms for functions of one set, with constants. `val V t s`: the value at s. `rudcl_iff`: **rud_V(U ∪ {U}) is the set of the values of the terms with constants in U ∪ {U}.**
`rud_trans`: if U is transitive, so is this closure.
-/

namespace LogicUnity.CrossRepo.PlainMeas.Jh
open Ordinal

set_option autoImplicit false

universe u

/-! ### Terms -/

inductive Op
  | id | fst | snd | upr | dif | cap

inductive Tm : Type (u+1)
  | con (a : ZFSet.{u})
  | op (k : Op)
  | cmp (t s : Tm)
  | frk (t s : Tm)
  | uni (t : Tm)

open Classical in
/-- The first part of a pair, ∅ for other sets. -/
noncomputable def p1 (s : ZFSet.{u}) : ZFSet.{u} := if h : ∃ a b, s = ZFSet.pair a b then h.choose else ∅
open Classical in
/-- The second part of a pair, ∅ for other sets. -/
noncomputable def p2 (s : ZFSet.{u}) : ZFSet.{u} := if h : ∃ a b, s = ZFSet.pair a b then h.choose_spec.choose else ∅

theorem p1_pair (a b : ZFSet.{u}) : p1 (ZFSet.pair a b) = a := by
  have h : ∃ a' b', ZFSet.pair a b = ZFSet.pair a' b' := ⟨a, b, rfl⟩
  rw [p1, dif_pos h]; exact (ZFSet.pair_inj.mp h.choose_spec.choose_spec).1.symm
theorem p2_pair (a b : ZFSet.{u}) : p2 (ZFSet.pair a b) = b := by
  have h : ∃ a' b', ZFSet.pair a b = ZFSet.pair a' b' := ⟨a, b, rfl⟩
  rw [p2, dif_pos h]; exact (ZFSet.pair_inj.mp h.choose_spec.choose_spec).2.symm
theorem p1_not {s : ZFSet.{u}} (h : ¬ ∃ a b, s = ZFSet.pair a b) : p1 s = ∅ := dif_neg h
theorem p2_not {s : ZFSet.{u}} (h : ¬ ∃ a b, s = ZFSet.pair a b) : p2 s = ∅ := dif_neg h

/-- The union of g(y) over y ∈ x. -/
noncomputable def big (x : ZFSet.{u}) (g : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} := (ZFSet.range fun y : {y : ZFSet.{u} // y ∈ x} => g y.1).sUnion

theorem mem_big {x z : ZFSet.{u}} {g : ZFSet.{u} → ZFSet.{u}} : z ∈ big x g ↔ ∃ y ∈ x, z ∈ g y := by
  simp only [big, ZFSet.mem_sUnion, ZFSet.mem_range, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨w, ⟨y, hy, rfl⟩, h⟩; exact ⟨y, hy, h⟩
  · rintro ⟨y, hy, h⟩; exact ⟨_, ⟨y, hy, rfl⟩, h⟩

variable (V : Set ZFSet.{u})

noncomputable def opv : Op → ZFSet.{u} → ZFSet.{u}
  | .id, s => s
  | .fst, s => p1 s
  | .snd, s => p2 s
  | .upr, s => {p1 s, p2 s}
  | .dif, s => p1 s \ p2 s
  | .cap, s => ZFSet.sep (fun z => z ∈ V) s

/-- **The value of a term.** -/
noncomputable def val : Tm.{u} → ZFSet.{u} → ZFSet.{u}
  | .con a, _ => a
  | .op k, s => opv V k s
  | .cmp t t', s => val t (val t' s)
  | .frk t t', s => ZFSet.pair (val t s) (val t' s)
  | .uni t, s => big (p1 s) fun y => val t (ZFSet.pair y (p2 s))

/-- All constants have the property P. -/
def Cst (P : ZFSet.{u} → Prop) : Tm.{u} → Prop
  | .con a => P a
  | .op _ => True
  | .cmp t t' => Cst P t ∧ Cst P t'
  | .frk t t' => Cst P t ∧ Cst P t'
  | .uni t => Cst P t

theorem Cst.mono {P Q : ZFSet.{u} → Prop} (h : ∀ a, P a → Q a) {t : Tm.{u}} (k : Cst P t) : Cst Q t := by
  induction t with
  | con a => exact h a k
  | op _ => trivial
  | cmp _ _ i j => exact ⟨i k.1, j k.2⟩
  | frk _ _ i j => exact ⟨i k.1, j k.2⟩
  | uni _ i => exact i k

/-- The values of the terms with constants in u ∪ {u}. -/
def FR (u : ZFSet.{u}) : Set ZFSet.{u} := {y | ∃ t, Cst (fun a => a ∈ u ∨ a = u) t ∧ y = val V t ∅}

/-! ### From rudimentary functions to terms -/

/-- A tuple as one set. -/
noncomputable def tup : ∀ {k : ℕ}, (Fin k → ZFSet.{u}) → ZFSet.{u}
  | 0, _ => ∅
  | _+1, x => ZFSet.pair (x 0) (tup (Fin.tail x))

def prj : ℕ → Tm.{u}
  | 0 => .op .fst
  | n+1 => .cmp (prj n) (.op .snd)

variable {V}

theorem val_prj : ∀ {k : ℕ} (i : Fin k) (x : Fin k → ZFSet.{u}), val V (prj i.1) (tup x) = x i
  | _+1, ⟨0, _⟩, x => p1_pair _ _
  | _+1, ⟨n+1, h⟩, x => by
    have := val_prj ⟨n, Nat.lt_of_succ_lt_succ h⟩ (Fin.tail x)
    change val V (prj n) (p2 (ZFSet.pair _ _)) = _
    rw [p2_pair]; exact this

theorem cst_prj {P : ZFSet.{u} → Prop} : ∀ n, Cst P (prj n)
  | 0 => trivial
  | n+1 => ⟨cst_prj n, trivial⟩

/-- The empty set as a term. -/
def tz : Tm.{u} := .cmp (.op .dif) (.frk (.op .id) (.op .id))
theorem sdiff_self' (x : ZFSet.{u}) : x \ x = ∅ := by ext z; simp
theorem val_tz (s : ZFSet.{u}) : val V tz s = ∅ := by
  change p1 (ZFSet.pair s s) \ p2 (ZFSet.pair s s) = ∅
  rw [p1_pair, p2_pair, sdiff_self']

def ttup : ∀ {k : ℕ}, (Fin k → Tm.{u}) → Tm.{u}
  | 0, _ => tz
  | _+1, t => .frk (t 0) (ttup (Fin.tail t))
theorem val_ttup (s : ZFSet.{u}) : ∀ {k : ℕ} (t : Fin k → Tm.{u}), val V (ttup t) s = tup fun i => val V (t i) s
  | 0, _ => val_tz s
  | _+1, t => by
    change ZFSet.pair _ (val V (ttup _) s) = ZFSet.pair _ _
    rw [val_ttup s (Fin.tail t)]; rfl
theorem cst_ttup {P : ZFSet.{u} → Prop} : ∀ {k : ℕ} (t : Fin k → Tm.{u}), (∀ i, Cst P (t i)) → Cst P (ttup t)
  | 0, _, _ => ⟨trivial, trivial, trivial⟩
  | _+1, t, h => ⟨h 0, cst_ttup (Fin.tail t) fun i => h i.succ⟩

theorem rud_term {k : ℕ} {f : (Fin k → ZFSet.{u}) → ZFSet.{u}} (h : Rud V f) : ∃ t : Tm.{u}, (∀ P, Cst P t) ∧ ∀ x, val V t (tup x) = f x := by
  induction h with
  | proj i => exact ⟨prj i.1, fun P => cst_prj _, val_prj i⟩
  | diff i j =>
    refine ⟨.cmp (.op .dif) (.frk (prj i.1) (prj j.1)), fun P => ⟨trivial, cst_prj _, cst_prj _⟩, fun x => ?_⟩
    change p1 (ZFSet.pair _ _) \ p2 (ZFSet.pair _ _) = _
    rw [p1_pair, p2_pair, val_prj, val_prj]
  | pair i j =>
    refine ⟨.cmp (.op .upr) (.frk (prj i.1) (prj j.1)), fun P => ⟨trivial, cst_prj _, cst_prj _⟩, fun x => ?_⟩
    change {p1 (ZFSet.pair _ _), p2 (ZFSet.pair _ _)} = _
    rw [p1_pair, p2_pair, val_prj, val_prj]
  | comp _ _ ih ih' =>
    obtain ⟨t, c, e⟩ := ih
    choose t' c' e' using ih'
    refine ⟨.cmp t (ttup t'), fun P => ⟨c P, cst_ttup _ fun i => c' i P⟩, fun x => ?_⟩
    change val V t (val V (ttup t') _) = _
    rw [val_ttup, e]; congr 1; funext i; exact e' i x
  | union _ ih =>
    obtain ⟨t, c, e⟩ := ih
    refine ⟨.uni t, fun P => c P, fun x => ?_⟩
    change big (p1 (ZFSet.pair (x 0) (tup (Fin.tail x)))) (fun y => val V t (ZFSet.pair y (p2 (ZFSet.pair (x 0) (tup (Fin.tail x)))))) = _
    rw [p1_pair, p2_pair]
    have : (fun y => val V t (ZFSet.pair y (tup (Fin.tail x)))) = fun y => _ := funext fun y => e (Fin.cons y (Fin.tail x))
    rw [this]; rfl
  | inter => exact ⟨.cmp (.op .cap) (.op .fst), fun P => ⟨trivial, trivial⟩, fun x => by
      change ZFSet.sep _ (p1 (ZFSet.pair (x 0) _)) = _
      rw [p1_pair]⟩

/-! ### From terms to rudimentary functions -/

theorem rcast {k : ℕ} {f g : (Fin k → ZFSet.{u}) → ZFSet.{u}} (h : Rud V f) (e : ∀ x, g x = f x) : Rud V g := (funext e : g = f) ▸ h
theorem r_re {k l : ℕ} {f : (Fin k → ZFSet.{u}) → ZFSet.{u}} (h : Rud V f) (ρ : Fin k → Fin l) : Rud V fun x : Fin l → ZFSet.{u} => f fun i => x (ρ i) :=
  Rud.comp h fun i => Rud.proj (ρ i)
theorem r_c2 {k : ℕ} {h : (Fin 2 → ZFSet.{u}) → ZFSet.{u}} {f g : (Fin k → ZFSet.{u}) → ZFSet.{u}} (hh : Rud V h) (hf : Rud V f) (hg : Rud V g) :
    Rud V fun x => h ![f x, g x] :=
  rcast (Rud.comp (g := ![f, g]) hh (Fin.forall_fin_two.mpr ⟨hf, hg⟩)) fun x => by
    congr 1; funext i; revert i; exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

section Clos
variable {k : ℕ} {f g h : (Fin k → ZFSet.{u}) → ZFSet.{u}}
theorem r_diff (hf : Rud V f) (hg : Rud V g) : Rud V fun x => f x \ g x := r_c2 (h := fun x => x 0 \ x 1) (Rud.diff 0 1) hf hg
theorem r_upr (hf : Rud V f) (hg : Rud V g) : Rud V fun x => ({f x, g x} : ZFSet.{u}) := r_c2 (h := fun x => {x 0, x 1}) (Rud.pair 0 1) hf hg
theorem r_sing (hf : Rud V f) : Rud V fun x => ({f x} : ZFSet.{u}) := rcast (r_upr hf hf) fun x => by ext z; simp
theorem r_pair (hf : Rud V f) (hg : Rud V g) : Rud V fun x => ZFSet.pair (f x) (g x) := r_upr (r_sing hf) (r_upr hf hg)
theorem r_cap (hf : Rud V f) : Rud V fun x => ZFSet.sep (fun z => z ∈ V) (f x) := Rud.comp (g := fun _ : Fin 1 => f) Rud.inter fun _ => hf
theorem r_big {G : (Fin (k+1) → ZFSet.{u}) → ZFSet.{u}} (hf : Rud V f) (hG : Rud V G) : Rud V fun x => big (f x) fun y => G (Fin.cons y x) := by
  refine rcast (Rud.comp (g := (Fin.cons f fun i x => x i : Fin (k+1) → (Fin k → ZFSet.{u}) → ZFSet.{u})) (Rud.union hG) (Fin.cases hf fun i => Rud.proj i)) fun x => ?_
  rfl
theorem r_uni (hf : Rud V f) : Rud V fun x => (f x).sUnion :=
  rcast (r_big hf (Rud.proj 0)) fun x => by ext z; rw [mem_big, ZFSet.mem_sUnion]; exact Iff.rfl
theorem r_tail (hf : Rud V f) : Rud V fun x : Fin (k+1) → ZFSet.{u} => f (Fin.tail x) := r_re hf Fin.succ

open Classical in
theorem r_ife (hf : Rud V f) (hg : Rud V g) (hh : Rud V h) : Rud V fun x => if f x = g x then h x else ∅ :=
  rcast (r_big (r_diff (r_sing hf) (r_diff (r_sing hf) (r_sing hg))) (r_tail hh)) fun x => by
    ext z
    rw [mem_big]
    have e (y : ZFSet.{u}) : Fin.tail (Fin.cons y x : Fin (k+1) → ZFSet.{u}) = x := Fin.tail_cons _ _
    simp only [e, ZFSet.mem_sdiff, ZFSet.mem_singleton]
    split_ifs with c
    · exact ⟨fun hz => ⟨f x, ⟨rfl, fun k => k.2 c⟩, hz⟩, fun ⟨_, _, hz⟩ => hz⟩
    · exact ⟨fun hz => absurd hz (ZFSet.notMem_empty z), fun ⟨y, ⟨e, k⟩, _⟩ => absurd ⟨e, fun e' => c (e.symm.trans e')⟩ k⟩
end Clos

theorem parts (a b : ZFSet.{u}) : a ∈ (ZFSet.pair a b).sUnion ∧ b ∈ (ZFSet.pair a b).sUnion := by
  constructor <;> exact ZFSet.mem_sUnion.mpr ⟨{a, b}, by simp [ZFSet.pair], by simp⟩

open Classical in
theorem p1_eq (s : ZFSet.{u}) : p1 s = big s.sUnion fun a => big s.sUnion fun b => if s = ZFSet.pair a b then a else ∅ := by
  ext z
  simp only [mem_big]
  by_cases h : ∃ a b, s = ZFSet.pair a b
  · obtain ⟨a, b, rfl⟩ := h
    rw [p1_pair]
    refine ⟨fun hz => ⟨a, (parts a b).1, b, (parts a b).2, by rw [if_pos rfl]; exact hz⟩, fun ⟨a', _, b', _, hz⟩ => ?_⟩
    split_ifs at hz with c
    · rw [(ZFSet.pair_inj.mp c).1]; exact hz
    · exact absurd hz (ZFSet.notMem_empty z)
  · rw [p1_not h]
    refine ⟨fun hz => absurd hz (ZFSet.notMem_empty z), fun ⟨a', _, b', _, hz⟩ => ?_⟩
    rw [if_neg fun c => h ⟨_, _, c⟩] at hz; exact hz
open Classical in
theorem p2_eq (s : ZFSet.{u}) : p2 s = big s.sUnion fun a => big s.sUnion fun b => if s = ZFSet.pair a b then b else ∅ := by
  ext z
  simp only [mem_big]
  by_cases h : ∃ a b, s = ZFSet.pair a b
  · obtain ⟨a, b, rfl⟩ := h
    rw [p2_pair]
    refine ⟨fun hz => ⟨a, (parts a b).1, b, (parts a b).2, by rw [if_pos rfl]; exact hz⟩, fun ⟨a', _, b', _, hz⟩ => ?_⟩
    split_ifs at hz with c
    · rw [(ZFSet.pair_inj.mp c).2]; exact hz
    · exact absurd hz (ZFSet.notMem_empty z)
  · rw [p2_not h]
    refine ⟨fun hz => absurd hz (ZFSet.notMem_empty z), fun ⟨a', _, b', _, hz⟩ => ?_⟩
    rw [if_neg fun c => h ⟨_, _, c⟩] at hz; exact hz

section Parts
variable {k : ℕ} {f g h : (Fin k → ZFSet.{u}) → ZFSet.{u}}
theorem r_p1 (hf : Rud V f) : Rud V fun x => p1 (f x) := by
  classical
  exact rcast (r_big (r_uni hf) (r_big (r_tail (r_uni hf)) (r_ife (r_tail (r_tail hf)) (r_pair (Rud.proj 1) (Rud.proj 0)) (Rud.proj 1)))) fun x => p1_eq _
theorem r_p2 (hf : Rud V f) : Rud V fun x => p2 (f x) := by
  classical
  exact rcast (r_big (r_uni hf) (r_big (r_tail (r_uni hf)) (r_ife (r_tail (r_tail hf)) (r_pair (Rud.proj 1) (Rud.proj 0)) (Rud.proj 0)))) fun x => p2_eq _
theorem r_op (o : Op) (hf : Rud V f) : Rud V fun x => opv V o (f x) := by
  cases o with
  | id => exact hf
  | fst => exact r_p1 hf
  | snd => exact r_p2 hf
  | upr => exact r_upr (r_p1 hf) (r_p2 hf)
  | dif => exact r_diff (r_p1 hf) (r_p2 hf)
  | cap => exact r_cap hf
end Parts

/-- The term with its constants as further variables. -/
theorem term_rud {P : ZFSet.{u} → Prop} {t : Tm.{u}} (h : Cst P t) : ∃ (k : ℕ) (x : Fin k → ZFSet.{u}) (f : (Fin (k+1) → ZFSet.{u}) → ZFSet.{u}), (∀ i, P (x i)) ∧
    Rud V f ∧ ∀ s, val V t s = f (Fin.cons s x) := by
  -- two lists of constants
  have two {k l : ℕ} (x : Fin k → ZFSet.{u}) (y : Fin l → ZFSet.{u}) (hx : ∀ i, P (x i)) (hy : ∀ i, P (y i)) :
      ∃ (z : Fin (k+l) → ZFSet.{u}) (ρ : Fin (k+1) → Fin (k+l+1)) (σ : Fin (l+1) → Fin (k+l+1)), (∀ i, P (z i)) ∧ ∀ s : ZFSet.{u},
        (fun i => (Fin.cons s z : Fin (k+l+1) → ZFSet.{u}) (ρ i)) = Fin.cons s x ∧ (fun i => (Fin.cons s z : Fin (k+l+1) → ZFSet.{u}) (σ i)) = Fin.cons s y := by
    refine ⟨Fin.append x y, Fin.cons 0 fun i => (Fin.castAdd l i).succ, Fin.cons 0 fun i => (Fin.natAdd k i).succ, fun i => ?_, fun s => ⟨?_, ?_⟩⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hx, hy]
    · funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
    · funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
  induction t with
  | con a => exact ⟨1, fun _ => a, fun x => x 1, fun _ => h, Rud.proj 1, fun s => rfl⟩
  | op o => exact ⟨0, Fin.elim0, fun x => opv V o (x 0), fun i => i.elim0, r_op o (Rud.proj 0), fun s => rfl⟩
  | cmp t t' ih ih' =>
    obtain ⟨k, x, f, hx, hf, e⟩ := ih h.1
    obtain ⟨l, y, g, hy, hg, e'⟩ := ih' h.2
    obtain ⟨z, ρ, σ, hz, c⟩ := two x y hx hy
    refine ⟨k+l, z, fun v => f (Fin.cons (g fun i => v (σ i)) fun i => v (ρ i.succ)), hz, ?_, fun s => ?_⟩
    · exact rcast (Rud.comp (g := (Fin.cons (fun v => g fun i => v (σ i)) fun i v => v (ρ i.succ) : Fin (k+1) → (Fin (k+l+1) → ZFSet.{u}) → ZFSet.{u})) hf
        (Fin.cases (r_re hg σ) fun i => Rud.proj _)) fun v => congrArg f (funext (Fin.cases rfl fun i => rfl))
    · change val V t (val V t' s) = _
      rw [e, e']; beta_reduce; rw [(c s).2]
      exact congrArg f (funext (Fin.cases rfl fun i => (congrFun (c s).1 i.succ).symm))
  | frk t t' ih ih' =>
    obtain ⟨k, x, f, hx, hf, e⟩ := ih h.1
    obtain ⟨l, y, g, hy, hg, e'⟩ := ih' h.2
    obtain ⟨z, ρ, σ, hz, c⟩ := two x y hx hy
    refine ⟨k+l, z, fun v => ZFSet.pair (f fun i => v (ρ i)) (g fun i => v (σ i)), hz, r_pair (r_re hf ρ) (r_re hg σ), fun s => ?_⟩
    change ZFSet.pair (val V t s) (val V t' s) = _
    rw [e, e']; beta_reduce; rw [(c s).1, (c s).2]
  | uni t ih =>
    obtain ⟨k, x, f, hx, hf, e⟩ := ih h
    refine ⟨k, x, fun v => big (p1 (v 0)) fun y => (fun w : Fin (k+2) → ZFSet.{u} => f (Fin.cons (ZFSet.pair (w 0) (p2 (w 1))) fun i => w i.succ.succ)) (Fin.cons y v), hx,
      r_big (G := fun w : Fin (k+2) → ZFSet.{u} => f (Fin.cons (ZFSet.pair (w 0) (p2 (w 1))) fun i => w i.succ.succ)) (r_p1 (Rud.proj 0)) ?_, fun s => ?_⟩
    · exact rcast (Rud.comp (g := (Fin.cons (fun w => ZFSet.pair (w 0) (p2 (w 1))) fun i w => w i.succ.succ : Fin (k+1) → (Fin (k+2) → ZFSet.{u}) → ZFSet.{u})) hf
        (Fin.cases (r_pair (Rud.proj 0) (r_p2 (Rud.proj 1))) fun i => Rud.proj _)) fun v => congrArg f (funext (Fin.cases rfl fun i => rfl))
    · change big (p1 s) _ = big (p1 s) _
      exact congrArg _ (funext fun y => e _)

/-- u is the set of the elements of U. -/
def S (u : ZFSet.{u}) (U : Set ZFSet.{u}) : Prop := ∀ z, z ∈ u ↔ z ∈ U

theorem S.uniq {u u' : ZFSet.{u}} {U : Set ZFSet.{u}} (h : S u U) (h' : S u' U) : u = u' := by ext z; rw [h z, h' z]

/-- **rud_V(U ∪ {U}) is the set of the values of the terms with constants in U ∪ {U}.** -/
theorem rudcl_iff {u : ZFSet.{u}} {U : Set ZFSet.{u}} (h : S u U) : RudCl V U = FR V u := by
  ext y
  constructor
  · rintro ⟨k, f, hf, x, hx, rfl⟩
    obtain ⟨t, c, e⟩ := rud_term hf
    refine ⟨.cmp t (ttup fun i => .con (x i)), ⟨c _, cst_ttup _ fun i => ?_⟩, ?_⟩
    · exact (hx i).elim (fun k => .inl ((h _).mpr k)) fun k => .inr (S.uniq k h)
    · change f x = val V t (val V (ttup _) ∅)
      rw [val_ttup]; exact (e x).symm
  · rintro ⟨t, c, rfl⟩
    obtain ⟨k, x, f, hx, hf, e⟩ := term_rud (V := V) c
    have m : ∀ i, (Fin.cons u x : Fin (k+1) → ZFSet.{u}) i ∈ U ∨ ∀ z, z ∈ (Fin.cons u x : Fin (k+1) → ZFSet.{u}) i ↔ z ∈ U :=
      Fin.cases (.inr h) fun i => (hx i).elim (fun k => .inl ((h _).mp k)) fun k => .inr (by change S (x i) U; rw [k]; exact h)
    refine ⟨k+1, fun v => f (Fin.cons (v 0 \ v 0) fun i => v i.succ), ?_, Fin.cons u x, m, ?_⟩
    · exact rcast (Rud.comp (g := (Fin.cons (fun v => v 0 \ v 0) fun i v => v i.succ : Fin (k+1) → (Fin (k+1) → ZFSet.{u}) → ZFSet.{u})) hf
        (Fin.cases (Rud.diff 0 0) fun i => Rud.proj _)) fun v => congrArg f (funext (Fin.cases rfl fun i => rfl))
    · rw [e]; exact congrArg f (funext (Fin.cases (sdiff_self' _).symm fun i => rfl))

/-! ### The closure is transitive -/

/-- x and all sets below x are in W. -/
inductive Her (W : Set ZFSet.{u}) : ZFSet.{u} → Prop
  | mk (x : ZFSet.{u}) : x ∈ W → (∀ y ∈ x, Her W y) → Her W x

theorem Her.mem {W : Set ZFSet.{u}} {x : ZFSet.{u}} : Her W x → x ∈ W | .mk _ h _ => h
theorem Her.dn {W : Set ZFSet.{u}} {x y : ZFSet.{u}} : Her W x → y ∈ x → Her W y | .mk _ _ h, k => h y k

theorem self_mem (u : ZFSet.{u}) : u ∈ FR V u := ⟨.con u, .inr rfl, rfl⟩
theorem elt_mem {u z : ZFSet.{u}} (h : z ∈ u) : z ∈ FR V u := ⟨.con z, .inl h, rfl⟩

/-- Rudimentary images of elements are elements. -/
theorem fr_app {u : ZFSet.{u}} (t : Tm.{u}) (c : Cst (fun a => a ∈ u ∨ a = u) t) {s : ZFSet.{u}} (h : s ∈ FR V u) : val V t s ∈ FR V u := by
  obtain ⟨t', c', rfl⟩ := h; exact ⟨.cmp t t', ⟨c, c'⟩, rfl⟩
theorem fr_pair {u a b : ZFSet.{u}} (ha : a ∈ FR V u) (hb : b ∈ FR V u) : ZFSet.pair a b ∈ FR V u := by
  obtain ⟨t, c, rfl⟩ := ha; obtain ⟨t', c', rfl⟩ := hb; exact ⟨.frk t t', ⟨c, c'⟩, rfl⟩
theorem fr_op {u s : ZFSet.{u}} (o : Op) (h : s ∈ FR V u) : opv V o s ∈ FR V u := fr_app (.op o) trivial h
theorem fr_empty (u : ZFSet.{u}) : ∅ ∈ FR V u := ⟨tz, ⟨trivial, trivial, trivial⟩, (val_tz _).symm⟩
theorem fr_upr {u a b : ZFSet.{u}} (ha : a ∈ FR V u) (hb : b ∈ FR V u) : {a, b} ∈ FR V u := by
  have := fr_op (V := V) .upr (fr_pair ha hb)
  change {p1 _, p2 _} ∈ _ at this
  rwa [p1_pair, p2_pair] at this

theorem her_empty (u : ZFSet.{u}) : Her (FR V u) ∅ := .mk _ (fr_empty u) fun y h => absurd h (ZFSet.notMem_empty y)
theorem her_upr {u a b : ZFSet.{u}} (ha : Her (FR V u) a) (hb : Her (FR V u) b) : Her (FR V u) {a, b} :=
  .mk _ (fr_upr ha.mem hb.mem) fun y h => by rcases ZFSet.mem_pair.mp h with rfl | rfl; exacts [ha, hb]
theorem her_pair {u a b : ZFSet.{u}} (ha : Her (FR V u) a) (hb : Her (FR V u) b) : Her (FR V u) (ZFSet.pair a b) := by
  have h1 : Her (FR V u) {a} := by have := her_upr ha ha; rwa [ZFSet.pair_eq_singleton] at this
  exact her_upr h1 (her_upr ha hb)
theorem her_parts {W : Set ZFSet.{u}} {a b : ZFSet.{u}} (h : Her W (ZFSet.pair a b)) : Her W a ∧ Her W b := by
  obtain ⟨h1, h2⟩ := parts a b
  obtain ⟨x, hx, k1⟩ := ZFSet.mem_sUnion.mp h1
  obtain ⟨y, hy, k2⟩ := ZFSet.mem_sUnion.mp h2
  exact ⟨(h.dn hx).dn k1, (h.dn hy).dn k2⟩
theorem her_p {u s : ZFSet.{u}} (h : Her (FR V u) s) : Her (FR V u) (p1 s) ∧ Her (FR V u) (p2 s) := by
  by_cases c : ∃ a b, s = ZFSet.pair a b
  · obtain ⟨a, b, rfl⟩ := c; rw [p1_pair, p2_pair]; exact her_parts h
  · rw [p1_not c, p2_not c]; exact ⟨her_empty u, her_empty u⟩

/-- **If U is transitive, so is the closure.** -/
theorem fr_trans {u : ZFSet.{u}} (tu : ∀ x ∈ u, ∀ y ∈ x, y ∈ u) : ∀ x ∈ FR V u, ∀ y ∈ x, y ∈ FR V u := by
  have hu : ∀ x, x ∈ u → Her (FR V u) x := fun x => by
    induction x using ZFSet.inductionOn with
    | _ x ih => exact fun h => .mk _ (elt_mem h) fun y hy => ih y hy (tu x h y hy)
  have main (t : Tm.{u}) (c : Cst (fun a => a ∈ u ∨ a = u) t) : ∀ s, Her (FR V u) s → Her (FR V u) (val V t s) := by
    induction t with
    | con a => rcases c with c | rfl; exacts [fun _ _ => hu a c, fun _ _ => .mk _ (self_mem _) hu]
    | op o =>
      intro s h
      have m : opv V o s ∈ FR V u := fr_op o h.mem
      obtain ⟨h1, h2⟩ := her_p h
      cases o with
      | id => exact h
      | fst => exact h1
      | snd => exact h2
      | upr => exact her_upr h1 h2
      | dif => exact .mk _ m fun y hy => h1.dn (ZFSet.mem_sdiff.mp hy).1
      | cap => exact .mk _ m fun y hy => h.dn (ZFSet.mem_sep.mp hy).1
    | cmp t t' ih ih' => exact fun s h => ih c.1 _ (ih' c.2 s h)
    | frk t t' ih ih' => exact fun s h => her_pair (ih c.1 s h) (ih' c.2 s h)
    | uni t ih =>
      refine fun s h => .mk _ (fr_app (.uni t) c h.mem) fun y hy => ?_
      obtain ⟨w, hw, k⟩ := mem_big.mp hy
      exact (ih c _ (her_pair ((her_p h).1.dn hw) (her_p h).2)).dn k
  rintro x ⟨t, c, rfl⟩ y hy
  exact ((main t c ∅ (her_empty u)).dn hy).mem

end LogicUnity.CrossRepo.PlainMeas.Jh
