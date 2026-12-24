import LogicUnity.CrossRepo.RoadCrossRootMainPlainJTerm

/-!
# Certificates for the values of terms

`DFn`: functions with a definable graph over a transitive X, a calculus without formulas. `Hi V M`: M is an increasing sequence of transitive classes in which a definable part of
one class is an element of the next; the levels L_α[V] and J_{ω·α}[V] are of this kind.

`Just X e`: every element of e is a triple (term, argument, value) that follows by a rule from other triples in e. `just_val`: these values are right. `cert`: if γ is a limit and
b + ω < γ for b < γ, then the class M γ contains certificates for all values at the elements of a set B ∈ M γ.
-/

namespace LogicUnity.CrossRepo.PlainMeas.Jh
open Ordinal
open MainCoitPart (Df)
open MainCoitPart.Rel (Dl Trans')

set_option autoImplicit false

universe u

variable {V X : Set ZFSet.{u}} {n : ℕ}

/-! ### Definable functions -/

/-- A function of tuples with values in X and a definable graph. -/
def DFn (V X : Set ZFSet.{u}) (n : ℕ) (f : (Fin n → X) → ZFSet.{u}) : Prop := (∀ v, f v ∈ X) ∧ Dl V X (n+1) fun v => (v (Fin.last n)).1 = f (Fin.init v)

/-- One more variable. -/
theorem df_up2 {R : (Fin (n+1) → X) → Prop} (h : Dl V X (n+1) R) : Dl V X (n+2) fun v => R (Fin.snoc (Fin.init (Fin.init v)) (v (Fin.last (n+1)))) := by
  refine (Df.rename h (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2))).congr fun v => iff_of_eq (congrArg R ?_)
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init]

theorem DFn.vr {g : (Fin n → X) → X} (h : ∃ i, ∀ v, g v = v i) : DFn V X n fun v => (g v).1 := by
  obtain ⟨i, e⟩ := h
  exact ⟨fun v => (g v).2, (Dl.eq (Fin.last n) i.castSucc).congr fun v => by beta_reduce; rw [e]; rfl⟩
theorem DFn.con {c : ZFSet.{u}} (h : c ∈ X) : DFn V X n fun _ => c := ⟨fun _ => h, Dl.eqc h _⟩
theorem DFn.up {f : (Fin n → X) → ZFSet.{u}} (h : DFn V X n f) : DFn V X (n+1) fun v => f (Fin.init v) :=
  ⟨fun v => h.1 _, (df_up2 h.2).congr fun v => by rw [Fin.snoc_last, Fin.init_snoc]⟩

theorem df_sub {R : (Fin n → X) → X → Prop} {f : (Fin n → X) → ZFSet.{u}} (hR : Dl V X (n+1) fun v => R (Fin.init v) (v (Fin.last n))) (h : DFn V X n f) :
    Dl V X n fun v => R v ⟨f v, h.1 v⟩ :=
  (Df.ex (Q := fun v x => x.1 = f v ∧ R v x) (h.2.and hR)).congr fun v =>
    ⟨fun k => ⟨_, rfl, k⟩, fun ⟨x, e, k⟩ => by have : x = ⟨f v, h.1 v⟩ := Subtype.ext e; exact this ▸ k⟩

section Atoms
variable {f g : (Fin n → X) → ZFSet.{u}}
theorem df_mem (h : DFn V X n f) (k : DFn V X n g) : Dl V X n fun v => f v ∈ g v :=
  df_sub (R := fun v x => f v ∈ x.1) (df_sub (R := fun v x => x.1 ∈ (v (Fin.last n)).1) (Dl.mem (Fin.last (n+1)) (Fin.last n).castSucc) h.up) k
theorem df_eq (h : DFn V X n f) (k : DFn V X n g) : Dl V X n fun v => f v = g v :=
  df_sub (R := fun v x => x.1 = g v) k.2 h
theorem df_V (h : DFn V X n f) : Dl V X n fun v => f v ∈ V := df_sub (R := fun _ x => x.1 ∈ V) (Dl.big (Fin.last n)) h
theorem DFn.ext (t : Trans' X) (hf : ∀ v, f v ∈ X) (h : Dl V X (n+1) fun v => (v (Fin.last n)).1 ∈ f (Fin.init v)) : DFn V X n f := by
  refine ⟨hf, (Df.all (Q := fun v (z : X) => z.1 ∈ (v (Fin.last n)).1 ↔ z.1 ∈ f (Fin.init v)) ((Dl.mem (Fin.last (n+1)) (Fin.last n).castSucc).iff
    ((df_up2 h).congr fun v => by rw [Fin.snoc_last, Fin.init_snoc]))).congr fun v => ?_⟩
  refine ⟨fun e z => by rw [e], fun k => ?_⟩
  ext z
  exact ⟨fun hz => (k ⟨z, t _ (v _).2 z hz⟩).mp hz, fun hz => (k ⟨z, t _ (hf _) z hz⟩).mpr hz⟩
end Atoms

/-- A transitive class with the simplest closure properties. -/
structure Nice (V X : Set ZFSet.{u}) : Prop where
  tr : Trans' X
  emp : ∅ ∈ X
  upr : ∀ {a b}, a ∈ X → b ∈ X → {a, b} ∈ X
  dif : ∀ {a b}, a ∈ X → b ∈ X → a \ b ∈ X
  cap : ∀ {a}, a ∈ X → ZFSet.sep (fun z => z ∈ V) a ∈ X

namespace Nice
variable (N : Nice V X)
include N
theorem sing {a : ZFSet.{u}} (h : a ∈ X) : {a} ∈ X := by have := N.upr h h; rwa [ZFSet.pair_eq_singleton] at this
theorem pair {a b : ZFSet.{u}} (ha : a ∈ X) (hb : b ∈ X) : ZFSet.pair a b ∈ X := N.upr (N.sing ha) (N.upr ha hb)
theorem parts {a b : ZFSet.{u}} (h : ZFSet.pair a b ∈ X) : a ∈ X ∧ b ∈ X := by
  obtain ⟨h1, h2⟩ := Jh.parts a b
  obtain ⟨x, hx, k1⟩ := ZFSet.mem_sUnion.mp h1
  obtain ⟨y, hy, k2⟩ := ZFSet.mem_sUnion.mp h2
  exact ⟨N.tr _ (N.tr _ h _ hx) _ k1, N.tr _ (N.tr _ h _ hy) _ k2⟩
theorem ps {s : ZFSet.{u}} (h : s ∈ X) : p1 s ∈ X ∧ p2 s ∈ X := by
  by_cases c : ∃ a b, s = ZFSet.pair a b
  · obtain ⟨a, b, rfl⟩ := c; rw [p1_pair, p2_pair]; exact N.parts h
  · rw [p1_not c, p2_not c]; exact ⟨N.emp, N.emp⟩
theorem opv {s : ZFSet.{u}} (h : s ∈ X) (o : Op) : opv V o s ∈ X := by
  cases o with
  | id => exact h
  | fst => exact (N.ps h).1
  | snd => exact (N.ps h).2
  | upr => exact N.upr (N.ps h).1 (N.ps h).2
  | dif => exact N.dif (N.ps h).1 (N.ps h).2
  | cap => exact N.cap h

variable {f g : (Fin n → X) → ZFSet.{u}}
theorem dupr (h : DFn V X n f) (k : DFn V X n g) : DFn V X n fun v => {f v, g v} :=
  .ext N.tr (fun v => N.upr (h.1 v) (k.1 v)) (((df_eq (.vr ⟨_, fun _ => rfl⟩) h.up).or (df_eq (.vr ⟨_, fun _ => rfl⟩) k.up)).congr fun v => ZFSet.mem_pair)
theorem dpair (h : DFn V X n f) (k : DFn V X n g) : DFn V X n fun v => ZFSet.pair (f v) (g v) := by
  have h1 : DFn V X n fun v => {f v} := by have := N.dupr h h; simpa only [ZFSet.pair_eq_singleton] using this
  exact N.dupr h1 (N.dupr h k)
theorem dp1 (h : DFn V X n f) : DFn V X n fun v => p1 (f v) := by
  refine .ext N.tr (fun v => (N.ps (h.1 v)).1) ((Df.ex (Q := fun v (a : X) => ∃ b : X, f (Fin.init v) = ZFSet.pair a.1 b.1 ∧ (v (Fin.last n)).1 ∈ a.1)
    (Df.ex (Q := fun v (b : X) => f (Fin.init (Fin.init v)) = ZFSet.pair (v (Fin.last (n+1))).1 b.1 ∧ (Fin.init v (Fin.last n)).1 ∈ (v (Fin.last (n+1))).1)
      ((df_eq h.up.up.up (N.dpair (.vr ⟨_, fun _ => rfl⟩) (.vr ⟨_, fun _ => rfl⟩))).and (df_mem (.vr ⟨_, fun _ => rfl⟩) (.vr ⟨_, fun _ => rfl⟩))))).congr fun v => ?_)
  by_cases c : ∃ a b, f (Fin.init v) = ZFSet.pair a b
  · obtain ⟨a, b, e⟩ := c
    have := N.parts (e ▸ h.1 (Fin.init v))
    rw [e, p1_pair]
    refine ⟨fun k => ⟨⟨a, this.1⟩, ⟨b, this.2⟩, rfl, k⟩, fun ⟨a', b', e', k⟩ => ?_⟩
    rw [(ZFSet.pair_inj.mp e').1]; exact k
  · rw [p1_not c]
    exact ⟨fun k => absurd k (ZFSet.notMem_empty _), fun ⟨a', b', e', _⟩ => absurd ⟨_, _, e'⟩ c⟩
theorem dp2 (h : DFn V X n f) : DFn V X n fun v => p2 (f v) := by
  refine .ext N.tr (fun v => (N.ps (h.1 v)).2) ((Df.ex (Q := fun v (a : X) => ∃ b : X, f (Fin.init v) = ZFSet.pair a.1 b.1 ∧ (v (Fin.last n)).1 ∈ b.1)
    (Df.ex (Q := fun v (b : X) => f (Fin.init (Fin.init v)) = ZFSet.pair (v (Fin.last (n+1))).1 b.1 ∧ (Fin.init v (Fin.last n)).1 ∈ b.1)
      ((df_eq h.up.up.up (N.dpair (.vr ⟨_, fun _ => rfl⟩) (.vr ⟨_, fun _ => rfl⟩))).and (df_mem (.vr ⟨_, fun _ => rfl⟩) (.vr ⟨_, fun _ => rfl⟩))))).congr fun v => ?_)
  by_cases c : ∃ a b, f (Fin.init v) = ZFSet.pair a b
  · obtain ⟨a, b, e⟩ := c
    have := N.parts (e ▸ h.1 (Fin.init v))
    rw [e, p2_pair]
    refine ⟨fun k => ⟨⟨a, this.1⟩, ⟨b, this.2⟩, rfl, k⟩, fun ⟨a', b', e', k⟩ => ?_⟩
    rw [(ZFSet.pair_inj.mp e').2]; exact k
  · rw [p2_not c]
    exact ⟨fun k => absurd k (ZFSet.notMem_empty _), fun ⟨a', b', e', _⟩ => absurd ⟨_, _, e'⟩ c⟩
theorem ddif (h : DFn V X n f) (k : DFn V X n g) : DFn V X n fun v => f v \ g v :=
  .ext N.tr (fun v => N.dif (h.1 v) (k.1 v)) (((df_mem (.vr ⟨_, fun _ => rfl⟩) h.up).and (df_mem (.vr ⟨_, fun _ => rfl⟩) k.up).not).congr fun v => ZFSet.mem_sdiff)
theorem dcap (h : DFn V X n f) : DFn V X n fun v => ZFSet.sep (fun z => z ∈ V) (f v) :=
  .ext N.tr (fun v => N.cap (h.1 v)) (((df_mem (.vr ⟨_, fun _ => rfl⟩) h.up).and (df_V (.vr ⟨_, fun _ => rfl⟩))).congr fun v => ZFSet.mem_sep)
theorem dopv (h : DFn V X n f) (o : Op) : DFn V X n fun v => Jh.opv V o (f v) := by
  cases o with
  | id => exact h
  | fst => exact N.dp1 h
  | snd => exact N.dp2 h
  | upr => exact N.dupr (N.dp1 h) (N.dp2 h)
  | dif => exact N.ddif (N.dp1 h) (N.dp2 h)
  | cap => exact N.dcap h
end Nice

theorem df_exOp {R : Op → (Fin n → X) → Prop} (h : ∀ o, Dl V X n (R o)) : Dl V X n fun v => ∃ o, R o v :=
  ((h .id).or ((h .fst).or ((h .snd).or ((h .upr).or ((h .dif).or (h .cap)))))).congr fun v => by
    constructor
    · rintro ⟨o, k⟩; cases o <;> simp [k]
    · rintro (k | k | k | k | k | k); exacts [⟨_, k⟩, ⟨_, k⟩, ⟨_, k⟩, ⟨_, k⟩, ⟨_, k⟩, ⟨_, k⟩]

/-! ### Codes -/

noncomputable def tg : ℕ → ZFSet.{u}
  | 0 => ∅
  | n+1 => {tg n}
theorem tg_inj : ∀ {m n : ℕ}, tg.{u} m = tg n → m = n
  | 0, 0, _ => rfl
  | 0, n+1, h => absurd ((show (∅ : ZFSet.{u}) = {tg n} from h).symm ▸ ZFSet.mem_singleton.mpr rfl : tg n ∈ (∅ : ZFSet.{u})) (ZFSet.notMem_empty _)
  | m+1, 0, h => absurd ((show ({tg m} : ZFSet.{u}) = ∅ from h) ▸ ZFSet.mem_singleton.mpr rfl : tg m ∈ (∅ : ZFSet.{u})) (ZFSet.notMem_empty _)
  | m+1, n+1, h => congrArg _ (tg_inj (ZFSet.singleton_injective h))
theorem Nice.tg (N : Nice V X) : ∀ n, tg n ∈ X
  | 0 => N.emp
  | n+1 => N.sing (N.tg n)

def Op.num : Op → ℕ
  | .id => 0 | .fst => 1 | .snd => 2 | .upr => 3 | .dif => 4 | .cap => 5
theorem Op.num_inj {o o' : Op} (h : o.num = o'.num) : o = o' := by cases o <;> cases o' <;> simp_all [Op.num]

noncomputable def cco (a : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair (tg 0) a
noncomputable def cop (o : Op) : ZFSet.{u} := ZFSet.pair (tg 1) (tg o.num)
noncomputable def ccm (a b : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair (tg 2) (ZFSet.pair a b)
noncomputable def cfr (a b : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair (tg 3) (ZFSet.pair a b)
noncomputable def cun (a : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair (tg 4) a
noncomputable def code : Tm.{u} → ZFSet.{u}
  | .con a => cco a
  | .op o => cop o
  | .cmp t t' => ccm (code t) (code t')
  | .frk t t' => cfr (code t) (code t')
  | .uni t => cun (code t)

namespace Nice
variable (N : Nice V X)
include N
theorem code {t : Tm.{u}} (h : Cst (fun a => a ∈ X) t) : code t ∈ X := by
  induction t with
  | con a => exact N.pair (N.tg _) h
  | op o => exact N.pair (N.tg _) (N.tg _)
  | cmp _ _ i j => exact N.pair (N.tg _) (N.pair (i h.1) (j h.2))
  | frk _ _ i j => exact N.pair (N.tg _) (N.pair (i h.1) (j h.2))
  | uni _ i => exact N.pair (N.tg _) (i h)
variable {f g : (Fin n → X) → ZFSet.{u}}
theorem dcco (h : DFn V X n f) : DFn V X n fun v => cco (f v) := N.dpair (.con (N.tg _)) h
theorem dcop (o : Op) : DFn V X n fun _ => cop o := N.dpair (.con (N.tg _)) (.con (N.tg _))
theorem dccm (h : DFn V X n f) (k : DFn V X n g) : DFn V X n fun v => ccm (f v) (g v) := N.dpair (.con (N.tg _)) (N.dpair h k)
theorem dcfr (h : DFn V X n f) (k : DFn V X n g) : DFn V X n fun v => cfr (f v) (g v) := N.dpair (.con (N.tg _)) (N.dpair h k)
theorem dcun (h : DFn V X n f) : DFn V X n fun v => cun (f v) := N.dpair (.con (N.tg _)) h
end Nice

/-- Definable relations and functions over a nice class, by their form. -/
macro "dl " N:term : tactic => `(tactic| repeat' (first
  | with_reducible exact Df.true
  | with_reducible assumption
  | with_reducible refine Df.and ?_ ?_
  | with_reducible refine Df.or ?_ ?_
  | with_reducible refine Df.iff ?_ ?_
  | with_reducible refine Df.not ?_
  | with_reducible refine df_exOp fun _ => ?_
  | with_reducible refine Df.ex ?_
  | with_reducible refine Df.all ?_
  | with_reducible refine Df.imp ?_ ?_
  | with_reducible refine df_mem ?_ ?_
  | with_reducible refine df_eq ?_ ?_
  | exact DFn.vr ⟨_, fun _ => rfl⟩
  | with_reducible exact DFn.con (by first | assumption | exact Nice.emp $N | exact Nice.tg $N _)
  | with_reducible refine Nice.dopv $N ?_ _
  | with_reducible refine Nice.dcop $N _
  | with_reducible refine Nice.dcco $N ?_
  | with_reducible refine Nice.dccm $N ?_ ?_
  | with_reducible refine Nice.dcfr $N ?_ ?_
  | with_reducible refine Nice.dcun $N ?_
  | with_reducible refine Nice.dp1 $N ?_
  | with_reducible refine Nice.dp2 $N ?_
  | with_reducible refine Nice.dpair $N ?_ ?_))

/-! ### Certificates -/

/-- The triple (t, s, v) is in e. -/
def Ent (e t s v : ZFSet.{u}) : Prop := ZFSet.pair t (ZFSet.pair s v) ∈ e

/-- The triple (t, s, v) follows from triples in e. -/
def Ru (V X : Set ZFSet.{u}) (e t s v : ZFSet.{u}) : Prop :=
  (∃ a : X, t = cco a.1 ∧ v = a.1) ∨ (∃ o : Op, t = cop o ∧ v = opv V o s) ∨
  (∃ t1 t2 w : X, t = ccm t1.1 t2.1 ∧ ZFSet.pair t2.1 (ZFSet.pair s w.1) ∈ e ∧ ZFSet.pair t1.1 (ZFSet.pair w.1 v) ∈ e) ∨
  (∃ t1 t2 a b : X, t = cfr t1.1 t2.1 ∧ ZFSet.pair t1.1 (ZFSet.pair s a.1) ∈ e ∧ ZFSet.pair t2.1 (ZFSet.pair s b.1) ∈ e ∧ v = ZFSet.pair a.1 b.1) ∨
  ∃ g : X, t = cun g.1 ∧ (∀ y : X, y.1 ∈ p1 s → ∃ w : X, ZFSet.pair g.1 (ZFSet.pair (ZFSet.pair y.1 (p2 s)) w.1) ∈ e ∧ ∀ z : X, z.1 ∈ w.1 → z.1 ∈ v) ∧
    ∀ z : X, z.1 ∈ v → ∃ y w : X, y.1 ∈ p1 s ∧ ZFSet.pair g.1 (ZFSet.pair (ZFSet.pair y.1 (p2 s)) w.1) ∈ e ∧ z.1 ∈ w.1

def Just (V X : Set ZFSet.{u}) (e : ZFSet.{u}) : Prop := ∀ q : X, q.1 ∈ e → ∃ t s v : X, q.1 = ZFSet.pair t.1 (ZFSet.pair s.1 v.1) ∧ Ru V X e t.1 s.1 v.1

theorem df_just (N : Nice V X) {e : (Fin n → X) → X} (h : ∃ i, ∀ v, e v = v i) : Dl V X n fun v => Just V X (e v).1 := by
  obtain ⟨i, hi⟩ := h
  simp only [hi, Just, Ru]
  dl N

/-- **The values in a certificate are right.** -/
theorem just_val (N : Nice V X) {e : ZFSet.{u}} (he : e ∈ X) (J : Just V X e) (t : Tm.{u}) : ∀ s v, Ent e (code t) s v → v = val V t s := by
  have get {t' s v : ZFSet.{u}} (h : Ent e t' s v) : Ru V X e t' s v := by
    obtain ⟨t1, s1, v1, e1, k⟩ := J ⟨_, N.tr _ he _ h⟩ h
    obtain ⟨rfl, e2⟩ := ZFSet.pair_inj.mp e1
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e2
    exact k
  have no {i j : ℕ} {a b : ZFSet.{u}} (h : ZFSet.pair (tg i) a = ZFSet.pair (tg j) b) : i = j := tg_inj (ZFSet.pair_inj.mp h).1
  induction t with
  | con a =>
    intro s v h
    rcases get h with ⟨a', e1, e2⟩ | ⟨o, e1, -⟩ | ⟨_, _, _, e1, -⟩ | ⟨_, _, _, _, e1, -⟩ | ⟨_, e1, -⟩
    · exact e2.trans (ZFSet.pair_inj.mp e1).2.symm
    all_goals exact absurd (no e1) (by decide)
  | op o =>
    intro s v h
    rcases get h with ⟨a', e1, e2⟩ | ⟨o', e1, e2⟩ | ⟨_, _, _, e1, -⟩ | ⟨_, _, _, _, e1, -⟩ | ⟨_, e1, -⟩
    · exact absurd (no e1) (by decide)
    · obtain rfl := Op.num_inj (tg_inj (ZFSet.pair_inj.mp e1).2); exact e2
    all_goals exact absurd (no e1) (by decide)
  | cmp t t' ih ih' =>
    intro s v h
    rcases get h with ⟨a', e1, e2⟩ | ⟨o', e1, e2⟩ | ⟨t1, t2, w, e1, h1, h2⟩ | ⟨_, _, _, _, e1, -⟩ | ⟨_, e1, -⟩
    · exact absurd (no e1) (by decide)
    · exact absurd (no e1) (by decide)
    · obtain ⟨e3, e4⟩ := ZFSet.pair_inj.mp (ZFSet.pair_inj.mp e1).2
      have k1 := ih' s w.1 (by rw [Ent, e4]; exact h1)
      have k2 := ih w.1 v (by rw [Ent, e3]; exact h2)
      rw [k2, k1]; rfl
    all_goals exact absurd (no e1) (by decide)
  | frk t t' ih ih' =>
    intro s v h
    rcases get h with ⟨a', e1, e2⟩ | ⟨o', e1, e2⟩ | ⟨t1, t2, w, e1, h1, h2⟩ | ⟨t1, t2, a, b, e1, h1, h2, h3⟩ | ⟨_, e1, -⟩
    · exact absurd (no e1) (by decide)
    · exact absurd (no e1) (by decide)
    · exact absurd (no e1) (by decide)
    · obtain ⟨e3, e4⟩ := ZFSet.pair_inj.mp (ZFSet.pair_inj.mp e1).2
      have k1 := ih s a.1 (by rw [Ent, e3]; exact h1)
      have k2 := ih' s b.1 (by rw [Ent, e4]; exact h2)
      rw [h3, k2, k1]; rfl
    · exact absurd (no e1) (by decide)
  | uni t ih =>
    intro s v h
    have hv : v ∈ X := (N.parts (N.parts (N.tr _ he _ h)).2).2
    have hs : s ∈ X := (N.parts (N.parts (N.tr _ he _ h)).2).1
    rcases get h with ⟨a', e1, e2⟩ | ⟨o', e1, e2⟩ | ⟨t1, t2, w, e1, h1, h2⟩ | ⟨t1, t2, a, b, e1, h1, h2, h3⟩ | ⟨g, e1, h1, h2⟩
    iterate 4 exact absurd (no e1) (by decide)
    have e3 := (ZFSet.pair_inj.mp e1).2
    ext z
    refine Iff.trans ?_ mem_big.symm
    constructor
    · intro hz
      obtain ⟨y, w, k1, k2, k3⟩ := h2 ⟨z, N.tr _ hv _ hz⟩ hz
      exact ⟨y.1, k1, by rw [← ih _ w.1 (by rw [Ent, e3]; exact k2)]; exact k3⟩
    · rintro ⟨y, k1, k3⟩
      obtain ⟨w, k2, k4⟩ := h1 ⟨y, N.tr _ (N.ps hs).1 _ k1⟩ k1
      rw [← ih _ w.1 (by rw [Ent, e3]; exact k2)] at k3
      exact k4 ⟨z, N.tr _ w.2 _ k3⟩ k3

theorem Ru.mono {e e' t s v : ZFSet.{u}} (h : ∀ z ∈ e, z ∈ e') (k : Ru V X e t s v) : Ru V X e' t s v := by
  rcases k with k | k | ⟨t1, t2, w, e1, h1, h2⟩ | ⟨t1, t2, a, b, e1, h1, h2, h3⟩ | ⟨g, e1, h1, h2⟩
  · exact .inl k
  · exact .inr (.inl k)
  · exact .inr (.inr (.inl ⟨t1, t2, w, e1, h _ h1, h _ h2⟩))
  · exact .inr (.inr (.inr (.inl ⟨t1, t2, a, b, e1, h _ h1, h _ h2, h3⟩)))
  · refine .inr (.inr (.inr (.inr ⟨g, e1, fun y hy => ?_, fun z hz => ?_⟩)))
    · obtain ⟨w, k1, k2⟩ := h1 y hy; exact ⟨w, h _ k1, k2⟩
    · obtain ⟨y, w, k0, k1, k2⟩ := h2 z hz; exact ⟨y, w, k0, h _ k1, k2⟩

/-! ### Hierarchies -/

/-- An increasing sequence of transitive classes; a definable part of one class is an element of the next. -/
structure Hi (V : Set ZFSet.{u}) (M : Ordinal.{u} → Set ZFSet.{u}) : Prop where
  tr : ∀ a, Trans' (M a)
  mono : ∀ {a b}, a ≤ b → M a ⊆ M b
  lim : ∀ {a}, Order.IsSuccLimit a → ∀ {x}, x ∈ M a → ∃ b < a, x ∈ M b
  cut : ∀ (a : Ordinal.{u}) (Q : ZFSet.{u} → Prop), Dl V (M a) 1 (fun v => Q (v 0).1) → ∃ y ∈ M (Order.succ a), ∀ z, z ∈ y ↔ z ∈ M a ∧ Q z

namespace Hi
variable {M : Ordinal.{u} → Set ZFSet.{u}} (H : Hi V M)
include H

theorem two {a : Ordinal.{u}} (l : Order.IsSuccLimit a) {x y : ZFSet.{u}} (hx : x ∈ M a) (hy : y ∈ M a) : ∃ b < a, x ∈ M b ∧ y ∈ M b := by
  obtain ⟨b, hb, h1⟩ := H.lim l hx
  obtain ⟨c, hc, h2⟩ := H.lim l hy
  exact ⟨max b c, max_lt hb hc, H.mono (le_max_left _ _) h1, H.mono (le_max_right _ _) h2⟩

theorem nice {a : Ordinal.{u}} (l : Order.IsSuccLimit a) : Nice V (M a) where
  tr := H.tr a
  emp := by
    obtain ⟨y, hy, k⟩ := H.cut 0 (fun _ => False) Df.false
    have : y = ∅ := by ext z; rw [k]; simp
    exact this ▸ H.mono (Order.succ_le_of_lt l.bot_lt) hy
  upr {x y} hx hy := by
    obtain ⟨b, hb, h1, h2⟩ := H.two l hx hy
    obtain ⟨w, hw, k⟩ := H.cut b (fun z => z = x ∨ z = y) ((Dl.eqc h1 0).or (Dl.eqc h2 0))
    have : w = {x, y} := by
      ext z; rw [k, ZFSet.mem_pair]; exact ⟨fun k => k.2, fun k => ⟨by rcases k with rfl | rfl; exacts [h1, h2], k⟩⟩
    exact this ▸ H.mono (Order.succ_le_of_lt hb) hw
  dif {x y} hx hy := by
    obtain ⟨b, hb, h1, h2⟩ := H.two l hx hy
    obtain ⟨w, hw, k⟩ := H.cut b (fun z => z ∈ x ∧ ¬ z ∈ y) ((Dl.memc h1 0).and (Dl.memc h2 0).not)
    have : w = x \ y := by
      ext z; rw [k, ZFSet.mem_sdiff]; exact ⟨fun k => k.2, fun k => ⟨H.tr b _ h1 _ k.1, k⟩⟩
    exact this ▸ H.mono (Order.succ_le_of_lt hb) hw
  cap {x} hx := by
    obtain ⟨b, hb, h1⟩ := H.lim l hx
    obtain ⟨w, hw, k⟩ := H.cut b (fun z => z ∈ x ∧ z ∈ V) ((Dl.memc h1 0).and (Dl.big 0))
    have : w = ZFSet.sep (fun z => z ∈ V) x := by
      ext z; rw [k, ZFSet.mem_sep]; exact ⟨fun k => k.2, fun k => ⟨H.tr b _ h1 _ k.1, k⟩⟩
    exact this ▸ H.mono (Order.succ_le_of_lt hb) hw

theorem uni {a : Ordinal.{u}} (l : Order.IsSuccLimit a) {x y : ZFSet.{u}} (hx : x ∈ M a) (hy : y ∈ M a) : ∃ w ∈ M a, ∀ z, z ∈ w ↔ z ∈ x ∨ z ∈ y := by
  obtain ⟨b, hb, h1, h2⟩ := H.two l hx hy
  obtain ⟨w, hw, k⟩ := H.cut b (fun z => z ∈ x ∨ z ∈ y) ((Dl.memc h1 0).or (Dl.memc h2 0))
  exact ⟨w, H.mono (Order.succ_le_of_lt hb) hw, fun z => (k z).trans ⟨fun k => k.2, fun k => ⟨k.elim (H.tr b _ h1 _) (H.tr b _ h2 _), k⟩⟩⟩
end Hi

/-- A limit of limits. -/
structure LL (γ : Ordinal.{u}) : Prop where
  lim : Order.IsSuccLimit γ
  add : ∀ b < γ, b + ω < γ

namespace Hi
variable {M : Ordinal.{u} → Set ZFSet.{u}} (H : Hi V M) {γ : Ordinal.{u}} (hγ : LL γ)
include H hγ

theorem low {x : ZFSet.{u}} (h : x ∈ M γ) : ∃ b < γ, Order.IsSuccLimit b ∧ x ∈ M b := by
  obtain ⟨b, hb, k⟩ := H.lim hγ.lim h
  exact ⟨b + ω, hγ.add b hb, isSuccLimit_add b isSuccLimit_omega0, H.mono (le_add_right (le_refl b)) k⟩

omit hγ in
/-- **A definable function on a set, as a set of triples.** -/
theorem graph {b : Ordinal.{u}} (hb : b < γ) (lb : Order.IsSuccLimit b) {B c : ZFSet.{u}} (hB : B ∈ M b) (hc : c ∈ M b) {f : ZFSet.{u} → ZFSet.{u}}
    (hf : ∀ s ∈ B, f s ∈ M b) (h : Dl V (M b) 2 fun v => (v 0).1 ∈ B ∧ (v 1).1 = f (v 0).1) :
    ∃ N ∈ M γ, ∀ q, q ∈ N ↔ ∃ s ∈ B, q = ZFSet.pair c (ZFSet.pair s (f s)) := by
  have N := H.nice lb
  have h' : Dl V (M b) 3 fun v => (v 1).1 ∈ B ∧ (v 2).1 = f (v 1).1 := Df.rename h ![1, 2]
  obtain ⟨y, hy, k⟩ := H.cut b (fun q => ∃ s w : M b, (s.1 ∈ B ∧ w.1 = f s.1) ∧ q = ZFSet.pair c (ZFSet.pair s.1 w.1)) (by
    refine Df.ex (Df.ex (Df.and h' ?_))
    dl N)
  refine ⟨y, H.mono (Order.succ_le_of_lt hb) hy, fun q => (k q).trans ⟨?_, ?_⟩⟩
  · rintro ⟨-, s, w, ⟨h1, h2⟩, e⟩; exact ⟨s.1, h1, by rw [← h2]; exact e⟩
  · rintro ⟨s, h1, e⟩
    have hs : s ∈ M b := H.tr b _ hB _ h1
    exact ⟨e ▸ N.pair hc (N.pair hs (hf s h1)), ⟨s, hs⟩, ⟨f s, hf s h1⟩, ⟨h1, rfl⟩, e⟩

/-- One more term in a certificate. -/
theorem more {b : Ordinal.{u}} (hb : b < γ) (lb : Order.IsSuccLimit b) {B e : ZFSet.{u}} {t : Tm.{u}} (hB : B ∈ M b) (he : e ∈ M γ) (J : Just V (M γ) e)
    (hc : code t ∈ M b) (hf : ∀ s ∈ B, val V t s ∈ M b) (h : Dl V (M b) 2 fun v => (v 0).1 ∈ B ∧ (v 1).1 = val V t (v 0).1)
    (r : ∀ s ∈ B, Ru V (M γ) e (code t) s (val V t s)) : ∃ e ∈ M γ, Just V (M γ) e ∧ ∀ s ∈ B, ∃ v, Ent e (code t) s v := by
  obtain ⟨N, hN, k⟩ := H.graph hb lb hB hc hf h
  obtain ⟨e', he', k'⟩ := H.uni hγ.lim he hN
  have up {x} : x ∈ M b → x ∈ M γ := fun h => H.mono hb.le h
  refine ⟨e', he', fun q hq => ?_, fun s hs => ⟨_, (k' _).mpr (.inr ((k _).mpr ⟨s, hs, rfl⟩))⟩⟩
  rcases (k' _).mp hq with h1 | h1
  · obtain ⟨t1, s1, v1, e1, k1⟩ := J q h1
    exact ⟨t1, s1, v1, e1, k1.mono fun z hz => (k' z).mpr (.inl hz)⟩
  · obtain ⟨s, hs, e1⟩ := (k _).mp h1
    exact ⟨⟨_, up hc⟩, ⟨s, up (H.tr b _ hB _ hs)⟩, ⟨_, up (hf s hs)⟩, e1, (r s hs).mono fun z hz => (k' z).mpr (.inl hz)⟩

theorem just_uni {e e' : ZFSet.{u}} (he : e ∈ M γ) (he' : e' ∈ M γ) (J : Just V (M γ) e) (J' : Just V (M γ) e') :
    ∃ w ∈ M γ, Just V (M γ) w ∧ (∀ z ∈ e, z ∈ w) ∧ ∀ z ∈ e', z ∈ w := by
  obtain ⟨w, hw, k⟩ := H.uni hγ.lim he he'
  refine ⟨w, hw, fun q hq => ?_, fun z hz => (k z).mpr (.inl hz), fun z hz => (k z).mpr (.inr hz)⟩
  rcases (k _).mp hq with h1 | h1
  · obtain ⟨t1, s1, v1, e1, k1⟩ := J q h1
    exact ⟨t1, s1, v1, e1, k1.mono fun z hz => (k z).mpr (.inl hz)⟩
  · obtain ⟨t1, s1, v1, e1, k1⟩ := J' q h1
    exact ⟨t1, s1, v1, e1, k1.mono fun z hz => (k z).mpr (.inr hz)⟩

/-- **Certificates exist.** -/
theorem cert (t : Tm.{u}) (c : Cst (fun a => a ∈ M γ) t) : ∀ B ∈ M γ, ∃ e ∈ M γ, Just V (M γ) e ∧ ∀ s ∈ B, ∃ v, Ent e (code t) s v := by
  have Nγ := H.nice hγ.lim
  have emp : Just V (M γ) ∅ := fun q hq => absurd hq (ZFSet.notMem_empty _)
  induction t with
  | con a =>
    intro B hB
    obtain ⟨b, hb, lb, k⟩ := H.low hγ (Nγ.pair hB c)
    have N := H.nice lb
    obtain ⟨h1, h2⟩ := N.parts k
    refine H.more hγ hb lb (t := .con a) h1 Nγ.emp emp (N.code h2) (fun _ _ => h2) ?_ fun s hs => .inl ⟨⟨a, c⟩, rfl, rfl⟩
    change Dl V (M b) 2 fun v => (v 0).1 ∈ B ∧ (v 1).1 = a
    dl N
  | op o =>
    intro B hB
    obtain ⟨b, hb, lb, h1⟩ := H.low hγ hB
    have N := H.nice lb
    refine H.more hγ hb lb (t := .op o) h1 Nγ.emp emp (N.code trivial) (fun s hs => N.opv (N.tr _ h1 _ hs) o) ?_ fun s hs => .inr (.inl ⟨o, rfl, rfl⟩)
    change Dl V (M b) 2 fun v => (v 0).1 ∈ B ∧ (v 1).1 = opv V o (v 0).1
    dl N
  | cmp t t' ih ih' =>
    intro B hB
    obtain ⟨e1, he1, J1, k1⟩ := ih' c.2 B hB
    -- the values
    obtain ⟨B', hB', kB⟩ : ∃ B' ∈ M γ, ∀ w, w ∈ B' ↔ ∃ s ∈ B, Ent e1 (code t') s w := by
      obtain ⟨b, hb, lb, k⟩ := H.low hγ (Nγ.pair hB (Nγ.pair he1 (Nγ.code c.2)))
      have N := H.nice lb
      obtain ⟨h1, h2⟩ := N.parts k
      obtain ⟨h2, h3⟩ := N.parts h2
      obtain ⟨y, hy, k⟩ := H.cut b (fun w => ∃ s : M b, s.1 ∈ B ∧ ZFSet.pair (code t') (ZFSet.pair s.1 w) ∈ e1) (by dl N)
      exact ⟨y, H.mono (Order.succ_le_of_lt hb) hy, fun w => (k w).trans ⟨fun ⟨_, s, k⟩ => ⟨s.1, k⟩, fun ⟨s, h, k⟩ =>
        ⟨(N.parts (N.parts (N.tr _ h2 _ k)).2).2, ⟨s, N.tr _ h1 _ h⟩, h, k⟩⟩⟩
    obtain ⟨e2, he2, J2, k2⟩ := ih c.1 B' hB'
    obtain ⟨e, he, J, s1, s2⟩ := H.just_uni hγ he1 he2 J1 J2
    obtain ⟨b, hb, lb, k⟩ := H.low hγ (Nγ.pair hB (Nγ.pair he (Nγ.pair (Nγ.code c.1) (Nγ.code c.2))))
    have N := H.nice lb
    obtain ⟨h1, h2⟩ := N.parts k
    obtain ⟨h2, h3⟩ := N.parts h2
    obtain ⟨h3, h4⟩ := N.parts h3
    have ent (s) (hs : s ∈ B) : Ent e (code t') s (val V t' s) ∧ Ent e (code t) (val V t' s) (val V t (val V t' s)) := by
      obtain ⟨w, hw⟩ := k1 s hs
      obtain ⟨v, hv⟩ := k2 w ((kB w).mpr ⟨s, hs, hw⟩)
      obtain rfl := just_val Nγ he1 J1 t' _ _ hw
      obtain rfl := just_val Nγ he2 J2 t _ _ hv
      exact ⟨s1 _ hw, s2 _ hv⟩
    have low (s) (hs : s ∈ B) : val V t' s ∈ M b ∧ val V t (val V t' s) ∈ M b := N.parts (N.parts (N.tr _ h2 _ (ent s hs).2)).2
    refine H.more hγ hb lb (t := .cmp t t') h1 he J (N.pair (N.tg _) (N.pair h3 h4)) (fun s hs => (low s hs).2) ?_ fun s hs => ?_
    · have : Dl V (M b) 2 fun v => (v 0).1 ∈ B ∧ ∃ w : M b, ZFSet.pair (code t') (ZFSet.pair (v 0).1 w.1) ∈ e ∧ ZFSet.pair (code t) (ZFSet.pair w.1 (v 1).1) ∈ e := by dl N
      refine this.congr fun v => and_congr_right fun hs => ⟨fun k => ⟨⟨_, (low _ hs).1⟩, (ent _ hs).1, by rw [k]; exact (ent _ hs).2⟩, fun ⟨w, k1, k2⟩ => ?_⟩
      rw [just_val Nγ he J t _ _ k2, just_val Nγ he J t' _ _ k1]; rfl
    · exact .inr (.inr (.inl ⟨⟨_, Nγ.code c.1⟩, ⟨_, Nγ.code c.2⟩, ⟨_, H.mono hb.le (low s hs).1⟩, rfl, (ent s hs).1, (ent s hs).2⟩))
  | frk t t' ih ih' =>
    intro B hB
    obtain ⟨e1, he1, J1, k1⟩ := ih c.1 B hB
    obtain ⟨e2, he2, J2, k2⟩ := ih' c.2 B hB
    obtain ⟨e, he, J, s1, s2⟩ := H.just_uni hγ he1 he2 J1 J2
    obtain ⟨b, hb, lb, k⟩ := H.low hγ (Nγ.pair hB (Nγ.pair he (Nγ.pair (Nγ.code c.1) (Nγ.code c.2))))
    have N := H.nice lb
    obtain ⟨h1, h2⟩ := N.parts k
    obtain ⟨h2, h3⟩ := N.parts h2
    obtain ⟨h3, h4⟩ := N.parts h3
    have ent (s) (hs : s ∈ B) : Ent e (code t) s (val V t s) ∧ Ent e (code t') s (val V t' s) := by
      obtain ⟨w, hw⟩ := k1 s hs
      obtain ⟨v, hv⟩ := k2 s hs
      obtain rfl := just_val Nγ he1 J1 t _ _ hw
      obtain rfl := just_val Nγ he2 J2 t' _ _ hv
      exact ⟨s1 _ hw, s2 _ hv⟩
    have low (s) (hs : s ∈ B) : val V t s ∈ M b ∧ val V t' s ∈ M b :=
      ⟨(N.parts (N.parts (N.tr _ h2 _ (ent s hs).1)).2).2, (N.parts (N.parts (N.tr _ h2 _ (ent s hs).2)).2).2⟩
    refine H.more hγ hb lb (t := .frk t t') h1 he J (N.pair (N.tg _) (N.pair h3 h4)) (fun s hs => N.pair (low s hs).1 (low s hs).2) ?_ fun s hs => ?_
    · have : Dl V (M b) 2 fun v => (v 0).1 ∈ B ∧ ∃ x y : M b, ZFSet.pair (code t) (ZFSet.pair (v 0).1 x.1) ∈ e ∧ ZFSet.pair (code t') (ZFSet.pair (v 0).1 y.1) ∈ e ∧
          (v 1).1 = ZFSet.pair x.1 y.1 := by dl N
      refine this.congr fun v => and_congr_right fun hs => ⟨fun k => ⟨⟨_, (low _ hs).1⟩, ⟨_, (low _ hs).2⟩, (ent _ hs).1, (ent _ hs).2, k⟩, fun ⟨x, y, k1, k2, k3⟩ => ?_⟩
      rw [k3, just_val Nγ he J t _ _ k1, just_val Nγ he J t' _ _ k2]; rfl
    · exact .inr (.inr (.inr (.inl ⟨⟨_, Nγ.code c.1⟩, ⟨_, Nγ.code c.2⟩, ⟨_, H.mono hb.le (low s hs).1⟩, ⟨_, H.mono hb.le (low s hs).2⟩, rfl, (ent s hs).1, (ent s hs).2, rfl⟩)))
  | uni t ih =>
    intro B hB
    have c : Cst (fun a => a ∈ M γ) t := c
    obtain ⟨B', hB', kB⟩ : ∃ B' ∈ M γ, ∀ w, w ∈ B' ↔ ∃ s ∈ B, ∃ y ∈ p1 s, w = ZFSet.pair y (p2 s) := by
      obtain ⟨b, hb, lb, h1⟩ := H.low hγ hB
      have N := H.nice lb
      obtain ⟨y, hy, k⟩ := H.cut b (fun w => ∃ s y : M b, s.1 ∈ B ∧ y.1 ∈ p1 s.1 ∧ w = ZFSet.pair y.1 (p2 s.1)) (by dl N)
      refine ⟨y, H.mono (Order.succ_le_of_lt hb) hy, fun w => (k w).trans ⟨fun ⟨_, s, y, h1, h2, h3⟩ => ⟨s.1, h1, y.1, h2, h3⟩, fun ⟨s, h2, y, h3, h4⟩ => ?_⟩⟩
      have hs := N.tr _ h1 _ h2
      have hy := N.tr _ (N.ps hs).1 _ h3
      exact ⟨h4 ▸ N.pair hy (N.ps hs).2, ⟨s, hs⟩, ⟨y, hy⟩, h2, h3, h4⟩
    obtain ⟨e, he, J, k1⟩ := ih c B' hB'
    have ent (s) (hs : s ∈ B) (y) (hy : y ∈ p1 s) : Ent e (code t) (ZFSet.pair y (p2 s)) (val V t (ZFSet.pair y (p2 s))) := by
      obtain ⟨w, hw⟩ := k1 _ ((kB _).mpr ⟨s, hs, y, hy, rfl⟩)
      have := just_val Nγ he J t _ _ hw; exact this ▸ hw
    obtain ⟨b, hb, lb, k⟩ := H.low hγ (Nγ.pair hB (Nγ.pair he (Nγ.code c)))
    have N := H.nice lb
    obtain ⟨h1, h2⟩ := N.parts k
    obtain ⟨h2, h3⟩ := N.parts h2
    have low (s) (hs : s ∈ B) (y) (hy : y ∈ p1 s) : val V t (ZFSet.pair y (p2 s)) ∈ M b := (N.parts (N.parts (N.tr _ h2 _ (ent s hs y hy))).2).2
    have mem (s : ZFSet.{u}) (hs : s ∈ B) (z : ZFSet.{u}) : z ∈ val V (.uni t) s ↔ z ∈ M b ∧ ∃ y w : M b, y.1 ∈ p1 s ∧ ZFSet.pair (code t) (ZFSet.pair (ZFSet.pair y.1 (p2 s)) w.1) ∈ e ∧ z ∈ w.1 := by
      refine Iff.trans mem_big ⟨fun ⟨y, hy, hz⟩ => ⟨N.tr _ (low s hs y hy) _ hz, ⟨y, N.tr _ (N.ps (N.tr _ h1 _ hs)).1 _ hy⟩, ⟨_, low s hs y hy⟩, hy, ent s hs y hy, hz⟩,
        fun ⟨_, y, w, hy, k, hz⟩ => ⟨y.1, hy, ?_⟩⟩
      rw [← just_val Nγ he J t _ _ k]; exact hz
    -- one limit higher
    have lb' : Order.IsSuccLimit (b + ω) := isSuccLimit_add b isSuccLimit_omega0
    have hb' := hγ.add b hb
    have up {x} (h : x ∈ M b) : x ∈ M (b + ω) := H.mono (le_add_right (le_refl b)) h
    have val_low (s) (hs : s ∈ B) : val V (.uni t) s ∈ M (b + ω) := by
      have hs' := N.tr _ h1 _ hs
      obtain ⟨y, hy, k⟩ := H.cut b (fun z => ∃ y w : M b, y.1 ∈ p1 s ∧ ZFSet.pair (code t) (ZFSet.pair (ZFSet.pair y.1 (p2 s)) w.1) ∈ e ∧ z ∈ w.1) (by
        have h4 := (N.ps hs').1
        have h5 := (N.ps hs').2
        dl N)
      have : y = val V (.uni t) s := by ext z; rw [k, mem s hs]
      exact this ▸ H.mono (Order.succ_le_of_lt (lt_add_of_pos_right b omega0_pos)) hy
    have N' := H.nice lb'
    refine H.more hγ hb' lb' (t := .uni t) (up h1) he J (N'.pair (N'.tg _) (up h3)) val_low ?_ fun s hs => ?_
    · have u1 := up h1
      have u2 := up h2
      have u3 := up h3
      have : Dl V (M (b+ω)) 2 fun v => (v 0).1 ∈ B ∧ ∀ z : M (b+ω), z.1 ∈ (v 1).1 ↔
          ∃ y w : M (b+ω), y.1 ∈ p1 (v 0).1 ∧ ZFSet.pair (code t) (ZFSet.pair (ZFSet.pair y.1 (p2 (v 0).1)) w.1) ∈ e ∧ z.1 ∈ w.1 := by dl N'
      refine this.congr fun v => and_congr_right fun hs => ?_
      have m (z : ZFSet.{u}) : z ∈ val V (.uni t) (v 0).1 ↔ ∃ y w : M (b+ω), y.1 ∈ p1 (v 0).1 ∧ ZFSet.pair (code t) (ZFSet.pair (ZFSet.pair y.1 (p2 (v 0).1)) w.1) ∈ e ∧ z ∈ w.1 := by
        rw [mem _ hs]
        refine ⟨fun ⟨_, y, w, k⟩ => ⟨⟨y.1, up y.2⟩, ⟨w.1, up w.2⟩, k⟩, fun ⟨y, w, k1, k2, k3⟩ => ?_⟩
        have hw := (N.parts (N.parts (N.tr _ h2 _ k2)).2).2
        exact ⟨N.tr _ hw _ k3, ⟨y.1, N.tr _ (N.ps (N.tr _ h1 _ hs)).1 _ k1⟩, ⟨w.1, hw⟩, k1, k2, k3⟩
      constructor
      · intro e z; rw [e]; exact m z.1
      · intro k
        ext z
        exact ⟨fun hz => (m z).mpr ((k ⟨z, N'.tr _ (v 1).2 _ hz⟩).mp hz), fun hz => (k ⟨z, N'.tr _ (val_low _ hs) _ hz⟩).mpr ((m z).mp hz)⟩
    · have ub {x} (h : x ∈ M b) : x ∈ M γ := H.mono hb.le h
      refine .inr (.inr (.inr (.inr ⟨⟨_, ub h3⟩, rfl, fun y hy => ⟨⟨_, ub (low s hs y.1 hy)⟩, ent s hs y.1 hy, fun z hz => mem_big.mpr ⟨y.1, hy, hz⟩⟩, fun z hz => ?_⟩)))
      obtain ⟨y, hy, hz⟩ := mem_big.mp hz
      exact ⟨⟨y, ub (N.tr _ (N.ps (N.tr _ h1 _ hs)).1 _ hy)⟩, ⟨_, ub (low s hs y hy)⟩, hy, ent s hs y hy, hz⟩
end Hi

end LogicUnity.CrossRepo.PlainMeas.Jh
