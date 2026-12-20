import LogicUnity.CrossRepo.ConeDownGlobalInterpolation

/-!
# Paths at fixed replies

The order compares an ancestor with a selected branch. Every request to a slot
on a path uses the same answer. No monotonicity in the answers is assumed.
This is sufficient for the lifting operations used in the level-two diagonal.
-/

namespace LogicUnity.CrossRepo.ConeDownGlobal

open Ordinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownQIndexedStrength
open LogicUnity.CrossRepo.ConeDownUnrestrictedRefFloorJoin
open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}

variable {Γ : List Type}

abbrev Answers (Γ : List Type) := ∀ i : Fin Γ.length, Γ.get i

def push (r : Answers Γ) (x : Tree Γ) : Answers (extend Γ) := fun i =>
  match ownerEnv x i with
  | .supplied a => a
  | .relay j f => f (r j)

theorem push_old (r : Answers Γ) (x : Tree Γ) (j : Fin Γ.length) :
    push r x (oldSlot j) = cast (oldSlot_get j).symm (r j) := by
  simp only [push, ownerEnv_oldSlot]

theorem push_new (r : Answers Γ) (x : Tree Γ) :
    push r x (newSlot Γ) = cast (newSlot_get Γ).symm x := by
  simp only [push, ownerEnv_newSlot]

def reply (w : Tree (sig 0)) : Answers (sig 1) :=
  push (fun i => False.elim (by have := i.isLt; simp [sig] at this)) w

/-- `Path r u v` reads from `v` down to `u` with answers `r`. -/
inductive Path (r : Answers Γ) : Tree Γ → Tree Γ → Prop
  | refl (t) : Path r t t
  | trans {t u v} : Path r t u → Path r u v → Path r t v
  | succ (t) : Path r t (.s t)
  | lim (f : ℕ → Tree Γ) (n : ℕ) : Path r (f (n + 1)) (.lim f)
  | ask (i : Fin Γ.length) (f : Γ.get i → Tree Γ) : Path r (f (r i)) (.ask i f)

def Incr (r : Answers Γ) (g : U Γ) := ∀ v, Path r v (g v)

def Extensive (r : Answers Γ) (c : C Γ) :=
  ∀ g, Incr r g → ∀ v, Path r (g v) (c g v)

theorem Extensive.incr {r : Answers Γ} {c : C Γ} (h : Extensive r c)
    {g : U Γ} (hg : Incr r g) : Incr r (c g) :=
  fun v => (hg v).trans (h g hg v)

theorem nodeF_path {r : Answers Γ} {g : U Γ} (hg : Incr r g) (v : Tree Γ) :
    Path r (g v) (nodeF g .z v) := by
  rw [nodeF]
  exact (hg (g v)).trans (Path.lim (dy g v) 0)

theorem nodeB_path {r : Answers Γ} {c : C Γ} (hc : Extensive r c)
    {g : U Γ} (hg : Incr r g) (v : Tree Γ) :
    Path r (c g v) (nodeB c .z g v) := by
  rw [nodeB]
  exact (hc (c g) (hc.incr hg) v).trans (Path.lim (fun n => dy c g n v) 0)

/-- Structural equations common to the plain and the request algebras. -/
structure Equations (A : Algs Γ) : Prop where
  isuc : ∀ d t, A.i d (.s t) = .lim (dy (fun e => A.i e t) d)
  ilim : ∀ d f, A.i d (.lim f) = .lim fun n => A.i d (f n)
  iask : ∀ d i f, A.i d (.ask i f) = .ask i fun z => A.i d (f z)
  fsuc : ∀ g t v, A.f g (.s t) v = .lim fun n => dy (fun u => A.f u t) g n v
  flim : ∀ g f v, A.f g (.lim f) v = .lim fun n => A.f g (f n) v
  fask : ∀ g i f v, A.f g (.ask i f) v = .ask i fun z => A.f g (f z) v
  bsuc : ∀ c t g v, A.b c (.s t) g v = .lim fun n => dy (fun e => A.b e t) c n g v
  blim : ∀ c f g v, A.b c (.lim f) g v = .lim fun n => A.b c (f n) g v
  bask : ∀ c i f g v, A.b c (.ask i f) g v = .ask i fun z => A.b c (f z) g v

structure Bounds (r : Answers Γ) (A : Algs Γ) : Prop where
  i : ∀ d t, Path r (.s d) (A.i d t)
  f : ∀ g, Incr r g → ∀ t v, Path r (nodeF g .z v) (A.f g t v)
  b : ∀ c, Extensive r c → ∀ t g, Incr r g → ∀ v, Path r (nodeB c .z g v) (A.b c t g v)

theorem Bounds.incr {r : Answers Γ} {A : Algs Γ} (h : Bounds r A)
    {g : U Γ} (hg : Incr r g) (t : Tree Γ) : Incr r (A.f g t) :=
  fun v => (hg v).trans ((nodeF_path hg v).trans (h.f _ hg t v))

theorem Bounds.extensive {r : Answers Γ} {A : Algs Γ} (h : Bounds r A)
    {c : C Γ} (hc : Extensive r c) (t : Tree Γ) : Extensive r (A.b c t) :=
  fun g hg v => (hc g hg v).trans ((nodeB_path hc hg v).trans (h.b _ hc t g hg v))

theorem bounds_of_zero (r : Answers Γ) {A : Algs Γ} (h : Equations A)
    (hi : ∀ d, Path r (.s d) (A.i d .z))
    (hf : ∀ g, Incr r g → ∀ v, Path r (nodeF g .z v) (A.f g .z v))
    (hb : ∀ c, Extensive r c → ∀ g, Incr r g → ∀ v, Path r (nodeB c .z g v) (A.b c .z g v)) :
    Bounds r A := by
  constructor
  · intro d t
    induction t generalizing d with
    | z => exact hi d
    | s t ih =>
      rw [h.isuc]
      exact (ih d).trans (((Path.succ _).trans (ih (A.i d t))).trans
        (Path.lim (dy (fun e => A.i e t) d) 0))
    | lim f ih => rw [h.ilim]; exact (ih 1 _).trans (Path.lim (fun z => A.i d (f z)) 0)
    | ask i f ih => rw [h.iask]; exact (ih (r i) _).trans (Path.ask i (fun z => A.i d (f z)))
  · intro g hg t
    induction t generalizing g with
    | z => exact hf g hg
    | s t ih =>
      intro v
      rw [h.fsuc]
      have h' : Incr r (A.f g t) := fun x =>
        (hg x).trans ((nodeF_path hg x).trans (ih _ hg x))
      exact (ih g hg v).trans (((nodeF_path h' v).trans (ih _ h' v)).trans
        (Path.lim (fun n => dy (fun u => A.f u t) g n v) 0))
    | lim f ih => intro v; rw [h.flim]; exact (ih 1 _ hg v).trans (Path.lim (fun z => A.f g (f z) v) 0)
    | ask i f ih => intro v; rw [h.fask]; exact (ih (r i) _ hg v).trans (Path.ask i (fun z => A.f g (f z) v))
  · intro c hc t
    induction t generalizing c with
    | z => exact hb c hc
    | s t ih =>
      intro g hg v
      rw [h.bsuc]
      have h' : Extensive r (A.b c t) := fun u hu x =>
        (hc u hu x).trans ((nodeB_path hc hu x).trans (ih _ hc u hu x))
      exact (ih c hc g hg v).trans (((nodeB_path h' hg v).trans (ih _ h' g hg v)).trans
        (Path.lim (fun n => dy (fun e => A.b e t) c n g v) 0))
    | lim f ih => intro g hg v; rw [h.blim]; exact (ih 1 _ hc g hg v).trans (Path.lim (fun z => A.b c (f z) g v) 0)
    | ask i f ih => intro g hg v; rw [h.bask]; exact (ih (r i) _ hc g hg v).trans (Path.ask i (fun z => A.b c (f z) g v))

theorem node_equations (Γ : List Type) : Equations (nodeAlgs Γ) := by
  constructor <;> intros <;> rfl

theorem req_equations (i : Fin Γ.length) (L : Γ.get i → Tree Γ) (A : Algs Γ) :
    Equations (reqAlgs i L A) := by
  constructor <;> intros <;> rfl

theorem node_bounds (r : Answers Γ) : Bounds r (nodeAlgs Γ) := by
  apply bounds_of_zero r (node_equations Γ) <;> intros <;> exact .refl _

theorem req_bounds {r : Answers Γ} (i : Fin Γ.length) (L : Γ.get i → Tree Γ)
    {A : Algs Γ} (h : Bounds r A) : Bounds r (reqAlgs i L A) := by
  apply bounds_of_zero r (req_equations i L A)
  · intro d
    exact (h.i d (L (r i))).trans (Path.ask i (fun z => A.i d (L z)))
  · intro g hg v
    exact (h.f _ hg (L (r i)) v).trans (Path.ask i (fun z => A.f g (L z) v))
  · intro c hc g hg v
    exact (h.b _ hc (L (r i)) _ hg v).trans (Path.ask i (fun z => A.b c (L z) g v))

theorem ready_bounds (r : Answers Γ) {G : Config Γ} (R : Ready G) (i : Fin Γ.length) :
    Bounds r (R.alg i) := by
  induction he : i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
    rw [Ready.alg]
    apply req_bounds
    split
    · exact node_bounds _
    · rename_i j hj
      exact ih j (he ▸ R.wellTyped i j hj) _ rfl

theorem bounded_bounds (r : Answers Γ) {G : Config Γ} (R : Ready G) (o : DotConeForest.Form)
    (h : Bounded Γ.length o) : Bounds r (boundedAlgs R o h) := by
  unfold boundedAlgs
  split
  · exact node_bounds _
  · exact ready_bounds _ _ _

theorem bounded_equations {G : Config Γ} (R : Ready G) (o : DotConeForest.Form)
    (h : Bounded Γ.length o) : Equations (boundedAlgs R o h) := by
  unfold boundedAlgs
  split
  · exact node_equations _
  · rw [Ready.alg]; exact req_equations _ _ _

theorem canonical_bounds {k : ℕ} (r : Answers (sig k)) : Bounds r (algsK k) :=
  bounded_bounds r _ _ _

theorem canonical_equations (k : ℕ) : Equations (algsK k) :=
  bounded_equations _ _ _

theorem inner_bounds {k : ℕ} (r : Answers (sig (k + 1))) : Bounds r (innerAlgK k) :=
  bounded_bounds r _ _ _

theorem inner_equations (k : ℕ) : Equations (innerAlgK k) :=
  bounded_equations _ _ _

section Maps

variable {A : Algs Γ} {r : Answers Γ}

theorem path_i (h : Equations A) (lo : Bounds r A) (d : Tree Γ) {u v : Tree Γ}
    (l : Path r u v) : Path r (A.i d u) (A.i d v) := by
  induction l with
  | refl => exact .refl _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | succ t =>
    rw [h.isuc]
    exact ((Path.succ _).trans (lo.i (A.i d t) t)).trans
      (Path.lim (dy (fun e => A.i e t) d) 0)
  | lim f n => rw [h.ilim]; exact Path.lim (fun j => A.i d (f j)) n
  | ask i f => rw [h.iask]; exact Path.ask i (fun z => A.i d (f z))

theorem path_b (h : Equations A) (lo : Bounds r A) {c : C Γ} (hc : Extensive r c)
    {g : U Γ} (hg : Incr r g) (x : Tree Γ) {u v : Tree Γ}
    (l : Path r u v) : Path r (A.b c u g x) (A.b c v g x) := by
  induction l with
  | refl => exact .refl _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | succ t =>
    rw [h.bsuc]
    have ht := lo.extensive hc t
    exact ((nodeB_path ht hg x).trans (lo.b _ ht t _ hg x)).trans
      (Path.lim (fun n => dy (fun e => A.b e t) c n g x) 0)
  | lim f n => rw [h.blim]; exact Path.lim (fun j => A.b c (f j) g x) n
  | ask i f => rw [h.bask]; exact Path.ask i (fun z => A.b c (f z) g x)

theorem Path.weaken {u v : Tree Γ} (l : Path r u v) (x : Tree Γ) :
    Path (push r x) (weaken u) (weaken v) := by
  induction l with
  | refl => exact .refl _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | succ t => exact .succ (DotConeOwnerComposition.weaken t)
  | lim f n => exact .lim (fun j => DotConeOwnerComposition.weaken (f j)) n
  | ask i f =>
    have h := Path.ask (r := push r x) (oldSlot i)
      (fun z => DotConeOwnerComposition.weaken (f (cast (oldSlot_get i) z)))
    rw [push_old, cast_cast] at h
    exact h

end Maps

section Read

variable {k : ℕ} {r : Answers (sig k)}

theorem read_path {c : C (sig k)} (hc : Extensive r c) (t : Tree (sig (k + 1)))
    {g : U (sig k)} (hg : Incr r g) (v : Tree (sig k)) :
    Path r (c g v) (readScoped (zeroK k) c t g v) := by
  induction t generalizing c g v with
  | z =>
    exact (nodeB_path hc hg v).trans ((canonical_bounds r).b _ hc v _ hg v)
  | s t ih =>
    have he : Extensive r (readScoped (zeroK k) c t) := by
      intro u hu x
      exact (hc u hu x).trans (ih hc hu x)
    rw [DotConeOwnerComposition.readScoped.eq_def]
    exact (ih hc hg v).trans ((ih he hg v).trans (Path.lim
      (fun n => dy (fun e => readScoped (zeroK k) e t) c n g v) 0))
  | lim f ih =>
    rw [DotConeOwnerComposition.readScoped.eq_def]
    exact (ih 1 hc hg v).trans (Path.lim (fun n => readScoped (zeroK k) c (f n) g v) 0)
  | ask i f ih =>
    rw [DotConeOwnerComposition.readScoped.eq_def]
    dsimp only
    split
    · exact ih _ hc hg v
    · rename_i j b _
      exact (ih (b (r j)) hc hg v).trans
        (Path.ask j (fun z => readScoped (zeroK k) c (f (b z)) g v))

theorem extensive_read {c : C (sig k)} (hc : Extensive r c) (t : Tree (sig (k + 1))) :
    Extensive r (readScoped (zeroK k) c t) :=
  fun _ hg v => (hc _ hg v).trans (read_path hc t hg v)

theorem path_read {c : C (sig k)} (hc : Extensive r c) {g : U (sig k)} (hg : Incr r g)
    {x : Tree (sig k)} {u v : Tree (extend (sig k))} (l : Path (push r x) u v) :
    Path r (readScoped (zeroK k) c u g x) (readScoped (zeroK k) c v g x) := by
  induction l with
  | refl => exact .refl _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | succ t =>
    exact (read_path (extensive_read hc t) t hg x).trans (Path.lim
      (fun n => dy (fun e => readScoped (zeroK k) e t) c n g x) 0)
  | lim f n =>
    exact .lim (fun j => readScoped (zeroK k) c (f j) g x) n
  | ask i f =>
    rw [DotConeOwnerComposition.readScoped.eq_def (zeroK k) c (.ask i f)]
    dsimp only [push]
    cases h : ownerEnv x i with
    | supplied a => exact .refl _
    | relay j b => exact Path.ask j (fun z => readScoped (zeroK k) c (f (b z)) g x)

theorem incr_seed (r : Answers (sig k)) : Incr r (seedK k) :=
  fun v => (Path.succ v).trans ((canonical_bounds r).i v v)

theorem extensive_mu (r : Answers (sig k)) : Extensive r (muK k) :=
  fun g hg v => (nodeF_path hg v).trans ((canonical_bounds r).f g hg v v)

theorem pending_zero_path (r : Answers (sig k)) (v : Tree (sig k)) :
    Path r (nodeF (seedK k) .z v) (pendingK k 0 v) :=
  ((canonical_bounds r).f _ (incr_seed r) v v).trans
    (read_path (extensive_mu r)
      (singleHead (canonEnv k).R (canonEnv k).o (canonEnv k).h v) (incr_seed r) v)

theorem incr_pending_zero (r : Answers (sig k)) : Incr r (pendingK k 0) :=
  fun v => (incr_seed r v).trans ((nodeF_path (incr_seed r) v).trans (pending_zero_path r v))

end Read

theorem path_stageRel {w : Tree (sig 0)} {u v : Tree (sig 1)} (h : Path (reply w) u v) :
    stageRel 0 w u v := by
  intro ds c q hq hc g hg
  induction h with
  | refl => exact le_rfl
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | succ t => exact (evalM_evalStage_lt_succ ds hq hc hg t).le
  | lim f n =>
    rw [evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c g (f (j + 1)) w)) n
  | ask j f =>
    have ej : j = newSlot (sig 0) := eq_newSlot_of_not_old j (by simp [sig])
    subst j
    rw [evalStage_ask_new, reply, push_new]
    exact le_rfl

#print axioms pending_zero_path
#print axioms path_read
#print axioms path_stageRel

end LogicUnity.CrossRepo.ConeDownGlobal
