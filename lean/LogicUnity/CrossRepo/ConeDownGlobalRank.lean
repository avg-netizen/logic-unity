import LogicUnity.CrossRepo.ConeDownGlobalPaths
import LogicUnity.CrossRepo.ConeDownFamilyUnionJoin

/-!
# A family rank with iteration as an elimination rule

Use all tests respecting fixed-answer paths, zero and successor. The class
contains the existing multi-stage lower test. A body action, or a tree action
at any stage, can itself be a test in this class. Applying a rank derivation
to such a test proves iteration without extracting a predecessor of the rank.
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

abbrev Low (α : Type) := TestK 2 0 α
abbrev T₀ := Tree (sig 0)
abbrev T₁ := Tree (sig 1)
abbrev T₂ := Tree (sig 2)

def Next {α : Type} (s : α → α) (P : Fam α) : Fam α :=
  fun w => ∃ u, P u ∧ w = s u

def All {α : Type} (B : α → Prop) (P : Fam α) : Prop := ∀ a, P a → B a

def leafRel : RelK 0 T₁ := fun w => Path (reply w)

structure Admissible (A : Low T₁) : Prop where
  path : ∀ {w x y}, leafRel w x y → A.r w x y
  zero : ∀ p X, A.R p 0 X
  succ : ∀ {p t X}, A.R p t X → A.R p (t + 1) (Next Tree.s X)

/-- The least family test with these three properties. -/
def Rated : Check T₁ := fun p t X => ∀ A : Low T₁, Admissible A → A.R p t X

def rating : Low T₁ where
  r := leafRel
  refl := fun _ _ => .refl _
  R := Rated
  join := by
    intro p t P first co A hA
    have lower {q w} (h : PartK 0 leafRel Rated P q w) :
        PartK 0 A.r A.R P q w := by
      obtain ⟨L, l, s⟩ := h
      refine ⟨L, l A hA, ?_⟩
      intro x hx y hy
      obtain ⟨v, hv, e⟩ := s hx hy
      exact ⟨v, hv, hA.path e⟩
    obtain ⟨b, bp, w, h⟩ := first
    refine A.join ⟨b, bp, w, lower h⟩ ?_
    intro a e l h z hz c
    obtain ⟨q, qa, u, zu, d⟩ := co a e l h z hz c
    exact ⟨q, qa, u, zu, lower d⟩

theorem rated_zero (p : O) (X : Fam T₁) : Rated p 0 X :=
  fun _ h => h.zero p X

theorem rated_succ {p t : O} {X : Fam T₁} (h : Rated p t X) :
    Rated p (t + 1) (Next Tree.s X) := fun A a => a.succ (h A a)

theorem rated_multi {p t : O} {X : Fam T₁} (h : Rated p t X) :
    MultiStrongKF 2 0 (by omega) p t X := by
  apply h (MTest 2 0 (by omega))
  exact ⟨fun l => path_stageRel l,
    fun q P => multiStrongKF_weaken (multiStrongKF_omegaN_all (by omega : 0 < 2) q P)
      le_rfl zero_le,
    fun l => ConeDownFamilyUnionJoin.multiStrongKF_succ l⟩

theorem rated_weaken {p t q v : O} {X : Fam T₁} (h : Rated p t X) (l : p ≤ q) (e : v ≤ t) :
    Rated q v X := rating.weaken h l e

theorem rated_project {p t : O} {X Y : Fam T₁} (h : Rated p t X)
    (s : DropK 0 leafRel p Y X) : Rated p t Y :=
  rating.project h s

theorem rated_join {p t : O} {X : Fam T₁}
    (co : ∀ a, E a → p < a → a < ΩN 1 → ∀ z < t, Hull 0 a z →
      ∃ q < a, ∃ w, z < w ∧ Rated q w X) : Rated p t X := by
  refine rating.join ⟨p, le_rfl, 0, X, rated_zero _ _, fun _ _ _ h => ⟨_, h, .refl _⟩⟩ ?_
  intro a e pa la z hz c
  obtain ⟨q, qa, w, l, d⟩ := co a e pa la z hz c
  exact ⟨q, qa, w, l, X, d, fun _ _ _ h => ⟨_, h, .refl _⟩⟩

theorem rated_cofinal {p t : O} {X : Fam T₁}
    (co : ∀ z < t, ∃ w, z < w ∧ Rated p w X) : Rated p t X :=
  rated_join fun _ _ l _ z hz _ => ⟨p, l, co z hz⟩

section Lift

variable {α β : Type}

/-- Promote a test, restricting the initial family to elements satisfying `B`. -/
def Action (A : Low α) (B : α → Prop) (op : α → β → α) : Check β :=
  fun p t L => ∀ ⦃q v G⦄, p ≤ q → All B G → A.R q v G → A.R q (bill v t) (pair op G L)

def promote (A : Low α) (B : α → Prop) (op : α → β → α)
    (r : RelK 0 β) (re : ∀ w b, r w b b)
    (mo : ∀ {w x y}, r w x y → ∀ g, B g → A.r w (op g x) (op g y)) : Low β where
  r := r
  refl := re
  R := Action A B op
  join := by
    intro p t P first co q v G pq hG d
    have sub {b w} (h : PartK 0 r (Action A B op) P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        PartK 0 A.r A.R (pair op G P) c (bill v w) := by
      obtain ⟨L, l, s⟩ := h
      refine ⟨_, l bc hG (A.weaken d qc le_rfl), ?_⟩
      rintro x hx _ ⟨g, hg, y, hy, rfl⟩
      obtain ⟨u, hu, hle⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨g, hg, u, hu, rfl⟩, mo hle g (hG g hg)⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine A.join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa la z hz c
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨q, qa, _, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
        (zero_le (a := u)))), sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, hy, fy, m⟩ := interpolate_gen (by omega : 0 < 2) e c ht v hz
    obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) la y hy fy
    exact ⟨_, max_lt ba qa, bill v w,
      m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
      sub s (le_max_left ..) (le_max_right ..)⟩

/-- The successor step for an action whose iterations preserve the side condition. -/
theorem action_succ {A : Low α} {B : α → Prop} {op : α → β → α}
    {s : β → β} {p t : O} {L : Fam β}
    (closed : ∀ g, B g → ∀ b, L b → B (op g b))
    (sel : ∀ w g b n, A.r w (dy (fun e => op e b) g (n + 1)) (op g (s b)))
    (d : Action A B op p t L) : Action A B op p (t + 1) (Next s L) := by
  intro q v G pq hG e
  have aux (j : ℕ) : ∃ H, All B H ∧ A.R q (v + ω ^ t * (j : O)) H ∧
      ∀ g, G g → ∀ b, L b → H ((fun a => op a b)^[j] g) := by
    induction j with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero]
      exact ⟨G, hG, e, fun _ h _ _ => h⟩
    | succ j ih =>
      obtain ⟨H, hH, h, l⟩ := ih
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      refine ⟨_, ?_, d pq hH h, ?_⟩
      · rintro _ ⟨g, hg, b, hb, rfl⟩
        exact closed g (hH g hg) b hb
      · intro g hg b hb
        rw [Function.iterate_succ_apply']
        exact ⟨_, l g hg b hb, b, hb, rfl⟩
  have sub (n : ℕ) : PartK 0 A.r A.R (pair op G (Next s L)) q
      (v + ω ^ t * ((2 ^ (n + 1) : ℕ) : O)) := by
    obtain ⟨H, _, h, m⟩ := aux (2 ^ (n + 1))
    refine ⟨H, h, ?_⟩
    rintro w _ _ ⟨g, hg, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨_, m g hg b hb, sel w g b n⟩
  rw [bill, opow_add_one]
  refine A.join ⟨q, le_rfl, _, sub 0⟩ ?_
  intro a _ qa _ z hz _
  have norm := (isNormal_add_right v).comp (isNormal_mul_right (opow_pos t omega0_pos))
  obtain ⟨j, hj⟩ := O11Gain2.dyCof norm hz
  have hj' : z < v + ω ^ t * ((2 ^ (j + 1) : ℕ) : O) :=
    hj.trans (norm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
  exact ⟨q, qa, _, hj', sub j⟩

/-- Apply a rank derivation to the test given by an iteration operation. -/
theorem rated_action (A : Low α) (B : α → Prop) (op : α → T₁ → α)
    (mo : ∀ {w x y}, leafRel w x y → ∀ g, B g → A.r w (op g x) (op g y))
    (zero : ∀ q Y, Action A B op q 0 Y)
    (closed : ∀ g, B g → ∀ b, B (op g b))
    (sel : ∀ w g b n, A.r w (dy (fun e => op e b) g (n + 1)) (op g (.s b)))
    {p i : O} {X : Fam T₁} (h : Rated p i X) : Action A B op p i X :=
  h (promote A B op leafRel (fun _ _ => .refl _) mo)
    ⟨fun d => d, zero, fun d => action_succ (fun g hg b _ => closed g hg b) sel d⟩

end Lift

def Any {α : Type} (_ : α) := True

theorem all_any {α : Type} (P : Fam α) : All Any P := fun _ _ => trivial

theorem rated_i {p i : O} {X : Fam T₁} (h : Rated p i X) :
    Action rating Any (algsK 1).i p i X := by
  apply rated_action rating Any (algsK 1).i _ _ _ _ h
  · exact fun {w _ _} l d _ =>
      path_i (canonical_equations 1) (canonical_bounds (reply w)) d l
  · intro q Y r v G _ _ d
    rw [bill, opow_zero]
    apply rating.project (rated_succ d)
    rintro w _ _ ⟨g, hg, y, _, rfl⟩
    exact ⟨_, ⟨g, hg, rfl⟩, (canonical_bounds (reply w)).i g y⟩
  · exact fun _ _ _ => trivial
  · intro w g b n
    rw [(canonical_equations 1).isuc]
    exact Path.lim _ n

theorem rated_seed {p i : O} {X : Fam T₁} (h : Rated p i X) :
    Rated p (bill i i) (Next (seedK 1) X) := by
  apply rated_project (rated_i h le_rfl (all_any X) h)
  rintro w _ _ ⟨x, hx, rfl⟩
  exact ⟨_, ⟨x, hx, x, hx, rfl⟩, .refl _⟩

theorem rated_pending_zero {p i : O} {X : Fam T₁} (h : Rated p i X) :
    Rated p (nextRef 0 i) (Next (pendingK 1 0) X) := by
  let f : O → O := fun s => bill s s
  have it (n : ℕ) : Rated p (f^[n] i) (Next ((seedK 1)^[n]) X) := by
    induction n with
    | zero =>
      apply rated_project h
      rintro _ _ _ ⟨x, hx, rfl⟩
      exact ⟨_, hx, .refl _⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      apply rated_project (rated_seed ih)
      rintro _ _ _ ⟨x, hx, rfl⟩
      rw [Function.iterate_succ_apply']
      exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, .refl _⟩
  apply rated_cofinal
  intro z hz
  obtain ⟨n, hn⟩ := ConeDownLaneSTower.dyadic_bill_cofinal i (hz.trans_le nextRef_zero_le_nfp_opow)
  refine ⟨_, hn, rated_project (it (2 ^ (n + 1))) ?_⟩
  rintro w _ _ ⟨x, hx, rfl⟩
  exact ⟨_, ⟨x, hx, rfl⟩,
    (Path.lim (dy (seedK 1) x) n).trans (pending_zero_path (reply w) x)⟩

/-- Reading an arbitrary level-zero owner into the plain node operation. -/
def basicOp (d : T₁) (x : T₀) : T₁ := nodeI d (weaken x)

theorem scheme_basicOp : SchemeK 2 0 rating basicOp where
  trans := fun p q => Path.trans p q
  lim := fun _ g f n => Path.lim (fun j => basicOp g (f j)) n
  suc := fun _ g b n => Path.lim (dy (fun e => basicOp e b) g) n
  ask := by intro _ _ j; exact absurd j.isLt (by simp [sig])
  zero_all := by
    intro p t P d
    apply rating.project (rated_succ d)
    rintro w _ _ ⟨g, hg, y, _, rfl⟩
    exact ⟨_, ⟨g, hg, rfl⟩, (node_bounds (reply w)).i g (weaken y)⟩

/-- The branch equality in `evalStage_algsK_i_zero`, before taking a stage. -/
theorem inner_zero_path {k : ℕ} (r : Answers (sig k)) (x : Tree (sig k)) (d : Tree (sig (k + 1))) :
    Path (push r x) ((innerAlgK k).i d (weaken x)) ((algsK (k + 1)).i d .z) := by
  have hi : (algsK (k + 1)).i d .z =
      .ask (newSlot (sig k)) fun z => (innerAlgK k).i d ((canonEnv (k + 1)).R.liftReply (newSlot (sig k)) z) := by
    change ((canonEnv (k + 1)).R.alg (newSlot (sig k))).i d .z = _
    rw [Ready.alg]
    simp only [reqAlgs, foldReqI]
    congr 1
    funext z
    have hform : (canonEnv (k + 1)).G.form (newSlot (sig k)) = (canonEnv k).o :=
      Config.form_new (canonEnv k).G (canonEnv k).o _
    simp only [innerAlgK, boundedAlgs]
    split
    · rename_i h1
      split
      · rfl
      · rename_i j _ _ h2 _
        rw [hform] at h1
        cases h1.symm.trans h2
    · rename_i j1 h1
      split
      · rename_i h2 _
        rw [hform] at h1
        cases h1.symm.trans h2
      · rename_i j2 _ _ h2 _
        rw [hform] at h1
        cases Option.some.inj (h1.symm.trans h2)
        rfl
  have hlift : (canonEnv (k + 1)).R.liftReply (newSlot (sig k)) (cast (newSlot_get (sig k)).symm x) = weaken x := by
    change (if h : (newSlot (sig k)).val < (sig k).length then _ else weaken (cast (castSlotNew _ h) _)) = _
    have hnot : ¬ (newSlot (sig k)).val < (sig k).length := by simp [newSlot]
    rw [dif_neg hnot]
    congr 1
    apply eq_of_heq
    exact (cast_heq _ _).trans (cast_heq _ _)
  rw [hi]
  have h := Path.ask (r := push r x) (newSlot (sig k))
    (fun a => (innerAlgK k).i d ((canonEnv (k + 1)).R.liftReply (newSlot (sig k)) a))
  rw [push_new] at h
  rw [← hlift]
  exact h


theorem seed_zero_path (w : T₀) : Path (reply w) (basicOp .z w) (seedK 1 .z) :=
  inner_zero_path (k := 0) (fun i => False.elim (by have := i.isLt; simp [sig] at this)) w .z

/-- A genuine entry into the epsilon inputs at `Ω₁`, obtained using the owner diagonal. -/
theorem rated_seed_zero : Rated 0 (ΩN 1) (one (seedK 1 .z)) := by
  have h : rating.R 0 (bill 0 (ΩN 1)) (one (seedK 1 .z)) := by
    apply diagonalK (by omega : 0 < 2) scheme_basicOp (rated_zero 0 (one .z))
    rintro w _ _ rfl
    exact ⟨.z, rfl, seed_zero_path w⟩
  have eq : bill 0 (ΩN 1) = ΩN 1 := by simp [bill, omegaN_succ_E 0]
  rwa [eq] at h

#print axioms rated_multi
#print axioms rated_action
#print axioms rated_pending_zero
#print axioms rated_seed_zero

end LogicUnity.CrossRepo.ConeDownGlobal
