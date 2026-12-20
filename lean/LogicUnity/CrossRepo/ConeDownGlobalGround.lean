import LogicUnity.CrossRepo.ConeDownGlobalRank

/-!
# Local reflection on a family of inputs

An operator acts at an epsilon input `b` on the indices in its upper hull.
A hull interpolation theorem proves the lower-test join. The variable index
`b` itself covers exactly the demands below `Ω₂` visible at that input.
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

abbrev U₁ := U (sig 1)
abbrev C₁ := C (sig 1)

/-- An input to the upper test. -/
structure Input (b : O) : Prop where
  e : E b
  low : ΩN 1 ≤ b
  high : b < ΩN 2

theorem input_one : Input (ΩN 1) :=
  ⟨omegaN_succ_E 0, le_rfl, omegaN_strictMono (by omega : 1 < 2)⟩

def Visible (b t u : O) : Prop := u = 0 ∨ u < t ∧ Hull 1 b u

theorem Visible.le {b t u : O} (h : Visible b t u) : u ≤ t := by
  rcases h with rfl | ⟨l, _⟩
  · exact zero_le
  · exact l.le

def outputs (G : Fam U₁) (X : Fam T₁) := pair (fun g x => g x) G X

def Ground : Check U₁ :=
  fun p t G => ∀ ⦃q b X⦄, p ≤ q → Input b → Rated q b X →
    ∀ ⦃u⦄, Visible b t u → Rated q (nextRef u b) (outputs G X)

abbrev Observe (α : Type) := T₀ → T₁ → α → α → Prop

def opObs : Observe U₁ := fun w x g f => Path (reply w) (g x) (f x)

def uniform {α : Type} (R : Observe α) : RelK 0 α :=
  fun w u v => ∀ x, R w x u v

def ground : Low U₁ where
  r := uniform opObs
  refl := fun _ _ _ => .refl _
  R := Ground
  join := by
    intro p t G first co q b X pq hb hx u hu
    have piece {s v r y : O} (h : PartK 0 (uniform opObs) Ground G s v)
        (sr : s ≤ r) (qr : q ≤ r) (hy : Visible b v y) :
        Rated r (nextRef y b) (outputs G X) := by
      obtain ⟨L, d, sub⟩ := h
      apply rated_project (d sr hb (rated_weaken hx qr le_rfl) hy)
      rintro w hw _ ⟨g, hg, x, hX, rfl⟩
      obtain ⟨f, hf, l⟩ := sub (sr.trans hw) hg
      exact ⟨_, ⟨f, hf, x, hX, rfl⟩, l x⟩
    rcases hu with rfl | ⟨lt, mem⟩
    · obtain ⟨s, sp, v, h⟩ := first
      exact piece h (sp.trans pq) le_rfl (Or.inl rfl)
    apply rated_join
    intro a e qa la z hz c
    obtain ⟨y, yu, ya, yb, zy⟩ := nextRef_interpolate e hb.e la hb.high hb.low mem c hz
    obtain ⟨s, sa, v, yv, h⟩ := co a e (pq.trans_lt qa) la y (yu.trans_lt lt) ya
    exact ⟨max s q, max_lt sa qa, _, zy,
      piece h (le_max_left ..) (le_max_right ..) (Or.inr ⟨yv, yb⟩)⟩

theorem pending_zero_ground : Ground 0 0 (one (pendingK 1 0)) := by
  intro q b X _ _ h u hu
  obtain rfl := le_antisymm hu.le (zero_le (a := u))
  apply rated_project (rated_pending_zero h)
  rintro _ _ _ ⟨_, rfl, x, hx, rfl⟩
  exact ⟨_, ⟨x, hx, rfl⟩, .refl _⟩

section Diagonal

variable {α β : Type}

/-- A varying index covers the part of `t` visible at every epsilon input. -/
def Covers (f : O → O) (t : O) : Prop :=
  ∀ ⦃b⦄, Input b → ∀ ⦃u⦄, u < t → Hull 1 b u → u < f b

theorem covers_id : Covers id (ΩN 2) :=
  fun _ hb _ l h => oldHull_gen (by omega : 1 < 2) hb.e l h

theorem Covers.bill {f : O → O} {t : O} (h : Covers f t) (v : O) :
    Covers (fun b => bill v (f b)) (bill v t) := by
  intro b hb u l hu
  rcases eq_zero_or_pos t with rfl | ht
  · exact l.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos zero_le))
  obtain ⟨y, yt, hy, uy⟩ := interpolate_gen (by omega : 1 < 2) hb.e hu ht v l
  exact uy.trans_le (add_le_add le_rfl
    (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt (h hb yt hy))))

/-- Selection is local to the very family whose rank is being used at the input. -/
def Select (R : Observe α) (q : O) (X : Fam T₁) (P L : Fam α) : Prop :=
  ∀ ⦃w⦄, q ≤ evalM 0 w → ∀ ⦃x⦄, X x → ∀ ⦃v⦄, P v → ∃ u, L u ∧ R w x u v

def Diagonal (A : Low α) (R : Observe α) : Prop :=
  ∀ ⦃p t P f⦄, Covers f t →
    (∀ ⦃q b X⦄, p ≤ q → Input b → Rated q b X →
      ∃ L, A.R q (f b) L ∧ Select R q X P L) → A.R p t P

theorem ground_diagonal : Diagonal ground opObs := by
  intro p t G f cover sel q b X pq hb hX u hu
  obtain ⟨L, d, s⟩ := sel pq hb hX
  have hv : Visible b (f b) u := by
    rcases hu with h | ⟨l, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨cover hb l h, h⟩
  apply rated_project (d le_rfl hb hX hv)
  rintro w hw _ ⟨g, hg, x, hx, rfl⟩
  obtain ⟨a, ha, l⟩ := s hw hx hg
  exact ⟨_, ⟨a, ha, x, hx, rfl⟩, l⟩

/-- Local selection commutes with promotion. In particular, the input family is
available through any number of upper stages. -/
theorem diagonal_lift {A : Low α} {B : α → Prop} {op : α → β → α}
    {D : Low β} (eq : D.R = Action A B op)
    {R : Observe α} (S : Observe β)
    (mo : ∀ {w x u v}, S w x u v → ∀ g, B g → R w x (op g u) (op g v))
    (d : Diagonal A R) : Diagonal D S := by
  intro p t P f cover sel
  rw [eq]
  intro q v G pq hG h
  apply d (cover.bill v)
  intro s b X qs hb hx
  obtain ⟨L, l, choose⟩ := sel (pq.trans qs) hb hx
  rw [eq] at l
  refine ⟨_, l le_rfl hG (A.weaken h qs le_rfl), ?_⟩
  rintro w hw x hX _ ⟨g, hg, a, ha, rfl⟩
  obtain ⟨u, hu, le⟩ := choose hw hX ha
  exact ⟨_, ⟨g, hg, u, hu, rfl⟩, mo le g (hG g hg)⟩

end Diagonal

#print axioms ground
#print axioms ground_diagonal
#print axioms diagonal_lift

end LogicUnity.CrossRepo.ConeDownGlobal
