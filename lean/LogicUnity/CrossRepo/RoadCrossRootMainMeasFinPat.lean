import LogicUnity.CrossRepo.RoadCrossRootMainMeasFinColl
import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpComp

/-!
# Finitely many relations: products with a point as the second factor

Three relations on the points of the iterates of (order, addition), next to x < y, x + y = z, "closed", x = 1 and "indecomposable":
* `Mark y`: y is one of the points ω, ω^ω, ω^(ω²), …, that is ω^(ω^j) for some j (see `mark_iff` in `RoadCrossRootMainMeasFinNeed` for a description without j);
* `Next x y`: x and y are consecutive points of 1, ω, ω^ω, ω^(ω²), …;
* `Tim x m y`: m is a mark and x·m = y.

A pattern (`Good`) is a decomposed one in which the first point is 1, all points m of facts `Tim` are given as marks, and `Next` is decided for 1 and the
marks. `kv`: the pattern fixes the numbers j of the marks of a minimal copy. `tr`: the pattern in the old language with these numbers.
-/

namespace LogicUnity.CrossRepo.MainMeasFin
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val norm Nm nf nlt ren)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {n : ℕ}

/-- The point ω^(ω^j). -/
noncomputable def pow (j : ℕ) : (plus r h).Iter I := pt r h [(none, [j])]

/-- The points 1, ω, ω^ω, ω^(ω²), … -/
noncomputable def qp : ℕ → (plus r h).Iter I
  | 0 => pt r h [(none, [])]
  | v+1 => pow r h v

def Mark (p : (plus r h).Iter I) : Prop := ∃ j, p = pow r h j

def Next (p q : (plus r h).Iter I) : Prop := ∃ v, p = qp r h v ∧ q = qp r h (v+1)

def Tim (p m q : (plus r h).Iter I) : Prop := ∃ j, m = pow r h j ∧ imul r h j p = q

theorem mul_one' (j : ℕ) : imul r h j (pt r h [((none, []) : Nm I)]) = pow r h j := imul_pt r h j none []

theorem qp_strict : StrictMono (qp r h (I := I)) := by
  refine strictMono_nat_of_lt_succ fun v => ?_
  obtain ⟨s, g⟩ := fine_nonempty r h (∅ : Finset I)
  have o (l : List ℕ) : Over (∅ : Finset I) ((none, l) : Nm I) := fun i hi => absurd hi (by simp)
  cases v with
  | zero =>
    refine (one_lt r h g (o _) (o _)).mpr ?_
    simpa [ex, val] using W_pos 0
  | succ v =>
    refine (one_lt r h g (o _) (o _)).mpr ?_
    simpa [ex, val] using MainMeasCalc.W_strict (Nat.lt_succ_self v)

theorem pow_inj {i j : ℕ} (e : pow r h (I := I) i = pow r h j) : i = j :=
  Nat.succ_injective ((qp_strict r h).injective (a₁ := i+1) (a₂ := j+1) e)

theorem next_qp {v w : ℕ} : Next r h (qp r h v : (plus r h).Iter I) (qp r h w) ↔ w = v + 1 := by
  constructor
  · rintro ⟨k, e1, e2⟩
    rw [(qp_strict r h).injective e1, (qp_strict r h).injective e2]
  · rintro rfl; exact ⟨v, rfl, rfl⟩

theorem tim_pow (j : ℕ) (p q : (plus r h).Iter I) : Tim r h p (pow r h j) q ↔ imul r h j p = q :=
  ⟨fun ⟨i, e, e'⟩ => by rw [pow_inj r h e]; exact e', fun e => ⟨j, rfl, e⟩⟩

/-- The fact of a code: 0 to 4 as before, 5 for `Tim`, 6 for `Mark`, 7 for `Next`. -/
def yh (x : Fin n → (plus r h).Iter I) (c : Cd) (hc : In n c) : Prop :=
  if c.1 < 5 then fholds r h x (factx c hc) else if c.1 = 5 then Tim r h (x ⟨_, hc.1⟩) (x ⟨_, hc.2.1⟩) (x ⟨_, hc.2.2⟩)
    else if c.1 = 6 then Mark r h (x ⟨_, hc.1⟩) else Next r h (x ⟨_, hc.1⟩) (x ⟨_, hc.2.1⟩)

/-- A copy of the pattern: the signed facts are right. -/
def CopY (D : Dat) (x : Fin D.1 → (plus r h).Iter I) : Prop := ∀ f ∈ D.2, ∀ hc : In D.1 f.1, yh r h x f.1 hc ↔ f.2 = true

theorem cop_codes (D : Dat) (x : Fin D.1 → (plus r h).Iter I) :
    Cop r h (patx D) x ↔ ∀ f ∈ D.2, ∀ hc : In D.1 f.1, fholds r h x (factx f.1 hc) ↔ f.2 = true := by
  constructor
  · intro H f hf hc; exact H _ (mem_patx.mpr ⟨f, hf, hc, rfl⟩)
  · intro H g hg
    obtain ⟨f, hf, hc, rfl⟩ := mem_patx.mp hg
    exact H f hf hc

theorem fact_mul (x : Fin n → (plus r h).Iter I) {j a b c : ℕ} (hc : In n (5+j, a, b, c)) :
    fholds r h x (factx (5+j, a, b, c) hc) ↔ imul r h j (x ⟨a, hc.1⟩) = x ⟨b, hc.2.1⟩ := by
  have : factx (5+j, a, b, c) hc = .mul j ⟨a, hc.1⟩ ⟨b, hc.2.1⟩ := by
    have e : 5 + j - 5 = j := by omega
    simp only [factx, if_neg (show ¬ 5 + j < 4 by omega), if_neg (show ¬ 5 + j = 4 by omega), e]
  rw [this]; rfl

end

/-! ### Patterns -/

/-- The point is given as a mark. -/
def Mk (D : Dat) (a : ℕ) : Prop := ((6, a, a, a), true) ∈ D.2

instance (D : Dat) (a : ℕ) : Decidable (Mk D a) := by unfold Mk; infer_instance

/-- The point is the first one, which is 1, or given as a mark. -/
def Qs (D : Dat) (a : ℕ) : Prop := a = 0 ∨ Mk D a

instance (D : Dat) (a : ℕ) : Decidable (Qs D a) := by unfold Qs; infer_instance

/-- Whether b is the next one after a is decided. -/
def Dn (D : Dat) (a b : ℕ) : Prop := ((7, a, b, b), true) ∈ D.2 ∨ ((7, a, b, b), false) ∈ D.2

instance (D : Dat) (a b : ℕ) : Decidable (Dn D a b) := by unfold Dn; infer_instance

/-- The conditions for a single fact. -/
def Ok (D : Dat) (f : Cd × Bool) : Prop := f.1.1 < 8 ∧ In D.1 f.1 ∧ (f.1.1 = 5 → Mk D f.1.2.2.1) ∧
  (f.1.1 = 6 → f.2 = true → Mk D f.1.2.1 ∧ ((4, f.1.2.1, f.1.2.1, f.1.2.1), true) ∈ D.2) ∧ (f.1.1 = 7 → Qs D f.1.2.1 ∧ Mk D f.1.2.2.1)

instance (D : Dat) (f : Cd × Bool) : Decidable (Ok D f) := by unfold Ok; infer_instance

/-- **The patterns**: decomposed, the first point is 1, products only with given marks, and `Next` is decided for 1 and the given marks. -/
def Good (D : Dat) : Prop := IsFull D ∧ ((3, 0, 0, 0), true) ∈ D.2 ∧ (∀ f ∈ D.2, Ok D f) ∧
  ∀ a < D.1, ∀ b < D.1, Qs D a → Mk D b → a ≠ b → Dn D a b

instance (D : Dat) : Decidable (Good D) :=
  have : Decidable (∀ a < D.1, ∀ b < D.1, Qs D a → Mk D b → a ≠ b → Dn D a b) := inferInstance
  have : Decidable (∀ f ∈ D.2, Ok D f) := inferInstance
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The pattern says that a is smaller than b. -/
def Lt (D : Dat) (a b : ℕ) : Prop := ∃ f ∈ D.2, f.2 = true ∧ f.1.1 = 0 ∧ f.1.2.1 = a ∧ f.1.2.2.1 = b

instance (D : Dat) (a b : ℕ) : Decidable (Lt D a b) := by unfold Lt; infer_instance

/-- What a says about the place of b, if a has the place k. -/
def wt (D : Dat) (k a b : ℕ) : ℕ :=
  if ((7, a, b, b), true) ∈ D.2 then k + 1 else if ((7, a, b, b), false) ∈ D.2 ∧ (a = 0 ∨ Lt D a b) then k + 2 else 0

/-- One round. -/
def rd (D : Dat) (v : List ℕ) : List ℕ := (List.range D.1).map fun b => ((List.range D.1).map fun a => wt D (v.getD a 0) a b).foldr max 0

def vt (D : Dat) : ℕ → List ℕ
  | 0 => []
  | t+1 => rd D (vt D t)

/-- **The place of a point** in the sequence 1, ω, ω^ω, …, as the pattern fixes it for minimal copies. -/
def kv (D : Dat) (a : ℕ) : ℕ := (vt D (2 * D.1)).getD a 0

/-- The places fit. -/
def Fits (D : Dat) : Prop := kv D 0 = 0 ∧ ∀ f ∈ D.2, (f.1.1 = 6 → f.2 = true → 1 ≤ kv D f.1.2.1) ∧
  (f.1.1 = 7 → (f.2 = true ↔ kv D f.1.2.2.1 = kv D f.1.2.1 + 1))

instance (D : Dat) : Decidable (Fits D) := by unfold Fits; infer_instance

/-- A number larger than those of all marks. -/
def top (D : Dat) : ℕ := (vt D (2 * D.1)).foldr max 0 + 1

/-- The fact in the old language. -/
def tf (D : Dat) (f : Cd × Bool) : List (Cd × Bool) :=
  if f.1.1 < 5 then [f] else if f.1.1 = 5 then [((5 + (kv D f.1.2.2.1 - 1), f.1.2.1, f.1.2.2.2, 0), f.2)]
    else if f.1.1 = 6 then (if f.2 = true then [((5 + (kv D f.1.2.1 - 1), 0, f.1.2.1, 0), true)]
      else (List.range (top D)).map fun j => ((5 + j, 0, f.1.2.1, 0), false)) else []

/-- **The pattern in the old language**; without copies if the places do not fit. -/
def tr (D : Dat) : Dat := (D.1, D.2.flatMap (tf D) ++ if Fits D then [] else [((0, 0, 0, 0), true)])

theorem foldr_max_le {m : ℕ} : ∀ {l : List ℕ}, (∀ k ∈ l, k ≤ m) → l.foldr max 0 ≤ m
  | [], _ => Nat.zero_le _
  | a :: _, H => max_le (H a List.mem_cons_self) (foldr_max_le fun k hk => H k (List.mem_cons_of_mem _ hk))

theorem kv_top (D : Dat) (a : ℕ) : kv D a < top D := by
  unfold kv top
  rcases lt_or_ge a (vt D (2 * D.1)).length with c | c
  · have := le_foldr_max (List.getElem_mem c)
    rw [List.getD_eq_getElem _ _ c]; omega
  · rw [List.getD_eq_default _ _ c]; omega

theorem rd_get (D : Dat) (v : List ℕ) {b : ℕ} (hb : b < D.1) :
    (rd D v).getD b 0 = ((List.range D.1).map fun a => wt D (v.getD a 0) a b).foldr max 0 := by
  simp [rd, List.getD, hb]

theorem mem_tr {D : Dat} {g : Cd × Bool} : g ∈ (tr D).2 ↔ (∃ f ∈ D.2, g ∈ tf D f) ∨ (¬ Fits D ∧ g = ((0, 0, 0, 0), true)) := by
  by_cases c : Fits D <;> simp [tr, c]

theorem tf_old {D : Dat} {f : Cd × Bool} (l : f.1.1 < 5) : tf D f = [f] := by rw [tf, if_pos l]

/-- The translation is decomposed. -/
theorem tr_full {D : Dat} (F : IsFull D) : IsFull (tr D) := by
  rw [isFull_iff] at F ⊢
  have sub {g : Fx D.1} {b : Bool} (hg : (∃ f, g = .base f) ∨ ∃ a, g = .ind a) (m : (g, b) ∈ patx D) : (g, b) ∈ (patx (tr D) : List (Fx D.1 × Bool)) := by
    obtain ⟨f, hf, hc, e⟩ := mem_patx.mp m
    have e1 := (Prod.mk.inj e).1
    have l5 : f.1.1 < 5 := by
      by_contra c
      have : factx f.1 hc = .mul (f.1.1 - 5) ⟨_, hc.1⟩ ⟨_, hc.2.1⟩ := by rw [factx, if_neg (by omega), if_neg (by omega)]
      rw [this] at e1
      rcases hg with ⟨f, rfl⟩ | ⟨a, rfl⟩ <;> cases e1
    exact mem_patx.mpr ⟨f, mem_tr.mpr (.inl ⟨f, hf, by rw [tf_old l5]; exact List.mem_singleton_self _⟩), hc, e⟩
  have bk {a : Fin D.1} {b : Bool} (m : (.ind a, b) ∈ (patx (tr D) : List (Fx D.1 × Bool))) : (.ind a, b) ∈ patx D := by
    obtain ⟨g, hg, hc, e⟩ := mem_patx.mp m
    have k4 : g.1.1 = 4 := by
      by_contra c
      have e1 := (Prod.mk.inj e).1
      unfold factx at e1
      split_ifs at e1
    rcases mem_tr.mp hg with ⟨f, hf, hg'⟩ | ⟨-, rfl⟩
    · have : g = f := by
        unfold tf at hg'
        split_ifs at hg' with c1 c2 c3 c4
        · exact List.mem_singleton.mp hg'
        · rw [List.mem_singleton.mp hg'] at k4; change 5 + _ = 4 at k4; omega
        · rw [List.mem_singleton.mp hg'] at k4; change 5 + _ = 4 at k4; omega
        · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg'; change 5 + j = 4 at k4; omega
        · exact absurd hg' List.not_mem_nil
      subst this
      exact mem_patx.mpr ⟨g, hf, hc, e⟩
    · exact absurd k4 (by simp)
  have bl {a : Fin D.1} (B : Built (patx D) a) : Built (patx (tr D) : List (Fx D.1 × Bool)) a := by
    induction B with
    | zero a m => exact .zero a (sub (.inl ⟨_, rfl⟩) m)
    | ind a m => exact .ind a (sub (.inr ⟨_, rfl⟩) m)
    | sum a b c m _ _ i1 i2 => exact .sum a b c (sub (.inl ⟨_, rfl⟩) m) i1 i2
  refine ⟨fun a => bl (F.1 a), fun a b ne ha hb => ?_⟩
  obtain ⟨c, hc⟩ := F.2 a b ne (bk ha) (bk hb)
  exact ⟨c, sub (.inl ⟨_, rfl⟩) hc⟩

end LogicUnity.CrossRepo.MainMeasFin
