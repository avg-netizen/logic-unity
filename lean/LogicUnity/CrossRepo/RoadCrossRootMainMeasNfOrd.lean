import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpComp

/-!
# Systems of conditions on exponents: the greedy solution

A decomposed pattern with the maps x ↦ x·ω^(ω^j) says about its indecomposable points ω^e: the order of the exponents e, some equations e c + ω^j = e d,
the negations of others, which exponents are multiples of ω^ω (closed points) and which are 0 (the point 1). Such a system is `Sys`; a solution
(`Sol`) is an increasing sequence of ordinals.

The least solution can be found from below, one exponent after the other, if one knows in advance the gaps: the c, i, f for which every solution has
e c + ω^i ≤ e f. `Gaps` lists the rules for them; they go from larger f to smaller ones. `Grd` describes the greedy sequence: an exponent with an equation is
given by it, any other one is the next possible value above the last one and the gaps.
* `grd_sol`: **if there is any solution, then the greedy sequence is one, and it is below every solution.** There is no going back.
-/

namespace LogicUnity.CrossRepo.MainMeasNf
open Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart (W W_pos W_ne W_le)
open LogicUnity.CrossRepo.MainMeasCalc (W_principal W_strict)

set_option autoImplicit false

universe u

/-! ### Sums with ω^j -/

section
variable {a b : Ordinal.{u}} {i j : ℕ}

/-- Between a and a + ω^j the sum with ω^j does not change. -/
theorem add_absorb (h : a ≤ b) (k : b < a + W j) : b + W j = a + W j := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  have : c < W j := lt_of_add_lt_add_left k
  rw [add_assoc]
  congr 1
  refine le_antisymm ?_ le_add_self
  rw [← not_lt]
  intro l
  have e : IsPrincipal (· + ·) (W.{u} j) := W_principal j
  have : c + W j = W j := by
    rw [show W.{u} j = ω ^ (j : Ordinal.{u}) by rw [W, opow_natCast]] at this ⊢
    exact add_of_omega0_opow_le this le_rfl
  exact absurd l (by rw [this]; exact lt_irrefl _)

theorem W_inj (h : W.{u} i = W j) : i = j := by
  rcases lt_trichotomy i j with c | c | c
  · exact absurd h (W_strict c).ne
  · exact c
  · exact absurd h (W_strict c).ne'

theorem same_pow (h : a ≤ b) (k : b < a + W j) (e : b + W i = a + W j) : i = j :=
  W_inj (add_left_cancel (e.trans (add_absorb h k).symm))

theorem pow_lt (h : a ≤ b) (k : b < a + W j) (e : b + W i < a + W j) : i < j := by
  by_contra c
  refine absurd e (not_lt.mpr ?_)
  rw [← add_absorb h k]
  exact add_le_add le_rfl (W_le (not_lt.mp c))

theorem add_lt (k : b < a + W j) (l : i < j) : b + W i < a + W j := by
  rcases le_total a b with h | h
  · rw [← add_absorb h k]
    exact (add_lt_add_iff_left b).mpr (W_strict l)
  · exact (add_le_add h le_rfl).trans_lt ((add_lt_add_iff_left a).mpr (W_strict l))

theorem W_zero : W.{u} 0 = 1 := by simp [W]

theorem one_le_W : 1 ≤ W.{u} i := by rw [← W_zero]; exact W_le (Nat.zero_le i)

theorem lt_add_W : a < a + W j := lt_add_of_pos_right a (W_pos j)

theorem add_nat_lt (k : b < a + W j) (l : 0 < j) (n : ℕ) : b + n < a + W j := by
  induction n with
  | zero => simpa using k
  | succ n ih =>
    have := add_lt (i := 0) ih l
    rwa [W_zero, add_assoc, ← Nat.cast_succ] at this

/-- The exponents of closed points are the multiples of ω^ω. -/
noncomputable abbrev V : Ordinal.{u} := ω ^ (ω : Ordinal.{u})

theorem W_lt_V (j : ℕ) : W.{u} j < V := by
  rw [W, ← opow_natCast]
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 j)

theorem not_dvd (a : Ordinal.{u}) (j : ℕ) : ¬ V ∣ a + W j := by
  intro h
  have v : (V : Ordinal.{u}) ≠ 0 := (opow_pos _ omega0_pos).ne'
  have p : IsPrincipal (· + ·) (V : Ordinal.{u}) := isPrincipal_add_omega0_opow _
  have e : a + W j = V * (a / V) + (a % V + W j) := by rw [← add_assoc, div_add_mod]
  rw [e] at h
  have h := (dvd_add_iff (dvd_mul_right _ _)).mp h
  have l : a % V + W j < V := p (mod_lt _ v) (W_lt_V j)
  exact absurd (le_of_dvd (((W_pos j).trans_le le_add_self).ne') h) (not_le.mpr l)

/-- No multiple of ω^ω lies strictly between a and a + ω^j. -/
theorem not_dvd_between (h : a < b) (k : b < a + W j) : ¬ V ∣ b := by
  intro d
  obtain ⟨c, rfl⟩ := exists_add_of_le h.le
  have p : IsPrincipal (· + ·) (V : Ordinal.{u}) := isPrincipal_add_omega0_opow _
  have v : (V : Ordinal.{u}) ≠ 0 := (opow_pos _ omega0_pos).ne'
  have c0 : c ≠ 0 := by rintro rfl; simp at h
  have cV : c < V := (lt_of_add_lt_add_left k).trans (W_lt_V j)
  rw [← div_add_mod a V, add_assoc] at d
  have d := (dvd_add_iff (dvd_mul_right _ _)).mp d
  exact absurd (le_of_dvd (((_root_.pos_iff_ne_zero.mpr c0).trans_le le_add_self).ne') d) (not_le.mpr (p (mod_lt _ v) cV))

theorem dvd_zero' : (V : Ordinal.{u}) ∣ 0 := dvd_zero _

end

/-! ### Systems -/

/-- Conditions on a sequence of exponents. -/
structure Sys where
  /-- e c + ω^j = e d -/
  Pos : ℕ → ℕ → ℕ → Prop
  /-- e c + ω^j ≠ e d -/
  Neg : ℕ → ℕ → ℕ → Prop
  /-- a multiple of ω^ω, or not -/
  Cl : ℕ → Prop
  Nc : ℕ → Prop
  /-- 0, or not -/
  On : ℕ → Prop
  No : ℕ → Prop

/-- The solutions. -/
structure Sol (S : Sys) (e : ℕ → Ordinal.{u}) : Prop where
  inc : StrictMono e
  pos : ∀ {c j d}, S.Pos c j d → e c + W j = e d
  neg : ∀ {c j d}, S.Neg c j d → e c + W j ≠ e d
  cl : ∀ {d}, S.Cl d → V ∣ e d
  nc : ∀ {d}, S.Nc d → ¬ V ∣ e d
  on : ∀ {d}, S.On d → e d = 0
  no : ∀ {d}, S.No d → e d ≠ 0

/-- The rules for gaps. `G c i f` stands for e c + ω^i ≤ e f. -/
structure Gaps (S : Sys) (G : ℕ → ℕ → ℕ → Prop) : Prop where
  lt : ∀ {c i f}, G c i f → c < f
  /-- c' < c < d with c + ω^j = d and c' + ω^j ≠ d -/
  r1 : ∀ {c' j c d}, c' < c → S.Neg c' j d → S.Pos c j d → G c' j c
  /-- a gap below an exponent that is given from above c' by a smaller power -/
  r2 : ∀ {c' j f b i}, G c' j f → S.Pos b i f → c' < b → b < f → i < j → G c' j b
  /-- a gap below an exponent that lies before c + ω^j -/
  r3 : ∀ {c' i f c j d}, G c' i f → S.Pos c j d → c' < c → c < f → f < d → j ≤ i → G c' i c

/-- The gaps are gaps in every solution. -/
theorem r1_sound {S : Sys} {e : ℕ → Ordinal.{u}} (s : Sol S e) {c' j c d : ℕ} (l : c' < c) (n : S.Neg c' j d) (p : S.Pos c j d) :
    e c' + W j ≤ e c := by
  by_contra k
  exact s.neg n ((add_absorb (s.inc l).le (not_le.mp k)).symm.trans (s.pos p))

theorem r2_sound {S : Sys} {e : ℕ → Ordinal.{u}} (s : Sol S e) {c' j f b i : ℕ} (g : e c' + W j ≤ e f) (p : S.Pos b i f)
    (h : i < j) : e c' + W j ≤ e b := by
  by_contra k
  rw [← s.pos p] at g
  exact absurd (add_lt (not_le.mp k) h) (not_lt.mpr g)

theorem r3_sound {S : Sys} {e : ℕ → Ordinal.{u}} (s : Sol S e) {c' i f c j d : ℕ} (g : e c' + W i ≤ e f) (p : S.Pos c j d) (l : c' < c)
    (h : f < d) (o : j ≤ i) : e c' + W i ≤ e c := by
  by_contra k
  have h1 : e f < e c + W j := by rw [s.pos p]; exact s.inc h
  have h2 : e c + W j ≤ e c' + W i := by rw [← add_absorb (s.inc l).le (not_le.mp k)]; exact add_le_add le_rfl (W_le o)
  exact absurd (h1.trans_le h2) (not_lt.mpr g)

/-- The values that the exponent d must avoid. -/
def Forb (S : Sys) (g : ℕ → Ordinal.{u}) (d : ℕ) (y : Ordinal.{u}) : Prop :=
  (∃ c i, c < d ∧ S.Neg c i d ∧ y = g c + W i) ∨ ((S.Nc d ∨ S.No d) ∧ y = 0)

/-- b is the first value above the last exponent and the gaps. -/
structure Base (G : ℕ → ℕ → ℕ → Prop) (g : ℕ → Ordinal.{u}) (d : ℕ) (b : Ordinal.{u}) : Prop where
  last : ∀ e, d = e + 1 → g e + 1 ≤ b
  gap : ∀ {c i}, G c i d → g c + W i ≤ b
  one : (d = 0 ∧ b = 0) ∨ (∃ e, d = e + 1 ∧ b = g e + 1) ∨ ∃ c i, G c i d ∧ b = g c + W i

/-- **The greedy sequence.** -/
def Grd (S : Sys) (G : ℕ → ℕ → ℕ → Prop) (g : ℕ → Ordinal.{u}) : Prop := ∀ d,
  (∃ c j, c < d ∧ S.Pos c j d ∧ g d = g c + W j) ∨
  (∃ b, Base G g d b ∧ S.Cl d ∧ ((d = 0 ∧ ¬ S.No d ∧ g d = 0) ∨ ((d ≠ 0 ∨ S.No d) ∧ V ∣ g d ∧ b < g d ∧ ∀ e, V ∣ e → b < e → g d ≤ e))) ∨
  (∀ c j, c < d → ¬ S.Pos c j d) ∧ ∃ b, Base G g d b ∧ ¬ S.Cl d ∧ ∃ n : ℕ, g d = b + n ∧ ¬ Forb S g d (g d) ∧ ∀ m < n, Forb S g d (b + m)

section
variable {S : Sys} {G : ℕ → ℕ → ℕ → Prop} {g e : ℕ → Ordinal.{u}}

/-- What is known of the greedy sequence at f. -/
structure Inv (S : Sys) (G : ℕ → ℕ → ℕ → Prop) (g e : ℕ → Ordinal.{u}) (f : ℕ) : Prop where
  le : g f ≤ e f
  room : ∀ {c j d}, S.Pos c j d → c ≤ f → f < d → g f < g c + W j
  gap : ∀ {c i}, G c i f → g c + W i ≤ g f
  inc : ∀ c < f, g c < g f

theorem grd_inv (hG : Gaps S G) (sound : ∀ {c i f}, G c i f → e c + W i ≤ e f) (H : Grd S G g) (s : Sol S e) : ∀ d, Inv S G g e d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have src {c j d} (p : S.Pos c j d) : c < d := s.inc.lt_iff_lt.mp ((s.pos p).symm ▸ lt_add_W)
    -- the base lies below the solution
    have base_le {b} (hb : Base G g d b) : b ≤ e d := by
      rcases hb.one with ⟨-, rfl⟩ | ⟨f, rfl, rfl⟩ | ⟨c, i, k, rfl⟩
      · exact _root_.zero_le
      · exact (add_le_add (ih f (Nat.lt_succ_self f)).le le_rfl).trans (Order.add_one_le_of_lt (s.inc (Nat.lt_succ_self f)))
      · exact (add_le_add (ih c (hG.lt k)).le le_rfl).trans (sound k)
    have below {b} (hb : Base G g d b) : ∀ c < d, g c < b := fun c hc => by
      obtain ⟨f, rfl⟩ : ∃ f, d = f + 1 := ⟨d-1, by omega⟩
      refine lt_of_lt_of_le ?_ (hb.last f rfl)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with l | rfl
      · exact ((ih f (Nat.lt_succ_self f)).inc c l).trans (lt_add_of_pos_right _ zero_lt_one)
      · exact lt_add_of_pos_right _ zero_lt_one
    rcases H d with ⟨b, i, hb, p, eg⟩ | ⟨b, hb, cl, h⟩ | ⟨np, b, hb, cl, n, eg, hn, hm⟩
    · -- an exponent with an equation
      have inc : ∀ c < d, g c < g d := fun c hc => by
        rw [eg]
        rcases le_total b c with l | l
        · exact (ih c hc).room p l hc
        · rcases l.lt_or_eq with l | rfl
          · exact ((ih b hb).inc c l).trans lt_add_W
          · exact lt_add_W
      refine ⟨by rw [eg, ← s.pos p]; exact add_le_add (ih b hb).le le_rfl, fun {c j D} q hc hD => ?_, fun {c j} k => ?_, inc⟩
      · rcases hc.lt_or_eq with hc | rfl
        swap
        · exact lt_add_W
        have l1 : e b + W i < e c + W j := by rw [s.pos p, s.pos q]; exact s.inc hD
        rw [eg]
        rcases le_or_gt c b with l | l
        · have l2 : e b < e c + W j := by rw [s.pos q]; exact s.inc (hb.trans hD)
          exact add_lt ((ih b hb).room q l (hb.trans hD)) (pow_lt (s.inc.monotone l) l2 l1)
        · have l2 : e c < e b + W i := by rw [s.pos p]; exact s.inc hc
          have : i < j := by
            by_contra no
            refine absurd l1 (not_lt.mpr ?_)
            rw [← add_absorb (s.inc l).le l2]
            exact add_le_add le_rfl (W_le (not_lt.mp no))
          exact (add_le_add ((ih c hc).inc b l).le le_rfl).trans_lt ((add_lt_add_iff_left _).mpr (W_strict this))
      · have hc := hG.lt k
        rw [eg]
        have so := sound k
        rw [← s.pos p] at so
        rcases le_or_gt b c with l | l
        · have l2 : e c < e b + W i := by rw [s.pos p]; exact s.inc hc
          have : j ≤ i := by
            by_contra no
            refine absurd so (not_le.mpr ?_)
            rw [← add_absorb (s.inc.monotone l) l2]
            exact (add_lt_add_iff_left _).mpr (W_strict (not_le.mp no))
          rw [← add_absorb _ ((ih c hc).room p l hc)]
          · exact add_le_add le_rfl (W_le this)
          · rcases l.lt_or_eq with l | rfl
            · exact ((ih c hc).inc b l).le
            · exact le_rfl
        · rcases le_or_gt j i with o | o
          · exact add_le_add ((ih b hb).inc c l).le (W_le o)
          · exact ((ih b hb).gap (hG.r2 k p l hb o)).trans (lt_add_W.le)
    · -- a closed point
      have pos0 : ∀ {c j D}, S.Pos c j D → c ≤ d → d < D → g d < g c + W j := fun {c j D} q hc hD => by
        rcases hc.lt_or_eq with hc | rfl
        · refine absurd (s.cl cl) (not_dvd_between (j := j) (s.inc hc) ?_)
          rw [s.pos q]; exact s.inc hD
        · exact lt_add_W
      rcases h with ⟨rfl, -, g0⟩ | ⟨h1, h2, h3, h4⟩
      · exact ⟨g0 ▸ _root_.zero_le, pos0, fun k => absurd (hG.lt k) (Nat.not_lt_zero _), fun c hc => absurd hc (Nat.not_lt_zero _)⟩
      · refine ⟨h4 _ (s.cl cl) (lt_of_le_of_ne (base_le hb) ?_), pos0, fun k => (hb.gap k).trans h3.le, fun c hc => (below hb c hc).trans h3⟩
        rintro rfl
        rcases hb.one with ⟨rfl, e0⟩ | ⟨f, rfl, e0⟩ | ⟨c, i, k, e0⟩
        · exact s.no (h1.resolve_left (fun h => h rfl)) e0
        · refine absurd (s.cl cl) ?_
          rw [e0, ← W_zero]; exact not_dvd _ _
        · refine absurd (s.cl cl) ?_
          rw [e0]; exact not_dvd _ _
    · -- a free exponent
      have le : g d ≤ e d := by
        by_contra no
        have no := not_le.mp no
        obtain ⟨m, hm'⟩ : ∃ m : ℕ, e d = b + m := by
          obtain ⟨c, hc⟩ := exists_add_of_le (base_le hb)
          rw [eg, hc] at no
          obtain ⟨m, rfl⟩ := lt_omega0.mp ((lt_of_add_lt_add_left no).trans (natCast_lt_omega0 n))
          exact ⟨m, hc⟩
        have mn : m < n := by
          rw [eg, hm'] at no
          exact Nat.cast_lt.mp (lt_of_add_lt_add_left no)
        rcases hm m mn with ⟨c, i, hc, q, y⟩ | ⟨q, y⟩
        · rw [← hm'] at y
          -- e c lies between g c and g c + ω^i
          have l : e c < g c + W i := y ▸ s.inc hc
          exact s.neg q ((add_absorb (ih c hc).le l).trans y.symm)
        · rw [← hm'] at y
          exact q.elim (fun q => s.nc q (y ▸ dvd_zero')) fun q => s.no q y
      refine ⟨le, fun {c j D} q hc hD => ?_, fun k => (hb.gap k).trans (eg ▸ le_self_add), fun c hc => (below hb c hc).trans_le (eg ▸ le_self_add)⟩
      rcases hc.lt_or_eq with hc | rfl
      swap
      · exact lt_add_W
      have l1 : e d < e c + W j := by rw [s.pos q]; exact s.inc hD
      have hj : 0 < j := by
        rcases Nat.eq_zero_or_pos j with rfl | h
        · rw [W_zero] at l1
          exact absurd (Order.lt_add_one_iff.mp l1) (not_le.mpr (s.inc hc))
        · exact h
      rw [eg]
      refine add_nat_lt ?_ hj n
      rcases hb.one with ⟨rfl, -⟩ | ⟨f, rfl, rfl⟩ | ⟨c', i, k, rfl⟩
      · exact absurd hc (Nat.not_lt_zero _)
      · have := add_nat_lt ((ih f (Nat.lt_succ_self f)).room q (Nat.lt_succ_iff.mp hc) ((Nat.lt_succ_self f).trans hD)) hj 1
        simpa using this
      · have hc' := hG.lt k
        have so := (sound k).trans_lt l1
        rcases le_or_gt c c' with l | l
        · have l2 : e c' < e c + W j := (s.inc hc').trans l1
          exact add_lt ((ih c' hc').room q l (hc'.trans hD)) (pow_lt (s.inc.monotone l) l2 so)
        · rcases lt_or_ge i j with o | o
          · exact (add_le_add ((ih c hc).inc c' l).le le_rfl).trans_lt ((add_lt_add_iff_left _).mpr (W_strict o))
          · exact ((ih c hc).gap (hG.r3 k q l hc hD o)).trans_lt lt_add_W

/-- **If there is a solution, the greedy sequence is a solution, and it lies below every solution.** -/
theorem grd_sol (hG : Gaps S G) (sound : ∀ {c i f}, G c i f → e c + W i ≤ e f) (H : Grd S G g) (s : Sol S e) :
    Sol S g ∧ ∀ d, g d ≤ e d := by
  have I := grd_inv hG sound H s
  have inc : StrictMono g := fun c d l => (I d).inc c l
  have src {c j d} (p : S.Pos c j d) : c < d := s.inc.lt_iff_lt.mp ((s.pos p).symm ▸ lt_add_W)
  have below {b d} (hb : Base G g d b) (h : d ≠ 0) : 0 < b := by
    obtain ⟨f, rfl⟩ : ∃ f, d = f + 1 := ⟨d-1, by omega⟩
    exact lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one le_add_self) (hb.last f rfl)
  have ndvd {b d} (hb : Base G g d b) (n : ℕ) (h : b + n ≠ 0) : ¬ V ∣ b + n := by
    cases n with
    | succ n =>
      rw [Nat.cast_succ, ← add_assoc, ← W_zero]; exact not_dvd _ _
    | zero =>
      rw [Nat.cast_zero, add_zero] at h ⊢
      rcases hb.one with ⟨-, e0⟩ | ⟨f, -, e0⟩ | ⟨c, i, k, e0⟩
      · exact absurd e0 h
      · rw [e0, ← W_zero]; exact not_dvd _ _
      · rw [e0]; exact not_dvd _ _
  -- two sources of one value have the same power
  have two {b i c j d} (p : S.Pos b i d) (hc : c < d) (l : b ≤ c) (x : g c + W j = g b + W i) : j = i ∧ e c + W j = e d := by
    have := same_pow (inc.monotone l) ((I c).room p l hc) x
    subst this
    refine ⟨rfl, ?_⟩
    have l2 : e c < e b + W j := by rw [s.pos p]; exact s.inc hc
    rw [add_absorb (s.inc.monotone l) l2, s.pos p]
  refine ⟨⟨inc, fun {c j d} p => ?_, fun {c j d} q x => ?_, fun {d} q => ?_, fun {d} q => ?_, fun {d} q => ?_, fun {d} q => ?_⟩, fun d => (I d).le⟩
  · have hc := src p
    rcases H d with ⟨b, i, hb, p', eg⟩ | ⟨b, hb, cl, -⟩ | ⟨np, b, hb, cl, n, eg, hn, hm⟩
    · rw [eg]
      have ee : e c + W j = e b + W i := (s.pos p).trans (s.pos p').symm
      rcases le_total b c with l | l
      · have l2 : e c < e b + W i := by rw [s.pos p']; exact s.inc hc
        obtain rfl := same_pow (s.inc.monotone l) l2 ee
        exact add_absorb (inc.monotone l) ((I c).room p' l hc)
      · have l2 : e b < e c + W j := by rw [s.pos p]; exact s.inc hb
        obtain rfl := same_pow (s.inc.monotone l) l2 ee.symm
        exact (add_absorb (inc.monotone l) ((I b).room p l hb)).symm
    · refine absurd (s.cl cl) ?_
      rw [← s.pos p]; exact not_dvd _ _
    · exact absurd p (np c j hc)
  · have hc : c < d := inc.lt_iff_lt.mp (x ▸ lt_add_W)
    rcases H d with ⟨b, i, hb, p', eg⟩ | ⟨b, hb, cl, h⟩ | ⟨np, b, hb, cl, n, eg, hn, hm⟩
    · rw [eg] at x
      rcases le_or_gt b c with l | l
      · exact s.neg q (two p' hc l x).2
      · have l2 : g b < g c + W j := by rw [x]; exact lt_add_W
        obtain rfl := same_pow (inc.monotone l.le) l2 x.symm
        exact absurd ((I b).gap (hG.r1 l q p')) (not_le.mpr l2)
    · rcases h with ⟨rfl, -, -⟩ | ⟨-, h2, -, -⟩
      · exact absurd hc (Nat.not_lt_zero _)
      · rw [← x] at h2; exact not_dvd _ _ h2
    · exact hn (.inl ⟨c, j, hc, q, x.symm⟩)
  · rcases H d with ⟨b, i, hb, p', eg⟩ | ⟨b, hb, cl, h⟩ | ⟨np, b, hb, cl, n, eg, hn, hm⟩
    · refine absurd (s.cl q) ?_
      rw [← s.pos p']; exact not_dvd _ _
    · rcases h with ⟨-, -, h⟩ | ⟨-, h2, -, -⟩
      · rw [h]; exact dvd_zero'
      · exact h2
    · exact absurd q cl
  · rcases H d with ⟨b, i, hb, p', eg⟩ | ⟨b, hb, cl, h⟩ | ⟨np, b, hb, cl, n, eg, hn, hm⟩
    · rw [eg]; exact not_dvd _ _
    · exact absurd (s.cl cl) (s.nc q)
    · rw [eg]
      refine ndvd hb n fun z => hn (.inr ⟨.inl q, eg.trans z⟩)
  · have d0 : d = 0 := by
      by_contra c
      exact absurd (s.on q) (((_root_.zero_le (a := e 0)).trans_lt (s.inc (Nat.pos_of_ne_zero c))).ne')
    subst d0
    exact le_antisymm ((I 0).le.trans (s.on q).le) (_root_.zero_le)
  · intro z
    have d0 : d = 0 := by
      by_contra c
      exact absurd z (((_root_.zero_le (a := g 0)).trans_lt (inc (Nat.pos_of_ne_zero c))).ne')
    subst d0
    rcases H 0 with ⟨b, i, hb, -, -⟩ | ⟨b, hb, cl, h⟩ | ⟨np, b, hb, cl, n, eg, hn, hm⟩
    · exact absurd hb (Nat.not_lt_zero _)
    · rcases h with ⟨-, h, -⟩ | ⟨-, -, h, -⟩
      · exact h q
      · rw [z] at h; exact absurd h (not_lt.mpr (_root_.zero_le))
    · exact hn (.inr ⟨.inr q, z⟩)

end

end LogicUnity.CrossRepo.MainMeasNf
