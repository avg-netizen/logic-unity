import LogicUnity.CrossRepo.RoadFootRankUp
import LogicUnity.CrossRepo.RoadFootRankGame
import LogicUnity.CrossRepo.RoadFootRankZero

/-!
# No bound: the word 0 (n + 2) has exactly the size of F nested n times more, for every n

A general system, one row of letters, changed at the end only; no bound on the reach. `Fn n` (`RoadFoothillIter`) is F for n = 0 and the
collapse of `Fn (n − 1)`, read as a system, for n > 0; so a collapse of `Fn n` has n + 1 levels.

**`start_eq`: the rank of 0 (n + 2) is the order type of the collapse of `Fn n` over two points.** `start_bd`: the same if only the kinds
1, …, n have bounds, and these are at least 2.

The upper bound is `RoadFootRankUp.start_le`. Here is the lower one.
* `K`: sums of ω^(Λ + ·) and of atoms; the atoms are the ε-numbers `eps x`, one for each element x of the level below the top. So each part of
  such an ordinal is seen in it, and nothing else.
* `add0`, `lift0`: a point of kind k whose contents realize x on level k adds `eps x` on the top level, and realizes x one level higher.
  `add1`: a point of the top kind adds ω^(Λ + x).
* `rec`: every element of every level has a realizer, by recursion on the number of levels above, with `RoadFootRankGame.coll` for the step.
-/

namespace LogicUnity.CrossRepo.RoadFootRankAll
open RoadFootReachMono RoadFootReachMono.F RoadFootReachEnds RoadFootReachCount Relation Ordinal LogicUnity.FoothillSystems
open RoadFootTwoAll (start start_step)
open RoadFootRankNest (kd_plug kd_step first_wf)
open RoadFootRankLow (St R R_lt R_le R_refl R_emb R_era R_leaf opow_le_R in_era in_eraS uniq rk rk_lt rk_le_of rest sz)
open RoadFootRankGame

/-! ## Sums -/
/-- The ε-numbers. -/
noncomputable def eps (r : Ordinal.{0}) : Ordinal.{0} := veblen 1 r
theorem eps_fix (r) : ω ^ eps r = eps r := by rw [← veblen_zero_apply]; exact veblen_veblen_of_lt zero_lt_one _
theorem eps_lt {r s} : eps r < eps s ↔ r < s := veblen_lt_veblen_iff_right
theorem eps_le {r s} : eps r ≤ eps s ↔ r ≤ s := by rw [← not_lt, ← not_lt, eps_lt]
theorem eps_one (r) : 1 < eps r := by
  rw [← eps_fix, ← eps_fix]; exact one_lt_opow.2 ⟨one_lt_omega0, (opow_pos _ omega0_pos).ne'⟩
theorem eps_next {r s} (h : r < s) : ω ^ (eps r + 1) < eps s := by
  rw [← eps_fix s]
  refine (opow_lt_opow_iff_right one_lt_omega0).2 ?_
  rw [← eps_fix s]
  exact isPrincipal_add_omega0_opow (eps s) (by rw [eps_fix]; exact eps_lt.2 h) (by rw [eps_fix]; exact eps_one s)

section ord
variable {Λ : Ordinal.{0}} {S : Set Ordinal.{0}}
inductive K (Λ : Ordinal.{0}) (S : Set Ordinal.{0}) : Ordinal.{0} → Prop
  | zero : K Λ S 0
  | atom {a y} : K Λ S a → y ∈ S → K Λ S (a + ω ^ y)
  | big {a b} : K Λ S a → K Λ S b → K Λ S (a + ω ^ (Λ + b))
theorem K.add {a b} (ha : K Λ S a) (hb : K Λ S b) : K Λ S (a + b) := by
  induction hb with
  | zero => simpa using ha
  | atom _ h ih => rw [← add_assoc]; exact ih.atom h
  | big _ h ih _ => rw [← add_assoc]; exact ih.big h
/-- The leading term of every end piece. -/
def Lead (Q : Ordinal.{0} → Prop) (a : Ordinal.{0}) : Prop := ∀ j d, a = j + d → d = 0 ∨ ∃ z, Q z ∧ ω ^ z ≤ d ∧ d < ω ^ (z + 1)
theorem Lead.add {Q a y} (h : Lead Q a) (hy : Q y) : Lead Q (a + ω ^ y) := by
  have one : ∀ y : Ordinal.{0}, ω ^ y < ω ^ (y + 1) := fun y => (opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one _)
  intro j d e
  rcases le_total j a with q | q
  · obtain ⟨d', rfl⟩ := exists_add_of_le q
    rw [add_assoc] at e
    have e := (add_left_cancel e).symm
    rcases h j d' rfl with h | ⟨x, hx, h1, h2⟩
    · rw [h, zero_add] at e; exact .inr ⟨y, hy, e.ge, e ▸ one y⟩
    · rcases le_or_gt y x with q | q
      · refine .inr ⟨x, hx, h1.trans (e ▸ le_self_add), e ▸ ?_⟩
        exact isPrincipal_add_omega0_opow _ h2 ((opow_le_opow_right omega0_pos q).trans_lt (one x))
      · refine .inr ⟨y, hy, ?_⟩
        rw [e, add_omega0_opow (h2.trans_le (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt q)))]
        exact ⟨le_rfl, one y⟩
  · obtain ⟨j', rfl⟩ := exists_add_of_le q
    rw [add_assoc] at e
    rcases rest (add_left_cancel e).symm with h | h
    · exact .inl h
    · exact .inr ⟨y, hy, h.ge, h ▸ one y⟩
theorem K.inv {i} (h : K Λ S i) : Lead (fun z => z ∈ S ∨ ∃ y, K Λ S y ∧ z = Λ + y) i := by
  induction h with
  | zero =>
    intro j d e
    refine .inl ?_
    by_contra c; exact absurd e.symm (add_pos_of_nonneg_of_pos zero_le (pos_iff_ne_zero.2 c)).ne'
  | atom _ h ih => exact ih.add (.inl h)
  | big _ h ih _ => exact ih.add (.inr ⟨_, h, rfl⟩)
theorem K.top (hΛ : ω ^ Λ = Λ) : K Λ S Λ := by have := (K.zero (Λ := Λ) (S := S)).big .zero; rwa [zero_add, add_zero, hΛ] at this
/-- Closed under the values of the constructor F. -/
theorem K.mul (hΛ : ω ^ Λ = Λ) (hS : ∀ y ∈ S, ω ^ y = y) {a b} (ha : K Λ S a) (hb : K Λ S b) : K Λ S (First.F (Λ + Λ + a) b) := by
  set E := ω ^ (Λ + Λ + a) with hE
  have kE : K Λ S E := by have := (K.zero (Λ := Λ) (S := S)).big ((K.top hΛ).add ha); rwa [zero_add, ← add_assoc] at this
  have LE : Λ + E = E := by
    refine add_omega0_opow ?_
    conv_lhs => rw [← hΛ]
    refine (opow_lt_opow_iff_right one_lt_omega0).2 ((lt_add_of_pos_right Λ ?_).trans_le le_self_add)
    rw [← hΛ]; exact opow_pos _ omega0_pos
  have pw : ∀ {t c}, K Λ S t → K Λ S c → K Λ S (c + ω ^ (E + t)) := fun {t c} ht hc => by
    have := hc.big (kE.add ht)
    rwa [← add_assoc, LE] at this
  have at' : ∀ y ∈ S, K Λ S y := fun y hy => by have := (K.zero (Λ := Λ) (S := S)).atom hy; rwa [zero_add, hS y hy] at this
  have key : K Λ S (ω ^ E * b) := by
    clear ha
    induction hb with
    | zero => rw [mul_zero]; exact .zero
    | atom _ h ih => rw [mul_add, ← opow_add]; exact pw (at' _ h) ih
    | big _ h ih _ => rw [mul_add, ← opow_add]; exact pw ((K.top hΛ).add h) ih
  unfold First.F
  rw [mul_add_one]
  have := pw .zero key
  rwa [add_zero] at this
end ord

/-! ## What a point adds -/
section top
variable {X : Type} [LinearOrder X] [WellFoundedLT X]
/-- Above all ε-numbers in question. -/
noncomputable abbrev Lam (X : Type) [LinearOrder X] [WellFoundedLT X] : Ordinal.{0} := eps (typeLT X)
def KT (g : (ℕ → F) → X → Prop) (V : ℕ → F) (i : Ordinal.{0}) : Prop := K (Lam X) {y | ∃ x : X, y = eps (rk x) ∧ g V x} i
theorem rk_type (x : X) : rk x < typeLT X := typein_lt_type _ x
theorem lead {g : (ℕ → F) → X → Prop} {V i j d} (h : KT g V i) (e : i = j + d) : d = 0 ∨
    (∃ x, g V x ∧ eps (rk x) ≤ d ∧ d < ω ^ (eps (rk x) + 1)) ∨ ∃ y, KT g V y ∧ ω ^ (Lam X + y) ≤ d ∧ d < ω ^ (Lam X + y + 1) := by
  rcases h.inv j d e with h | ⟨z, ⟨x, rfl, hx⟩ | ⟨y, hy, rfl⟩, h1, h2⟩
  · exact .inl h
  · exact .inr (.inl ⟨x, hx, by rwa [eps_fix] at h1, h2⟩)
  · exact .inr (.inr ⟨y, hy, h1, h2⟩)
theorem lam_le (y) : Lam X ≤ ω ^ (Lam X + y) := (eps_fix (typeLT X)).symm.le.trans (opow_le_opow_right omega0_pos le_self_add)
theorem next_le (x : X) {a} (h : rk x < a) : ω ^ (eps (rk x) + 1) ≤ min (eps a) (Lam X) := le_min (eps_next h).le (eps_next (rk_type x)).le

/-- `A Y x`: the contents `Y` realize x on level κ. Then the point of kind κ adds `eps x` on the top level κ + 1. -/
def Had (κ : ℕ) (g : (ℕ → F) → X → Prop) (A : F → X → Prop) : Prop :=
  ∀ P j Y x, A Y x → Real (κ + 1) (KT g) P j → Real (κ + 1) (KT g) (pt P κ Y) (j + eps (rk x + 1))
/-- And it realizes x one level higher. -/
def HL (κ : ℕ) (g : (ℕ → F) → X → Prop) (A : F → X → Prop) : Prop :=
  ∀ cl : (ℕ → F) → Ordinal.{0} → Prop, (∀ V (y : X), cl V (rk y) → g V y) → ∀ P Y x, A Y x → Real (κ + 1) cl (pt P κ Y) (rk x + 1)
end top

section low
variable {D : WSys} {X E : Type} [LinearOrder X] [LinearOrder E] [WellFoundedLT E] (C : Col D.D X E) {k : ℕ} {g : (ℕ → F) → X → Prop}
theorem add0 {Y a} (hY : Real k (Cl C g) Y a) : ∀ {P j}, Real (k + 1) (KT (Up C g k)) P j → Real (k + 1) (KT (Up C g k)) (pt P k Y) (j + min (eps a) (Lam E)) := by
  have pos : ∀ a, 0 < min (eps a) (Lam E) := fun a => lt_min (zero_lt_one.trans (eps_one _)) (zero_lt_one.trans (eps_one _))
  have r1 : ∀ {P j} Y, Real (k + 1) (KT (Up C g k)) P j → Real (k + 1) (KT (Up C g k)) (pt P k Y) (j + 1) := fun Y r => r.succ _ _ _ (mvs (in_eraS [] _ k Y))
  have fromx : ∀ {x : E} {d a}, eps (rk x) ≤ d → d < min (eps a) (Lam E) → rk x < a := fun h h' => eps_lt.1 (h.trans_lt (h'.trans_le (min_le_left _ _)))
  have noty : ∀ {y d a}, ω ^ (Lam E + y) ≤ d → d < min (eps a) (Lam E) → False := fun h h' => absurd ((lam_le (X := E) _).trans h) (not_le.2 (h'.trans_le (min_le_right _ _)))
  have hnil : ∀ {a}, Real k (Cl C g) F.nil a → ∀ {P j}, Real (k + 1) (KT (Up C g k)) P j → Real (k + 1) (KT (Up C g k)) (pt P k F.nil) (j + min (eps a) (Lam E)) := by
    intro a hY P j r
    refine (r1 F.nil r).gap fun V i hV hi => ?_
    rcases lt_or_ge i j with q | q
    · exact q.trans (lt_add_one _)
    · obtain ⟨d, rfl⟩ := exists_add_of_le q
      have hi := lt_of_add_lt_add_left hi
      rcases lead hV rfl with rfl | ⟨x, hx, h1, h2⟩ | ⟨y, _, h1, _⟩
      · rw [add_zero]; exact lt_add_one _
      · exact absurd (fromx h1 hi) (hY.nil (V := V) ⟨x, rfl, hx.2⟩)
      · exact (noty h1 hi).elim
  have step : ∀ {Y a P j}, Y ≠ F.nil → Real (k + 1) (KT (Up C g k)) P j → (∀ V x, Up C g k V x → rk x < a → ∀ d < ω ^ (eps (rk x) + 1),
      ∃ Z, TS (k + 1) V (pt P k Y) Z ∧ Real (k + 1) (KT (Up C g k)) Z (j + d + 1)) → Real (k + 1) (KT (Up C g k)) (pt P k Y) (j + min (eps a) (Lam E)) := by
    intro Y a P j hY r H
    refine .lim' fun i hi V hV => ?_
    have old : i ≤ j → ∃ X', TS (k + 1) V (pt P k Y) X' ∧ Real (k + 1) (KT (Up C g k)) X' (i + 1) := fun q =>
      ((r1 Y r).inv i (Order.lt_add_one_iff.2 q) V hV).resolve_left fun ⟨S, h, _⟩ => by cases h; exact hY rfl
    rcases lt_or_ge i j with q | q
    · exact old q.le
    · obtain ⟨d, rfl⟩ := exists_add_of_le q
      have hi := lt_of_add_lt_add_left hi
      rcases lead hV rfl with rfl | ⟨x, hx, h1, h2⟩ | ⟨y, _, h1, _⟩
      · exact old (by rw [add_zero])
      · exact H V x hx (fromx h1 hi) d h2
      · exact (noty h1 hi).elim
  induction hY with
  | @top S a hS ih =>
    intro P j r
    refine step (by simp) r fun V x hx l d hd => ?_
    have l' : eps (rk x) ≤ min (eps a) (Lam E) := le_min (eps_le.2 (Order.lt_add_one_iff.1 l)) (eps_le.2 (rk_type x).le)
    have run : ∀ n : ℕ, Real (k + 1) (KT (Up C g k)) (rep P k S n) (j + eps (rk x) * ((n + 1 : ℕ) : Ordinal.{0})) := fun n => by
      induction n with
      | zero => simpa [rep] using (ih r).le (add_le_add_right l' j)
      | succ n ihn => rw [Nat.cast_succ (n + 1), mul_add_one, ← add_assoc]; exact (ih ihn).le (add_le_add_right l' _)
    rw [opow_add_one, eps_fix] at hd
    obtain ⟨n, hn, hd⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hd
    obtain ⟨n, rfl⟩ := lt_omega0.1 hn
    refine ⟨_, .inn (.zero P k [] S n), (run n).le (Order.add_one_le_of_lt (add_lt_add_right (hd.trans_le ?_) j))⟩
    gcongr; exact Nat.le_succ n
  | @gap Y a b _ h ih =>
    intro P j r
    refine (ih r).gap fun V i hV hi => ?_
    rcases lt_or_ge i j with q | q
    · exact q.trans_le le_self_add
    · obtain ⟨d, rfl⟩ := exists_add_of_le q
      have hi := lt_of_add_lt_add_left hi
      refine add_lt_add_right ?_ j
      rcases lead hV rfl with rfl | ⟨x, hx, h1, h2⟩ | ⟨y, _, h1, _⟩
      · exact pos a
      · exact h2.trans_le (next_le x (h V _ ⟨x, rfl, hx.2⟩ (fromx h1 hi)))
      · exact (noty h1 hi).elim
  | @lim Y a f h h' ih =>
    intro P j r
    by_cases hY : Y = F.nil
    · subst hY; exact hnil (.lim f h h') r
    refine step hY r fun V x hx l d hd => ?_
    refine ⟨_, ts_pt (h (rk x) l V ⟨x, rfl, hx.2⟩) P (Nat.le_succ k), (ih (rk x) l V ⟨x, rfl, hx.2⟩ r).le ?_⟩
    rw [add_assoc]
    exact add_le_add_right ((Order.add_one_le_of_lt hd).trans (next_le x (lt_add_one _))) j
theorem had_up : Had k (Up C g k) (fun Y e => Real k (Cl C g) Y (rk e + 1)) := fun P j Y x h r => by
  have := add0 C h r
  rwa [min_eq_left (eps_le.2 (Order.add_one_le_of_lt (rk_type x)))] at this

theorem lift0 {cl : (ℕ → F) → Ordinal.{0} → Prop} (hcl : ∀ V (e : E), cl V (rk e) → Up C g k V e) {Y a} (hY : Real k (Cl C g) Y a) :
    ∀ P, Real (k + 1) cl (pt P k Y) (min a (typeLT E)) := by
  have el : ∀ {i a V}, i < min a (typeLT E) → cl V i → ∃ e : E, rk e = i ∧ Cl C g V i ∧ i < a := fun {i a V} hi hV => by
    obtain ⟨e, he⟩ := typein_surj (α := E) (· < ·) (hi.trans_le (min_le_right _ _))
    have he : rk e = i := he
    subst he
    exact ⟨e, rfl, ⟨e, rfl, (hcl V e hV).2⟩, hi.trans_le (min_le_left _ _)⟩
  induction hY with
  | @top S a hS ih =>
    refine fun P => .lim' fun i hi V hV => ?_
    obtain ⟨e, rfl, h1, h2⟩ := el hi hV
    have r := (ih P).le (le_min (Order.lt_add_one_iff.1 h2) (rk_type e).le)
    exact ⟨rep P k S 1, .inn (.zero P k [] S 1), r.succ _ _ _ (mvs (in_eraS [] _ k S))⟩
  | @gap Y a b _ h ih =>
    refine fun P => (ih P).gap fun V i hV hi => ?_
    obtain ⟨e, rfl, h1, h2⟩ := el hi hV
    exact lt_min (h V _ h1 h2) (rk_type e)
  | @lim _ a f h h' ih =>
    refine fun P => .lim' fun i hi V hV => ?_
    obtain ⟨e, rfl, h1, h2⟩ := el hi hV
    exact ⟨_, ts_pt (h _ h2 V h1) P (Nat.le_succ k), (ih _ h2 V h1 P).le (le_min le_rfl (Order.add_one_le_of_lt (rk_type e)))⟩
theorem hl_up : HL k (Up C g k) (fun Y e => Real k (Cl C g) Y (rk e + 1)) := fun cl hcl P Y x h =>
  (lift0 C hcl h P).le (le_min le_rfl (Order.add_one_le_of_lt (rk_type x)))
end low

/-! ## The top level -/
section top
variable {X : Type} [LinearOrder X] [WellFoundedLT X] {κ : ℕ} {g : (ℕ → F) → X → Prop} {A : F → X → Prop}
/-- A point of the top kind adds at least Λ. -/
theorem base (hA : ∀ V x, g V x → A (V κ) x) (H : Had κ g A) (Z) {P j} (r : Real (κ + 1) (KT g) P j) : Real (κ + 1) (KT g) (pt P (κ + 1) Z) (j + Lam X) := by
  have h0 : Real (κ + 1) (KT g) (pt P (κ + 1) nil) (j + Lam X) := by
    refine .lim' fun i hi V hV => ⟨pt P κ (V κ), .sup [] P κ (Nat.lt_succ_self κ) (by simp), ?_⟩
    have r1 : Real (κ + 1) (KT g) (pt P κ (V κ)) (j + 1) := r.succ _ _ _ (mvs (in_eraS [] _ κ _))
    rcases lt_or_ge i j with q | q
    · exact r1.le (add_le_add_left q.le 1)
    · obtain ⟨d, rfl⟩ := exists_add_of_le q
      have hi := lt_of_add_lt_add_left hi
      rcases lead hV rfl with rfl | ⟨x, hx, h1, h2⟩ | ⟨y, _, h1, _⟩
      · rw [add_zero]; exact r1
      · refine (H P j _ x (hA V x hx) r).le ?_
        rw [add_assoc]; exact add_le_add_right ((Order.add_one_le_of_lt h2).trans (eps_next (lt_add_one _)).le) j
      · exact absurd ((lam_le y).trans h1) (not_le.2 hi)
  rcases reflTransGen_iff_eq_or_transGen.1 (in_era Z [(P, κ + 1)]) with h | h
  · have h : pt P (κ + 1) nil = pt P (κ + 1) Z := h
    rw [← h]; exact h0
  · exact h0.ups (mvs h)
/-- **What a point of the top kind adds.** -/
theorem add1 (hA : ∀ V x, g V x → A (V κ) x) (H : Had κ g A) {Z z} (h : Real (κ + 1) (KT g) Z z) :
    ∀ {P j}, Real (κ + 1) (KT g) P j → Real (κ + 1) (KT g) (pt P (κ + 1) Z) (j + ω ^ (Lam X + z)) := by
  induction h with
  | @gap Z a b _ h ih =>
    intro P j r
    refine (ih r).gap fun V i hV hi => ?_
    rcases lt_or_ge i j with q | q
    · exact q.trans_le le_self_add
    · obtain ⟨d, rfl⟩ := exists_add_of_le q
      have hi := lt_of_add_lt_add_left hi
      refine add_lt_add_right ?_ j
      rcases lead hV rfl with rfl | ⟨x, hx, h1, h2⟩ | ⟨y, hy, h1, h2⟩
      · exact opow_pos _ omega0_pos
      · exact h2.trans ((eps_next (rk_type x)).trans_le (lam_le a))
      · have := h V y hy (lt_of_add_lt_add_left ((opow_lt_opow_iff_right one_lt_omega0).1 (h1.trans_lt hi)))
        exact h2.trans_le (opow_le_opow_right omega0_pos (by rw [add_assoc]; exact add_le_add_right (Order.add_one_le_of_lt this) _))
  | @top S a _ ih =>
    intro P j r
    refine .lim' fun i hi _ _ => ?_
    rw [← add_assoc, opow_add_one] at hi
    have run : ∀ n : ℕ, Real (κ + 1) (KT g) (rep P (κ + 1) S n) (j + ω ^ (Lam X + a) * ((n + 1 : ℕ) : Ordinal.{0})) := fun n => by
      induction n with
      | zero => simpa [rep] using ih r
      | succ n ihn => rw [Nat.cast_succ (n + 1), mul_add_one, ← add_assoc]; exact ih ihn
    obtain ⟨n, hn⟩ : ∃ n : ℕ, i < j + ω ^ (Lam X + a) * (n : Ordinal.{0}) := by
      rcases lt_or_ge i j with q | q
      · exact ⟨0, by simpa using q⟩
      · obtain ⟨d, rfl⟩ := exists_add_of_le q
        obtain ⟨n, hn, hd⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 (lt_of_add_lt_add_left hi)
        obtain ⟨n, rfl⟩ := lt_omega0.1 hn
        exact ⟨n, by gcongr⟩
    refine ⟨_, .inn (.zero P (κ + 1) [] S n), (run n).le (Order.add_one_le_of_lt (hn.trans_le ?_))⟩
    gcongr; exact Nat.le_succ n
  | @lim Z z f h h' ih =>
    intro P j r
    rcases eq_or_ne z 0 with rfl | z0
    · rw [add_zero, eps_fix]; exact base hA H Z r
    have z0 := pos_iff_ne_zero.2 z0
    refine .lim' fun i hi V hV => ?_
    have go : ∀ y (hy : y < z) (ky : KT g V y), i < j + ω ^ (Lam X + (y + 1)) → ∃ X', TS (κ + 1) V (pt P (κ + 1) Z) X' ∧ Real (κ + 1) (KT g) X' (i + 1) :=
      fun y hy ky l => ⟨_, ts_pt (h y hy V ky) P le_rfl, (ih y hy V ky r).le (Order.add_one_le_of_lt l)⟩
    rcases lt_or_ge i j with q | q
    · exact go 0 z0 .zero (q.trans_le le_self_add)
    · obtain ⟨d, rfl⟩ := exists_add_of_le q
      rcases lead hV rfl with rfl | ⟨x, hx, h1, h2⟩ | ⟨y, hy, h1, h2⟩
      · exact go 0 z0 .zero (add_lt_add_right (opow_pos _ omega0_pos) j)
      · exact go 0 z0 .zero (add_lt_add_right (h2.trans ((eps_next (rk_type x)).trans_le (lam_le _))) j)
      · have : y < z := lt_of_add_lt_add_left ((opow_lt_opow_iff_right one_lt_omega0).1 (h1.trans_lt (lt_of_add_lt_add_left hi)))
        exact go y this hy (add_lt_add_right (by rw [← add_assoc]; exact h2) j)
/-- Every such ordinal has a realizer. -/
theorem real_of_K {n} (hn : κ + 1 ≤ n) (hA : ∀ V x, g V x → A (V κ) x) (H : Had κ g A) {i}
    (h : K (Lam X) {y | ∃ x : X, y = eps (rk x) ∧ ∃ Y, Kd n Y ∧ A Y x} i) : ∃ Z, Kd n Z ∧ Real (κ + 1) (KT g) Z i := by
  induction h with
  | zero => exact ⟨nil, trivial, .zero _⟩
  | atom _ h ih =>
    obtain ⟨P, k1, r1⟩ := ih
    obtain ⟨x, rfl, Y, k2, a⟩ := h
    refine ⟨pt P κ Y, ⟨k1, by omega, k2⟩, (H P _ Y x a r1).le (add_le_add_right ?_ _)⟩
    rw [eps_fix]; exact (eps_lt.2 (lt_add_one _)).le
  | big _ _ iha ihb =>
    obtain ⟨P, k1, r1⟩ := iha; obtain ⟨Z, k2, r2⟩ := ihb
    exact ⟨pt P (κ + 1) Z, ⟨k1, hn, k2⟩, add1 hA H r2 r1⟩

/-! ### Values of the terms of F -/
variable {E : Type} [LinearOrder E] (C : Col First.D X E) (Λ : Ordinal.{0})
theorem sm2 {x z : E} (h : x < z) : StrictMono (![x, z] : Fin 2 → E) := fun i j hij => by
  fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)
omit [WellFoundedLT X] in
theorem lt_c {x z : E} (h : x < z) : z < C.th ⟨(), ![x, z], sm2 h⟩ := C.arg ⟨(), ![x, z], sm2 h⟩ (1 : Fin 2)
inductive Val : E → Ordinal.{0} → Prop
  | pt (e) : Val (C.at' e) (eps (rk e))
  | c {x z a b} (h : x < z) : Val x a → Val z b → Val (C.th ⟨(), ![x, z], sm2 h⟩) (First.F (Λ + Λ + a) b)
variable {C Λ}
theorem val_ex : ∀ q, ∃ a, Val C Λ q a := C.gen {q | ∃ a, Val C Λ q a} (fun e => ⟨_, .pt e⟩) fun p hp => by
  obtain ⟨⟨⟩, v, hv⟩ := p
  obtain ⟨a, ha⟩ := hp (0 : Fin 2); obtain ⟨b, hb⟩ := hp (1 : Fin 2)
  refine ⟨First.F (Λ + Λ + a) b, ?_⟩
  have l : v (0 : Fin 2) < v (1 : Fin 2) := hv (show (0 : Fin 2) < 1 by decide)
  have e : (⟨(), v, hv⟩ : Tm First.ar E) = ⟨(), ![v (0 : Fin 2), v (1 : Fin 2)], sm2 l⟩ := by congr 1; funext i; fin_cases i <;> rfl
  change Val C Λ (C.th _) _
  rw [e]; exact .c l ha hb
omit [WellFoundedLT X] in
theorem c_inj {x z y w : E} {h : x < z} {g : y < w} (e : C.th ⟨(), ![x, z], sm2 h⟩ = C.th ⟨(), ![y, w], sm2 g⟩) : x = y ∧ z = w := by
  have := C.th_inj e
  simp only [Tm.mk.injEq, heq_eq_eq, true_and] at this
  exact ⟨congrFun this 0, congrFun this 1⟩
theorem val_uniq {q a} (h : Val C Λ q a) : ∀ {b}, Val C Λ q b → a = b := by
  induction h with
  | pt e =>
    intro b g
    generalize e1 : C.at' e = q at g
    cases g with
    | pt e' => rw [C.at_lt.injective e1]
    | c h => exact absurd e1 C.at_ne
  | c h _ _ ih1 ih2 =>
    intro b' g
    generalize e1 : C.th _ = q at g
    cases g with
    | pt e' => exact absurd e1.symm C.at_ne
    | c h' g1 g2 => obtain ⟨rfl, rfl⟩ := c_inj (h := h) (g := h') e1; rw [ih1 g1, ih2 g2]
theorem val_lt (hr : ∀ e : X, eps (rk e) < Λ) : ∀ q' q a a', Val C Λ q a → Val C Λ q' a' → q < q' → a < a' := by
  haveI : WellFoundedLT E := C.wf first_wf
  intro q'
  induction q' using WellFoundedLT.induction with
  | ind q' ihq' =>
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ihq =>
  intro a a' h h' l
  cases h with
  | pt e =>
    cases h' with
    | pt e' => exact eps_lt.2 (rk_lt.2 (C.at_lt.lt_iff_lt.1 l))
    | @c x z a b g h1 h2 =>
      refine (hr e).trans_le ((le_self_add.trans le_self_add).trans ((right_le_opow _ one_lt_omega0).trans ((right_le_opow (ω ^ (Λ + Λ + a)) one_lt_omega0).trans ?_)))
      exact le_mul_of_one_le_right zero_le (by simp)
  | @c x z a b g h1 h2 =>
    cases h' with
    | pt e' => exact absurd l (C.at_th _ _).asymm
    | @c y w a' b' g' h1' h2' =>
      have xy : a' < b' := ihq' w (lt_c C g') y _ _ h1' h2' g'
      rcases C.lt_iff.1 l with ⟨h3, h4⟩ | ⟨i, hi⟩
      · have zl : b < First.F (Λ + Λ + a') b' := ihq z (lt_c C g) _ _ h2 (.c g' h1' h2') (h4 (1 : Fin 2))
        rcases h3 with h3 | ⟨h3, h3'⟩
        · exact First.F_lt (add_lt_add_right (ihq' y (g'.trans (lt_c C g')) x _ _ h1 h1' h3) _) zl
        · have h3 : x = y := h3
          subst h3
          obtain rfl := val_uniq h1 h1'
          have := ihq' w (lt_c C g') z _ _ h2 h2' h3'
          unfold First.F
          refine mul_lt_mul_of_pos_left ?_ (opow_pos _ omega0_pos)
          rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one]; exact Order.succ_lt_succ this
      · have big := First.F_big (Λ + Λ + a') b'
        have : ∀ u o, u < C.th ⟨(), ![y, w], sm2 g'⟩ → Val C Λ u o → o ≤ b' → C.th ⟨(), ![x, z], sm2 g⟩ ≤ u → First.F (Λ + Λ + a) b < First.F (Λ + Λ + a') b' := fun u o hu hv ho hle => by
          refine lt_of_le_of_lt ?_ big
          rcases hle.lt_or_eq with k | k
          · exact (ihq' u hu _ _ _ (.c g h1 h2) hv k).le.trans ho
          · subst k; rw [val_uniq (.c g h1 h2) hv]; exact ho
        fin_cases i
        · exact this y a' (g'.trans (lt_c C g')) h1' xy.le hi
        · exact this w b' (lt_c C g') h2' le_rfl hi
theorem val_K (hΛ : ω ^ Λ = Λ) {S : Set Ordinal.{0}} (hS : ∀ y ∈ S, ω ^ y = y) {q a} (h : Val C Λ q a) : (∀ e, C.Par e q → eps (rk e) ∈ S) → K Λ S a := by
  induction h with
  | pt e => intro h; have := (K.zero (Λ := Λ) (S := S)).atom (h e .pt); rwa [zero_add, eps_fix] at this
  | c h _ _ ih1 ih2 =>
    intro g
    exact K.mul hΛ hS (ih1 fun e he => g e (C.par_th.2 ⟨(0 : Fin 2), he⟩)) (ih2 fun e he => g e (C.par_th.2 ⟨(1 : Fin 2), he⟩))
end top

/-! ## All levels -/
theorem Real.upr {k cl X X' a} (h : ReflTransGen In X X') (r : Real k cl X' a) : Real k cl X a := by
  rcases reflTransGen_iff_eq_or_transGen.1 h with rfl | h
  · exact r
  · exact r.ups (mvs h)
theorem rk_at {G : WSys} {X E E' : Type} [LinearOrder X] [LinearOrder E] [LinearOrder E'] [WellFoundedLT X] [WellFoundedLT E] {K : Col G.next.D X E}
    (N : Lev K E') (x : X) : rk (K.at' x) = rk x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine le_antisymm (rk_le_of fun e l => ?_) (rk_le_of fun y l => by rw [← ih y l]; exact rk_lt.2 (K.at_lt l))
    rcases cases₀ N e with ⟨y, rfl⟩ | ⟨q, rfl⟩
    · have := K.at_lt.lt_iff_lt.1 l
      rw [ih y this]; exact rk_lt.2 this
    · exact absurd l (N.pt_th _ _).asymm

/-- **Every element has a realizer.** -/
theorem rec : ∀ (m κ n : ℕ), κ + 1 + m = n → ∀ (X E : Type) [LinearOrder X] [LinearOrder E] [WellFoundedLT X] [WellFoundedLT E] (K : Col (Fn m).D X E)
    (g : (ℕ → F) → X → Prop) (A : F → X → Prop), (∀ V x, g V x → A (V κ) x) → (∀ V V' x, (∀ j < κ + 1, V j = V' j) → g V x → g V' x) → HL κ g A → Had κ g A →
    ∃ v' : E → Ordinal.{0}, StrictMono v' ∧ ∃ cl', (∀ V q, (∀ x, K.Par x q → g V x) → cl' V (v' q)) ∧
      ∀ q, (∀ x, K.Par x q → ∃ Y, Kd n Y ∧ A Y x) → ∃ X', Kd n X' ∧ Real (κ + 1) cl' X' (v' q + 1) := by
  intro m
  induction m with
  | zero =>
    intro κ n hn X E _ _ _ _ C g A hA loc hl had
    change Col First.D X E at C
    choose v hv using val_ex (C := C) (Λ := Lam X)
    refine ⟨v, fun a b l => val_lt (fun e => eps_lt.2 (rk_type e)) _ _ _ _ (hv a) (hv b) l, KT g, fun V q h => ?_, fun q h => ?_⟩
    · exact val_K (eps_fix _) (by rintro _ ⟨x, rfl, _⟩; exact eps_fix _) (hv q) fun e he => ⟨e, rfl, h e he⟩
    · obtain ⟨Z, k, r⟩ := real_of_K (n := n) (by omega) hA had (val_K (eps_fix _) (by rintro _ ⟨x, rfl, _⟩; exact eps_fix _) (hv q) fun e he => ⟨e, rfl, h e he⟩)
      exact ⟨pt Z 0 nil, ⟨k, Nat.zero_le _, trivial⟩, r.succ _ _ _ (mvs (in_eraS [] _ 0 _))⟩
  | succ m ih =>
    intro κ n hn X E _ _ _ _ K g A hA loc hl had
    obtain ⟨E', _, _, ⟨N⟩⟩ := ex_lev (G := Fn m) K
    obtain ⟨v', hv, cl', hcl, hr⟩ := ih (κ + 1) n (by omega) E E' N.C (Up (D := (Fn m).next) K g (κ + 1)) (fun Y e => Real (κ + 1) (Cl (D := (Fn m).next) K g) Y (rk e + 1))
      (fun V x h => h.1) (fun V V' x h h' => ⟨by rw [← h (κ + 1) (Nat.lt_succ_self _)]; exact h'.1, fun y hy => loc V V' y (fun j hj => h j (by omega)) (h'.2 y hy)⟩)
      (hl_up (D := (Fn m).next) K) (had_up (D := (Fn m).next) K)
    refine ⟨rk, fun a b l => rk_lt.2 l, Cl (D := (Fn m).next) K g, fun V q h => ⟨q, rfl, h⟩, ?_⟩
    refine real_step N (n := n) (by omega) loc hv hcl (fun P X' x => ?_) (fun x => ∃ Y, Kd n Y ∧ A Y x) hr
    have h1 : Real (κ + 1) (Cl (D := (Fn m).next) K g) (pt P (κ + 1) nil) (rk (K.at' x) + 1) := .lim' fun i hi V hV => by
      obtain ⟨e, rfl, he⟩ := hV
      refine ⟨pt P κ (V κ), .sup [] P κ (Nat.lt_succ_self κ) (by simp), ?_⟩
      rcases cases₀ N e with ⟨y, rfl⟩ | ⟨q, rfl⟩
      · rw [rk_at N]
        refine hl _ (fun V y h => ?_) P _ y (hA V y (he y (K.par_at.2 rfl)))
        obtain ⟨e, h1, h2⟩ := h
        rw [← rk_at N] at h1
        obtain rfl := rk_inj h1
        exact h2 y (K.par_at.2 rfl)
      · exact absurd (rk_lt.2 (N.pt_th x q)) (not_lt.2 (Order.lt_add_one_iff.1 hi))
    have s : Mv (κ + 1) (pt P (κ + 1 + 1) nil) (it P (κ + 1) [] 1) := .go [] [] P (κ + 1) 1 (by simp) (by simp) fun _ => le_rfl
    exact Real.upr (in_era X' [(P, κ + 1 + 1)]) ((Real.upr (in_era P [(P, κ + 1)]) h1).up s)

/-- On the ground, to realize is to have at least that rank. -/
theorem real_R {D : WSys} {X E : Type} [LinearOrder X] [LinearOrder E] [WellFoundedLT E] {C : Col D.D X E} {Y a} (h : Real 0 (Cl C fun _ _ => True) Y a) :
    min a (typeLT E) ≤ R Y := by
  have el : ∀ {i a}, i < min a (typeLT E) → Cl C (fun _ _ => True) (fun _ => F.nil) i ∧ i < a ∧ i + 1 ≤ typeLT E := fun {i a} hi => by
    obtain ⟨e, he⟩ := typein_surj (α := E) (· < ·) (hi.trans_le (min_le_right _ _))
    exact ⟨⟨e, he, fun _ _ => trivial⟩, hi.trans_le (min_le_left _ _), Order.add_one_le_of_lt (hi.trans_le (min_le_right _ _))⟩
  induction h with
  | @top S a _ ih =>
    rw [R_leaf]
    refine le_of_forall_lt fun i hi => ?_
    obtain ⟨_, h1, h2⟩ := el hi
    exact Order.lt_add_one_iff.2 ((le_min (Order.lt_add_one_iff.1 h1) (le_self_add.trans h2)).trans ih)
  | @gap Y a b _ h ih =>
    refine le_of_forall_lt fun i hi => ?_
    obtain ⟨h0, h1, h2⟩ := el hi
    exact (lt_min (h _ i h0 h1) (lt_of_lt_of_le (lt_add_one i) h2)).trans_le ih
  | @lim _ a f h h' ih =>
    refine le_of_forall_lt fun i hi => ?_
    obtain ⟨h0, h1, h2⟩ := el hi
    have l := (le_min le_rfl h2).trans (ih i h1 _ h0)
    refine (lt_add_one i).trans_le (l.trans ?_)
    have s := h i h1 _ h0
    generalize f i h1 _ h0 = Z at s
    cases s with
    | inn s => exact (R_lt (st_of_mv s)).le
    | sup C S i hi => exact absurd hi (Nat.not_lt_zero _)

/-! ## The word 0 (n + 2) is above all words with jumps at most n + 1 -/
section start
variable {n : ℕ}
def cp (n : ℕ) (Z : F) : ℕ → F | 0 => nil | a + 1 => pt (cp n Z a) n Z
def U (n m : ℕ) : ℕ → F | 0 => nil | a + 1 => cp n (U n m a) m
theorem emb_U : ∀ V, Kd n V → ∀ m b a, sz V ≤ m → sz V ≤ b → sz V ≤ a → Emb none V (cp n (U n m b) a) := by
  intro V
  induction V with
  | nil => exact fun _ _ _ _ _ _ _ => .bot _
  | pt S k X ihS ihX =>
    intro h m b a h1 h2 h3
    simp only [sz] at h1 h2 h3
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ n', b = n' + 1 := ⟨b - 1, by omega⟩
    exact .pt (ihS h.1 m (b + 1) a (by omega) (by omega) (by omega)) h.2.1 (.of _ (ihX h.2.2 m b m (by omega) (by omega) (by omega)))
theorem rep_cp (Z m) : rep nil n Z m = cp n Z (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rep, ih]; rfl
theorem tower (m b) : ∀ C, ReflTransGen St (plug C (it nil n [] (b + 1))) (plug C (pt (U n m b) 0 nil)) := by
  induction b with
  | zero => exact fun C => low C nil (Nat.zero_le n)
  | succ b ih =>
    intro C
    refine (ih ((nil, n) :: C)).trans ((ReflTransGen.single (.zero nil n C (U n m b) m)).trans ?_)
    rw [rep_cp]
    exact (era' C (cp n (U n m b) m) n (U n m b)).trans (low C _ (Nat.zero_le n))
theorem below_start {V} (h : Kd n V) : R V < R (start n) := by
  have h1 : R V ≤ R (U n (sz V) (sz V + 1)) := R_emb (.of _ (emb_U V h _ _ _ le_rfl le_rfl le_rfl))
  have h2 := h1.trans_lt (R_era [] (U n (sz V) (sz V + 1)) 0 nil)
  have h3 := h2.trans_le (R_refl (tower (sz V) (sz V + 1) []))
  have h4 := h3.trans_le ((right_le_opow _ one_lt_omega0).trans (opow_le_R [] nil _))
  refine h4.trans (R_lt ?_)
  exact .go [] [(nil, 0)] nil n _ ⟨fun h => absurd trivial h, fun _ => ⟨by simp, fun f B e => by cases e; exact Nat.zero_lt_succ _⟩⟩

/-- Every element of the collapse of `Fn (m + 1)` over two points lies below the rank of a word. -/
theorem all_below {m : ℕ} {E : Type} [LinearOrder E] [WellFoundedLT E] (K : Col (Fn (m + 1)).D (Fin 2) E) (e : E) : ∃ Y, Kd (m + 1) Y ∧ rk e < R Y := by
  obtain ⟨E', _, _, ⟨N⟩⟩ := ex_lev (G := Fn m) K
  obtain ⟨v', hv, cl', hcl, hr⟩ := rec m 0 (m + 1) (by omega) E E' N.C (Up (D := (Fn m).next) K (fun _ _ => True) 0) (fun Y e => Real 0 (Cl (D := (Fn m).next) K fun _ _ => True) Y (rk e + 1))
    (fun V x h => h.1) (fun V V' x h h' => ⟨by rw [← h 0 Nat.zero_lt_one]; exact h'.1, fun _ _ => trivial⟩) (hl_up (D := (Fn m).next) K) (had_up (D := (Fn m).next) K)
  have two : ∀ x : Fin 2, rk x ≤ 1 := by
    have h0 : rk (0 : Fin 2) ≤ 0 := rk_le_of fun e l => absurd l (Fin.not_lt_zero e)
    intro x
    fin_cases x
    · exact h0.trans zero_le_one
    · refine rk_le_of fun e l => ?_
      have : e = 0 := by change e < 1 at l; omega
      subst this; exact h0.trans_lt zero_lt_one
  obtain ⟨Y, k, r⟩ := real_step N (n := m + 1) (g := fun _ _ => True) (by omega) (fun _ _ _ _ h => h) hv hcl (fun P X' x => by
    have h1 : Real 0 (Cl (D := (Fn m).next) K fun _ _ => True) (pt P 0 P) (0 + 1) := (Real.zero P).succ _ _ _ (mvs (in_eraS [] P 0 P))
    have s : Mv 0 (pt P (0 + 1) nil) (it P 0 [] 1) := .go [] [] P 0 1 (by simp) (by simp) fun _ => le_rfl
    refine Real.upr (in_era X' [(P, 0 + 1)]) ((h1.succ _ _ _ (.single s)).le ?_)
    rw [zero_add, rk_at N]; exact add_le_add_left (two x) 1) (fun _ => True) hr e fun _ _ => trivial
  have := real_R r
  rw [min_eq_left (Order.add_one_le_of_lt (rk_type e))] at this
  exact ⟨Y, k, (lt_add_one _).trans_le this⟩

/-- **No bound: the word 0 (n + 2) has exactly the size of F nested n times more**, over two points. -/
theorem start_eq (n : ℕ) {E : Type} [LinearOrder E] [WellFoundedLT E] (Q : Col (Fn n).D (Fin 2) E) : (ends (start n)).rank = typeLT E := by
  refine le_antisymm (RoadFootRankUp.start_le Q) ?_
  cases n with
  | zero =>
    have h : typeLT E = ε₀ := First.type_eq (E := E) (show Col First.D (Fin 2) E from Q)
    have h' := RoadFootRankZero.rank_start 0
    rw [h]
    refine le_of_eq_of_le (Eq.trans ?_ h'.symm) (less_reach_all (m' := fun _ => ⊤) (fun _ => zero_le) (fun _ => .inr rfl) (start 0) |>.trans ?_)
    · simp
    · exact (rank_reach (fun i A B b => max_free ((bd_max (I := Set.univ) (fun i h => absurd trivial h) (fun _ _ => rfl) i A B).1 b)) (ends (start 0))).2
  | succ m =>
    refine not_lt.1 fun c => ?_
    obtain ⟨e, he⟩ := typein_surj (α := E) (· < ·) c
    obtain ⟨V, k, l⟩ := all_below Q e
    exact absurd (l.trans (below_start k)) (by rw [show rk e = R (start (m + 1)) from he]; exact lt_irrefl _)

/-- The same if the kinds 1, …, n have bounds of at least 2, finite or not; other bounds do not matter. -/
theorem start_bd (n : ℕ) {m : ℕ → ℕ∞} (hm : ∀ i, 0 < i → i ≤ n → 2 ≤ m i) {E : Type} [LinearOrder E] [WellFoundedLT E] (Q : Col (Fn n).D (Fin 2) E) :
    (ends_bd m (start n)).rank = typeLT E := by
  rw [← start_eq n Q]
  refine le_antisymm (rank_reach (bd_free fun _ h => absurd trivial h) (ends (start n))).2 ?_
  obtain ⟨a, l⟩ := RoadFootTwoAll.start_ge (I := {i | 0 < i ∧ i ≤ n}) (m := m) (fun i hi => hm i hi.1 hi.2) n (ends_bd m (start n))
  refine le_trans ?_ l
  have key : ∀ {w} (b : Acc (Dn (Max {i | 0 < i ∧ i ≤ n})) w), Kd n w → (ends w).rank ≤ b.rank := by
    intro w b
    induction b with
    | intro w b ih =>
      intro hw
      rw [Acc.rank_eq (ends w)]
      refine Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ?_
      have s' : Step (Max {i | 0 < i ∧ i ≤ n}) w v := by
        cases s with
        | top => exact .top _
        | zero P j B S k => exact .zero P j B S k
        | go A B S i k h =>
          have := (kd_plug.1 hw).2.2.1
          exact .go A B S i k ⟨fun q => absurd ⟨Nat.succ_pos i, this⟩ q, fun _ => h.2 trivial⟩
      exact (ih v s' (kd_step s hw)).trans_lt (Acc.rank_lt_of_rel (Acc.intro w b) s')
  rw [Acc.rank_eq (ends (start n)), Acc.rank_eq a]
  refine Ordinal.iSup_le fun ⟨v, s⟩ => ?_
  obtain ⟨k, rfl⟩ := start_step s rfl
  have hk : ∀ k, Kd n (it nil n [] k) := fun k => by
    induction k with
    | zero => trivial
    | succ k ih => exact ⟨trivial, le_rfl, ih⟩
  have s' : Step (Max {i | 0 < i ∧ i ≤ n}) (start n) (pt nil 0 (it nil n [] k)) := by
    by_cases h0 : n + 1 ∈ {i | 0 < i ∧ i ≤ n}
    · exact absurd h0.2 (by omega)
    · exact .go [] [(nil, 0)] nil n k ⟨fun _ => rfl, fun h => absurd h h0⟩
  refine le_trans (Order.succ_le_succ (key (a.inv s') ⟨trivial, Nat.zero_le _, hk k⟩)) ?_
  exact Ordinal.le_iSup (fun b : {b // Dn (Max {i | 0 < i ∧ i ≤ n}) b (start n)} => Order.succ (a.inv b.2).rank) ⟨_, s'⟩
/-- Such collapses exist; by `Col.type_unique` all have the same size. -/
theorem exists_size (n : ℕ) : ∃ (E : Type) (_ : LinearOrder E) (_ : WellFoundedLT E), Nonempty (Col (Fn n).D (Fin 2) E) ∧
    ∀ m : ℕ → ℕ∞, (∀ i, 0 < i → i ≤ n → 2 ≤ m i) → (ends_bd m (start n)).rank = typeLT E := by
  obtain ⟨E, _, _, ⟨Q⟩⟩ := ex_fn n (Fin 2)
  exact ⟨E, inferInstance, inferInstance, ⟨Q⟩, fun _ hm => start_bd n hm Q⟩
end start
end LogicUnity.CrossRepo.RoadFootRankAll
