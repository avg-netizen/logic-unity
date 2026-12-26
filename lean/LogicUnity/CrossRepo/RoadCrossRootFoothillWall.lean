import LogicUnity.CrossRepo.RoadCrossRootFoothillLabels
import LogicUnity.CrossRepo.RoadCrossRootFoothillTables

/-!
# The cycle 0 → 1 → 0 with kind 2 as a wall: all runs end, from every start

Systems of `RoadFootReachMono`, kinds 0, 1, 2 at leaves and at points. Leaves of kind 1 pass kind 1 only,
leaves of kind 2 pass kind 0 only, so nothing passes a point of kind 2. `FoothillCycle` has the starts in which
kind 2 occurs at leaves only; here points of kind 2 may have contents, nested in any way.

* `wall_wf`: **all runs end**, from every forest with kinds at most 2.
* `wall_tab`: the same for the table `P 1 = {1}`, `P 2 = {0}`.

*Proof.* As in `FoothillCycle`, but the count `m` is an ordinal: a point of kind 2 with contents `X` counts
`ω ^ (rank of X)`. The rank exists by induction on the forest, because calls inside `X` stay inside. When
copies beside each other are made of such a point, the rank of its contents has fallen, so finitely many
copies count less than the point did. The labels are the ordinals `2 m + 1` and `2 m`
(`FoothillLabels.lb_wf`).
-/

namespace LogicUnity.FoothillWall
open Relation LogicUnity.CrossRepo.RoadFootReachMono LogicUnity.FoothillLabels Ordinal

local notation "fplug" => LogicUnity.CrossRepo.RoadFootReachMono.plug
local notation "fit" => LogicUnity.CrossRepo.RoadFootReachMono.it
local notation "frep" => LogicUnity.CrossRepo.RoadFootReachMono.rep
local notation "gplug" => LogicUnity.FoothillLabels.plug
local notation "git" => LogicUnity.FoothillLabels.it
local notation "grep" => LogicUnity.FoothillLabels.rep

/-- Labelled forests. -/
abbrev T := G (ℕ × Ordinal.{0})
abbrev Cy := Cx (ℕ × Ordinal.{0})

/-! ### Without the labels -/

def er : T → F | .nil => .nil | .pt S κ X => .pt (er S) κ.1 (er X)
def ec (C : Cy) : Ctx := C.map fun f => (er f.1, f.2.1)
theorem fplug_app : ∀ (A B : Ctx) (X : F), fplug (A ++ B) X = fplug B (fplug A X)
  | [], _, _ => rfl
  | (P, k) :: A, B, X => fplug_app A B (.pt P k X)
theorem er_plug : ∀ (C : Cy) (X : T), er (gplug C X) = fplug (ec C) (er X)
  | [], _ => rfl
  | (P, κ) :: C, X => er_plug C (.pt P κ X)
theorem er_it (S κ) (A : Cy) : ∀ n, er (git S κ A n) = fit (er S) κ.1 (ec A) n
  | 0 => rfl
  | n + 1 => by
    show F.pt (er S) κ.1 (er (gplug A (git S κ A n))) = _
    rw [er_plug, er_it S κ A n]; rfl
theorem er_rep (P j S) : ∀ n, er (grep P j S n) = frep (er P) j.1 (er S) n
  | 0 => rfl
  | n + 1 => by show F.pt (er (grep P j S n)) j.1 (er S) = _; rw [er_rep P j S n]; rfl

/-! ### The count -/

variable (Ok : ℕ → Ctx → Ctx → Prop)
open Classical in
noncomputable def rk (w : F) : Ordinal.{0} := if h : Acc (Dn Ok) w then h.rank else 0
theorem rk_lt {v w : F} (h : Acc (Dn Ok) w) (s : Dn Ok v w) : rk Ok v < rk Ok w := by
  rw [rk, rk, dif_pos h, dif_pos (h.inv s)]; exact h.rank_lt_of_rel s

noncomputable def mf : F → Ordinal.{0}
  | .nil => 0
  | .pt S k X => max (mf S) (if k = 2 then mf S + ω ^ rk Ok X else if k = 0 then mf X else 0)
noncomputable def m (x : T) : Ordinal.{0} := mf Ok (er x)

variable {Ok}
theorem m_le (S : T) (κ X) : m Ok S ≤ m Ok (.pt S κ X) := le_max_left _ _
theorem m_one {κ : ℕ × Ordinal.{0}} (h : κ.1 = 1) (S X) : m Ok (.pt S κ X) = m Ok S := by
  show max _ (if κ.1 = 2 then _ else if κ.1 = 0 then _ else _) = _
  rw [h]; simp [m]
theorem m_zero {κ : ℕ × Ordinal.{0}} (h : κ.1 = 0) (S X) : m Ok (.pt S κ X) = max (m Ok S) (m Ok X) := by
  show max _ (if κ.1 = 2 then _ else if κ.1 = 0 then _ else _) = _
  rw [h]; simp [m]
theorem m_two {κ : ℕ × Ordinal.{0}} (h : κ.1 = 2) (S X) : m Ok (.pt S κ X) = m Ok S + ω ^ rk Ok (er X) := by
  show max _ (if κ.1 = 2 then _ else _) = _
  rw [if_pos h]; exact max_eq_right le_self_add
theorem m_two_lt {κ : ℕ × Ordinal.{0}} (h : κ.1 = 2) (S X) : m Ok S < m Ok (.pt S κ X) := by
  rw [m_two h]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)

theorem e_le {a b : Ordinal.{0}} (h : a ≤ b) : 2 * a ≤ 2 * b := mul_le_mul_right h 2
theorem e_lt {a b : Ordinal.{0}} (h : a ≤ b) : 2 * a < 2 * b + 1 := (e_le h).trans_lt (lt_add_one _)
theorem o_lt {a b : Ordinal.{0}} (h : a < b) : 2 * a + 1 < 2 * b := by
  have h1 : 2 * (a + 1) ≤ 2 * b := e_le (Order.add_one_le_of_lt h)
  rw [mul_add, mul_one] at h1
  refine lt_of_lt_of_le ?_ h1
  exact add_lt_add_right (by exact_mod_cast (show (1 : ℕ) < 2 by omega)) _

variable (Ok) (M : Ordinal.{0})
/-- Good labels in a list. `t`: the list stands in a point of kind 1 or 2, or at the bottom. -/
def Iv : Bool → T → Prop
  | _, .nil => True
  | t, .pt S κ X => Iv t S ∧ κ.1 ≤ 2 ∧ (X = .nil ∨ m Ok X ≤ M ∧
      (κ.1 = 0 ∧ Iv false X ∧ 2 * m Ok X ≤ κ.2 ∨
       κ.1 = 1 ∧ Iv true X ∧ (t = true → 2 * M + 1 ≤ κ.2) ∧ (t = false → 2 * m Ok S < κ.2) ∨
       κ.1 = 2 ∧ Iv true X ∧ Acc (Dn Ok) (er X)))
/-- In what kind of list the end of a path stands. -/
def ty : Cy → Bool → Bool | [], t => t | (_, κ) :: _, _ => decide (κ.1 ≠ 0)

variable {Ok} {M}
theorem weaken : ∀ {X : T}, Iv Ok M true X → m Ok X ≤ M → Iv Ok M false X
  | .nil, _, _ => trivial
  | .pt S κ X, h, hm => by
    have hs := (m_le S κ X).trans hm
    exact ⟨weaken h.1 hs, h.2.1, h.2.2.imp id fun q => ⟨q.1, q.2.imp id fun q => q.imp
      (fun q => ⟨q.1, q.2.1, by simp, fun _ => (e_lt hs).trans_le (q.2.2.1 rfl)⟩) id⟩⟩
theorem weak {t} {X : T} (h : Iv Ok M t X) (hm : m Ok X ≤ M) : Iv Ok M false X := by
  cases t with
  | false => exact h
  | true => exact weaken h hm

theorem sub : ∀ (C : Cy) {t} {X : T}, X ≠ .nil → Iv Ok M t (gplug C X) → m Ok (gplug C X) ≤ M →
    Iv Ok M (ty C t) X ∧ m Ok X ≤ M
  | [], _, _, _, h, hm => ⟨h, hm⟩
  | (P, κ) :: C, t, X, hX, h, hm => by
    obtain ⟨h1, -⟩ := sub C (X := .pt P κ X) (by simp) h hm
    obtain ⟨q1, q2 | q2 | q2⟩ := h1.2.2.resolve_left hX
    · exact ⟨by simpa [ty, q2.1] using q2.2.1, q1⟩
    · exact ⟨by simpa [ty, q2.1] using q2.2.1, q1⟩
    · exact ⟨by simpa [ty, q2.1] using q2.2.1, q1⟩

/-- The end of a path is replaced. For points of kind 2 on the path this has to be a call inside. -/
theorem repl : ∀ (C : Cy) {t} {X X' : T}, X ≠ .nil → Iv Ok M t (gplug C X) → m Ok (gplug C X) ≤ M →
    Iv Ok M (ty C t) X' → m Ok X' ≤ M → (ty C t = false → m Ok X' ≤ m Ok X) →
    (∀ C0 P κ C1, C = C0 ++ (P, κ) :: C1 → κ.1 = 2 → Dn Ok (er (gplug C0 X')) (er (gplug C0 X))) →
    Iv Ok M t (gplug C X') ∧ m Ok (gplug C X') ≤ M ∧ (t = false → m Ok (gplug C X') ≤ m Ok (gplug C X))
  | [], _, _, _, _, _, _, h1, h2, h3, _ => ⟨h1, h2, h3⟩
  | (P, κ) :: C, t, X, X', hX, h, hm, h1, h2, h3, H => by
    obtain ⟨a, am⟩ := sub C (X := .pt P κ X) (by simp) h hm
    obtain ⟨q1, q⟩ := a.2.2.resolve_left hX
    have pm := (m_le P κ X).trans am
    have key : Iv Ok M (ty C t) (.pt P κ X') ∧ m Ok (.pt P κ X') ≤ m Ok (.pt P κ X) ∨
        κ.1 = 0 ∧ Iv Ok M (ty C t) (.pt P κ X') ∧ m Ok (.pt P κ X') ≤ m Ok (.pt P κ X) := by
      rcases q with q | q | q
      · simp only [ty, q.1, ne_eq, not_true_eq_false, decide_false] at h1 h3
        have h3 := h3 trivial
        refine .inl ⟨⟨a.1, a.2.1, .inr ⟨h2, .inl ⟨q.1, h1, (e_le h3).trans q.2.2⟩⟩⟩, ?_⟩
        rw [m_zero q.1, m_zero q.1]; exact max_le_max le_rfl h3
      · simp only [ty, q.1] at h1
        refine .inl ⟨⟨a.1, a.2.1, .inr ⟨h2, .inr (.inl ⟨q.1, by simpa using h1, q.2.2⟩)⟩⟩, ?_⟩
        rw [m_one q.1, m_one q.1]
      · simp only [ty, q.1] at h1
        have s := H [] P κ C rfl q.1
        refine .inl ⟨⟨a.1, a.2.1, .inr ⟨h2, .inr (.inr ⟨q.1, by simpa using h1, q.2.2.inv s⟩)⟩⟩, ?_⟩
        rw [m_two q.1, m_two q.1]
        exact add_le_add_right (opow_le_opow_right omega0_pos (rk_lt Ok q.2.2 s).le) _
    have key : Iv Ok M (ty C t) (.pt P κ X') ∧ m Ok (.pt P κ X') ≤ m Ok (.pt P κ X) := key.elim id (·.2)
    exact repl C (X := .pt P κ X) (X' := .pt P κ X') (by simp) h hm key.1 (key.2.trans am) (fun _ => key.2)
      fun C0 P' κ' C1 e k => H ((P, κ) :: C0) P' κ' C1 (by rw [e]; rfl) k

/-- What a leaf of kind 1 passes has greater labels. -/
theorem pass_one : ∀ (A : Cy) {X : T}, X ≠ .nil → Iv Ok M false (gplug A X) → m Ok (gplug A X) ≤ M →
    (∀ f ∈ A, f.2.1 = 1) → ∀ f ∈ A, 2 * m Ok (gplug A X) < f.2.2
  | [], _, _, _, _, _ => by simp
  | (P, κ) :: A, X, hX, h, hm, k => by
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · have hk : κ.1 = 1 := k (P, κ) (by simp)
      obtain ⟨a, am⟩ := sub A (X := .pt P κ X) (by simp) h hm
      obtain ⟨-, q | q | q⟩ := a.2.2.resolve_left hX
      · omega
      · cases A with
        | nil =>
          show 2 * m Ok (.pt P κ X) < _
          rw [m_one hk]; exact q.2.2.2 rfl
        | cons g A =>
          have e : ty (g :: A) false = true := by simp [ty, k g (by simp)]
          exact (e_lt hm).trans_le (q.2.2.1 e)
      · omega
    · exact pass_one A (X := .pt P κ X) (by simp) h hm (fun f hf => k f (by simp [hf])) f hf
/-- What a leaf of kind 2 passes has greater labels. -/
theorem pass_two : ∀ (A : Cy) {t} {X : T}, X ≠ .nil → Iv Ok M t (gplug A X) → m Ok (gplug A X) ≤ M →
    (∀ f ∈ A, f.2.1 = 0) → ∀ f ∈ A, 2 * m Ok X ≤ f.2.2
  | [], _, _, _, _, _, _ => by simp
  | (P, κ) :: A, t, X, hX, h, hm, k => by
    have hk : κ.1 = 0 := k (P, κ) (by simp)
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · obtain ⟨a, -⟩ := sub A (X := .pt P κ X) (by simp) h hm
      obtain ⟨-, q | q | q⟩ := a.2.2.resolve_left hX
      · exact q.2.2
      · omega
      · omega
    · have := pass_two A (X := .pt P κ X) (by simp) h hm (fun f hf => k f (by simp [hf])) f hf
      rw [m_zero hk] at this
      exact (e_le (le_max_right _ _)).trans this

/-! ### Each call keeps the labels good -/

theorem good_zero {P S : T} {j κ : ℕ × Ordinal.{0}} {B : Cy} (hκ : κ.1 = 0)
    (h : Iv Ok M true (gplug ((P, j) :: B) (.pt S κ .nil)))
    (hm : m Ok (gplug ((P, j) :: B) (.pt S κ .nil)) ≤ M) (k : ℕ) :
    Iv Ok M true (gplug B (grep P j S k)) ∧ m Ok (gplug B (grep P j S k)) ≤ M := by
  set L : T := .pt S κ .nil with hL
  obtain ⟨a, am⟩ := sub B (X := .pt P j L) (by simp) h hm
  obtain ⟨q1, q⟩ := a.2.2.resolve_left (by simp [hL])
  have ms : m Ok S ≤ m Ok L := m_le S κ .nil
  have st : Dn Ok (er S) (er L) := by
    show Step Ok (F.pt (er S) κ.1 F.nil) (er S)
    rw [hκ]; exact Step.top _
  have key : ∀ k, Iv Ok M (ty B true) (grep P j S k) ∧ m Ok (grep P j S k) ≤ m Ok (.pt P j L) := by
    rcases q with q | q | q
    · have one : ∀ R, Iv Ok M (ty B true) R → m Ok R ≤ m Ok (.pt P j L) →
          Iv Ok M (ty B true) (.pt R j S) ∧ m Ok (.pt R j S) ≤ m Ok (.pt P j L) := fun R r1 r2 =>
        ⟨⟨r1, a.2.1, .inr ⟨ms.trans q1, .inl ⟨q.1, q.2.1.1, (e_le ms).trans q.2.2⟩⟩⟩, by
          rw [m_zero q.1]
          refine max_le r2 (ms.trans ?_)
          rw [m_zero q.1]; exact le_max_right _ _⟩
      intro k
      induction k with
      | zero => exact one P a.1 (m_le _ _ _)
      | succ k ih => exact one _ ih.1 ih.2
    · have one : ∀ R, Iv Ok M (ty B true) R → m Ok R = m Ok P →
          Iv Ok M (ty B true) (.pt R j S) ∧ m Ok (.pt R j S) = m Ok P := fun R r1 r2 =>
        ⟨⟨r1, a.2.1, .inr ⟨ms.trans q1, .inr (.inl ⟨q.1, q.2.1.1, q.2.2.1, by rw [r2]; exact q.2.2.2⟩)⟩⟩, by
          rw [m_one q.1, r2]⟩
      have : ∀ k, Iv Ok M (ty B true) (grep P j S k) ∧ m Ok (grep P j S k) = m Ok P := by
        intro k
        induction k with
        | zero => exact one P a.1 rfl
        | succ k ih => exact one _ ih.1 ih.2
      exact fun k => ⟨(this k).1, by rw [(this k).2, m_one q.1]⟩
    · have low : ω ^ rk Ok (er S) < ω ^ rk Ok (er L) :=
        (opow_lt_opow_iff_right one_lt_omega0).2 (rk_lt Ok q.2.2 st)
      have one : ∀ R x, Iv Ok M (ty B true) R → m Ok R = m Ok P + x → x < ω ^ rk Ok (er L) →
          Iv Ok M (ty B true) (.pt R j S) ∧ ∃ y, m Ok (.pt R j S) = m Ok P + y ∧ y < ω ^ rk Ok (er L) :=
        fun R x r1 r2 r3 =>
        ⟨⟨r1, a.2.1, .inr ⟨ms.trans q1, .inr (.inr ⟨q.1, q.2.1.1, q.2.2.inv st⟩)⟩⟩, _, by
          rw [m_two q.1, r2, add_assoc], isPrincipal_add_omega0_opow _ r3 low⟩
      have : ∀ k, Iv Ok M (ty B true) (grep P j S k) ∧ ∃ y, m Ok (grep P j S k) = m Ok P + y ∧ y < ω ^ rk Ok (er L) := by
        intro k
        induction k with
        | zero => exact one P 0 a.1 (add_zero _).symm (opow_pos _ omega0_pos)
        | succ k ih =>
          obtain ⟨r1, y, r2, r3⟩ := ih
          exact one _ y r1 r2 r3
      intro k
      obtain ⟨r1, y, r2, r3⟩ := this k
      refine ⟨r1, ?_⟩
      rw [r2, m_two q.1]; exact add_le_add_right r3.le _
  obtain ⟨r1, r2⟩ := key k
  obtain ⟨z1, z2, -⟩ := repl B (X := .pt P j L) (by simp) h hm r1 (r2.trans am) (fun _ => r2)
    fun C0 P' κ' C1 _ _ => by
      show Step Ok _ _
      rw [er_plug, er_plug, er_rep]
      show Step Ok (fplug ((er P, j.1) :: ec C0) (F.pt (er S) κ.1 F.nil)) _
      rw [hκ]; exact Step.zero (er P) j.1 (ec C0) (er S) k
  exact ⟨z1, z2⟩

/-- A raised copy, seen from a point of kind 2 outside. -/
theorem inside {S : T} {κ κ' : ℕ × Ordinal.{0}} {A C0 : Cy} (hk : κ.1 = κ'.1 + 1)
    (hO : Ok (κ'.1 + 1) (ec A) (ec C0)) (n : ℕ) :
    Dn Ok (er (gplug C0 (gplug A (git S κ' A n)))) (er (gplug C0 (gplug A (.pt S κ .nil)))) := by
  show Step Ok _ _
  rw [er_plug, er_plug, er_plug, er_plug, er_it, ← fplug_app, ← fplug_app]
  show Step Ok (fplug (ec A ++ ec C0) (F.pt (er S) κ.1 F.nil)) _
  rw [hk]; exact Step.go (ec A) (ec C0) (er S) κ'.1 n hO

theorem good_one {S : T} {κ : ℕ × Ordinal.{0}} {A B : Cy} (hκ : κ.1 = 1)
    (h : Iv Ok M true (gplug (A ++ B) (.pt S κ .nil)))
    (hm : m Ok (gplug (A ++ B) (.pt S κ .nil)) ≤ M) (hA : ∀ f ∈ A, f.2.1 = 1)
    (cut : ∀ C0 P (κ : ℕ × Ordinal.{0}) C1, B = C0 ++ (P, κ) :: C1 → κ.1 = 2 → Ok 1 (ec A) (ec C0)) :
    ∃ κ' : ℕ × Ordinal.{0}, κ'.1 = 0 ∧ κ'.2 < 2 * M + 2 ∧ (∀ f ∈ A, κ'.2 < f.2.2) ∧ ∀ n,
      Iv Ok M true (gplug (A ++ B) (git S κ' A n)) ∧ m Ok (gplug (A ++ B) (git S κ' A n)) ≤ M := by
  set X : T := .pt S κ .nil with hX
  have nX : X ≠ .nil := by simp [hX]
  have nA : gplug A X ≠ .nil := plug_ne A nX
  rw [FoothillLabels.plug_app] at h hm
  obtain ⟨a, am⟩ := sub B nA h hm
  have a' := weak a am
  refine ⟨(0, 2 * m Ok (gplug A X)), rfl, (e_le am).trans_lt (lt_add_of_pos_right _ (by simp)),
    pass_one A nX a' am hA, ?_⟩
  generalize hκ' : ((0, 2 * m Ok (gplug A X)) : ℕ × Ordinal.{0}) = κ'
  have k0 : κ'.1 = 0 := by rw [← hκ']
  have l0 : κ'.2 = 2 * m Ok (gplug A X) := by rw [← hκ']
  have mX : m Ok X = m Ok S := m_one hκ _ _
  obtain ⟨s1, sm⟩ := sub A nX a' am
  obtain ⟨s2, -⟩ := sub A nX a am
  have no : ∀ {Y : T}, ∀ C0 P (κ : ℕ × Ordinal.{0}) C1, A = C0 ++ (P, κ) :: C1 → κ.1 = 2 →
      Dn Ok (er (gplug C0 Y)) (er (gplug C0 X)) := fun C0 P κ C1 e k => by
    have := hA (P, κ) (by rw [e]; simp)
    simp only at this; omega
  have key : ∀ n, Iv Ok M (ty A false) (git S κ' A n) ∧ Iv Ok M (ty A (ty B true)) (git S κ' A n) ∧
      m Ok (git S κ' A n) ≤ M ∧ (A = [] → m Ok (git S κ' A n) ≤ m Ok X) := by
    intro n
    induction n with
    | zero => exact ⟨s1.1, s2.1, mX ▸ sm, fun _ => mX.ge⟩
    | succ n ih =>
      have e : ty A false = false → m Ok (git S κ' A n) ≤ m Ok X := by
        intro e
        cases A with
        | nil => exact ih.2.2.2 rfl
        | cons g A => simp [ty, hA g (by simp)] at e
      obtain ⟨y1, y2, y3⟩ := repl A nX a' am ih.1 ih.2.2.1 e no
      have y3 := y3 rfl
      have p : m Ok (gplug A (git S κ' A n)) ≤ M ∧ (κ'.1 = 0 ∧ Iv Ok M false (gplug A (git S κ' A n)) ∧
        2 * m Ok (gplug A (git S κ' A n)) ≤ κ'.2) := ⟨y2, k0, y1, by rw [l0]; exact e_le y3⟩
      have k2 : κ'.1 ≤ 2 := by omega
      refine ⟨⟨s1.1, k2, .inr ⟨p.1, .inl p.2⟩⟩, ⟨s2.1, k2, .inr ⟨p.1, .inl p.2⟩⟩, ?_, fun e => ?_⟩
      · show m Ok (.pt S κ' _) ≤ M
        rw [m_zero k0]; exact max_le (mX ▸ sm) y2
      · show m Ok (.pt S κ' _) ≤ _
        rw [m_zero k0]
        subst e
        exact max_le mX.ge y3
  intro n
  obtain ⟨r1, r2, r3, r4⟩ := key n
  have e : ty A (ty B true) = false → m Ok (git S κ' A n) ≤ m Ok X := by
    intro e
    cases A with
    | nil => exact r4 rfl
    | cons g A => simp [ty, hA g (by simp)] at e
  obtain ⟨y1, y2, y3⟩ := repl A nX a am r2 r3 e no
  rw [FoothillLabels.plug_app]
  obtain ⟨z1, z2, -⟩ := repl B nA h hm y1 y2 y3 fun C0 P κ1 C1 e k =>
    inside (by rw [hκ, k0]) (by rw [k0]; exact cut C0 P κ1 C1 e k) n
  exact ⟨z1, z2⟩

theorem good_two {S : T} {κ : ℕ × Ordinal.{0}} {A B : Cy} (hκ : κ.1 = 2)
    (h : Iv Ok M true (gplug (A ++ B) (.pt S κ .nil)))
    (hm : m Ok (gplug (A ++ B) (.pt S κ .nil)) ≤ M) (hA : ∀ f ∈ A, f.2.1 = 0) (hB : ty B true = true)
    (cut : ∀ C0 P (κ : ℕ × Ordinal.{0}) C1, B = C0 ++ (P, κ) :: C1 → κ.1 = 2 → Ok 2 (ec A) (ec C0)) :
    ∃ κ' : ℕ × Ordinal.{0}, κ'.1 = 1 ∧ κ'.2 < 2 * M + 2 ∧ (∀ f ∈ A, κ'.2 < f.2.2) ∧ ∀ n,
      Iv Ok M true (gplug (A ++ B) (git S κ' A n)) ∧ m Ok (gplug (A ++ B) (git S κ' A n)) ≤ M := by
  set X : T := .pt S κ .nil with hX
  have nX : X ≠ .nil := by simp [hX]
  have nA : gplug A X ≠ .nil := plug_ne A nX
  rw [FoothillLabels.plug_app] at h hm
  obtain ⟨a, am⟩ := sub B nA h hm
  rw [hB] at a
  have mX : m Ok S < m Ok X := m_two_lt hκ _ _
  obtain ⟨s1, sm⟩ := sub A nX a am
  have two : (2 * M + 1 : Ordinal.{0}) < 2 * M + 2 :=
    add_lt_add_right (by exact_mod_cast (show (1 : ℕ) < 2 by omega)) _
  obtain ⟨μ, m1, m2, m3, m4⟩ : ∃ μ : Ordinal.{0}, μ < 2 * M + 2 ∧ (∀ f ∈ A, μ < f.2.2) ∧
      (ty A true = true → 2 * M + 1 ≤ μ) ∧ (ty A true = false → 2 * m Ok S < μ) := by
    cases A with
    | nil => exact ⟨2 * M + 1, two, by simp, fun _ => le_rfl, by simp [ty]⟩
    | cons g A =>
      refine ⟨2 * m Ok S + 1, ?_, fun f hf => ?_, fun e => ?_, fun _ => lt_add_one _⟩
      · exact ((o_lt mX).trans_le (e_le sm)).trans ((lt_add_one _).trans two)
      · exact (o_lt mX).trans_le (pass_two (g :: A) nX a am hA f hf)
      · simp [ty, hA g (by simp)] at e
  refine ⟨(1, μ), rfl, m1, m2, ?_⟩
  generalize hκ' : ((1, μ) : ℕ × Ordinal.{0}) = κ'
  have k0 : κ'.1 = 1 := by rw [← hκ']
  have l0 : κ'.2 = μ := by rw [← hκ']
  have no : ∀ {Y : T}, ∀ C0 P (κ : ℕ × Ordinal.{0}) C1, A = C0 ++ (P, κ) :: C1 → κ.1 = 2 →
      Dn Ok (er (gplug C0 Y)) (er (gplug C0 X)) := fun C0 P κ C1 e k => by
    have := hA (P, κ) (by rw [e]; simp)
    simp only at this; omega
  have key : ∀ n, Iv Ok M (ty A true) (git S κ' A n) ∧ m Ok (git S κ' A n) = m Ok S := by
    intro n
    induction n with
    | zero => exact ⟨s1.1, rfl⟩
    | succ n ih =>
      obtain ⟨y1, y2, -⟩ := repl A nX a am ih.1 (ih.2.trans_le (mX.le.trans sm)) (fun _ => ih.2.trans_le mX.le) no
      exact ⟨⟨s1.1, by omega, .inr ⟨y2, .inr (.inl ⟨k0, y1, by rw [l0]; exact m3, by rw [l0]; exact m4⟩)⟩⟩, m_one k0 _ _⟩
  intro n
  obtain ⟨r1, r2⟩ := key n
  obtain ⟨y1, y2, -⟩ := repl A nX a am r1 (r2.trans_le (mX.le.trans sm)) (fun _ => r2.trans_le mX.le) no
  rw [FoothillLabels.plug_app]
  obtain ⟨z1, z2, -⟩ := repl B nA h hm (by rw [hB]; exact y1) y2 (fun e => by rw [hB] at e; cases e)
    fun C0 P κ1 C1 e k => inside (by rw [hκ, k0]) (by rw [k0]; exact cut C0 P κ1 C1 e k) n
  exact ⟨z1, z2⟩

/-! ### Runs -/

/-- What is asked of the rule, on paths with points of kinds 0, 1, 2. -/
structure Wall (Ok : ℕ → Ctx → Ctx → Prop) : Prop where
  one : ∀ A B, Ok 1 A B → (∀ f ∈ A ++ B, f.2 ≤ 2) → ∀ f ∈ A, f.2 = 1
  two : ∀ A B, Ok 2 A B → (∀ f ∈ A ++ B, f.2 ≤ 2) → (∀ f ∈ A, f.2 = 0) ∧ ∀ f B', B = f :: B' → f.2 ≠ 0
  /-- Calls inside a point of kind 2 do not depend on what is outside. -/
  cut : ∀ i A B P C, Ok i A (B ++ (P, 2) :: C) → Ok i A B

theorem low_path : ∀ (C : Cy) {t} {X : T}, X ≠ .nil → Iv Ok M t (gplug C X) → m Ok (gplug C X) ≤ M →
    ∀ f ∈ C, f.2.1 ≤ 2
  | [], _, _, _, _, _ => by simp
  | (P, κ) :: C, t, X, hX, h, hm => by
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact (sub C (X := .pt P κ X) (by simp) h hm).1.2.1
    · exact low_path C (X := .pt P κ X) (by simp) h hm f hf

theorem lift (ok : Wall Ok) {x : T} {w v : F} (h : Iv Ok M true x) (hm : m Ok x ≤ M)
    (e : er x = w) (s : Step Ok w v) : ∃ x', er x' = v ∧ (Iv Ok M true x' ∧ m Ok x' ≤ M) ∧ Lb (2 * M + 2) x x' := by
  have nx : x ≠ .nil := by
    rintro rfl
    change F.nil = w at e
    subst e
    generalize e : (F.nil : F) = w at s
    cases s with
    | top => cases e
    | zero P j B S k => exact absurd e.symm (FoothillKinds.plug_ne _ (by simp))
    | go A B S i k h => exact absurd e.symm (FoothillKinds.plug_ne _ (by simp))
  obtain ⟨C, S, κ, rfl⟩ := leaf_ex x nx
  rw [er_plug] at e
  change fplug (ec C) (F.pt (er S) κ.1 F.nil) = w at e
  cases s with
  | top S' =>
    obtain ⟨h1, h2, h3⟩ := FoothillKinds.plug_inj (C' := []) e
    obtain rfl : C = [] := by simpa [ec] using h1
    exact ⟨S, h2, ⟨h.1, (m_le _ _ _).trans hm⟩, .off [] S κ⟩
  | zero P j B S' k =>
    obtain ⟨h1, rfl, h3⟩ := FoothillKinds.plug_inj e
    cases C with
    | nil => cases h1
    | cons g C =>
      obtain ⟨P', j'⟩ := g
      simp only [ec, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h1
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
      exact ⟨gplug C (grep P' j' S k), by rw [er_plug, er_rep]; rfl, good_zero h3 h hm k, .side ..⟩
  | go A B S' i k hO =>
    obtain ⟨h1, rfl, h3⟩ := FoothillKinds.plug_inj e
    obtain ⟨A', B', rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 h1
    change Ok (i + 1) (ec A') (ec B') at hO
    have low := low_path (A' ++ B') (by simp) h hm
    have low' : ∀ f ∈ ec A' ++ ec B', f.2 ≤ 2 := by
      intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (show f ∈ ec (A' ++ B') by rw [h1]; exact hf)
      exact low g hg
    have k2 : κ.1 ≤ 2 := (sub (A' ++ B') (by simp) h hm).1.2.1
    have hi : i = 0 ∨ i = 1 := by omega
    have cut : ∀ C0 P (κ : ℕ × Ordinal.{0}) C1, B' = C0 ++ (P, κ) :: C1 → κ.1 = 2 → Ok (i + 1) (ec A') (ec C0) := by
      intro C0 P κ1 C1 e k
      refine ok.cut _ _ _ (er P) (ec C1) ?_
      rw [e] at hO
      have : ec (C0 ++ (P, κ1) :: C1) = ec C0 ++ (er P, 2) :: ec C1 := by simp [ec, k]
      rwa [this] at hO
    have fin : ∀ κ' : ℕ × Ordinal.{0}, κ'.1 = i → κ'.2 < 2 * M + 2 → (∀ f ∈ A', κ'.2 < f.2.2) →
        (∀ n, Iv Ok M true (gplug (A' ++ B') (git S κ' A' n)) ∧ m Ok (gplug (A' ++ B') (git S κ' A' n)) ≤ M) →
        ∃ x', er x' = fplug (ec A' ++ ec B') (fit (er S) i (ec A') k) ∧ (Iv Ok M true x' ∧ m Ok x' ≤ M) ∧
          Lb (2 * M + 2) (gplug (A' ++ B') (.pt S κ .nil)) x' := by
      intro κ' k1 k2 k3 k4
      refine ⟨_, ?_, k4 k, .go A' B' S κ κ' k (by omega) k2 k3⟩
      rw [er_plug, er_it, k1]; simp [ec]
    rcases hi with rfl | rfl
    · have hA := ok.one _ _ hO low'
      obtain ⟨κ', k1, k2, k3, k4⟩ := good_one (A := A') (B := B') (κ := κ) (by omega) h hm (fun f hf =>
        hA (er f.1, f.2.1) (List.mem_map.2 ⟨f, hf, rfl⟩)) cut
      exact fin κ' k1 k2 k3 k4
    · obtain ⟨hA, hB⟩ := ok.two _ _ hO low'
      obtain ⟨κ', k1, k2, k3, k4⟩ := good_two (A := A') (B := B') (κ := κ) (by omega) h hm (fun f hf =>
        hA (er f.1, f.2.1) (List.mem_map.2 ⟨f, hf, rfl⟩)) (by
          cases B' with
          | nil => rfl
          | cons g B' =>
            have := hB (er g.1, g.2.1) (ec B') rfl
            simp only [ty, decide_eq_true_eq]; exact this) cut
      exact fin κ' k1 k2 k3 k4

/-! ### The start -/

def Low : F → Prop | .nil => True | .pt S k X => Low S ∧ k ≤ 2 ∧ Low X
/-- What stands in points of kind 2 has only runs that end. -/
def In (Ok : ℕ → Ctx → Ctx → Prop) : F → Prop
  | .nil => True | .pt S k X => In Ok S ∧ In Ok X ∧ (k = 2 → Acc (Dn Ok) X)
def lb (L : Ordinal.{0}) : F → T | .nil => .nil | .pt S k X => .pt (lb L S) (k, L) (lb L X)
theorem er_lb (L) : ∀ w : F, er (lb L w) = w
  | .nil => rfl
  | .pt S k X => by show F.pt (er (lb L S)) k (er (lb L X)) = _; rw [er_lb L S, er_lb L X]
noncomputable def big (Ok : ℕ → Ctx → Ctx → Prop) : F → Ordinal.{0}
  | .nil => 0 | .pt S k X => max (mf Ok (.pt S k X)) (max (big Ok S) (big Ok X))
theorem mf_big (w : F) : mf Ok w ≤ big Ok w := by
  cases w with
  | nil => exact le_rfl
  | pt => exact le_max_left _ _
theorem iv_lb : ∀ (w : F) (t : Bool), Low w → In Ok w → big Ok w ≤ M → Iv Ok M t (lb (2 * M + 1) w)
  | .nil, _, _, _, _ => trivial
  | .pt S k X, t, h, i, hs => by
    have b1 : big Ok S ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
    have b2 : big Ok X ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
    have a : m Ok (lb (2 * M + 1) X) ≤ M := by rw [m, er_lb]; exact (mf_big X).trans b2
    have b : m Ok (lb (2 * M + 1) S) ≤ M := by rw [m, er_lb]; exact (mf_big S).trans b1
    refine ⟨iv_lb S t h.1 i.1 b1, h.2.1, .inr ⟨a, ?_⟩⟩
    have := h.2.1
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact .inl ⟨rfl, iv_lb X false h.2.2 i.2.1 b2, (e_lt a).le⟩
    · exact .inr (.inl ⟨rfl, iv_lb X true h.2.2 i.2.1 b2, fun _ => le_rfl, fun _ => e_lt b⟩)
    · exact .inr (.inr ⟨rfl, iv_lb X true h.2.2 i.2.1 b2, by rw [er_lb]; exact i.2.2 rfl⟩)

theorem core (ok : Wall Ok) (w : F) (hw : Low w) (hi : In Ok w) : Acc (Dn Ok) w := by
  have key : ∀ x : T, Iv Ok (big Ok w) true x → m Ok x ≤ big Ok w → Acc (Dn Ok) (er x) := by
    intro x
    induction x using (lb_wf (2 * big Ok w + 2)).induction with
    | _ x ih =>
      intro h hm
      refine ⟨_, fun v s => ?_⟩
      obtain ⟨x', rfl, h', s'⟩ := lift ok h hm rfl s
      exact ih x' s' h'.1 h'.2
  have := key (lb (2 * big Ok w + 1) w) (iv_lb w true hw hi le_rfl) (by rw [m, er_lb]; exact mf_big w)
  rwa [er_lb] at this

/-- **All runs end, from every forest with kinds at most 2.** Kind 1 passes kind 1 only, kind 2 passes
kind 0 only. -/
theorem wall_wf (ok : Wall Ok) : ∀ w : F, Low w → Acc (Dn Ok) w := by
  have : ∀ w : F, Low w → In Ok w ∧ Acc (Dn Ok) w := by
    intro w
    induction w with
    | nil => exact fun _ => ⟨trivial, core ok .nil trivial trivial⟩
    | pt S k X i1 i2 =>
      intro h
      have hi : In Ok (.pt S k X) := ⟨(i1 h.1).1, (i2 h.2.2).1, fun _ => (i2 h.2.2).2⟩
      exact ⟨hi, core ok _ h hi⟩
  exact fun w h => (this w h).2

/-- For the table `P 1 = {1}`, `P 2 = {0}`, with greatest reach. -/
theorem wall_tab {P : ℕ → ℕ → Prop} (h1 : ¬ P 1 0) (h2 : P 2 0) (h2' : ¬ P 2 1)
    (h0 : ∀ i, ¬ P i 2) (w : F) (hw : Low w) : Acc (Dn (FoothillTables.Tab P)) w := by
  refine wall_wf ⟨fun A B q l f hf => ?_, fun A B q l => ⟨fun f hf => ?_, fun f B' e k => ?_⟩, ?_⟩ w hw
  · have := l f (by simp [hf])
    have p := q.1 f hf
    rcases (show f.2 = 0 ∨ f.2 = 1 ∨ f.2 = 2 by omega) with e | e | e
    · exact absurd (e ▸ p) h1
    · exact e
    · exact absurd (e ▸ p) (h0 _)
  · have := l f (by simp [hf])
    have p := q.1 f hf
    rcases (show f.2 = 0 ∨ f.2 = 1 ∨ f.2 = 2 by omega) with e | e | e
    · exact e
    · exact absurd (e ▸ p) h2'
    · exact absurd (e ▸ p) (h0 _)
  · exact absurd (k ▸ h2) (q.2 f B' e)
  · intro i A B P' C q
    refine ⟨q.1, fun f B' e => q.2 f (B' ++ (P', 2) :: C) (by rw [e]; rfl)⟩

end LogicUnity.FoothillWall

#print axioms LogicUnity.FoothillWall.wall_wf
#print axioms LogicUnity.FoothillWall.wall_tab
