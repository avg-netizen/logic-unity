-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeDownGlobalVisible; 147 of 203 lines, cut by cut.py.
-- Author: Codex (note A-R1800, which presents the file).
import LogicUnity.CrossRepo.ConeDownGlobalLocalTest
import LogicUnity.CrossRepo.ConeDownJointHull

/-! # ConeDownGlobalVisible

23 of the 23 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeDownGlobalUniform:
`reflectN`, `reflect_spec`, `reflect_E`, `reflect_mono`, `psi_le_reflect`, `Op`, `Body`, `opObs`, `outputs`,
`Visible`, `Visible.le`, `Ground`, `ground_closed`, `ground_diagonal`.
-/

namespace LogicUnity.CrossRepo.ConeDownGlobalUniform

open Ordinal

open O6Gain2 (E ep plus pow big)

open O10Gain2 (dy)

open O13Gain2 (bill)

open LogicUnity.CrossRepo.ConeBuchholzNCardinal

open LogicUnity.CrossRepo.DotConeOwnerComposition

open LogicUnity.CrossRepo.ConeDownCrossLevelBridge

open LogicUnity.CrossRepo.ConeDownGlobal (Answers push Path Incr Extensive nodeF_path nodeB_path Equations Bounds canonical_bounds canonical_equations inner_bounds inner_equations path_i read_path extensive_read path_read incr_seed extensive_mu pending_zero_path incr_pending_zero)

open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}

variable {N k j : ℕ} {a b u v z t : O}

noncomputable def reflectN (N k : ℕ) (u b : O) :=
  genPsi [baseN N] (fsN N k) u b

theorem reflect_spec (N : ℕ) (t : O) (h : Input k b) :
    b < reflectN N k t b ∧ reflectN N k t b < ΩN (k + 1) ∧
    GenReflect [baseN N] (fsN N k) (reflectN N k t b) t :=
  genPsi_spec k _ _ _ h.high

theorem reflect_E (N : ℕ) (t : O) (h : Input k b) : E (reflectN N k t b) :=
  (reflect_spec N t h).2.2.e

theorem reflect_mono (N : ℕ) (h : Input k b) (l : u ≤ v) :
    reflectN N k u b ≤ reflectN N k v b :=
  genPsi_le (reflect_spec N v h).1 ((reflect_spec N v h).2.2.down l)

theorem psi_le_reflect (N : ℕ) (t : O) (h : Input k b) : psiN N k t ≤ reflectN N k t b :=
  genPsi_le (h.low.trans_lt (reflect_spec N t h).1) (reflect_spec N t h).2.2

theorem input_lt (hj : j < k) (ha : Input j a) (hb : Input k b) : a < b := by
  have l : ΩN (j + 1) ≤ baseN k := baseN_mono hj
  exact ha.high.trans_le (l.trans hb.low)

theorem hull_succ (ea : E a) (h : Hull N k a u) : Hull N k a (u + 1) :=
  .add h (.old (big ea))

/-- A demand from any earlier level below `reflectN N k u b` can be met by
a level-`k` index at most `u` that also belongs to the earlier hull. -/
theorem reflect_interpolate (hj : j < k) (hk : k < N) (ha : Input j a) (hb : Input k b)
    (hu : Hull N k b u) (hz : Hull N j a z) (l : z < reflectN N k u b) :
    ∃ y, y ≤ u ∧ Hull N j a y ∧ Hull N k b y ∧ z < reflectN N k y b := by
  have base {x : O} (hx : x ≤ b) :
      ∃ y, y ≤ u ∧ Hull N j a y ∧ Hull N k b y ∧ x < reflectN N k y b :=
    ⟨0, zero_le, .old (ep ha.e), .old (ep hb.e), hx.trans_lt (reflect_spec N 0 hb).1⟩
  have ab := input_lt hj ha hb
  induction hz with
  | old h => exact base (h.trans ab).le
  | c h =>
    have low := (constN_E_and_ge hk h).2
    exact False.elim (l.not_ge ((reflect_spec N u hb).2.1.le.trans low))
  | exp _ ih =>
    obtain ⟨y, hy, ya, yb, ly⟩ := ih ((right_le_opow _ one_lt_omega0).trans_lt l)
    exact ⟨y, hy, ya, yb, pow (reflect_E N y hb) ly⟩
  | add _ _ ix iy =>
    obtain ⟨x, hx, xa, xb, lx⟩ := ix (le_self_add.trans_lt l)
    obtain ⟨y, hy, ya, yb, ly⟩ := iy (le_add_self.trans_lt l)
    rcases le_total x y with h | h
    · exact ⟨y, hy, ya, yb, plus (reflect_E N y hb)
        (lx.trans_le (reflect_mono N hb h)) ly⟩
    · exact ⟨x, hx, xa, xb, plus (reflect_E N x hb)
        lx (ly.trans_le (reflect_mono N hb h))⟩
  | @app f v hf hv _ =>
    obtain ⟨i, _, _, rfl⟩ := ConeDownUniformLower.mem_fsN_exists (hj.trans hk) hf
    rcases lt_trichotomy i k with h | rfl | h
    · have low : ΩN (i + 1) ≤ baseN k := baseN_mono h
      exact base ((psiN_spec N i v).2.1.le.trans (low.trans hb.low))
    · rcases le_or_gt (psiN N i v) b with e | e
      · exact base e
      have vu : v < u := lt_of_not_ge fun m =>
        l.not_ge (genPsi_le e ((psiN_spec N i v).2.2.down m))
      obtain ⟨y, vy, yu, ya, yb⟩ :=
        ConeDownJointHull.interpolate hj.le hk ha.e hb.e ab.le hv hu vu.le
      rcases yu.lt_or_eq with yu | rfl
      · have hr := reflect_spec N (y + 1) hb
        obtain ⟨w, gw, lw, rw⟩ := hr.2.2.sub (lt_add_one y) (yb.up hr.1.le)
          (hb.low.trans_lt hr.1)
        exact ⟨y + 1, Order.add_one_le_of_lt yu, hull_succ ha.e ya, hull_succ hb.e yb,
          (genPsi_le gw (rw.down vy)).trans_lt lw⟩
      · exact ⟨_, le_rfl, ya, yb, l⟩
    · have low : ΩN (k + 1) ≤ baseN i := baseN_mono h
      exact False.elim (l.not_ge ((reflect_spec N u hb).2.1.le.trans
        (low.trans (psiN_spec N i v).1.le)))

abbrev Op (k : ℕ) := U (sig k)

abbrev Body (k : ℕ) := C (sig k)

def opObs (k : ℕ) : Observe (Op k) :=
  fun w g f => treeObs k w (g (w k)) (f (w k))

theorem opObs_at {g f : Op k} (w : World) (x : T k)
    (h : opObs k (Function.update w k x) g f) : treeObs k w (g x) (f x) := by
  unfold opObs treeObs at h
  rwa [Function.update_self, answers_update w k x k le_rfl] at h

def outputs (G : Fam (Op k)) (X : Fam (T k)) := pair (fun g x => g x) G X

def Visible (N k : ℕ) (b t u : O) : Prop := u = 0 ∨ u < t ∧ Hull N k b u

theorem Visible.le (h : Visible N k b t u) : u ≤ t := by
  rcases h with rfl | ⟨l, _⟩
  · exact zero_le
  · exact l.le

theorem Visible.access (h : Visible N k b t u) :
    ∃ m, Request N k b t m ∧ Visible N k b m u := by
  rcases h with rfl | ⟨l, c⟩
  · exact ⟨0, .zero, Or.inl rfl⟩
  · exact ⟨u + 1, .succ l c, Or.inr ⟨lt_add_one u, c⟩⟩

def Ground (N k : ℕ) : Score (Op k) :=
  fun t G => ∀ ⦃b X⦄, Input k b → Rated N k b X →
    ∀ ⦃u⦄, Visible N k b t u → Rated N k (reflectN N k u b) (outputs G X)

theorem ground_closed (N k : ℕ) : Closed (opObs k) (Ground N k) where
  refl := fun _ _ => .refl _
  project := by
    intro s G F d sub b X hb hx u hu
    apply (rated_valid N k).project (d hb hx hu)
    rintro _ ⟨g, hg, y, hy, rfl⟩
    obtain ⟨f, hf, h⟩ := sub hg
    exact ⟨_, ⟨f, hf, y, hy, rfl⟩, fun w => opObs_at w y (h _)⟩
  weaken := by
    intro s t G d ts b X hb hx u hu
    apply d hb hx
    exact hu.imp_right fun e => ⟨e.1.trans_le ts, e.2⟩
  join := by
    rintro s G ⟨_, d⟩ co b X hb hx u hu
    rcases hu with rfl | ⟨l, h⟩
    · exact d hb hx (Or.inl rfl)
    obtain ⟨t, ut, e⟩ := co u l
    exact e hb hx (Or.inr ⟨ut, h⟩)

/-- Selection at the current slot uses the very input family of the test. -/
theorem current_diagonal (N k : ℕ) :
    Diagonal N k (Rated N k) (opObs k) (Ground N k) := by
  intro s G choose b X hb hx u hu
  obtain ⟨m, hm, H⟩ := hu.access
  obtain ⟨L, d, sub⟩ := choose hb hx hm
  apply (rated_valid N k).project (d hb hx H)
  rintro _ ⟨g, hg, y, hy, rfl⟩
  obtain ⟨f, hf, l⟩ := sub hy hg
  exact ⟨_, ⟨f, hf, y, hy, rfl⟩, fun w => opObs_at w y (l _ (Function.update_self ..))⟩

theorem earlier_request (hj : j < k) (hk : k < N) (ha : Input j a) (hb : Input k b)
    (hu : Visible N k b t u) {m : O} (r : Request N j a (reflectN N k u b) m) :
    ∃ q, Request N j a t q ∧ ∃ y, Visible N k b q y ∧ m ≤ reflectN N k y b := by
  cases r with
  | zero => exact ⟨0, .zero, 0, Or.inl rfl, zero_le⟩
  | succ l h =>
    rcases hu with rfl | ⟨lt, c⟩
    · exact ⟨0, .zero, 0, Or.inl rfl, Order.add_one_le_of_lt l⟩
    obtain ⟨y, yu, ya, yb, ly⟩ := reflect_interpolate hj hk ha hb c h l
    exact ⟨y + 1, .succ (yu.trans_lt lt) ya, y, Or.inr ⟨lt_add_one y, yb⟩,
      Order.add_one_le_of_lt ly⟩

/-- A selection from any earlier slot passes through the reflection test. -/
theorem earlier_diagonal (hj : j < k) (hk : k < N) :
    Diagonal N j (Rated N j) (opObs k) (Ground N k) := by
  intro s G choose b X hb hx u hu
  apply (rated_valid N k).diag j hj
  intro a Y m ha hy r
  obtain ⟨q, hq, y, vis, l⟩ := earlier_request hj hk ha hb hu r
  obtain ⟨L, d, sub⟩ := choose ha hy hq
  refine ⟨_, (rated_valid N k).weaken (d hb hx vis) l, ?_⟩
  rintro owner hz _ ⟨g, hg, x, hX, rfl⟩
  obtain ⟨f, hf, h⟩ := sub hz hg
  refine ⟨_, ⟨f, hf, x, hX, rfl⟩, ?_⟩
  intro w hw
  apply opObs_at
  apply h
  rwa [Function.update_of_ne hj.ne]

theorem ground_diagonal (hj : j ≤ k) (hk : k < N) :
    Diagonal N j (Rated N j) (opObs k) (Ground N k) := by
  rcases hj.lt_or_eq with l | rfl
  · exact earlier_diagonal l hk
  · exact current_diagonal _ _

end LogicUnity.CrossRepo.ConeDownGlobalUniform
