import LogicUnity.CrossRepo.RoadELeast
import LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
import LogicUnity.CrossRepo.JointPinsCutPrefixLowering
import LogicUnity.CrossRepo.JointPinsLowerCutAlgebra

/-!
# One row of E with two fixed low pins

A row of `E` whose fixed low pins are exchanged for others, while the high entries stay.
`Wall p`: the point `p` is guarded by points up to `p`, and no row with a higher roof moves an
entry up to `p`. At a wall every such exchange is allowed (`Wall.exchange`), for rows of any width.
If walls are cofinal below the first stage `S`, then `S = C`. Whether they are is not decided here.
-/

namespace LogicUnity.CrossRepo.RoadClosureETwoPins

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.RoadELeast

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {p e e₀ e₁ a₀ a₁ q₀ q₁ s b : Ω} {n m : ℕ} {x y : ℕ → Ω}

/-- `e` is not lowered by any positive map of a certain finite set of points up to `p`. -/
def Guard (p e : Ω) : Prop :=
  ∃ V : Finset Ω, e ∈ V ∧ (∀ z ∈ V, z ≤ p) ∧ ∀ g, PosMap V g → e ≤ g e

structure Wall (p : Ω) : Prop where
  top : Guard p p
  still : ∀ (n : ℕ) (x y : ℕ → Ω), E n x y → p < y n → ∀ i < n, y i ≤ p → x i = y i

theorem posMap_of_response {F : Finset Ω} {f : Ω → Ω} (r : Response n x y E E F f) : PosMap F f :=
  ⟨r.mono, r.keep⟩

/-- If every point up to `p` is guarded by points up to `p`, then `p` is a wall. -/
theorem wall_of_guards (H : ∀ e ≤ p, Guard p e) : Wall p := by
  classical
  refine ⟨H p le_rfl, fun n x y r py i hi yp => ?_⟩
  refine (r.shape.le i hi.le).eq_or_lt.resolve_right fun lt => ?_
  obtain ⟨V, xV, low, gd⟩ := H (x i) (lt.le.trans yp)
  obtain ⟨f, R⟩ := r.respond (insert (y i) V) fun z hz => by
    rcases Finset.mem_insert.mp hz with rfl | hz
    exacts [r.shape.right i n hi le_rfl, (low z hz).trans_lt py]
  have up := gd f ((posMap_of_response R).sub (Finset.subset_insert _ _))
  have dn := R.mono _ (Finset.mem_insert_of_mem xV) _ (Finset.mem_insert_self _ _) lt
  rw [R.pin i hi.le (Finset.mem_insert_self _ _)] at dn
  exact dn.not_ge up

/-- A row with roof above a wall has a low fixed block and a high block. -/
theorem Wall.split (W : Wall p) (r : E n x y) (py : p < y n) :
    p < x n ∧ ∀ i ≤ n, x i ≤ p → x i = y i := by
  classical
  obtain ⟨V, pV, low, gd⟩ := W.top
  have top : p < x n := by
    obtain ⟨f, R⟩ := r.respond V fun z hz => (low z hz).trans_lt py
    exact (gd f (posMap_of_response R)).trans_lt (R.bound p pV)
  refine ⟨top, fun i hi xp => ?_⟩
  have hi' : i < n := hi.lt_of_ne fun h => (h ▸ xp).not_gt top
  refine W.still n x y r py i hi' (le_of_not_gt fun lt => ?_)
  obtain ⟨f, R⟩ := r.respond (insert (y i) V) fun z hz => by
    rcases Finset.mem_insert.mp hz with rfl | hz
    exacts [r.shape.right i n hi' le_rfl, (low z hz).trans_lt py]
  have up := gd f ((posMap_of_response R).sub (Finset.subset_insert _ _))
  have dn := R.mono _ (Finset.mem_insert_of_mem pV) _ (Finset.mem_insert_self _ _) lt
  rw [R.pin i hi (Finset.mem_insert_self _ _)] at dn
  exact (up.trans_lt dn).not_ge xp

/-- **Exchange of the fixed low pins at a wall.** The new row has the same roofs, its entries are
fixed points up to `p` or pairs of the old row above `p`. No bound on the widths, and the new low
pins need not lie below the old ones. -/
theorem Wall.exchange (W : Wall p) : ∀ (c : Ω) {n : ℕ} {x y : ℕ → Ω}, y n = c → E n x y → p < y n →
    ∀ {m : ℕ} {u v : ℕ → Ω}, Shape m u v → u m = x n → v m = y n → (u 0 ≤ p ∨ u 0 = x 0) →
      (∀ i ≤ m, (u i = v i ∧ v i ≤ p) ∨ ∃ j ≤ n, p < y j ∧ u i = x j ∧ v i = y j) → E m u v := by
  classical
  intro c
  induction c using WellFoundedLT.induction with
  | _ c ih =>
  intro n x y yc r py m u v sh ux vy start ent
  obtain ⟨px, -⟩ := W.split r py
  refine unfold_E.mpr ⟨sh, fun F low => ?_⟩
  rw [vy] at low
  obtain ⟨V, pV, lowV, gd⟩ := W.top
  obtain ⟨f, R⟩ := r.respond (F ∪ V) fun z hz => by
    rcases Finset.mem_union.mp hz with hz | hz
    exacts [low z hz, (lowV z hz).trans_lt py]
  have FF : F ⊆ F ∪ V := Finset.subset_union_left
  have pp : p ≤ f p := gd f ((posMap_of_response R).sub Finset.subset_union_right)
  have hi (z) (hz : z ∈ F) (l : p < z) : p < f z :=
    pp.trans_lt (R.mono p (Finset.mem_union_right _ pV) z (FF hz) l)
  let g (z : Ω) := if z ≤ p then z else f z
  have gl {z} (l : z ≤ p) : g z = z := if_pos l
  have gh {z} (l : p < z) : g z = f z := if_neg l.not_ge
  have mono : ∀ z ∈ F, ∀ w ∈ F, z < w → g z < g w := by
    intro z hz w hw zw
    rcases le_or_gt w p with l | l
    · rwa [gl l, gl (zw.le.trans l)]
    · rcases le_or_gt z p with k | k
      · rw [gl k, gh l]; exact k.trans_lt (hi w hw l)
      · rw [gh k, gh l]; exact R.mono z (FF hz) w (FF hw) zw
  refine ⟨g, mono, ?_, ?_, ?_, ?_⟩
  · intro z hz l
    rcases le_or_gt z p with k | k
    · exact gl k
    · rw [gh k]
      refine R.fix z (FF hz) ?_
      rcases start with h | h
      exacts [absurd (l.trans_le h) k.not_gt, h ▸ l]
  · intro i im hv
    rcases ent i im with ⟨h, l⟩ | ⟨j, jn, l, hu, hv'⟩
    · rw [gl l, h]
    · rw [hv'] at hv ⊢
      rw [gh l, hu]
      exact R.pin j jn (FF hv)
  · intro z hz
    rw [ux]
    rcases le_or_gt z p with k | k
    · rw [gl k]; exact k.trans_lt px
    · rw [gh k]; exact R.bound z (FF hz)
  · intro k a d t inF
    rcases le_or_gt (d k) p with l | l
    · have dl (i) (hk : i ≤ k) : d i ≤ p := by
        rcases hk.eq_or_lt with rfl | h
        exacts [l, (t.shape.right i k h le_rfl).le.trans l]
      exact t.congr (fun i hk => (gl ((t.shape.le i hk).trans (dl i hk))).symm)
        (fun i hk => (gl (dl i hk)).symm)
    · obtain ⟨pa, sp⟩ := W.split t l
      have t' : E k (f ∘ a) (f ∘ d) := R.keep k a d t fun i hk => ⟨FF (inF i hk).1, FF (inF i hk).2⟩
      have dk := (inF k le_rfl).2
      refine ih (f (d k)) ?_ rfl t' (hi _ dk l) ?_ (gh pa) (gh l) ?_ ?_
      · rw [← yc]
        exact (R.bound _ (FF dk)).trans_le (r.shape.le n le_rfl)
      · refine ⟨fun i j ij jk => ?_, fun i j ij jk => ?_, fun i hk => ?_⟩
        · exact mono _ (inF i (by omega)).1 _ (inF j jk).1 (t.shape.left i j ij jk)
        · exact mono _ (inF i (by omega)).2 _ (inF j jk).2 (t.shape.right i j ij jk)
        · rcases (t.shape.le i hk).eq_or_lt with h | h
          · exact (congrArg g h).le
          · exact (mono _ (inF i hk).1 _ (inF i hk).2 h).le
      · rcases le_or_gt (a 0) p with h | h
        · exact .inl (by simpa [Function.comp, gl h] using h)
        · exact .inr (gh h)
      · intro i hk
        rcases le_or_gt (a i) p with h | h
        · have eq := sp i hk h
          refine .inl ⟨congrArg g eq, ?_⟩
          change g (d i) ≤ p
          rw [gl (eq ▸ h)]; exact eq ▸ h
        · have h' := h.trans_le (t.shape.le i hk)
          exact .inr ⟨i, hk, hi _ (inF i hk).2 h', gh h, gh h'⟩

/-! ### Two pins -/

/-- The row with two fixed low pins. -/
def Two (e₀ e₁ s b : Ω) : Prop :=
  E 2 (cons e₀ (cons e₁ fun _ => s)) (cons e₀ (cons e₁ fun _ => b))

omit [WellFoundedLT Ω] in
theorem two_shape (h : e₀ < e₁) (k : e₁ < s) (l : s ≤ b) :
    Shape 2 (cons e₀ (cons e₁ fun _ => s)) (cons e₀ (cons e₁ fun _ => b)) := by
  refine ⟨fun i j ij j2 => ?_, fun i j ij j2 => ?_, fun i i2 => ?_⟩
  · interval_cases j <;> interval_cases i
    exacts [h, h.trans k, k]
  · interval_cases j <;> interval_cases i
    exacts [h, (h.trans k).trans_le l, k.trans_le l]
  · interval_cases i
    exacts [le_rfl, le_rfl, l]

/-- Same second pin: the first one may be lowered. -/
theorem two_first (r : Two a₀ e₁ s b) (h : e₀ ≤ a₀) : Two e₀ e₁ s b := E_lower_param h r

/-- Both new pins at or below the old first one. -/
theorem two_head (r : Two a₀ a₁ s b) (h : e₀ < e₁) (k : e₁ ≤ a₀) : Two e₀ e₁ s b := by
  classical
  have a1 : a₀ < a₁ := r.shape.left 0 1 (by omega) (by omega)
  have as : a₁ < s := r.shape.left 1 2 (by omega) (by omega)
  have sb : s ≤ b := r.shape.le 2 le_rfl
  refine unfold_E.mpr ⟨two_shape h (k.trans_lt (a1.trans as)) sb, fun F low => ?_⟩
  obtain ⟨f, R⟩ := r.respond F low
  have fx (z) (hz : z ∈ F) (l : z ≤ a₀) : f z = z := by
    rcases l.eq_or_lt with rfl | l
    exacts [R.pin 0 (by omega) hz, R.fix z hz l]
  refine ⟨f, R.mono, fun z hz l => fx z hz (l.le.trans (h.le.trans k)), fun i i2 hy => ?_, R.bound,
    R.keep⟩
  interval_cases i
  exacts [fx _ hy (h.le.trans k), fx _ hy k, R.pin 2 le_rfl hy]

/-- With a wall between the new second pin and the high entry, any two old pins will do. -/
theorem two_wall (W : Wall p) (r : Two a₀ a₁ s b) (h : e₀ < e₁) (k : e₁ ≤ p) (l : p < s) :
    Two e₀ e₁ s b := by
  have sb : s ≤ b := r.shape.le 2 le_rfl
  refine W.exchange b rfl r (l.trans_le sb) (two_shape h (k.trans_lt l) sb) rfl rfl
    (.inl (h.le.trans k)) fun i i2 => ?_
  interval_cases i
  exacts [.inl ⟨rfl, h.le.trans k⟩, .inl ⟨rfl, k⟩, .inr ⟨2, le_rfl, l.trans_le sb, rfl, rfl⟩]

/-- **What the family of two-pin rows says.** For `p` above some point, the row with the one pin
`p` holds iff all rows with the two pins `q < p` and `p` hold. -/
theorem one_iff_two (h : q₀ < p) (k : p < s) (l : s ≤ b) :
    E 1 (cons p fun _ => s) (cons p fun _ => b) ↔ ∀ q < p, Two q p s b := by
  classical
  refine ⟨fun r q qp => (r.param (p := q) qp).congr (fun _ _ => rfl) (fun _ _ => rfl), fun H => ?_⟩
  refine unfold_E.mpr ⟨⟨fun i j ij j1 => ?_, fun i j ij j1 => ?_, fun i i1 => ?_⟩, fun F low => ?_⟩
  · interval_cases j <;> interval_cases i
    exact k
  · interval_cases j <;> interval_cases i
    exact k.trans_le l
  · interval_cases i
    exacts [le_rfl, l]
  let G := insert q₀ (F.filter (· < p))
  have ne : G.Nonempty := ⟨q₀, Finset.mem_insert_self _ _⟩
  have qp : G.max' ne < p := by
    rcases Finset.mem_insert.mp (G.max'_mem ne) with e | e
    · rw [e]; exact h
    · exact (Finset.mem_filter.mp e).2
  obtain ⟨f, R⟩ := (H _ qp).respond F low
  have fx (z) (hz : z ∈ F) (zp : z < p) : f z = z := by
    have zG := G.le_max' z (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz, zp⟩))
    rcases zG.eq_or_lt with e | e
    · rw [e] at hz ⊢
      exact R.pin 0 (by omega) hz
    · exact R.fix z hz e
  refine ⟨f, R.mono, fx, fun i i1 hy => ?_, R.bound, R.keep⟩
  interval_cases i
  exacts [R.pin 1 (by omega) hy, R.pin 2 le_rfl hy]

/-- `S = C` iff all rows with two fixed pins below `S` run from `S` to `C`. -/
theorem stageOne_eq_coreLimit_iff_two (hreg : OmegaRegular Ω) :
    (iterCore hreg 1).1 = coreLimit hreg ↔ ∀ q p, q < p → p < (iterCore hreg 1).1 →
      Two q p (iterCore hreg 1).1 (coreLimit hreg) := by
  have SC := iterCore_le_core hreg (coreLimit_isCore hreg) 1
  rw [stageOne_eq_coreLimit_iff_forall_E1 hreg]
  refine ⟨fun H q p qp pS => (one_iff_two qp pS SC).mp (H p pS) q qp, fun H p pS => ?_⟩
  rcases (botElem_le hreg p).eq_or_lt with e | e
  · rw [← e]; exact stageOne_E1_coreLimit_bot hreg
  · exact (one_iff_two e pS SC).mpr fun q qp => H q p qp pS

/-- `PinnedDownIn e` at the immediate successor `e` of `p` makes `p` a wall. -/
theorem wall_of_pinnedDownIn (cov : p ⋖ e) (H : JointPinsCutPrefixLowering.PinnedDownIn e) :
    Wall p := by
  classical
  refine wall_of_guards fun z zp => ?_
  obtain ⟨k, D, i, least, v, hv, vi, top⟩ := H z (zp.trans_lt cov.lt)
  refine ⟨Finset.univ.image v, vi ▸ Finset.mem_image_of_mem v (Finset.mem_univ i),
    fun w hw => ?_, fun g hg => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
    exact cov.wcovBy.le_of_lt ((hv.1.monotone (Fin.le_last j)).trans_lt top)
  · have := least.2 (g ∘ v)
      (hv.map (fun j => Finset.mem_image_of_mem v (Finset.mem_univ j)) hg.mono hg.keep)
    simpa [Function.comp, vi] using this

/-- A wall below `S` makes every point up to it a fixed parameter of `S`; so in a gap `S < C` every
wall below `S` lies below the least failing parameter. -/
theorem Wall.param (hreg : OmegaRegular Ω) (W : Wall p) (pS : p < (iterCore hreg 1).1)
    (ep : e ≤ p) : E 1 (cons e fun _ => (iterCore hreg 1).1) (cons e fun _ => coreLimit hreg) := by
  have SC := iterCore_le_core hreg (coreLimit_isCore hreg) 1
  have eS := ep.trans_lt pS
  refine W.exchange _ rfl (stageOne_E1_coreLimit_bot hreg) (pS.trans_le SC) ?_ rfl rfl
    (.inl ep) fun i i1 => ?_
  · refine ⟨fun i j ij j1 => ?_, fun i j ij j1 => ?_, fun i i1 => ?_⟩
    · interval_cases j <;> interval_cases i
      exact eS
    · interval_cases j <;> interval_cases i
      exact eS.trans_le SC
    · interval_cases i
      exacts [le_rfl, SC]
  · interval_cases i
    exacts [.inl ⟨rfl, ep⟩, .inr ⟨1, le_rfl, pS.trans_le SC, rfl, rfl⟩]

/-- Walls cofinal below `S` give `S = C`. -/
theorem stageOne_eq_coreLimit_of_cofinal_walls (hreg : OmegaRegular Ω)
    (H : ∀ e < (iterCore hreg 1).1, ∃ p, e ≤ p ∧ p < (iterCore hreg 1).1 ∧ Wall p) :
    (iterCore hreg 1).1 = coreLimit hreg :=
  (stageOne_eq_coreLimit_iff_forall_E1 hreg).mpr fun e eS =>
    let ⟨_, ep, pS, W⟩ := H e eS
    W.param hreg pS ep

/-- `PinnedDownIn q` for successors `q` cofinal below `S` gives `S = C`; `(L)` is not needed.
This is more than `(P)` of A-R1604. -/
theorem stageOne_eq_coreLimit_of_cofinal_pinned (hreg : OmegaRegular Ω)
    (H : ∀ e < (iterCore hreg 1).1, ∃ p q, e ≤ p ∧ p < (iterCore hreg 1).1 ∧ p ⋖ q ∧
      JointPinsCutPrefixLowering.PinnedDownIn q) :
    (iterCore hreg 1).1 = coreLimit hreg :=
  stageOne_eq_coreLimit_of_cofinal_walls hreg fun e eS =>
    let ⟨p, _, ep, pS, cov, P⟩ := H e eS
    ⟨p, ep, pS, wall_of_pinnedDownIn cov P⟩

open Ordinal in
/-- A wall above `ε₀·ω`, on the ordinals. -/
theorem wall_eps0_mul_omega_add_two :
    Wall (JointPinsZfcEps0Calibration.eps0 * ω + 2 : Ordinal.{0}) :=
  wall_of_pinnedDownIn (e := JointPinsZfcEps0Calibration.eps0 * ω + 3)
    (by
      have h : (JointPinsZfcEps0Calibration.eps0 * ω + 3 : Ordinal.{0}) =
          Order.succ (JointPinsZfcEps0Calibration.eps0 * ω + 2) := by
        rw [Order.succ_eq_add_one, add_assoc]; norm_num
      rw [h]; exact Order.covBy_succ _)
    JointPinsLowerCutAlgebra.pinnedDownIn_eps0_mul_omega_add_three

#print axioms Wall.param
#print axioms wall_eps0_mul_omega_add_two
#print axioms one_iff_two
#print axioms stageOne_eq_coreLimit_iff_two
#print axioms wall_of_pinnedDownIn
#print axioms stageOne_eq_coreLimit_of_cofinal_walls
#print axioms stageOne_eq_coreLimit_of_cofinal_pinned
#print axioms wall_of_guards
#print axioms Wall.split
#print axioms Wall.exchange
#print axioms two_first
#print axioms two_head
#print axioms two_wall

end LogicUnity.CrossRepo.RoadClosureETwoPins
