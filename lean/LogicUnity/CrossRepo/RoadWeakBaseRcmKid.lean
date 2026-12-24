import LogicUnity.CrossRepo.RoadWeakBaseRcmWord

/-!
# WEAK BASE, covering by the rows, part 6: one kid block, in every model of RCA₀

* `Good W h t`: the rows W are well formed, and t is read from the last piece that names the first row, at the level h (`Rt`).
* `IsL.cases`: the names and first entries of the rows of L(m); `IsL.lv`: the level of m.
* **`Blk.rd`**: the tree read from a kid row.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rcm
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {i j k l m n o p q r s t e f h x y z a b c d w T W P Q K C E1 E2 : 𝔐.N} {G : 𝔐.N → 𝔐.N}

/-- More on the rows W: the first two, and the small first entries. -/
structure Gf (W : 𝔐.N) : Prop where
  z3 : Nm W (nu 4) = nu 3
  f4 : Fe W (nu 4) = 0
  f5 : Fe W (nu 5) = nu 3
  f3 : ∀ y, y < slo W → Fe W y < nu 4 → Fe W y = 0 ∨ Fe W y = nu 3
  ge : nu 9 ≤ slo W
/-- y is a piece that names the first row. -/
def cR (W y : 𝔐.N) : Prop := Pc W y ∧ Nm W y = nu 4
/-- **The tree of the rows W at the level h**, read from the last piece that names the first row; the seed if there is none. -/
def Rt (W h t : 𝔐.N) : Prop := Br W (Lst W (cR W)) h (atom (1 + 1)) t
theorem sig_Rt : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Rt (v 0) (v 1) (v 2) := by unfold Rt Br Op Lst cR; tdd [sig_Pc.ap2, sig_Rd.ap4, fn_Nm.app2, fn_slo.app1]
structure Good (W h t : 𝔐.N) : Prop where
  wf : Wf W
  gf : Gf W
  rt : Rt W h t
theorem sig_Good : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Good (v 0) (v 1) (v 2) := by
  have : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => (nu 5 ≤ slo (v 0) ∧ Sh (v 0) (nu 4) = 0 ∧ Nm (v 0) (nu 4) < nu 4 ∧ (∀ y, y < slo (v 0) → nu 5 ≤ y → nu 4 ≤ Nm (v 0) y ∧ Nm (v 0) y < y) ∧
      (∀ y, y < slo (v 0) → nu 5 ≤ y → Sh (v 0) y = 0 → ¬ Nm (v 0) y = nu 4) ∧ (∀ y, y < slo (v 0) → y + 1 = slo (v 0) → Sh (v 0) y = 0) ∧ ∀ y, y < slo (v 0) → nu 4 ≤ y → Fe (v 0) y < nu 4 ∨ nu 4 < Fe (v 0) y ∧ Fe (v 0) y < y) ∧
      (Nm (v 0) (nu 4) = nu 3 ∧ Fe (v 0) (nu 4) = 0 ∧ Fe (v 0) (nu 5) = nu 3 ∧ (∀ y, y < slo (v 0) → Fe (v 0) y < nu 4 → Fe (v 0) y = 0 ∨ Fe (v 0) y = nu 3) ∧ nu 9 ≤ slo (v 0)) ∧ Rt (v 0) (v 1) (v 2) := by
    rdd [sig_Rt.ap3, fn_slo.app1, fn_Sh.app2, fn_Nm.app2, fn_Fe.app2]
  exact this.of_iff fun v => ⟨fun ⟨⟨a, b, c, d, e, f, g⟩, ⟨a', b', c', d', e'⟩, r⟩ => ⟨⟨a, b, c, fun y i j => d y j i, fun y i j => e y j i, fun y _ i => f y i, fun y i j => g y j i⟩, ⟨a', b', c', d', e'⟩, r⟩,
    fun ⟨⟨a, b, c, d, e, f, g⟩, ⟨a', b', c', d', e'⟩, r⟩ => ⟨⟨a, b, c, fun y i j => d y j i, fun y i j => e y j i, fun y i => f y (by rw [← i]; exact lt_succ_self _) i, fun y i j => g y j i⟩, ⟨a', b', c', d', e'⟩, r⟩⟩

/-! ### Small facts -/

theorem out_row (h : slo T ≤ y) : pl T y = 0 := by
  rw [pl]; split_ifs with h'
  · rfl
  · exact nth_none _ _ (by rw [slo] at h; have := mns_add (not_lt.mp h'); mo)
theorem fe_nil : fe (0 : 𝔐.N) = 0 := by rw [fe, hd_zero, hd_zero]
theorem fe_out (h : slo T ≤ y) : Fe T y = 0 := by rw [Fe, out_row h, fe_nil]
theorem low_row (h : y < nu 4) : Nm T y = 0 ∧ Fe T y = 0 ∧ Sh T y = nu 4 := by
  have : pl T y = 0 := pl_low h
  refine ⟨?_, by rw [Fe, this, fe_nil], by rw [Sh, this, shp, if_pos rfl]⟩
  rw [Nm, this, nmd, if_pos fe_nil, ff, hd_zero, tl_zero, tl_zero, tl_zero, hd_zero]
theorem ge4 (h : Sh T y ≠ nu 4) : nu 4 ≤ y := by by_contra k; exact h (low_row (not_le.mp k)).2.2
theorem n01 (h : Sh T y = 0) : Sh T y ≠ nu 4 := by rw [h]; exact nu4_ne.1.symm
theorem n05 : (0 : 𝔐.N) < nu 5 := nu_lt (i := 0) (by decide)

/-- The names and the first entries in a copy. -/
theorem Cp.names (c : Cp W T d G) (w : Wf W) (g : Gf W) (e : G (nu 3) = a) :
    (Nm T (nu 4 + d) = a ∧ Sh T (nu 4 + d) = 0 ∧ Fe T (nu 4 + d) = 0 ∧ Fe T (nu 5 + d) = a) ∧ ∀ y, nu 4 + d < y → y < slo W + d → nu 4 + d ≤ Nm T y ∧ Nm T y < y ∧ (Fe T y = 0 ∨ Fe T y = a ∨ nu 4 + d < Fe T y ∧ Fe T y < y) ∧ Sh T y ≠ nu 4 ∧ (y + 1 = slo W + d → Sh T y = 0) := by
  have l5 : nu 5 < slo W := (nu_lt (by decide)).trans_le g.ge
  have l4 : nu 4 < slo W := (nu_lt (by decide)).trans_le g.ge
  refine ⟨⟨by rw [c.nz w.z l4, g.z3, e], by rw [c.sh le_rfl l4, w.z], by rw [c.fe le_rfl l4, g.f4, c.z], by rw [c.fe (nu_lt (by decide)).le l5, g.f5, e]⟩, fun y h1 h2 => ?_⟩
  rcases split W d y with (o | o) | ⟨y, i, j', rfl⟩
  · exact absurd o h1.not_gt
  · exact absurd h2 (not_lt.mpr o)
  have i5 : nu 5 ≤ y := (succ_le _ _).mpr (lt_of_add_lt_add_right h1)
  obtain ⟨a1, a2⟩ := w.nm y i5 j'
  rw [c.nm i j' a1, c.fe i j', c.sh i j']
  refine ⟨add_le_add_left a1 d, add_lt_add_left a2 d, ?_, fun e => ?_, fun e => ?_⟩
  · rcases w.fe y i j' with k | ⟨k, k'⟩
    · rcases g.f3 y j' k with k | k
      · exact .inl (by rw [k, c.z])
      · exact .inr (.inl (by rw [k, e]))
    · exact .inr (.inr (by rw [c.h _ k.le]; exact ⟨add_lt_add_left k d, add_lt_add_left k' d⟩))
  · rw [Sh, shp] at e
    split_ifs at e with u
    · exfalso
      have h0 : Sh W y = nu 4 := by rw [Sh, u, shp, if_pos rfl]
      have : Nm W y = 0 := by rw [Nm, u, nmd, if_pos fe_nil, ff, hd_zero, tl_zero, tl_zero, tl_zero, hd_zero]
      rw [this] at a1; exact absurd a1 (not_le.mpr (nu_lt (i := 0) (by decide)))
    · exact nu4_ne.1 e.symm
    · exact nu4_ne.2.1 e.symm
    · exact nu4_ne.2.2.1 e.symm
    · exact nu4_ne.2.2.2 e.symm
  · exact w.la y (add_right_cancel (by rw [← e]; ring))

/-! ### The rows of L -/

/-- The number of rows of L. -/
noncomputable def lL (k P Q : 𝔐.N) : 𝔐.N := tbl k + (nu 4 + (leng P + leng Q))
/-- **The five kinds of rows after the first one**: pads, the first row of the copy of P, its other rows, the first row of the copy of Q, its other rows. -/
theorem IsL.cases (g : IsL T k P Q m) (w : Wf P) (f : Gf P) (w' : Wf Q) (f' : Gf Q) (l : m < y) (l' : y < m + lL k P Q) :
    (y < m + (tbl k + nu 4) ∧ Nm T y = m ∧ (Fe T y = 0 ∨ Fe T y = nu 3)) ∨
    (y = m + (tbl k + nu 4) ∧ Nm T y = m + (tbl k + nu 2) ∧ Fe T y = 0) ∨
    (m + (tbl k + nu 4) < y ∧ y < m + (tbl k + nu 4 + leng P) ∧ m + (tbl k + nu 4) ≤ Nm T y ∧ Nm T y < y ∧ (Fe T y = 0 ∨ Fe T y = m + (tbl k + nu 2) ∨ m + (tbl k + nu 4) < Fe T y ∧ Fe T y < y)) ∨
    (y = m + (tbl k + nu 4 + leng P) ∧ Nm T y = m + tbl k ∧ Fe T y = 0) ∨
    (m + (tbl k + nu 4 + leng P) < y ∧ m + (tbl k + nu 4 + leng P) ≤ Nm T y ∧ Nm T y < y ∧ (Fe T y = 0 ∨ Fe T y = m + tbl k ∨ m + (tbl k + nu 4 + leng P) < Fe T y ∧ Fe T y < y)) := by
  obtain ⟨G, c, e⟩ := g.cp; obtain ⟨G', c', e'⟩ := g.cq
  obtain ⟨⟨a1, -, a3, -⟩, a5⟩ := c.names w f e
  obtain ⟨⟨b1, -, b3, -⟩, b5⟩ := c'.names w' f' e'
  have r1 : nu 4 + (m + tbl k) = m + (tbl k + nu 4) := by ring
  have r2 : nu 4 + (m + (tbl k + leng P)) = m + (tbl k + nu 4 + leng P) := by ring
  have r3 : slo P + (m + tbl k) = m + (tbl k + nu 4 + leng P) := by rw [slo]; ring
  have r4 : slo Q + (m + (tbl k + leng P)) = m + lL k P Q := by rw [slo, lL]; ring
  rw [r1] at a1 a3 a5; rw [r2] at b1 b3 b5; rw [r3] at a5; rw [r4] at b5
  rcases lt_trichotomy y (m + (tbl k + nu 4)) with u | rfl | u
  · obtain ⟨x1, x2, -⟩ := g.pad y l u; exact .inl ⟨u, x1, x2⟩
  · exact .inr (.inl ⟨rfl, a1, a3⟩)
  rcases lt_trichotomy y (m + (tbl k + nu 4 + leng P)) with v | rfl | v
  · obtain ⟨x1, x2, x3, -⟩ := a5 y u v; exact .inr (.inr (.inl ⟨u, v, x1, x2, x3⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, b1, b3⟩)))
  · obtain ⟨x1, x2, x3, -⟩ := b5 y v l'; exact .inr (.inr (.inr (.inr ⟨v, x1, x2, x3⟩)))
/-- Names and first entries of the rows of L, roughly. -/
theorem IsL.nms (g : IsL T k P Q m) (w : Wf P) (f : Gf P) (w' : Wf Q) (f' : Gf Q) (l : m < y) (l' : y < m + lL k P Q) :
    m ≤ Nm T y ∧ Nm T y < y ∧ ((Fe T y = 0 ∨ Fe T y = nu 3) ∨ m < Fe T y ∧ Fe T y < y) ∧ (Nm T y = m → y < m + (tbl k + nu 4)) := by
  have b2 := tbl2 k
  rcases g.cases w f w' f' l l' with ⟨u, v, x⟩ | ⟨u, v, x⟩ | ⟨u, u', v, v', x⟩ | ⟨u, v, x⟩ | ⟨u, v, v', x⟩
  · exact ⟨v.ge, by rwa [v], .inl x, fun _ => u⟩
  · rw [v, x]; refine ⟨le_self_add, ?_, .inl (.inl rfl), fun e => ?_⟩ <;> clear g <;> mo
  · refine ⟨le_self_add.trans v, v', ?_, fun e => ?_⟩
    · rcases x with x | x | ⟨x, x'⟩
      · rw [x]; exact .inl (.inl rfl)
      · rw [x]; right; clear g v v'; constructor <;> mo
      · exact .inr ⟨le_self_add.trans_lt x, x'⟩
    · rw [e] at v; clear g x; mo
  · rw [v, x]; refine ⟨le_self_add, ?_, .inl (.inl rfl), fun e => ?_⟩ <;> clear g <;> mo
  · refine ⟨le_self_add.trans v, v', ?_, fun e => ?_⟩
    · rcases x with x | x | ⟨x, x'⟩
      · rw [x]; exact .inl (.inl rfl)
      · rw [x]; right; clear g v v'; constructor <;> mo
      · exact .inr ⟨le_self_add.trans_lt x, x'⟩
    · rw [e] at v; clear g x; mo
/-- **The level of m**, if no row of shape 3 after L names m. -/
theorem IsL.lv (g : IsL T k P Q m) (w : Wf P) (f : Gf P) (w' : Wf Q) (f' : Gf Q) (le : m + lL k P Q ≤ slo T) (H : ∀ y, y < slo T → m + lL k P Q ≤ y → Sh T y = 1 + 1 + 1 → Nm T y ≠ m) : Lv T m (tbl k + nu 2) := by
  have b2 := tbl2 k
  have l1 : m + (tbl k + nu 2) < m + (tbl k + nu 4) := by clear g; mo
  have l2 : m + (tbl k + nu 4) ≤ m + lL k P Q := by unfold lL; clear g H; mo
  refine ⟨l1.trans_le (l2.trans le), ⟨g.sc, (g.pad _ (by clear g H; mo) l1).1⟩, fun y l ⟨c1, c2⟩ => ?_⟩
  by_contra k'
  have k' := not_le.mp k'
  rcases lt_or_ge y (m + lL k P Q) with v | v
  · have := (g.nms w f w' f' (le_self_add.trans_lt k') v).2.2.2 c2
    have : y = m + (tbl k + nu 3) := by clear g H c1 c2; mo
    rw [this, g.sd] at c1; exact three_ne.1 c1.symm
  · exact H y l v c1 c2
theorem IsL.it (g : IsL T k P Q m) (z0 : Sh T (nu 4) = 0) : It T m := ⟨g.sh, by rw [g.nm, z0], g.s1⟩

/-! ### A kid block -/

/-- **The rows of a kid block**: the rows of L at q, the copy of the rows K of the kid, the rows of the links of the exponent f. -/
structure Raw (T k P Q K h t f q d E1 E2 : 𝔐.N) : Prop where
  q5 : nu 5 ≤ q
  L : IsL T k P Q q
  gP : Wf P ∧ Gf P
  gQ : Wf Q ∧ Gf Q
  gK : Good K h t
  cK : ∃ G, Cp K T d G ∧ G (nu 3) = q
  dE : nu 4 + d = q + lL k P Q
  e1 : E1 = slo K + d
  e2 : E2 = E1 + leng (pwW f)
  nf : NF f
  lk : ∀ r, r < leng (pwW f) → Sh T (E1 + r) = 0 ∧ Fe T (E1 + r) = 0 ∧ (nth (pwW f) r = 0 → Nm T (E1 + r) = q) ∧ ∀ t, nth (pwW f) r = thr + t → Nm T (E1 + r) = E1 + t
/-- **A kid block in a tape**, with what is known of the rows after it. -/
structure Blk (T k P Q K h t f C q d E1 E2 : 𝔐.N) : Prop extends Raw T k P Q K h t f q d E1 E2 where
  nl : Nlt T
  fl : ∀ y, nu 4 ≤ y → y < slo T → Fe T y ≤ y
  z0 : Sh T (nu 4) = 0
  le : E2 ≤ slo T
  re : ∀ y, y < slo T → E2 ≤ y → (Nm T y = nu 4 ∨ E2 ≤ Nm T y) ∧ (Fe T y < nu 4 ∨ E2 ≤ Fe T y)
  nx : (∀ y, y < slo T → E2 ≤ y → It T y → Nm T y ≠ nu 4) ∧ C = atom 0 ∨ E2 < slo T ∧ Nm T E2 = nu 4 ∧ Kd T E2 ∧ Rd T E2 h C

namespace Raw
variable (g : Raw T k P Q K h t f q d E1 E2)
include g
theorem kn : Nm T (q + lL k P Q) = q ∧ Sh T (q + lL k P Q) = 0 ∧ Fe T (q + lL k P Q) = 0 ∧ Fe T (q + lL k P Q + 1) = q ∧
    ∀ y, q + lL k P Q < y → y < E1 → q + lL k P Q ≤ Nm T y ∧ Nm T y < y ∧ (Fe T y = 0 ∨ Fe T y = q ∨ q + lL k P Q < Fe T y ∧ Fe T y < y) := by
  obtain ⟨G, c, e⟩ := g.cK
  obtain ⟨⟨a, b, b', c'⟩, d'⟩ := c.names g.gK.wf g.gK.gf e
  have e5 : nu 5 + d = q + lL k P Q + 1 := by rw [← g.dE]; change nu 4 + 1 + d = _; ring
  rw [g.dE] at a b b' d'; rw [e5] at c'
  exact ⟨a, b, b', c', fun y h1 h2 => by obtain ⟨x1, x2, x3, -⟩ := d' y h1 (by rwa [← g.e1]); exact ⟨x1, x2, x3⟩⟩
theorem lE : q + lL k P Q + nu 5 ≤ E1 := by rw [g.e1, ← g.dE]; have := g.gK.gf.ge; clear g; mo
theorem lb (l : y < E2) (l' : E1 ≤ y) : ∃ r, r < leng (pwW f) ∧ y = E1 + r := by
  obtain ⟨r, rfl⟩ := exists_add_of_le l'
  exact ⟨r, by rw [g.e2] at l; exact lt_of_add_lt_add_left l, rfl⟩
theorem ln (l : r < leng (pwW f)) : Nm T (E1 + r) = q ∨ E1 ≤ Nm T (E1 + r) := by
  obtain ⟨-, -, a, b⟩ := g.lk r l
  rcases (Skl.pwW_spec g.nf).1.2.2 r l with e | e
  · exact .inl (a e)
  · obtain ⟨t, e⟩ := exists_add_of_le e; exact .inr (by rw [b t e]; exact le_self_add)
/-- The rows of the block after the first one name places from q on. -/
theorem n1 (l : q < y) (l' : y < E2) : q ≤ Nm T y := by
  rcases lt_or_ge y (q + lL k P Q) with u | u
  · exact (g.L.nms g.gP.1 g.gP.2 g.gQ.1 g.gQ.2 l u).1
  rcases lt_or_ge y E1 with v | v
  · rcases eq_or_lt_of_le u with rfl | u
    · exact g.kn.1.ge
    · exact le_self_add.trans (g.kn.2.2.2.2 y u v).1
  · obtain ⟨r, a, rfl⟩ := g.lb l' v
    rcases g.ln a with e | e
    · exact e.ge
    · exact (le_self_add.trans (le_self_add.trans g.lE)).trans e
/-- **The rows of the block after the first one.** -/
theorem n0 (l : q < y) (l' : y < E2) : Nm T y < y ∧ (Fe T y = 0 ∨ Fe T y = nu 3 ∨ q ≤ Fe T y ∧ Fe T y < y) ∧ (y + 1 = E2 → Sh T y = 0) := by
  have pos : q < q + lL k P Q := by unfold lL; clear g; mo
  have lE := g.lE
  have E12 := g.e2
  rcases lt_or_ge y (q + lL k P Q) with u | u
  · obtain ⟨-, a, b, -⟩ := g.L.nms g.gP.1 g.gP.2 g.gQ.1 g.gQ.2 l u
    refine ⟨a, ?_, fun e => ?_⟩
    · rcases b with (b | b) | b
      exacts [.inl b, .inr (.inl b), .inr (.inr ⟨b.1.le, b.2⟩)]
    · exfalso; clear g a b; mo
  rcases lt_or_ge y E1 with v | v
  · obtain ⟨G, c, e⟩ := g.cK
    obtain ⟨⟨a, b, b', -⟩, d'⟩ := c.names g.gK.wf g.gK.gf e
    rw [g.dE] at a b b' d'; rw [← g.e1] at d'
    rcases eq_or_lt_of_le u with rfl | u
    · exact ⟨by rwa [a], .inl b', fun _ => b⟩
    · obtain ⟨-, x2, x3, -, x5⟩ := d' y u v
      refine ⟨x2, ?_, fun e => x5 ?_⟩
      · rcases x3 with x | x | ⟨x, x'⟩
        exacts [.inl x, .inr (.inr (by rw [x]; exact ⟨le_rfl, l⟩)), .inr (.inr ⟨le_self_add.trans x.le, x'⟩)]
      · clear g d' x3 c; mo
  · obtain ⟨r, a, rfl⟩ := g.lb l' v
    obtain ⟨x1, x2, x3, x4⟩ := g.lk r a
    refine ⟨?_, .inl x2, fun _ => x1⟩
    rcases (Skl.pwW_spec g.nf).1.2.2 r a with e | e
    · rwa [x3 e]
    · obtain ⟨t, e⟩ := exists_add_of_le e
      rw [x4 t e]
      have := (Skl.pwW_spec g.nf).1.2.1 r a
      rw [e] at this; exact add_lt_add_right (lt_of_add_lt_add_left this) _
end Raw
namespace Blk
variable (g : Blk T k P Q K h t f C q d E1 E2)
include g
/-- The rows that name q. -/
theorem n2 (l : y < slo T) (h4 : nu 4 ≤ y) (e : Nm T y = q) : q < y ∧ (y < q + (tbl k + nu 4) ∨ y = q + lL k P Q ∨ E1 ≤ y ∧ y < E2) := by
  have lq : q < y := by have := g.nl y h4 l; rwa [e] at this
  refine ⟨lq, ?_⟩
  have pos : q < q + lL k P Q := by unfold lL; clear g; mo
  rcases lt_or_ge y (q + lL k P Q) with u | u
  · exact .inl ((g.L.nms g.gP.1 g.gP.2 g.gQ.1 g.gQ.2 lq u).2.2.2 e)
  rcases eq_or_lt_of_le u with u | u
  · exact .inr (.inl u.symm)
  rcases lt_or_ge y E1 with v | v
  · have := (g.kn.2.2.2.2 y u v).1; rw [e] at this; exact absurd pos this.not_gt
  rcases lt_or_ge y E2 with v' | v'
  · exact .inr (.inr ⟨v, v'⟩)
  · exfalso
    rcases (g.re y l v').1 with a | a <;> rw [e] at a
    · have := g.q5; rw [a] at this; exact absurd this (not_le.mpr (nu_lt (by decide)))
    · have := g.lE; have := g.e2; clear g; mo
/-- The first row of the copy of K is the only row of shape 0 that names q and is followed by a row with the first entry q. -/
theorem zz (l : z < slo T) (a : Sh T z = 0) (b : Nm T z = q) (c : Fe T (z + 1) = q) : z = q + lL k P Q := by
  have q0 : q ≠ 0 := (n05.trans_le g.q5).ne'
  have q4 : ¬ q < nu 4 := not_lt.mpr ((nu_lt (by decide)).le.trans g.q5)
  obtain ⟨lq, h⟩ := g.n2 l (ge4 (n01 a)) b
  rcases h with h | h | ⟨h, h'⟩
  · exfalso
    have l2 : z + 1 < q + lL k P Q := by have := g.gP.2.ge; rw [slo] at this; have := tbl2 k; unfold lL; clear g; mo
    rcases g.L.cases g.gP.1 g.gP.2 g.gQ.1 g.gQ.2 (lq.trans (lt_succ_self _)) l2 with ⟨u, v, x⟩ | ⟨u, v, x⟩ | ⟨u, -⟩ | ⟨u, -⟩ | ⟨u, -⟩
    · rw [c] at x; exact x.elim q0 fun x => q4 (by rw [x]; exact nu_lt (by decide))
    · rw [c] at x; exact q0 x
    · clear g; mo
    · have := g.gP.2.ge; rw [slo] at this; clear g; mo
    · have := g.gP.2.ge; rw [slo] at this; clear g; mo
  · exact h
  · exfalso
    rcases lt_or_ge (z + 1) E2 with u | u
    · obtain ⟨r, x, y⟩ := g.lb u (h.trans le_self_add)
      rw [y, (g.lk r x).2.1] at c; exact q0 c.symm
    rcases lt_or_ge (z + 1) (slo T) with v | v
    · rcases (g.re _ v u).2 with x | x <;> rw [c] at x
      · exact q4 x
      · clear g; mo
    · rw [fe_out v] at c; exact q0 c.symm
theorem lT : q + lL k P Q < slo T := by have := g.lE; have := g.e2; have := g.le; clear g; mo
theorem reg : Reg K T d := by
  obtain ⟨G, c, e⟩ := g.cK
  have ee : slo K + d = E1 := g.e1.symm
  have E12 : E1 ≤ E2 := by rw [g.e2]; exact le_self_add
  have pos : q < q + lL k P Q := by unfold lL; clear g; mo
  have q5 := g.q5
  have l45 : (nu 4 : 𝔐.N) < nu 5 := nu_lt (by decide)
  have aft (y : 𝔐.N) (l : y < slo T) (v : E1 ≤ y) : (Nm T y < q + lL k P Q ∨ E1 ≤ Nm T y) ∧ (Fe T y ≤ q + lL k P Q ∨ E1 ≤ Fe T y) := by
    rcases lt_or_ge y E2 with u | u
    · obtain ⟨r, a, rfl⟩ := g.lb u v
      exact ⟨(g.ln a).imp_left fun e => by rwa [e], .inl (by rw [(g.lk r a).2.1]; exact _root_.zero_le)⟩
    · obtain ⟨a, b⟩ := g.re y l u
      refine ⟨a.imp (fun e => ?_) E12.trans, b.imp (fun e => ?_) E12.trans⟩
      · rw [e]; exact l45.trans_le (q5.trans pos.le)
      · exact e.le.trans (l45.le.trans (q5.trans pos.le))
  refine c.reg g.gK.wf (by rw [ee]; exact E12.trans g.le) (fun y l u => ?_) (fun y l u => ?_) fun y l u _ e => ?_
  all_goals rw [ee] at u
  all_goals simp only [g.dE, ee] at *
  · rcases u with u | u
    · rcases lt_or_ge y (nu 4) with v | v
      · rw [(low_row v).1]; exact .inl (_root_.zero_le.trans_lt pos)
      · exact .inl ((g.nl y v l).trans u)
    · exact (aft y l u).1.imp_right .inl
  · rcases u with u | u
    · rcases lt_or_ge y (nu 4) with v | v
      · rw [(low_row v).2.1]; exact .inl _root_.zero_le
      · exact .inl ((g.fl y v l).trans u.le)
    · exact (aft y l u).2
  · exfalso
    rcases (aft y l u).1 with a | a <;> rw [e] at a
    · exact lt_irrefl _ a
    · have := g.lE; clear g; mo
theorem kd : Kd T q := ⟨g.L.it g.z0, q + lL k P Q + 1, by have := g.lE; have := g.e2; have := g.le; clear g; mo, by unfold lL; clear g; mo, g.kn.2.2.2.1⟩
/-- **The tree read from the kid row.** -/
theorem rd (eh : h = tbl k + nu 2) : Rd T q h (node 1 t (lam f) C) := by
  have R := g.reg
  have q4 : (nu 4 : 𝔐.N) ≠ q := ((nu_lt (by decide)).trans_le g.q5).ne
  have pos : q < q + lL k P Q := by unfold lL; clear g R; mo
  have k5 : nu 4 < slo K := (nu_lt (by decide)).trans_le g.gK.gf.ge
  have lE := g.lE
  refine rd_n1 g.kd ?_ ?_ ?_ ?_
  · rw [eh]
    refine g.L.lv g.gP.1 g.gP.2 g.gQ.1 g.gQ.2 g.lT.le fun y l v a b => ?_
    rcases (g.n2 l ((nu_lt (by decide)).le.trans (g.q5.trans (pos.le.trans v))) b).2 with u | u | ⟨u, u'⟩
    · have := g.gP.2.ge; rw [slo] at this; unfold lL at v; clear g R lE; mo
    · rw [u, g.kn.2.1] at a; exact three_ne.1 a.symm
    · obtain ⟨r, x, rfl⟩ := g.lb u' u
      rw [(g.lk r x).1] at a; exact three_ne.1 a.symm
  · have tr : Tra K T d (cK1 T q) (cR K) := fun y l => by
      constructor
      · rintro ⟨a, b, c⟩
        have lz : Nm T y < slo T := Reg.sh_lt (by rw [a.1.2.1]; exact nu4_ne.1.symm)
        have ez := g.zz lz a.1.2.1 b c
        have ly : y < slo K + d := by
          rw [← g.e1]; by_contra v
          have v := not_lt.mp v
          rcases lt_or_ge y E2 with u | u
          · obtain ⟨r, x, rfl⟩ := g.lb u v
            rcases g.ln x with w | w <;> rw [ez] at w
            · exact pos.ne' w
            · clear g R; mo
          · have := g.e2
            rcases (g.re y l u).1 with w | w <;> rw [ez] at w
            · have := g.q5; rw [w] at pos; exact absurd (this.trans_lt pos) (nu_lt (by decide)).not_gt
            · clear g R; mo
        obtain ⟨y, i, j, rfl, e⟩ := R.named l le_rfl k5 (by rw [ez, g.dE]) (.inr ly)
        exact ⟨y, i, j, rfl, (R.pc i j).mp a, e⟩
      · rintro ⟨y, i, j, rfl, a, b⟩
        have e : Nm T (y + d) = q + lL k P Q := by rw [R.nm y i j, b, g.dE]
        exact ⟨(R.pc i j).mpr a, by rw [e, g.kn.1], by rw [e, g.kn.2.2.2.1]⟩
    have h5 : ∀ y, cR K y → nu 5 ≤ y := fun y c => Reg.It5 g.gK.wf c.1.1
    exact R.op (R.last tr h5) (fun y c => h5 y c.1) (fun p i j r => R.read i j r) g.gK.rt
  · have hc : ∀ y, y < slo T → cK2 T q y → E1 ≤ y ∧ y < E2 := by
      rintro y l ⟨a, b, z, lz, a', b', c'⟩
      have ez := g.zz (lz.trans l) a' b' c'
      rcases (g.n2 l (ge4 (n01 a)) b).2 with u | u | u
      · have := g.gP.2.ge; rw [slo] at this; rw [ez] at lz; unfold lL at lz; clear g R lE; mo
      · rw [u, ez] at lz; exact absurd lz (lt_irrefl _)
      · exact u
    have H : Lw T (pwW f) E1 q := ⟨by have := g.q5; clear g R; mo, by rw [← g.e2]; exact g.le, pos.trans_le (le_self_add.trans lE), fun r l => (g.lk r l).1, fun r l => (g.lk r l).2.2.1, fun r l t _ => (g.lk r l).2.2.2 t,
      fun y l v => by
        rw [← g.e2] at v ⊢
        exact (g.re y l v).1.imp_left fun e => by rw [e]; have := g.q5; clear g R; mo,
      fun y l v _ e => by
        rw [← g.e2] at v
        rcases (g.re y l v).1 with w | w <;> rw [e] at w
        · exact q4 w.symm
        · have := g.e2; clear g R; mo⟩
    rcases lw_read g.nl g.nf H h with ⟨a, b⟩ | ⟨a, b⟩
    · refine .inr ⟨fun y l c => ?_, b⟩
      obtain ⟨u, v⟩ := hc y l c.1
      rw [g.e2, a, leng_nil, RCA0.add_zero] at v; exact absurd v (not_lt.mpr u)
    · have l0 := leng_pos a
      have p := (Skl.pwW_spec g.nf).1
      have f0 : nth (pwW f) 0 = 0 := by
        rcases p.2.2 0 l0 with e | e
        · exact e
        · have := p.2.1 0 l0; rw [RCA0.add_zero] at this; exact absurd this (not_lt.mpr e)
      have lk := g.lk 0 l0
      rw [RCA0.add_zero] at lk
      refine .inl ⟨E1, by have := g.e2; have := g.le; clear g R; mo, ⟨⟨lk.1, lk.2.2.1 f0, q + lL k P Q, by clear g R; mo, g.kn.2.1, g.kn.1, g.kn.2.2.2.1⟩, fun y l c => (hc y l c).1⟩, b⟩
  · have hc : ∀ y, y < slo T → cNx T q y → E2 ≤ y ∧ It T y ∧ Nm T y = nu 4 := by
      rintro y l ⟨a, b, c⟩
      rw [g.L.nm] at c
      refine ⟨?_, b, c⟩
      by_contra v
      have := g.n1 a (not_le.mp v); rw [c] at this; exact absurd (g.q5.trans this) (not_le.mpr (nu_lt (by decide)))
    rcases g.nx with ⟨a, b⟩ | ⟨a, b, c, e⟩
    · exact .inr ⟨fun y l c => by obtain ⟨u, v, w⟩ := hc y l c.1.1; exact a y l u v w, b⟩
    · exact .inl ⟨E2, a, ⟨⟨⟨by have := g.e2; clear g R; mo, c.1, by rw [b, g.L.nm]⟩, fun y l c => (hc y l c).1⟩, c⟩, e⟩
end Blk
end

end LogicUnity.CrossRepo.WeakBase.Rcm
