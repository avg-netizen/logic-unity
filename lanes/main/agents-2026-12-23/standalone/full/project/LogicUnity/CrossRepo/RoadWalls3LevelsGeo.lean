-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadWalls3LevelsGeo; 410 of 453 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadWalls3LevelsBase

/-! # RoadWalls3LevelsGeo

18 of the 18 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadWalls3Levels:
`Co`, `Geo`, `wid`, `Geo.lower`, `Geo.no3`, `Geo.shiftP`, `Geo.first`, `Geo.start`, `mul_lt_mul_L`,
`below_row`, `row`.
-/

namespace LogicUnity.CrossRepo.RoadWalls3Levels

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCarlsonRecurrence RoadWalls3EpsLaw Walls3LocalizedIsoReflection

open Walls3IsoCoreDownwardCofinal DotWalls3EpsilonRoof

open RnCarlsonRecurrence (NoRow2Across exists_add_opow_last)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnKappaIndex (Min1)

open scoped Ordinal

variable {R : Rows} {n : ℕ} {L H J : O} {w : O → O}

def Co (L ζ B ξ b : O) : Prop := (ξ < ζ ∧ b < L) ∨ (ξ = ζ ∧ b < B)

structure Geo (R : Rows) (n : ℕ) (L H : O) (w : O → O) (A ζ B : O) : Prop where
  pos : 0 < A
  prof : CrossProfile R n A H
  reach : R 1 A H
  shift : ∀ ξ a b, Co L ζ B ξ b → 0 < a → a ≤ b → ∀ j, 1 ≤ j → j ≤ n → (R j (A + L * ξ + a) (A + L * ξ + b) ↔ R j a b)
  cut : ∀ ξ ≤ ζ, ∀ x, A < x → x < A + L * ξ → ∀ y, A + L * ξ ≤ y → ¬ R 1 x y
  tgt : ∀ ξ, 0 < ξ → ξ ≤ ζ → R 2 A (A + L * ξ)
  notgt : ∀ ξ b, Co L ζ B ξ b → 0 < b → ¬ R 2 A (A + L * ξ + b)
  dead2 : ∀ ξ b, 0 < ξ → Co L ζ B ξ b → 0 < b → ¬ R 2 (A + L * ξ) (A + L * ξ + b)
  dead1 : ∀ ξ b, 0 < ξ → Co L ζ B ξ b → 0 < b → (R 1 (A + L * ξ) (A + L * ξ + b) ↔ b ≤ w (lastE ξ))

/-- Width of the closed part of level `ζ`. -/
noncomputable def wid (L : O) (w : O → O) (ζ : O) : O := L * ζ + w (lastE ζ)

namespace Geo

variable {A ζ B : O}

theorem mono (G : Geo R n L H w A ζ B) {ζ' B' : O} (hz : ζ' ≤ ζ) (h : ∀ ξ b, Co L ζ' B' ξ b → Co L ζ B ξ b) :
    Geo R n L H w A ζ' B' :=
  ⟨G.pos, G.prof, G.reach, fun ξ a b c => G.shift ξ a b (h _ _ c), fun ξ x => G.cut ξ (x.trans hz),
    fun ξ p x => G.tgt ξ p (x.trans hz), fun ξ b c => G.notgt ξ b (h _ _ c), fun ξ b p c => G.dead2 ξ b p (h _ _ c),
    fun ξ b p c => G.dead1 ξ b p (h _ _ c)⟩

theorem lower (G : Geo R n L H w A ζ B) {ζ' : O} (hz : ζ' < ζ) : Geo R n L H w A ζ' L :=
  G.mono hz.le fun ξ b c => Or.inl (by
    rcases c with ⟨h, h'⟩ | ⟨rfl, h'⟩
    · exact ⟨h.trans hz, h'⟩
    · exact ⟨hz, h'⟩)

theorem no3 (K : Ctx R n L H w J) (G : Geo R n L H w A ζ B) {b : O} (b0 : 0 < b) {j : ℕ} (j3 : 3 ≤ j) (jn : j ≤ n) :
    ¬ R j A (A + b) := by
  intro T
  obtain ⟨x, _, xq, rel⟩ := R3FirstLaws.third_source_rowTwo_cofinal K.hR K.n1 K.hn (j3.trans jn)
    (lt_add_of_pos_right _ b0) (rowsN_mono K.hR (by decide) j3 jn T) 0 G.pos
  exact G.prof.two _ xq _ le_rfl rel

theorem shiftP (K : Ctx R n L H w J) {P : O} (X : Per R n L H P) (G : Geo R n L H w A ζ B) : Geo R n L H w (P + A) ζ B := by
  have sh : ∀ (a b : O) (_ : 0 < a) (_ : a ≤ b) {j : ℕ} (_ : 1 ≤ j) (_ : j ≤ n), R j (P + a) (P + b) ↔ R j a b :=
    fun a b a0 ab _ j1 jn => X.shift a b a0 ab _ j1 jn
  refine ⟨G.pos.trans_le le_add_self, ⟨fun x hx y hy yH => ⟨fun r => ?_, fun r => K.laws.between r (hx.le.trans hy) yH⟩, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have Py : P < y := (lt_add_of_pos_right _ G.pos).trans_le hy
    rcases le_or_gt x P with l | l
    · exact X.reaches x l y Py r
    · obtain ⟨a, rfl⟩ := exists_add_of_le l.le
      obtain ⟨b, rfl⟩ := exists_add_of_le Py.le
      have a0 : 0 < a := by simpa using l
      rw [add_lt_add_iff_left] at hx
      rw [add_le_add_iff_left] at hy
      have bH : b ≤ H := (add_le_add_iff_left P).1 (by rwa [X.absorb])
      have h := (G.prof.one a hx b hy bH).1 ((sh a b a0 (hx.le.trans hy) le_rfl K.n1).1 r)
      have := (sh a H a0 (K.laws.le h) le_rfl K.n1).2 h
      rwa [X.absorb] at this
  · intro x hx y hy r
    have Py : P < y := (lt_add_of_pos_right _ G.pos).trans_le hy
    rcases le_or_gt x P with l | l
    · exact X.cut x l y Py r
    · obtain ⟨a, rfl⟩ := exists_add_of_le l.le
      obtain ⟨b, rfl⟩ := exists_add_of_le Py.le
      have a0 : 0 < a := by simpa using l
      rw [add_lt_add_iff_left] at hx
      rw [add_le_add_iff_left] at hy
      exact G.prof.two a hx b hy ((sh a b a0 (hx.le.trans hy) (by decide) K.hn).1 r)
  · have := (sh A H G.pos (K.laws.le G.reach) le_rfl K.n1).2 G.reach
    rwa [X.absorb] at this
  · intro ξ a b c a0 ab j j1 jn
    have := sh (A + L * ξ + a) (A + L * ξ + b) (a0.trans_le le_add_self) ((add_le_add_iff_left _).2 ab) j1 jn
    simp only [← add_assoc] at this
    rw [this]; exact G.shift ξ a b c a0 ab j j1 jn
  · intro ξ hξ x Ax xT y Ty r
    have PA : P < x := le_self_add.trans_lt Ax
    obtain ⟨a, rfl⟩ := exists_add_of_le PA.le
    obtain ⟨b, rfl⟩ := exists_add_of_le (PA.le.trans (xT.le.trans Ty))
    rw [add_assoc, add_lt_add_iff_left] at xT
    rw [add_assoc, add_le_add_iff_left] at Ty
    rw [add_lt_add_iff_left] at Ax
    exact G.cut ξ hξ a Ax xT b Ty ((sh a b (G.pos.trans Ax) (xT.le.trans Ty) le_rfl K.n1).1 r)
  · intro ξ p hξ
    rw [add_assoc, sh _ _ G.pos le_self_add (by decide) K.hn]; exact G.tgt ξ p hξ
  · intro ξ b c b0
    rw [add_assoc, add_assoc, sh _ _ G.pos le_self_add (by decide) K.hn, ← add_assoc]; exact G.notgt ξ b c b0
  · intro ξ b p c b0
    rw [add_assoc, add_assoc, sh _ _ (G.pos.trans_le le_self_add) le_self_add (by decide) K.hn]
    exact G.dead2 ξ b p c b0
  · intro ξ b p c b0
    rw [add_assoc, add_assoc, sh _ _ (G.pos.trans_le le_self_add) le_self_add le_rfl K.n1]
    exact G.dead1 ξ b p c b0

/-- `L` itself has level `0`. -/
theorem first (K : Ctx R n L H w J) (hH : HardWall R H) (B : O) : Geo R n L H w L 0 B := by
  have X := Per.first K hH
  have z : ∀ {ξ b : O}, Co L 0 B ξ b → ξ = 0 := fun c => by
    rcases c with ⟨h, _⟩ | ⟨h, _⟩
    · exact (not_lt_zero h).elim
    · exact h
  refine ⟨K.base.pos, ⟨fun x hx y hy _ => ⟨fun r => (K.base.m x hx (K.laws.between r hx.le hy)).elim,
      fun r => (K.base.m x hx (K.laws.between r hx.le K.LH)).elim⟩,
      fun x hx y hy r => K.base.m x hx (K.laws.between (K.base.two_one r) hx.le hy)⟩, K.one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ a b c a0 ab j j1 jn
    rw [z c, mul_zero, add_zero]; exact X.shift a b a0 ab j j1 jn
  · intro ξ h x Lx xT
    rw [le_antisymm h zero_le, mul_zero, add_zero] at xT; exact (Lx.not_gt xT).elim
  · intro ξ p h; exact (p.not_ge h).elim
  · intro ξ b c b0
    rw [z c, mul_zero, add_zero]; exact X.cut L le_rfl _ (lt_add_of_pos_right _ b0)
  · intro ξ b p c; exact (p.ne' (z c)).elim
  · intro ξ b p c; exact (p.ne' (z c)).elim

theorem start (K : Ctx R n L H w J) {Q : O} {G : O → Prop} (F : Cofp R n L H Q G) : Geo R n L H w Q 0 0 := by
  have z : ∀ {ξ b : O}, ¬ Co L 0 0 ξ b := fun c => by
    rcases c with ⟨h, _⟩ | ⟨_, h⟩ <;> exact not_lt_zero h
  refine ⟨K.base.pos.trans F.LQ, F.prof K, F.reach K, fun ξ a b c => (z c).elim, ?_, fun ξ p h => (p.not_ge h).elim,
    fun ξ b c => (z c).elim, fun ξ b _ c => (z c).elim, fun ξ b _ c => (z c).elim⟩
  intro ξ h x Lx xT
  rw [le_antisymm h zero_le, mul_zero, add_zero] at xT; exact (Lx.not_gt xT).elim

end Geo

section row

variable {Q ξ : O} {Gd : O → Prop}

theorem mul_lt_mul_L {a b : O} (h : a < b) : L * a + L ≤ L * b := by
  rw [← mul_add_one]; exact mul_le_mul_right (Order.add_one_le_of_lt h) L

theorem room_row (K : Ctx R n L H w J) {B : O} (G : Geo R n L H w Q ξ B) (p : 0 < ξ) :
    ∀ x < Q + L * ξ, ∃ c, x ≤ c ∧ (∀ a < L, c + a < Q + L * ξ) ∧
      ∀ a b, 0 < a → a ≤ b → b < L → ∀ j, 1 ≤ j → j ≤ n → (R j (c + a) (c + b) ↔ R j a b) := by
  intro x hx
  rcases lt_or_ge x Q with l | l
  · refine ⟨Q, l.le, fun a ha => (add_lt_add_iff_left _).2 (ha.trans_le ?_), fun a b a0 ab bL j j1 jn => ?_⟩
    · simpa using mul_lt_mul_L p
    · simpa using G.shift 0 a b (Or.inl ⟨p, bL⟩) a0 ab j j1 jn
  · obtain ⟨y, rfl⟩ := exists_add_of_le l
    rw [add_lt_add_iff_left] at hx
    have ηl : y / L < ξ := (Ordinal.lt_mul_iff_div_lt K.base.pos.ne').1 hx
    obtain ⟨v, hv, bv, vL⟩ := K.above (Ordinal.mod_lt y K.base.pos.ne')
    refine ⟨Q + L * (y / L) + v, ?_, fun a ha => ?_, fun a b a0 ab bL j j1 jn => ?_⟩
    · rw [add_assoc, add_le_add_iff_left]
      conv_lhs => rw [← Ordinal.div_add_mod y L]
      exact (add_le_add_iff_left _).2 bv.le
    · rw [add_assoc, add_assoc, add_lt_add_iff_left]
      exact ((add_lt_add_iff_left _).2 (K.prin v vL a ha)).trans_le (mul_lt_mul_L ηl)
    · rw [add_assoc _ v, add_assoc _ v, G.shift _ _ _ (Or.inl ⟨ηl, K.prin v vL b bL⟩) (a0.trans_le le_add_self)
        ((add_le_add_iff_left _).2 ab) j j1 jn]
      exact hardWall_shiftN K.hR K.hn hv ab j1 jn

theorem row_two (K : Ctx R n L H w J) (F : Cofp R n L H Q Gd) (G : Geo R n L H w Q ξ 0) :
    ∀ d, 0 < d → d < L → ∀ u ≤ Q + L * ξ, ¬ R 2 u (Q + L * ξ + d) := by
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro d0 dL u uT
    have N : NoRow2Across R (Q + L * ξ) d := by
      intro u' hu' y uy yd
      obtain ⟨d', rfl⟩ := exists_add_of_le uy.le
      have dd := (add_lt_add_iff_left _).1 yd
      exact ih d' dd (by simpa using uy) (dd.trans dL) u' hu'
    rcases lt_trichotomy u Q with l | rfl | l
    · exact G.prof.two u l _ (le_self_add.trans le_self_add)
    · refine no_two K (fun x hx => ?_) d0 dL N
      obtain ⟨P, xP, PQ, X, _⟩ := F.per x hx
      exact ⟨P, xP.le, fun a ha => F.prin _ PQ _ (ha.trans F.LQ), fun a b a0 ab _ j j1 jn => X.shift a b a0 ab j j1 jn⟩
    · rcases uT.lt_or_eq with l' | rfl
      · exact fun r => G.cut ξ le_rfl u l l' _ le_self_add (K.base.two_one r)
      · have p : 0 < ξ := by
          by_contra c
          rw [le_antisymm (not_lt.1 c) zero_le] at l; simp at l
        exact no_two K (room_row K G p) d0 dL N

theorem row_shift (K : Ctx R n L H w J) (F : Cofp R n L H Q Gd) (G : Geo R n L H w Q ξ 0) {a b : O} (a0 : 0 < a) (ab : a ≤ b)
    (bL : b < L) {j : ℕ} (j1 : 1 ≤ j) (jn : j ≤ n) : R j (Q + L * ξ + a) (Q + L * ξ + b) ↔ R j a b := by
  refine mainStructuralLemmaN K.hR K.hn b ?_ a b a0 ab le_rfl j j1 jn
  intro u hu y uy yb
  obtain ⟨d, rfl⟩ := exists_add_of_le uy.le
  exact row_two K F G d (by simpa using uy) (((add_lt_add_iff_left _).1 yb).trans bL) u hu

/-- Points of a finite set below `Q + L ξ`, `ξ` a limit, lie below an earlier `Q + L η`. -/
theorem below_row (p : Order.IsSuccLimit ξ) (X : Finset O) (h : ∀ x ∈ X, x < Q + L * ξ) :
    ∃ η < ξ, ∀ x ∈ X, x < Q + L * η := by
  induction X using Finset.induction_on with
  | empty => exact ⟨0, p.bot_lt, by simp⟩
  | insert a X _ ih =>
    obtain ⟨η, hη, hX⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    have ha := h a (Finset.mem_insert_self _ _)
    obtain ⟨η', hη', ha'⟩ : ∃ η' < ξ, a < Q + L * η' := by
      rcases lt_or_ge a Q with l | l
      · exact ⟨0, p.bot_lt, by simpa using l⟩
      · obtain ⟨y, rfl⟩ := exists_add_of_le l
        rw [add_lt_add_iff_left] at ha
        obtain ⟨c, hc, hy⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit p).1 ha
        exact ⟨c, hc, (add_lt_add_iff_left _).2 hy⟩
    refine ⟨max η η', max_lt hη hη', fun x hx => ?_⟩
    have mm : ∀ {c d : O}, c ≤ d → Q + L * c ≤ Q + L * d := fun h => (add_le_add_iff_left _).2 (mul_le_mul_right h L)
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ha'.trans_le (mm (le_max_right _ _))
    · exact (hX x hx).trans_le (mm (le_max_left _ _))

theorem Qreach {B : O} (K : Ctx R n L H w J) (F : Cofp R n L H Q Gd) (G : Geo R n L H w Q ξ B) (p : 0 < ξ) {b : O}
    (h : b = 0 ∨ R 1 (Q + L * ξ) (Q + L * ξ + b)) : R 1 Q (Q + L * ξ + b) ∧ Q + L * ξ + b ≤ H := by
  have r1 : R 1 Q (Q + L * ξ) := K.base.two_one (G.tgt ξ p (by
    exact le_rfl))
  have r : R 1 Q (Q + L * ξ + b) := by
    rcases h with rfl | h
    · rwa [add_zero]
    · exact rowsN_trans K.hR le_rfl K.n1 r1 h
  exact ⟨r, K.greatest _ (rowsN_trans K.hR le_rfl K.n1 (K.laws.between K.one F.LQ.le (F.QH K)) r)⟩

theorem row_out (K : Ctx R n L H w J) (F : Cofp R n L H Q Gd) (G : Geo R n L H w Q ξ 0) (p : 0 < ξ) (e : lastE ξ < J) :
    ¬ R 1 (Q + L * ξ) (Q + L * ξ + (w (lastE ξ) + 1)) := by
  classical
  intro T
  obtain ⟨γ, γl, eq⟩ := lastE_spec p
  obtain ⟨q, D, ⟨v, sat, vl⟩, least⟩ := K.val _ e
  have vle : ∀ i, v i ≤ w (lastE ξ) := fun i => (sat.1.monotone (Fin.le_last i)).trans_eq vl
  have eL : w (lastE ξ) + 1 < L := by
    obtain ⟨y, l, l'⟩ := K.base.exists_gt (K.wL _ e)
    exact (Order.add_one_le_of_lt l).trans_lt l'
  let t := Q + L * ξ
  have Qt : Q < t := lt_add_of_pos_right _ (mul_pos K.base.pos p)
  let X : Finset O := {Q, Q + L * γ}
  let Y : Finset O := insert t (Finset.univ.image fun i => t + v i)
  have tY : t ∈ X ∪ Y := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have vY : ∀ i, t + v i ∈ X ∪ Y := fun i => Finset.mem_union_right _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have QX : Q ∈ X ∪ Y := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have gX : Q + L * γ ∈ X ∪ Y := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have gt' : Q + L * γ < t := (add_lt_add_iff_left _).2 ((mul_lt_mul_iff_right₀ K.base.pos).2 γl)
  obtain ⟨f, iso, fX, fY⟩ := (rows1_iff_isoReflects K.hR K.n1 le_self_add).mp T X Y
    (fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Qt
      · rw [Finset.mem_singleton.mp hx]; exact gt')
    (fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨le_rfl, lt_add_of_pos_right _ (zero_le.trans_lt (lt_add_one _))⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
        exact ⟨le_self_add, (add_lt_add_iff_left _).2 (Order.lt_add_one_iff.2 (vle i))⟩)
  have fQ : f Q = Q := fX Q (Finset.mem_insert_self _ _)
  have fγ : f (Q + L * γ) = Q + L * γ := fX _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have ftl : f t < t := fY t (Finset.mem_insert_self _ _)
  have γf : Q + L * γ < f t := by rw [← fγ]; exact iso.1 gX tY gt'
  have r2 : R 2 Q (f t) := by
    have := (iso.2 _ QX _ tY 2 (by decide) K.hn).2 (G.tgt ξ p le_rfl)
    rwa [fQ] at this
  -- `f t` is an earlier target
  obtain ⟨y, ey⟩ := exists_add_of_le (le_self_add.trans γf.le)
  have yl : y < L * ξ := (add_lt_add_iff_left Q).1 (by rw [← ey]; exact ftl)
  have ηl : y / L < ξ := (Ordinal.lt_mul_iff_div_lt K.base.pos.ne').1 yl
  have bl := Ordinal.mod_lt y K.base.pos.ne'
  have dm := Ordinal.div_add_mod y L
  have b0 : y % L = 0 := by
    by_contra c
    refine G.notgt (y / L) (y % L) (Or.inl ⟨ηl, bl⟩) (pos_iff_ne_zero.2 c) ?_
    rw [add_assoc, dm, ← ey]; exact r2
  rw [b0, add_zero] at dm
  generalize y / L = η at *
  have et : f t = Q + L * η := by rw [ey, dm]
  have γη : γ < η := by
    rw [et, add_lt_add_iff_left] at γf
    exact (mul_lt_mul_iff_right₀ K.base.pos).1 γf
  have η0 : 0 < η := zero_le.trans_lt γη
  have eη : lastE η < lastE ξ := lastE_between γη (eq ▸ ηl)
  have fle : ∀ i, f t ≤ f (t + v i) := fun i => iso.1.monotoneOn tY (vY i) le_self_add
  let z : Fin (q + 1) → O := fun i => f (t + v i) - f t
  have ez : ∀ i, f (t + v i) = f t + z i := fun i => (Ordinal.add_sub_cancel_of_le (fle i)).symm
  have rt : ∀ i, R 1 (f t) (f t + z i) := fun i => by
    rw [← ez]
    exact (iso.2 _ tY _ (vY i) 1 le_rfl K.n1).2 (K.laws.between T le_self_add
      ((add_le_add_iff_left _).2 ((vle i).trans le_self_add)))
  have zL : ∀ i, z i < L := fun i => by
    by_contra c
    refine G.cut (η + 1) (Order.add_one_le_of_lt ηl) (f t) ?_ ?_ (f t + z i) ?_ (rt i)
    · rw [et]; exact lt_add_of_pos_right _ (mul_pos K.base.pos η0)
    · rw [et, add_lt_add_iff_left, mul_add_one]; exact lt_add_of_pos_right _ K.base.pos
    · rw [et, mul_add_one, ← add_assoc]; exact (add_le_add_iff_left _).2 (not_lt.1 c)
  have zw : ∀ i, z i ≤ w (lastE η) := fun i => by
    rcases eq_zero_or_pos (z i) with h | h
    · rw [h]; exact zero_le
    · have := rt i
      rw [et] at this
      exact (G.dead1 η (z i) η0 (Or.inl ⟨ηl, zL i⟩) h).1 this
  have zs : SatPos R n q D z := by
    refine ⟨fun i j ij => ?_, fun i j r d => ?_⟩
    · refine (add_lt_add_iff_left (f t)).1 ?_
      rw [← ez, ← ez]; exact iso.1 (vY i) (vY j) ((add_lt_add_iff_left _).2 (sat.1 ij))
    · have rel := sat.2 i j r d
      have le := rowsN_le K.hR (by omega) rel
      rcases le.lt_or_eq with l | l
      · have vp : 0 < v i := (strict_row_source_isLimit K.hR (j := r.val + 1) (by omega) (by omega) l rel).bot_lt
        have zp : 0 < z i := by
          refine (add_lt_add_iff_left (f t)).1 ?_
          rw [← ez, add_zero]; exact iso.1 tY (vY i) (lt_add_of_pos_right _ vp)
        have h1 := (row_shift K F G vp l.le ((vle j).trans_lt (K.wL _ e)) (j := r.val + 1) (by omega) (by omega)).2 rel
        have h2 := (iso.2 _ (vY i) _ (vY j) (r.val + 1) (by omega) (by omega)).2 h1
        rw [ez, ez] at h2
        have zij : z i ≤ z j := (add_le_add_iff_left _).1 (rowsN_le K.hR (by omega) h2)
        rw [et] at h2
        exact (G.shift η (z i) (z j) (Or.inl ⟨ηl, zL j⟩) zp zij _ (by omega) (by omega)).1 h2
      · have ij : i = j := sat.1.injective l
        rw [ij]; exact rowsN_refl K.hR (by omega) _
  exact ((least z zs).trans (zw _)).not_gt (K.mono _ _ eη e)

theorem row_in (K : Ctx R n L H w J) (F : Cofp R n L H Q Gd) (G : Geo R n L H w Q ξ 0) (e : lastE ξ < J) :
    ∀ b, b ≤ w (lastE ξ) → R 1 (Q + L * ξ) (Q + L * ξ + b) := by
  classical
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro bw
    rcases eq_zero_or_pos b with rfl | b0
    · rw [add_zero]; exact rowsN_refl K.hR K.n1 _
    have e0 : 0 < lastE ξ := by
      by_contra c
      rw [le_antisymm (not_lt.1 c) zero_le, K.w0] at bw
      exact b0.not_ge bw
    have lim := limit_of_lastE e0
    have p : 0 < ξ := lim.bot_lt
    have wl := K.wL _ e
    apply (rows1_iff_isoReflects K.hR K.n1 le_self_add).mpr
    intro X Y xT yT
    obtain ⟨η₁, η₁l, Xη⟩ := below_row lim X xT
    let t := Q + L * ξ
    have ey : ∀ y ∈ Y, t + (y - t) = y := fun y hy => Ordinal.add_sub_cancel_of_le (yT y hy).1
    have yb : ∀ y ∈ Y, y - t < b := fun y hy => (add_lt_add_iff_left t).1 (by rw [ey y hy]; exact (yT y hy).2)
    obtain ⟨e', el, g, gi, g0, gw⟩ := K.copy _ e e0 (Y.image fun y => y - t) (by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact (yb y hy).trans_le bw)
    have mY : ∀ y ∈ Y, y - t ∈ insert 0 (Y.image fun y => y - t) := fun y hy =>
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy)
    have m0 : (0 : O) ∈ insert 0 (Y.image fun y => y - t) := Finset.mem_insert_self _ _
    let η := η₁ + ω ^ e'
    have ηl : η < ξ := add_opow_lt η₁l el
    have η1 : η₁ ≤ η := le_self_add
    have η0 : 0 < η := (opos e').trans_le le_add_self
    have lη : lastE η = e' := lastE_add _ _
    let s := Q + L * η
    have gL : ∀ y ∈ Y, g (y - t) < L := fun y hy => (gw _ (mY y hy)).trans_lt (K.wL _ (el.trans e))
    let f (x : O) := if x < t then x else s + g (x - t)
    have fX : ∀ x ∈ X, f x = x := fun x h => if_pos (xT x h)
    have fY : ∀ y ∈ Y, f y = s + g (y - t) := fun y h => if_neg (yT y h).1.not_gt
    have sL : s + L ≤ t := by
      show Q + L * η + L ≤ Q + L * ξ
      rw [add_assoc]; exact (add_le_add_iff_left _).2 (mul_lt_mul_L ηl)
    have fT : ∀ y ∈ Y, f y < t := fun y hy => by
      rw [fY y hy]; exact ((add_lt_add_iff_left _).2 (gL y hy)).trans_le sL
    have tH : ∀ y ∈ Y, R 1 Q y ∧ y ≤ H := fun y hy => by
      have := Qreach K F G p (b := y - t) (Or.inr (ih _ (yb y hy) ((yb y hy).le.trans bw)))
      rwa [show Q + L * ξ + (y - t) = y from ey y hy] at this
    have Qf : ∀ y ∈ Y, R 1 Q (f y) ∧ f y ≤ H := fun y hy => by
      have h2 := fT y hy
      have h3 : R 1 Q t := K.base.two_one (G.tgt ξ p le_rfl)
      have Qs : Q ≤ f y := by rw [fY y hy]; exact le_self_add.trans le_self_add
      exact ⟨K.laws.between h3 Qs h2.le, h2.le.trans ((yT y hy).1.trans (tH y hy).2)⟩
    have Xs : ∀ x ∈ X, x < s := fun x hx => (Xη x hx).trans_le ((add_le_add_iff_left _).2 (mul_le_mul_right η1 L))
    refine ⟨f, iso_of_pairs K.hR ?_, fX, fT⟩
    intro x hx y hy xy
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hy with hy | hy
      · rw [fX x hx, fX y hy]; exact ⟨xy, fun _ _ _ => Iff.rfl⟩
      rw [fX x hx]
      have sf : s ≤ f y := by rw [fY y hy]; exact le_self_add
      refine ⟨(Xs x hx).trans_le sf, fun j j1 jn => ?_⟩
      rcases lt_trichotomy x Q with l | rfl | l
      · exact CrossProfile.all (H' := H) K.hR K.hn G.prof G.prof l l (le_self_add.trans (yT y hy).1) (le_self_add.trans sf)
          (tH y hy).2 (Qf y hy).2 j1 jn |>.symm
      · rcases j1.eq_or_lt with rfl | j2
        · exact iff_of_true (Qf y hy).1 (tH y hy).1
        rcases (show 2 ≤ j by omega).eq_or_lt with rfl | j3
        · rcases eq_zero_or_pos (y - t) with h | h
          · have yt : y = t := by rw [← ey y hy, h, add_zero]
            rw [fY y hy, h, g0, add_zero, yt]
            exact iff_of_true (G.tgt η η0 ηl.le) (G.tgt ξ p le_rfl)
          · have gp : 0 < g (y - t) := by rw [← g0]; exact gi.1 m0 (mY y hy) h
            refine iff_of_false ?_ ?_
            · rw [fY y hy]; exact G.notgt η _ (Or.inl ⟨ηl, gL y hy⟩) gp
            · rw [← ey y hy]
              exact row_two K F G _ h ((yb y hy).trans_le bw |>.trans wl) _ le_self_add
        · have pp : ∀ y, x < y → ¬ R j x y := fun y l => by
            obtain ⟨c, rfl⟩ := exists_add_of_le l.le
            exact G.no3 K (by simpa using l) j3 jn
          exact iff_of_false (pp _ ((Xs x hx).trans_le sf)) (pp _ xy)
      · exact iff_of_false (fun r => G.cut η ηl.le x l (Xs x hx) _ sf (K.down1 j1 jn r))
          (fun r => G.cut ξ le_rfl x l (xT x hx) _ (yT y hy).1 (K.down1 j1 jn r))
    · rcases Finset.mem_union.mp hy with hy | hy
      · exact (((yT x hx).1.trans_lt xy).not_gt (xT y hy)).elim
      have xy' : x - t < y - t := (add_lt_add_iff_left t).1 (by rw [ey x hx, ey y hy]; exact xy)
      have gg := gi.1 (mY x hx) (mY y hy) xy'
      rw [fY x hx, fY y hy]
      refine ⟨(add_lt_add_iff_left _).2 gg, fun j j1 jn => ?_⟩
      have yp : 0 < y - t := zero_le.trans_lt xy'
      have gyp : 0 < g (y - t) := zero_le.trans_lt gg
      rcases eq_zero_or_pos (x - t) with h | h
      · have xt : x = t := by rw [← ey x hx, h, add_zero]
        rw [h, g0, add_zero, xt]
        rcases j1.eq_or_lt with rfl | j2
        · refine iff_of_true ((G.dead1 η _ η0 (Or.inl ⟨ηl, gL y hy⟩) gyp).2 (by rw [lη]; exact gw _ (mY y hy))) ?_
          rw [← ey y hy]; exact ih _ (yb y hy) ((yb y hy).le.trans bw)
        · refine iff_of_false (fun r => G.dead2 η _ η0 (Or.inl ⟨ηl, gL y hy⟩) gyp (K.down j2 jn r)) (fun r => ?_)
          rw [← ey y hy] at r
          exact row_two K F G _ yp ((yb y hy).trans_le bw |>.trans wl) _ le_rfl (K.down j2 jn r)
      · have gxp : 0 < g (x - t) := by rw [← g0]; exact gi.1 m0 (mY x hx) h
        have r1 := G.shift η _ _ (Or.inl ⟨ηl, gL y hy⟩) gxp gg.le j j1 jn
        have r2 := row_shift K F G h xy'.le ((yb y hy).trans_le bw |>.trans wl) j1 jn
        rw [show Q + L * ξ + (x - t) = x from ey x hx, show Q + L * ξ + (y - t) = y from ey y hy] at r2
        rw [r1, r2]; exact gi.2 _ (mY x hx) _ (mY y hy) j j1 jn

/-- The row after a target is complete. -/
theorem row (K : Ctx R n L H w J) (F : Cofp R n L H Q Gd) (G : Geo R n L H w Q ξ 0) (e : lastE ξ < J) :
    Geo R n L H w Q ξ L := by
  have sp : ∀ {η b : O}, Co L ξ L η b → Co L ξ 0 η b ∨ (η = ξ ∧ b < L) := fun c => by
    rcases c with c | c
    · exact Or.inl (Or.inl c)
    · exact Or.inr c
  refine ⟨G.pos, G.prof, G.reach, ?_, G.cut, G.tgt, ?_, ?_, ?_⟩
  · intro η a b c a0 ab j j1 jn
    rcases sp c with c | ⟨rfl, bL⟩
    · exact G.shift η a b c a0 ab j j1 jn
    · exact row_shift K F G a0 ab bL j1 jn
  · intro η b c b0
    rcases sp c with c | ⟨rfl, bL⟩
    · exact G.notgt η b c b0
    · exact row_two K F G b b0 bL _ le_self_add
  · intro η b p c b0
    rcases sp c with c | ⟨rfl, bL⟩
    · exact G.dead2 η b p c b0
    · exact row_two K F G b b0 bL _ le_rfl
  · intro η b p c b0
    rcases sp c with c | ⟨rfl, bL⟩
    · exact G.dead1 η b p c b0
    · refine ⟨fun r => ?_, row_in K F G e b⟩
      by_contra h
      exact row_out K F G p e (K.laws.between r le_self_add ((add_le_add_iff_left _).2 (Order.add_one_le_of_lt (not_le.1 h))))

end row

end LogicUnity.CrossRepo.RoadWalls3Levels
