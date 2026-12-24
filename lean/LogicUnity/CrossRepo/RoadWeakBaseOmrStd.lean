import LogicUnity.CrossRepo.RoadWeakBaseOmrIso
import LogicUnity.CrossRepo.RoadWeakBaseNamStd

/-!
# WEAK BASE: on ℕ the level with ω·ξ over ω + Y is the level `rep (ω · ·)`

Y = (D, L) is a well-order on a set of natural numbers, φ its rank function and κ its order type (`Std.Rk`). The world is ω^(ω + κ).

* `rks φ`: the rank function of ω + Y; `sum_rk`: its order type is ω + κ.
* `sh_true`: x = ω·z for names iff it holds for the values.
* **`closedM_true`**: an increasing tuple is closed (`ClosedM`) iff its set of values is `ClS (ω · ·)`.
* `iso_core`: for increasing tuples of the same length in two worlds, `IsoS` says that the three relations agree place by place. `iso_len`: tuples with isomorphic sets of values have the same length.
* **`isoM_true`, `isoB_true`**: two closed tuples, in two worlds, have a common datum iff their sets of values satisfy `IsoS`, for ω·ξ and for ξ ↦ β + ξ. **`copM_true`**: so `CopM` is "copies of one pattern of `rep (ω · ·)`" (by `rep_iso`).
-/

namespace LogicUnity.CrossRepo.WeakBase.Omr
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Omc LogicUnity.CrossRepo.WeakBase.Std Ordinal Set

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The rank function of ω + Y -/

open Classical in
/-- The rank of (0, n) is n, the rank of (1, u) is ω + φ(u). -/
noncomputable def rks (φ : ℕ → Ordinal.{0}) (e : ℕ) : Ordinal.{0} := if (WeakBase.fst (𝔐 := standard) e : ℕ) = (0 : standard.N) then Nat.cast (R := Ordinal.{0}) (show ℕ from WeakBase.snd (𝔐 := standard) e) else ω + φ (WeakBase.snd (𝔐 := standard) e)

theorem rks0 (φ : ℕ → Ordinal.{0}) (n : ℕ) : rks φ (RCA0.pair (𝔐 := standard) (0 : standard.N) n) = (n : Ordinal.{0}) := by
  unfold rks; rw [fst_pair, snd_pair, if_pos rfl]
theorem rks1 (φ : ℕ → Ordinal.{0}) (u : ℕ) : rks φ (RCA0.pair (𝔐 := standard) (1 : standard.N) u) = ω + φ u := by
  unfold rks; rw [fst_pair, snd_pair, if_neg fun h => ne01 (𝔐 := standard) h.symm]

theorem sum_rk {D L : Set ℕ} {φ : ℕ → Ordinal.{0}} {κ : Ordinal.{0}} (R : Rk D L φ κ) : Rk (FD (𝔐 := standard) D) (FL (𝔐 := standard) L) (rks φ) (ω + κ) where
  lt a b ha hb := by
    rcases fd_cases (𝔐 := standard) ha with ⟨n, rfl⟩ | ⟨u, hu, rfl⟩ <;> rcases fd_cases (𝔐 := standard) hb with ⟨m, rfl⟩ | ⟨v, hv, rfl⟩
    · rw [rks0, rks0]; exact (fl00 (𝔐 := standard)).trans Nat.cast_lt.symm
    · rw [rks0, rks1]; exact iff_of_true (fl01 (𝔐 := standard)) ((natCast_lt_omega0 _).trans_le le_self_add)
    · rw [rks1, rks0]; exact iff_of_false (fl10 (𝔐 := standard)) (not_lt.mpr ((natCast_lt_omega0 _).le.trans le_self_add))
    · rw [rks1, rks1, add_lt_add_iff_left]; exact (fl11 (𝔐 := standard)).trans (R.lt u v hu hv)
  on o := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases fd_cases (𝔐 := standard) ha with ⟨n, rfl⟩ | ⟨u, hu, rfl⟩
      · rw [rks0]; exact (natCast_lt_omega0 _).trans_le le_self_add
      · rw [rks1, add_lt_add_iff_left]; exact (R.on _).mp ⟨u, hu, rfl⟩
    · intro h
      rcases lt_or_ge o ω with q | q
      · obtain ⟨n, rfl⟩ := lt_omega0.mp q; exact ⟨_, fd0 (𝔐 := standard) n, rks0 φ n⟩
      · obtain ⟨o', rfl⟩ := exists_add_of_le q
        obtain ⟨u, hu, rfl⟩ := (R.on o').mpr ((add_lt_add_iff_left _).mp h)
        exact ⟨_, fd1 (𝔐 := standard) hu, rks1 φ u⟩

/-! ### The map -/

section
variable {D L : Set ℕ} {φ : ℕ → Ordinal.{0}} {κ : Ordinal.{0}} (l : Lin (𝔐 := standard) D L) (R : Rk D L φ κ)
include l R

/-- **On ℕ the relation x = ω·z of names is the relation of the values.** -/
theorem sh_true {z x : ℕ} (hz : z ∈ Pw (𝔐 := standard) (FD D) (FL L)) (hx : x ∈ Pw (𝔐 := standard) (FD D) (FL L)) : ShR (𝔐 := standard) z x ↔ ω * ev (rks φ) z = ev (rks φ) x := by
  have s := sum_lin l; have Q := sum_rk R
  obtain ⟨F, f, M, hf⟩ := mul_map l
  have e := mul_true s Q M z hz
  constructor
  · intro h
    obtain rfl : f.val z = x := (sf_PI (𝔐 := standard) L 1).eq (hf z hz) h rfl
    exact e.symm
  · intro h
    obtain rfl : f.val z = x := ev_inj s Q (M.into z hz) hx (e.trans h)
    exact hf z hz

/-- **`ClosedM` is `ClS (ω · ·)`**: an increasing tuple of names over ω + Y is closed iff the set of its values is a closed set of the level. -/
theorem closedM_true {y : ℕ} (hy : Tup (𝔐 := standard) (Pw (FD D) (FL L)) (LexL (FL L)) (ln y) y) : ClosedM (𝔐 := standard) D L y ↔ MainBenchMrp.ClS (fun x => ω * x) (vs (rks φ) (ω + κ) y) := by
  have s := sum_lin l; have Q := sum_rk R
  have W (p : ℕ) (hp : p < ln y) : en y p ∈ Pw (𝔐 := standard) (FD D) (FL L) := hy.dom p hp
  refine (and_congr_left' (closedB_true s Q (pw_nil (𝔐 := standard)) hy)).trans ⟨fun ⟨⟨h1, h2, _⟩, h⟩ => ⟨h1, h2, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2, ?_⟩, fun z hz q hq S => ?_⟩⟩
  · rintro x y' e ⟨q, hq, ey⟩
    obtain ⟨z, hz, ez⟩ := ev_onto s Q x.2
    obtain ⟨r, hr, e'⟩ := h z hz q hq ((sh_true l R hz (W q hq)).mpr (by rw [ez, ey]; exact e))
    exact ⟨r, hr, (congrArg (ev (rks φ)) e').trans ez⟩
  · intro x y' e hq
    have e : ev (rks φ) (0 : standard.N) + (x : Ordinal.{0}) = y' := e
    rw [ev_zero s Q (len_zero (𝔐 := standard)), zero_add] at e
    rwa [show x = y' from Subtype.ext e]
  · obtain ⟨r, hr, e⟩ := h3 (pt s Q hz) (pt s Q (W q hq)) ((sh_true l R hz (W q hq)).mp S) ⟨q, hq, rfl⟩
    exact ⟨r, hr, ev_inj s Q (W r hr) hz e⟩
end

/-! ### Two worlds -/

section
variable {D L D' L' : Set ℕ} {φ φ' : ℕ → Ordinal.{0}} {κ κ' : Ordinal.{0}} (l : Lin (𝔐 := standard) D L) (R : Rk D L φ κ) (l' : Lin (𝔐 := standard) D' L') (R' : Rk D' L' φ' κ')
include l R l' R'

/-- Tuples with isomorphic sets of values have the same length. -/
theorem iso_len {S : Ordinal.{0} → Ordinal.{0}} {y c : ℕ} (hy : Tup (𝔐 := standard) (Pw D L) (LexL L) (ln y) y) (hc : Tup (𝔐 := standard) (Pw D' L') (LexL L') (ln c) c) (h : MainBenchMrp.IsoS S (vs φ κ y) (vs φ' κ' c)) : ln c = ln y := by
  obtain ⟨f, -⟩ := h
  obtain ⟨a, -⟩ := enum l R rfl hy
  obtain ⟨b, -⟩ := enum l' R' rfl hc
  exact (Fin.equiv_iff_eq.mp ⟨(a.trans (f.trans b.symm)).toEquiv⟩).symm

/-- **`IsoS` place by place.** -/
theorem iso_core {S : Ordinal.{0} → Ordinal.{0}} {y c : ℕ} (hy : Tup (𝔐 := standard) (Pw D L) (LexL L) (ln y) y) (hc : Tup (𝔐 := standard) (Pw D' L') (LexL L') (ln c) c) (e : ln c = ln y) :
    MainBenchMrp.IsoS S (vs φ κ y) (vs φ' κ' c) ↔
      (∀ p < ln y, ∀ p' < ln y, ∀ q < ln y, ∀ q' < ln y, p ≤ p' → q ≤ q' → (EasR (𝔐 := standard) D L (en y p) (en y p') (en y q) (en y q') ↔ EasR (𝔐 := standard) D' L' (en c p) (en c p') (en c q) (en c q'))) ∧
      (∀ p < ln y, ∀ q < ln y, p < q → (TigR (𝔐 := standard) D L (en y p) (en y q) ↔ TigR (𝔐 := standard) D' L' (en c p) (en c q))) ∧
      ∀ p < ln y, ∀ q < ln y, (S (ev φ (en y p)) = ev φ (en y q) ↔ S (ev φ' (en c p)) = ev φ' (en c q)) := by
  have W (p : ℕ) (hp : p < ln y) : en y p ∈ Pw (𝔐 := standard) D L := hy.dom p hp
  have V (p : ℕ) (hp : p < ln y) : en c p ∈ Pw (𝔐 := standard) D' L' := hc.dom p (show p < ln c from e.symm ▸ hp)
  obtain ⟨eY, y1⟩ := enum l R rfl hy
  obtain ⟨eC, c1⟩ := enum l' R' e hc
  have py (i : Fin (ln y)) : (eY i).1 = pt l R (W i i.2) := Subtype.ext (y1 i)
  have pc (i : Fin (ln y)) : (eC i).1 = pt l' R' (V i i.2) := Subtype.ext (c1 i)
  have le {i j : Fin (ln y)} (h : i ≤ j) : ev φ (en y i) ≤ ev φ (en y j) := by have := eY.monotone h; rw [← y1, ← y1]; exact this
  have le' {i j : Fin (ln y)} (h : i ≤ j) : ev φ' (en c i) ≤ ev φ' (en c j) := by have := eC.monotone h; rw [← c1, ← c1]; exact this
  have E (i i' j j' : Fin (ln y)) (h : i ≤ i') (k : j ≤ j') : (EasR (𝔐 := standard) D L (en y i) (en y i') (en y j) (en y j') ↔ EasR (𝔐 := standard) D' L' (en c i) (en c i') (en c j) (en c j')) ↔
      (MainBenchMrp.Easier (eY i).1 (eY i').1 (eY j).1 (eY j').1 ↔ MainBenchMrp.Easier (eC i).1 (eC i').1 (eC j).1 (eC j').1) := by
    rw [py, py, py, py, pc, pc, pc, pc, eas_true l R (W i i.2) (W i' i'.2) (W j j.2) (W j' j'.2) (le h) (le k), eas_true l' R' (V i i.2) (V i' i'.2) (V j j.2) (V j' j'.2) (le' h) (le' k)]
  have T (i j : Fin (ln y)) : (TigR (𝔐 := standard) D L (en y i) (en y j) ↔ TigR (𝔐 := standard) D' L' (en c i) (en c j)) ↔ (MainBenchMrp.Tight (eY i).1 (eY j).1 ↔ MainBenchMrp.Tight (eC i).1 (eC j).1) := by
    rw [py, py, pc, pc, tig_true l R (W i i.2) (W j j.2), tig_true l' R' (V i i.2) (V j j.2)]
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, h3⟩
    have g (i : Fin (ln y)) : f (eY i) = eC i := by
      have : eY.trans f = eC := Subsingleton.elim _ _
      rw [← this]; rfl
    refine ⟨fun p hp p' hp' q hq q' hq' a b => ?_, fun p hp q hq a => ?_, fun p hp q hq => ?_⟩
    · refine (E ⟨p, hp⟩ ⟨p', hp'⟩ ⟨q, hq⟩ ⟨q', hq'⟩ a b).mpr ?_
      have := h1 _ _ _ _ (eY.monotone (show (⟨p, hp⟩ : Fin (ln y)) ≤ ⟨p', hp'⟩ from a)) (eY.monotone (show (⟨q, hq⟩ : Fin (ln y)) ≤ ⟨q', hq'⟩ from b)); rwa [g, g, g, g] at this
    · refine (T ⟨p, hp⟩ ⟨q, hq⟩).mpr ?_
      have := h2 _ _ (eY.strictMono (show (⟨p, hp⟩ : Fin (ln y)) < ⟨q, hq⟩ from a)); rwa [g, g] at this
    · have := h3 (eY ⟨p, hp⟩) (eY ⟨q, hq⟩)
      rwa [g, g, y1, y1, c1, c1] at this
  · rintro ⟨h1, h2, h3⟩
    have g (i : Fin (ln y)) : (eY.symm.trans eC) (eY i) = eC i := by simp
    refine ⟨eY.symm.trans eC, ⟨fun x x' z z' hx hz => ?_, fun x z hx => ?_⟩, fun x z => ?_⟩
    · obtain ⟨i, rfl⟩ := eY.surjective x; obtain ⟨i', rfl⟩ := eY.surjective x'; obtain ⟨j, rfl⟩ := eY.surjective z; obtain ⟨j', rfl⟩ := eY.surjective z'
      rw [g, g, g, g]
      exact (E i i' j j' (eY.le_iff_le.mp hx) (eY.le_iff_le.mp hz)).mp (h1 i i.2 i' i'.2 j j.2 j' j'.2 (eY.le_iff_le.mp hx) (eY.le_iff_le.mp hz))
    · obtain ⟨i, rfl⟩ := eY.surjective x; obtain ⟨j, rfl⟩ := eY.surjective z
      rw [g, g]; exact (T i j).mp (h2 i i.2 j j.2 (eY.lt_iff_lt.mp hx))
    · obtain ⟨i, rfl⟩ := eY.surjective x; obtain ⟨j, rfl⟩ := eY.surjective z
      rw [g, g, y1, y1, c1, c1]; exact h3 i i.2 j j.2

/-- **For ξ ↦ β + ξ on ℕ: a common datum of closed tuples in two worlds is `IsoS (β + ·)`.** β has the name B in the first world and B′ in the second. -/
theorem isoB_true {B B' y c : ℕ} (hB : B ∈ Pw (𝔐 := standard) D L) (hB' : B' ∈ Pw (𝔐 := standard) D' L') (β : ev φ' B' = ev φ B) (hy : ClosedB (𝔐 := standard) D L B y) (hc : ClosedB (𝔐 := standard) D' L' B' c) :
    (∃ P, DatB (𝔐 := standard) D L B P y ∧ DatB (𝔐 := standard) D' L' B' P c) ↔ MainBenchMrp.IsoS (fun x => ev φ B + x) (vs φ κ y) (vs φ' κ' c) := by
  have W (p : ℕ) (hp : p < ln y) : en y p ∈ Pw (𝔐 := standard) D L := hy.tup.dom p hp
  have key (e : ln c = ln y) (p : ℕ) (hp : p < ln y) (q : ℕ) (hq : q < ln y) : (AddR (𝔐 := standard) L B (en y p) (en y q) ↔ AddR (𝔐 := standard) L' B' (en c p) (en c q)) ↔ (ev φ B + ev φ (en y p) = ev φ (en y q) ↔ ev φ B + ev φ' (en c p) = ev φ' (en c q)) := by
    have V (p : ℕ) (hp : p < ln y) : en c p ∈ Pw (𝔐 := standard) D' L' := hc.tup.dom p (show p < ln c from e.symm ▸ hp)
    rw [ev_add l R hB (W p hp) (W q hq), ev_add l' R' hB' (V p hp) (V q hq), β]
    exact iff_congr eq_comm eq_comm
  constructor
  · rintro ⟨P, d, d'⟩
    have S := (dat_sam (𝔐 := standard) d).mp d'
    have e : ln c = ln y := S.len
    exact (iso_core l R l' R' hy.tup hc.tup e).mpr ⟨fun p hp p' hp' q hq q' hq' a b => S.eas p hp p' hp' q hq q' hq' ((le_std _ _).mpr a) ((le_std _ _).mpr b), S.tig, fun p hp q hq => (key e p hp q hq).mp (S.map p hp q hq)⟩
  · intro i
    have e := iso_len l R l' R' hy.tup hc.tup i
    obtain ⟨h1, h2, h3⟩ := (iso_core l R l' R' hy.tup hc.tup e).mp i
    obtain ⟨h, i1, i2, i3⟩ := idn_ex (𝔐 := standard) (ln y)
    refine (isoB_iff (𝔐 := standard) l hB hy hc).mpr ⟨h, idn_iso (𝔐 := standard) e ⟨i1, i2, i3⟩, ⟨fun p hp p' hp' q hq q' hq' a b => ?_, fun p hp q hq => ?_⟩, fun p hp q hq => ?_⟩
    · rw [i3 p hp, i3 p' hp', i3 q hq, i3 q' hq']; exact h1 p hp p' hp' q hq q' hq' ((le_std _ _).mp a) ((le_std _ _).mp b)
    · rw [i3 p hp, i3 q hq]; exact h2 p hp q hq
    · rw [i3 p hp, i3 q hq]; exact (key e p hp q hq).mpr (h3 p hp q hq)

/-- **For ω·ξ on ℕ: a common datum of closed tuples over ω + Y and ω + Y′ is `IsoS (ω · ·)`.** -/
theorem isoM_true {y c : ℕ} (hy : ClosedM (𝔐 := standard) D L y) (hc : ClosedM (𝔐 := standard) D' L' c) :
    (∃ P, DatM (𝔐 := standard) D L P y ∧ DatM (𝔐 := standard) D' L' P c) ↔ MainBenchMrp.IsoS (fun x => ω * x) (vs (rks φ) (ω + κ) y) (vs (rks φ') (ω + κ') c) := by
  have s := sum_lin l; have Q := sum_rk R; have s' := sum_lin l'; have Q' := sum_rk R'
  have W (p : ℕ) (hp : p < ln y) : en y p ∈ Pw (𝔐 := standard) (FD D) (FL L) := hy.1.tup.dom p hp
  have key (e : ln c = ln y) (p : ℕ) (hp : p < ln y) (q : ℕ) (hq : q < ln y) : (ShR (𝔐 := standard) (en y p) (en y q) ↔ ShR (𝔐 := standard) (en c p) (en c q)) ↔ (ω * ev (rks φ) (en y p) = ev (rks φ) (en y q) ↔ ω * ev (rks φ') (en c p) = ev (rks φ') (en c q)) := by
    have V (p : ℕ) (hp : p < ln y) : en c p ∈ Pw (𝔐 := standard) (FD D') (FL L') := hc.1.tup.dom p (show p < ln c from e.symm ▸ hp)
    rw [sh_true l R (W p hp) (W q hq), sh_true l' R' (V p hp) (V q hq)]
  constructor
  · rintro ⟨P, d, d'⟩
    obtain ⟨S, m, -⟩ := (datM_sam (𝔐 := standard) d).mp d'
    have e : ln c = ln y := S.len
    exact (iso_core s Q s' Q' hy.1.tup hc.1.tup e).mpr ⟨fun p hp p' hp' q hq q' hq' a b => S.eas p hp p' hp' q hq q' hq' ((le_std _ _).mpr a) ((le_std _ _).mpr b), S.tig, fun p hp q hq => (key e p hp q hq).mp (m p hp q hq)⟩
  · intro i
    have e := iso_len s Q s' Q' hy.1.tup hc.1.tup i
    obtain ⟨h1, h2, h3⟩ := (iso_core s Q s' Q' hy.1.tup hc.1.tup e).mp i
    obtain ⟨h, i1, i2, i3⟩ := idn_ex (𝔐 := standard) (ln y)
    refine (isoM_iff (𝔐 := standard) l l' hy hc).mpr ⟨h, idn_iso (𝔐 := standard) e ⟨i1, i2, i3⟩, ⟨fun p hp p' hp' q hq q' hq' a b => ?_, fun p hp q hq => ?_⟩, fun p hp q hq => ?_⟩
    · rw [i3 p hp, i3 p' hp', i3 q hq, i3 q' hq']; exact h1 p hp p' hp' q hq q' hq' ((le_std _ _).mp a) ((le_std _ _).mp b)
    · rw [i3 p hp, i3 q hq]; exact h2 p hp q hq
    · rw [i3 p hp, i3 q hq]; exact (key e p hp q hq).mpr (h3 p hp q hq)
end

/-- **`CopM` is "copies of one pattern of `rep (ω · ·)`"**, for closed tuples over ω + Y. -/
theorem copM_true {D L : Set ℕ} {φ : ℕ → Ordinal.{0}} {κ : Ordinal.{0}} (l : Lin (𝔐 := standard) D L) (R : Rk D L φ κ) {y c : ℕ} (hy : ClosedM (𝔐 := standard) D L y) (hc : ClosedM (𝔐 := standard) D L c) :
    CopM (𝔐 := standard) D L y c ↔ MainBenchMrp.IsoS (fun x => ω * x) (vs (rks φ) (ω + κ) y) (vs (rks φ) (ω + κ) c) := by
  rw [← isoM_true l R l R hy hc]
  constructor
  · intro h
    obtain ⟨P, d⟩ := datM_ex (𝔐 := standard) l hy.1.tup.dom
    exact ⟨P, d, (datM_iff (𝔐 := standard) d hc.1.tup).mpr h⟩
  · rintro ⟨P, d, d'⟩; exact (datM_iff (𝔐 := standard) d hc.1.tup).mp d'

end LogicUnity.CrossRepo.WeakBase.Omr
