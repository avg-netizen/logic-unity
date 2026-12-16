import LogicUnity.CrossRepo.Wilken2021Thm336Final
/-!
# W21 — The four-point configuration refutes `MuCrux`, `MtsReject` and `MtsLexMax`

W20 reduced the full Theorem 3.36 to any one of `MuCruxAll`, `MtsRejectAll`, `MtsLexMaxAll`.
This module shows that **each of the three is refuted by a single four-point configuration**:

`CruxConfig T c y u w`: epsilons `T < c < y < u` and `w ∈ M` with

* `u ≤ µ_c < w`, `w ≤ µ_y`, `w ≤ µ_u` (all `µ = muBase T`);
* `c`-localization of `y` is `(c, y)` (`locLen (baseΩ c) y = 1`);
* `y`-localization of `w` has length 2 (it is then `(y, u, w)`, by W16 `muEdgeLoc_holds`).

From these hypotheses alone (no ϑ-arithmetic) we derive, in Lean:

* `ts^y(w) = (u, w)` (`CruxConfig.tsMult_yw`), so `head ts^y(w) = u ≤ µ_c`;
* `mts_c(w) = (c, y, w)` (`CruxConfig.mts_cw`), and it is a µ-covering (`CruxConfig.cov`);
* `(c, u, w)` is a µ-covering from `c` to `w`, lexicographically **above** `mts_c(w)`;
* hence `¬ MuCrux T`, `¬ MtsReject T c w`, `¬ MtsLexMax T c w`, and the three `…All`
  statements fail (`CruxConfig.not_muCruxAll`, `…not_mtsRejectAll`, `…not_mtsLexMaxAll`).

Whether such a configuration exists is a question about the values of `µ` on concrete
ϑ-terms. `REPORT.md` (W21) gives an explicit candidate (base `T = 1`):
`y = ϑ^c(Ω₁·ϑ₁(Ω₂²·ω+1))`, `u = ϑ^y(Ω₁²·ω)`, `w = ω^{u·ω}`, and `c = ϑ(Ω₁·λ)` with
`ι_{1,c}(λ) = u`, so that `µ_c ∈ {u, u·ω}`. That existence claim is **not** verified in Lean.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021

/-- **The four-point configuration** against `MuCrux`/`MtsReject`/`MtsLexMax`. -/
structure CruxConfig (T c y u w : TSOrd) : Prop where
  ht : IsE1 T
  ec : IsEps c
  ey : IsEps y
  eu : IsEps u
  Tc : T < c
  cy : c < y
  yu : y < u
  uw : u < w
  mw : IsMultPrincipal w
  pw : IsAddPrincipal w
  wInf : w < infOp T
  u_le_c : u ≤ muBase T c
  c_lt_w : muBase T c < w
  w_le_y : w ≤ muBase T y
  w_le_u : w ≤ muBase T u
  locY : locLen (baseΩ c) y = 1
  locW : locLen (baseΩ y) w = 2

/-! ### Generic `tsMult` evaluation from localization data -/

/-- A trivial localization gives a trivial tracking sequence. -/
theorem tsMult_of_locLen_one {t a : TSOrd} (h : locLen (baseΩ t) a = 1) : tsMult t a = [a] := by
  have z : tsIndex t a = 0 := by
    unfold tsIndex
    rw [h, Nat.findGreatest_eq_iff]
    refine ⟨Nat.zero_le _, fun h0 => absurd rfl h0, fun n hn hn1 => ?_⟩
    have n1 : n = 1 := by omega
    subst n1
    rintro (k | ⟨k, _⟩) <;> omega
  rw [tsMult.eq_def]
  exact dif_neg fun k => k.1 z

/-- `tsIndex` is any index `i` covering `a` with no covering index above it. -/
theorem tsIndex_eq_of {t a : TSOrd} {i : ℕ} (hi : i < locLen (baseΩ t) a)
    (hm : a ≤ muBase t (loc (baseΩ t) a i))
    (hmax : ∀ j, i < j → j < locLen (baseΩ t) a → ¬ a ≤ muBase t (loc (baseΩ t) a j)) :
    tsIndex t a = i := by
  unfold tsIndex
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hi.le, fun _ => .inr ⟨hi, hm⟩, fun n hn hnl => ?_⟩
  rintro (k | ⟨k, km⟩)
  · omega
  · exact hmax n hn k km

/-- One step of `tsMult` at a known index. -/
theorem tsMult_at {t a : TSOrd} {i : ℕ} (hi : tsIndex t a = i) (h0 : i ≠ 0)
    (hlt : loc (baseΩ t) a i < a) :
    tsMult t a = tsMult t (loc (baseΩ t) a i) ++ [a] := by
  subst hi
  rw [tsMult.eq_def]
  exact dif_pos ⟨h0, hlt⟩

theorem tsMult_getLast (t a : TSOrd) : (tsMult t a).getLast? = some a := by
  rw [tsMult.eq_def]
  dsimp only
  split <;> simp

/-- A member of a localization list is a localization point at some index `≤ locLen`. -/
theorem locList_index {t a x : TSOrd} (h : x ∈ locList t a) :
    ∃ j, j ≤ locLen (baseΩ t) a ∧ loc (baseΩ t) a j = x := by
  obtain ⟨j, hj, e⟩ := List.mem_map.mp h
  exact ⟨j, Nat.le_of_lt_succ (List.mem_range.mp hj), e⟩

/-- If `x` lies in the `t`-localization of `a` and its own `t`-localization has length `k`,
then `x` is the `k`-th point of the `t`-localization of `a`. -/
theorem loc_eq_of_mem {t a x : TSOrd} (ht : IsE1 t) (ha : IsTheta0 (baseΩ t) a)
    (h : x ∈ locList t a) : loc (baseΩ t) a (locLen (baseΩ t) x) = x ∧
      locLen (baseΩ t) x ≤ locLen (baseΩ t) a := by
  obtain ⟨j, hj, rfl⟩ := locList_index h
  rw [(loc_loc (baseLadder ht) ha hj).1]
  exact ⟨rfl, hj⟩

namespace CruxConfig
variable {T c y u w : TSOrd} (C : CruxConfig T c y u w)
include C

theorem y_le_c : y ≤ muBase T c := C.yu.le.trans C.u_le_c
theorem cw : c < w := C.cy.trans (C.yu.trans C.uw)
theorem yw : y < w := C.yu.trans C.uw
theorem uInf : u < infOp T := C.uw.trans C.wInf
theorem yInf : y < infOp T := C.yu.trans C.uInf
theorem cInf : c < infOp T := C.cy.trans C.yInf
theorem Ty : T < y := C.Tc.trans C.cy

theorem infOp_y : infOp y = infOp T := infOp_of_between C.ht C.ey C.Ty C.yInf
theorem infOp_c : infOp c = infOp T := infOp_of_between C.ht C.ec C.Tc C.cInf

/-- `µ_u` does not depend on the base `y`. -/
theorem mu_u_y : muBase T u = muBase y u := muBase_between C.ht C.ey C.eu C.Ty C.yu C.uInf
theorem mu_u_c : muBase T u = muBase c u :=
  muBase_between C.ht C.ec C.eu C.Tc (C.cy.trans C.yu) C.uInf
theorem mu_y_c : muBase T y = muBase c y := muBase_between C.ht C.ec C.ey C.Tc C.cy C.yInf

theorem wTy : IsTheta0 (baseΩ y) w :=
  evalTheta (.inr C.ey) C.pw C.yw.le (by rw [C.infOp_y]; exact C.wInf)
theorem wTc : IsTheta0 (baseΩ c) w :=
  evalTheta (.inr C.ec) C.pw C.cw.le (by rw [C.infOp_c]; exact C.wInf)
theorem yTc : IsTheta0 (baseΩ c) y :=
  evalTheta (.inr C.ec) (epsP₁₉ C.ey) C.cy.le (by rw [C.infOp_c]; exact C.yInf)

/-- `u` is the first point of the `y`-localization `(y, u, w)` of `w`. -/
theorem loc_yw : loc (baseΩ y) w 1 = u ∧ locLen (baseΩ y) u = 1 := by
  have hy : IsE1 y := .inr C.ey
  have L := baseLadder hy
  have mem : u ∈ locList y w := muEdgeLoc_holds hy u w C.yu C.eu C.uw C.pw
    (by rw [C.infOp_y]; exact C.wInf) (by rw [← C.mu_u_y]; exact C.w_le_u)
  obtain ⟨j, hj, e⟩ := locList_index mem
  rw [C.locW] at hj
  have j0 : j ≠ 0 := by
    rintro rfl
    rw [loc_zero, baseΩ_zero] at e
    exact (ne_of_lt C.yu) e
  have j2 : j ≠ 2 := by
    rintro rfl
    rw [← C.locW, loc_locLen L C.wTy] at e
    exact (ne_of_lt C.uw) e.symm
  have j1 : j = 1 := by omega
  subst j1
  refine ⟨e, ?_⟩
  have k := (loc_loc L C.wTy (i := 1) (by rw [C.locW]; omega)).1
  rwa [e] at k

/-- **`ts^y(w) = (u, w)`**. -/
theorem tsMult_yw : tsMult y w = [u, w] := by
  obtain ⟨e1, lu⟩ := C.loc_yw
  have idx : tsIndex y w = 1 := tsIndex_eq_of (by rw [C.locW]; omega)
    (by rw [e1, ← C.mu_u_y]; exact C.w_le_u) (fun j h1 h2 => by rw [C.locW] at h2; omega)
  rw [tsMult_at idx one_ne_zero (by rw [e1]; exact C.uw), e1, tsMult_of_locLen_one lu]
  rfl

theorem tsBase_yw : tsBase y w = [u, w] := by
  rw [tsBase_mult (.inr C.ey) C.mw C.yw (by rw [C.infOp_y]; exact C.wInf), C.tsMult_yw]

/-- `y` is the first point of the `c`-localization of `w`. -/
theorem loc_cw : loc (baseΩ c) w 1 = y ∧ 1 < locLen (baseΩ c) w := by
  have hc : IsE1 c := .inr C.ec
  have mem : y ∈ locList c w := muEdgeLoc_holds hc y w C.cy C.ey C.yw C.pw
    (by rw [C.infOp_c]; exact C.wInf) (by rw [← C.mu_y_c]; exact C.w_le_y)
  obtain ⟨e, le⟩ := loc_eq_of_mem hc C.wTc mem
  rw [C.locY] at e le
  refine ⟨e, le.lt_of_ne fun h => ?_⟩
  rw [h, loc_locLen (baseLadder hc) C.wTc] at e
  exact (ne_of_lt C.yw) e.symm

/-- **`mts_c(w) = (c, y, w)`**: `c` does not cover `w`, `y` does. -/
theorem mts_cw : mts T c w = [c, y, w] := by
  have hc : IsE1 c := .inr C.ec
  obtain ⟨e1, l1⟩ := C.loc_cw
  have edge : MtsEdge T c w 1 := ⟨l1, by rw [e1]; exact C.yw, by rw [e1]; exact C.w_le_y⟩
  have ex : ∃ i, MtsEdge T c w i := ⟨1, edge⟩
  have f : Nat.find ex = 1 := by
    rw [Nat.find_eq_iff]
    refine ⟨edge, fun n hn => ?_⟩
    have n0 : n = 0 := by omega
    subst n0
    rintro ⟨_, _, k⟩
    rw [loc_zero, baseΩ_zero] at k
    exact absurd k (not_le.mpr C.c_lt_w)
  rw [mts.eq_def, dif_pos ex]
  simp only [f, e1]
  rw [mts_direct hc C.yTc C.cy C.y_le_c]
  rfl

theorem mem_cw : ∀ x ∈ [c, y, w], x ∈ locList c w := by
  have hc : IsE1 c := .inr C.ec
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), by rw [loc_zero, baseΩ_zero]⟩
  · exact List.mem_map.mpr ⟨1, List.mem_range.mpr (by have := C.loc_cw.2; omega), C.loc_cw.1⟩
  · exact List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.lt_succ_self _),
      loc_locLen (baseLadder hc) C.wTc⟩

/-- `mts_c(w)` is a µ-covering. -/
theorem cov : CovPath T c w (mts T c w) := by
  rw [C.mts_cw]
  have W : MuWalk T c w [c, y, w] := .step (.step .start C.cy C.y_le_c) C.yw C.w_le_y
  exact W.toCov (.inr C.ec) C.wTc C.mem_cw

/-- `(c, u, w)` is a µ-covering from `c` to `w`. -/
theorem cov_cuw : CovPath T c w [c, u, w] := by
  have hc : IsE1 c := .inr C.ec
  have W : MuWalk T c w [c, u, w] :=
    .step (.step .start (C.cy.trans C.yu) C.u_le_c) C.uw C.w_le_u
  refine W.toCov hc C.wTc ?_
  have mu : u ∈ locList c w := muEdgeLoc_holds hc u w (C.cy.trans C.yu) C.eu C.uw C.pw
    (by rw [C.infOp_c]; exact C.wInf) (by rw [← C.mu_u_c]; exact C.w_le_u)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact C.mem_cw x (by simp)
  · exact mu
  · exact C.mem_cw x (by simp)

/-! ### The refutations -/

/-- **`MuCrux T` fails.** -/
theorem not_muCrux : ¬ MuCrux T := by
  intro H
  have hd : (tsBase y w).headD 0 ≤ muBase T c := by rw [C.tsBase_yw]; exact C.u_le_c
  exact absurd (H c y w C.ec C.ey C.Tc C.cy C.yw C.wInf C.pw C.y_le_c C.w_le_y hd)
    (not_le.mpr C.c_lt_w)

/-- **`MtsReject T c w` fails**: `y` follows `c` in `mts_c(w)`, but `head ts^y(w) = u ≤ µ_c`. -/
theorem not_mtsReject : ¬ MtsReject T c w := by
  intro H
  have k := H [] c y [w] (by rw [C.mts_cw]; rfl) (by simp)
  rw [C.tsMult_yw] at k
  exact absurd C.u_le_c (not_le.mpr k)

/-- **`MtsLexMax T c w` fails**: `(c, u, w) >lex (c, y, w) = mts_c(w)`. -/
theorem not_mtsLexMax : ¬ MtsLexMax T c w := by
  intro H
  have up : SeqLexLT (mts T c w) [c, u, w] := by
    rw [C.mts_cw]; exact List.Lex.cons (List.Lex.rel C.yu)
  rcases H _ C.cov_cuw with e | e
  · rw [e] at up; exact SeqLexLT.irrefl _ up
  · exact SeqLexLT.irrefl _ (SeqLexLT.trans e up)

theorem not_muCruxAll : ¬ MuCruxAll := fun H => C.not_muCrux (H T C.ht)

theorem not_mtsRejectAll : ¬ MtsRejectAll := fun H =>
  C.not_mtsReject (H T c w C.ht C.ec C.Tc C.cw C.mw C.pw C.wInf C.cov)

theorem not_mtsLexMaxAll : ¬ MtsLexMaxAll := fun H =>
  C.not_mtsLexMax (H T c w C.ht C.ec C.Tc C.cw C.mw C.pw C.wInf C.cov)

end CruxConfig

/-- **Sharpness of W20's reduction.** Each of the three sufficient conditions for Theorem 3.36
fails as soon as one four-point configuration exists. -/
theorem crux_hypotheses_fail_of_config (h : ∃ T c y u w, CruxConfig T c y u w) :
    ¬ MuCruxAll ∧ ¬ MtsRejectAll ∧ ¬ MtsLexMaxAll := by
  obtain ⟨T, c, y, u, w, C⟩ := h
  exact ⟨C.not_muCruxAll, C.not_mtsRejectAll, C.not_mtsLexMaxAll⟩

#print axioms tsMult_of_locLen_one
#print axioms tsIndex_eq_of
#print axioms tsMult_at
#print axioms tsMult_getLast
#print axioms locList_index
#print axioms loc_eq_of_mem
#print axioms CruxConfig.y_le_c
#print axioms CruxConfig.cw
#print axioms CruxConfig.yw
#print axioms CruxConfig.uInf
#print axioms CruxConfig.yInf
#print axioms CruxConfig.cInf
#print axioms CruxConfig.Ty
#print axioms CruxConfig.infOp_y
#print axioms CruxConfig.infOp_c
#print axioms CruxConfig.mu_u_y
#print axioms CruxConfig.mu_u_c
#print axioms CruxConfig.mu_y_c
#print axioms CruxConfig.wTy
#print axioms CruxConfig.wTc
#print axioms CruxConfig.yTc
#print axioms CruxConfig.loc_yw
#print axioms CruxConfig.tsMult_yw
#print axioms CruxConfig.tsBase_yw
#print axioms CruxConfig.loc_cw
#print axioms CruxConfig.mts_cw
#print axioms CruxConfig.mem_cw
#print axioms CruxConfig.cov
#print axioms CruxConfig.cov_cuw
#print axioms CruxConfig.not_muCrux
#print axioms CruxConfig.not_mtsReject
#print axioms CruxConfig.not_mtsLexMax
#print axioms CruxConfig.not_muCruxAll
#print axioms CruxConfig.not_mtsRejectAll
#print axioms CruxConfig.not_mtsLexMaxAll
#print axioms crux_hypotheses_fail_of_config
end LogicUnity.CrossRepo.Wilken2021
