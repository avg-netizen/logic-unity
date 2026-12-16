import LogicUnity.CrossRepo.Wilken2021Thm336UncondCrux
/-!
# W21 — The four-point configuration makes `o` non-injective on `TS`

Over base `1`, suppose `CruxConfig 1 c y u w` holds, and in addition:

* the `c`-localization of `u` is `(c, y, u)` (`locLen (baseΩ c) u = 2`);
* the `u`-localization of `w` is `(u, w)` (`locLen (baseΩ u) w = 1`);
* `c` is the last proper point of the `1`-localization of `y`.

Then `(c, u, w)` and `(y, u, w)` are both in `TS`. Def. 3.35 case 4 sends both to the
**same** auxiliary sequence:

* for `(c, u, w)`: the pivot is `ts^c(u) = (y, u)`, `γ = y`, and
  `h_w((c)⌢y) = (c)⌢sk_w(y)`, since `mts_y(w) = (y, w)`;
* for `(y, u, w)`: the pivot is `ts(y) = ts(c)⌢(y)`, `γ = c`, and
  `h_w(c) = (c)⌢sk_w(y)`, since `mts_c(w) = (c, y, w)`.

Hence `o(c, u, w) = o(y, u, w)` (`EvalConfig.evalO_eq`), although `(c, u, w) <lex (y, u, w)`.
So Theorem 3.36(2) and (3) both fail (`EvalConfig.thm_3_36_2_fails`,
`EvalConfig.thm_3_36_3_fails`). This holds whatever `evalO` returns, including on
non-terminating sequences.

Existence of such a configuration is **not** proved here; see `REPORT.md` (W21).
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021

/-- The configuration of `Wilken2021Thm336UncondCrux` over base `1`, with the localization
data that Def. 3.35 reads off. -/
structure EvalConfig (c y u w : TSOrd) : Prop where
  crux : CruxConfig 1 c y u w
  locU : locLen (baseΩ c) u = 2
  locUW : locLen (baseΩ u) w = 1
  locC : loc (baseΩ 1) y (locLen (baseΩ 1) y - 1) = c

theorem base_one_seg : max (upsilon ((0 : TSOrd) + ((0 : ℕ) : TSOrd))) 1 = 1 := by
  simp [upsilon_zero]

theorem evalBase_one_of {x : TSOrd} (h1 : 1 < x) (h2 : x < infOp 1) : evalBase x = 1 := by
  have k := evalBase_of_between (l := 0) (m := 0) (Or.inl rfl) (by rw [base_one_seg]; exact h1)
    (by rw [base_one_seg]; exact h2)
  rwa [base_one_seg] at k

theorem ne_evalRoot_of {x : TSOrd} (h1 : 1 < x) (h2 : x < infOp 1) : x ≠ evalRoot x := by
  rw [evalRoot_of_between (l := 0) (m := 0) (Or.inl rfl) (by rw [base_one_seg]; exact h1)
    (by rw [base_one_seg]; exact h2)]
  simp only [Nat.cast_zero, add_zero, upsilon_zero]
  exact (zero_lt_one.trans h1).ne'

theorem segmentMu_one_of {x : TSOrd} (h1 : 1 < x) (h2 : x < infOp 1) :
    segmentMu x = muBase 1 x := by
  have k := segmentMu_interior (l := 0) (m := 0) (Or.inl rfl) (by rw [base_one_seg]; exact h1)
    (by rw [base_one_seg]; exact h2)
  rwa [base_one_seg] at k

namespace EvalConfig
variable {c y u w : TSOrd} (E : EvalConfig c y u w)
include E

theorem one_c : 1 < c := E.crux.Tc
theorem one_y : 1 < y := E.one_c.trans E.crux.cy
theorem one_u : 1 < u := E.one_y.trans E.crux.yu
theorem one_w : 1 < w := E.one_u.trans E.crux.uw
theorem u_le_y : u ≤ muBase 1 y := E.crux.uw.le.trans E.crux.w_le_y

theorem mnfHead_w : mnfHead w = w := by
  rw [mnfHead, mnf_single E.crux.mw E.crux.pw]; rfl

theorem mnf_len_w : (mnfFactors w).length = 1 := by
  rw [mnf_single E.crux.mw E.crux.pw]; rfl

/-! ### The tracking sequences Def. 3.35 reads off -/

/-- `ts(y) = ts(c)⌢(y)`. -/
theorem tsBase_1y : tsBase 1 y = tsMult 1 c ++ [y] := by
  have h1 : IsE1 (1 : TSOrd) := .inl rfl
  have L := baseLadder h1
  have hyT : IsTheta0 (baseΩ 1) y :=
    evalTheta h1 (epsP₁₉ E.crux.ey) E.one_y.le E.crux.yInf
  have b0 : baseΩ 1 0 = 1 := baseΩ_zero 1
  have n1 := one_le_locLen L hyT (by rw [b0]; exact E.one_y)
  have n0 : locLen (baseΩ 1) y - 1 ≠ 0 := by
    intro h
    have k := E.locC
    rw [h, loc_zero, b0] at k
    exact (ne_of_lt E.one_c) k
  have idx : tsIndex 1 y = locLen (baseΩ 1) y - 1 :=
    tsIndex_eq_of (by omega) (by rw [E.locC]; exact E.crux.y_le_c) (fun j h1 h2 => by omega)
  rw [tsBase_mult h1 (epsMult₁₉ E.crux.ey) E.one_y E.crux.yInf,
    tsMult_at idx n0 (by rw [E.locC]; exact E.crux.cy), E.locC]

/-- `ts^c(u) = (y, u)`. -/
theorem tsBase_cu : tsBase c u = [y, u] := by
  have hc : IsE1 c := .inr E.crux.ec
  have uc : u < infOp c := by rw [E.crux.infOp_c]; exact E.crux.uInf
  have uT : IsTheta0 (baseΩ c) u := evalTheta hc (epsP₁₉ E.crux.eu) (E.crux.cy.trans E.crux.yu).le uc
  have mem : y ∈ locList c u := muEdgeLoc_holds hc y u E.crux.cy E.crux.ey E.crux.yu
    (epsP₁₉ E.crux.eu) uc (by rw [← E.crux.mu_y_c]; exact E.u_le_y)
  have e1 := (loc_eq_of_mem hc uT mem).1
  rw [E.crux.locY] at e1
  have idx : tsIndex c u = 1 := tsIndex_eq_of (by rw [E.locU]; omega)
    (by rw [e1, ← E.crux.mu_y_c]; exact E.u_le_y) (fun j h1 h2 => by rw [E.locU] at h2; omega)
  rw [tsBase_mult hc (epsMult₁₉ E.crux.eu) (E.crux.cy.trans E.crux.yu) uc,
    tsMult_at idx one_ne_zero (by rw [e1]; exact E.crux.yu), e1,
    tsMult_of_locLen_one E.crux.locY]
  rfl

/-- `ts^y(u) = (u)`. -/
theorem tsBase_yu : tsBase y u = [u] := by
  rw [tsBase_mult (.inr E.crux.ey) (epsMult₁₉ E.crux.eu) E.crux.yu
    (by rw [E.crux.infOp_y]; exact E.crux.uInf), tsMult_of_locLen_one E.crux.loc_yw.2]

/-- `ts^u(w) = (w)`. -/
theorem tsBase_uw : tsBase u w = [w] := by
  have iu : infOp u = infOp 1 :=
    infOp_of_between (.inl rfl) E.crux.eu E.one_u E.crux.uInf
  rw [tsBase_mult (.inr E.crux.eu) E.crux.mw E.crux.uw (by rw [iu]; exact E.crux.wInf),
    tsMult_of_locLen_one E.locUW]

/-- `mts_y(w) = (y, w)`. -/
theorem mts_yw : mts 1 y w = [y, w] :=
  mts_direct (.inr E.crux.ey) E.crux.wTy E.crux.yw E.crux.w_le_y

/-! ### Def. 3.35 case 4 on both sequences -/

theorem not_c2 {a : TSOrd} (au : a = u) (p : List TSOrd) : ¬ EvalC2 (p ++ [a]) w := by
  subst au
  rintro ⟨_, k⟩
  rw [E.mnfHead_w, evalPrev, List.getLast?_concat] at k
  exact absurd k (not_le.mpr E.crux.uw)

theorem not_c3 (p : List TSOrd) : ¬ EvalC3 p w := by
  rintro ⟨_, _, k, _⟩
  rw [E.mnf_len_w] at k
  exact lt_irrefl _ k

theorem finalBlock {a : TSOrd} (au : a = u) (p : List TSOrd) :
    evalFinalBlock (p ++ [a]) w = [w] := by
  subst au
  have ep : evalPrev (p ++ [a]) w = a := by rw [evalPrev, List.getLast?_concat]; rfl
  have k : ¬ w ≤ evalPrev (p ++ [a]) w := by rw [ep]; exact not_le.mpr E.crux.uw
  rw [evalFinalBlock, if_neg k, if_neg (E.not_c3 _), E.mnfHead_w, ep, E.tsBase_uw]

theorem fourth_cuw : evalFourth [c, u] w = some (c :: sk w y) := by
  have rc : c ≠ evalRoot c := ne_evalRoot_of E.one_c E.crux.cInf
  have fb := E.finalBlock rfl [c]
  have bc : evalBase c = 1 := evalBase_one_of E.one_c E.crux.cInf
  have by1 : evalBase y = 1 := evalBase_one_of E.one_y E.crux.yInf
  have blocks : evalBlocks [c, u] w =
      [([], tsBase 1 c), ([c], [y, u]), ([c, u], [w])] := by
    have e := evalBlocks_seg (l := 0) (Or.inl rfl) 0 [c, u] w (by simpa using rc)
    simp only [segPrefix, List.nil_append] at e
    rw [e]
    simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.nil_append, List.map_cons, List.map_nil, List.cons_append]
    have f2 : evalFinalBlock [c, u] w = [w] := fb
    simp [evalPrev, bc, E.tsBase_cu, f2]
  unfold evalFourth evalPivot
  rw [blocks, E.mnfHead_w]
  by_cases h0 : 1 < (tsBase 1 c).length
  · simp only [List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, h0]
    simp [hOp, E.crux.yw, by1, E.mts_yw, evalLast]
  · simp only [List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, h0]
    simp [hOp, E.crux.yw, by1, E.mts_yw, evalLast]

theorem fourth_yuw : evalFourth [y, u] w = some (c :: sk w y) := by
  have ry : y ≠ evalRoot y := ne_evalRoot_of E.one_y E.crux.yInf
  have fb := E.finalBlock rfl [y]
  have by1 : evalBase y = 1 := evalBase_one_of E.one_y E.crux.yInf
  have bc : evalBase c = 1 := evalBase_one_of E.one_c E.crux.cInf
  have blocks : evalBlocks [y, u] w =
      [([], tsMult 1 c ++ [y]), ([y], [u]), ([y, u], [w])] := by
    have e := evalBlocks_seg (l := 0) (Or.inl rfl) 0 [y, u] w (by simpa using ry)
    simp only [segPrefix, List.nil_append] at e
    rw [e]
    simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.nil_append, List.map_cons, List.map_nil, List.cons_append]
    have f2 : evalFinalBlock [y, u] w = [w] := fb
    simp [evalPrev, by1, E.tsBase_1y, E.tsBase_yu, f2]
  have ne : tsMult 1 c ≠ [] := tsMult_ne_nil 1 c
  have len : 1 < (tsMult 1 c ++ [y]).length := by
    rw [List.length_append]
    have := List.length_pos_of_ne_nil ne
    simp only [List.length_singleton]; omega
  have last : evalLast (tsMult 1 c ++ [y]).dropLast = c := by
    rw [List.dropLast_concat, evalLast, tsMult_getLast]; rfl
  unfold evalFourth evalPivot
  rw [blocks, E.mnfHead_w]
  simp only [List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, len]
  simp only [decide_true, if_true, Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false,
    List.getLast?_singleton, Option.map_some, last]
  simp [hOp, E.crux.cw, bc, E.crux.mts_cw]

/-- **`o(c, u, w) = o(y, u, w)`.** -/
theorem evalO_eq : evalO [c, u, w] = evalO [y, u, w] := by
  have pw := E.crux.pw
  have s1 : ([c, u, w] : List TSOrd) = [c, u] ++ [w] := rfl
  have s2 : ([y, u, w] : List TSOrd) = [y, u] ++ [w] := rfl
  have c21 : ¬ EvalC2 [c, u] w := E.not_c2 rfl [c]
  have c22 : ¬ EvalC2 [y, u] w := E.not_c2 rfl [y]
  have step1 : EvalCall (c :: sk w y) ([c, u] ++ [w]) := by
    rw [EvalCall, evalStep]
    simp only [List.dropLast_concat, evalLast, List.getLast?_concat, Option.getD_some]
    rw [evalPlan, if_neg c21, if_neg (E.not_c3 _), E.fourth_cuw]
  have step2 : EvalCall (c :: sk w y) ([y, u] ++ [w]) := by
    rw [EvalCall, evalStep]
    simp only [List.dropLast_concat, evalLast, List.getLast?_concat, Option.getD_some]
    rw [evalPlan, if_neg c22, if_neg (E.not_c3 _), E.fourth_yuw]
  rw [s1, s2]
  by_cases A : Acc EvalCall (c :: sk w y)
  · rw [evalO_case4 pw c21 (E.not_c3 _)
        (fun r hr => by rw [E.fourth_cuw] at hr; cases hr; exact A),
      evalO_case4 pw c22 (E.not_c3 _)
        (fun r hr => by rw [E.fourth_yuw] at hr; cases hr; exact A),
      E.fourth_cuw, E.fourth_yuw]
  · have n1 : ¬ Acc EvalCall ([c, u] ++ [w]) := fun h => A (h.inv step1)
    have n2 : ¬ Acc EvalCall ([y, u] ++ [w]) := fun h => A (h.inv step2)
    unfold evalO
    rw [dif_neg n1, dif_neg n2]

/-! ### Both sequences are tracking sequences -/

theorem ext_of {a : TSOrd} (ea : IsEps a) (one_a : 1 < a) (au : a < u) (um : u ≤ muBase 1 a) :
    IsExtTS [a, u, w] := by
  have aInf : a < infOp 1 := au.trans E.crux.uInf
  have R : RefEnd 1 [a, u] u := .step (.first one_a ea aInf) au E.crux.eu E.crux.uInf um
  refine ⟨0, Or.inl rfl, w, E.crux.pw, Or.inr ⟨[a], u, rfl, ?_, E.one_w, ?_⟩⟩
  · refine ⟨Or.inl rfl, 0, [a, u], rfl, Or.inr ⟨u, ?_⟩⟩
    rw [base_one_seg]; exact R
  · rw [segmentMu_one_of E.one_u E.crux.uInf]; exact E.crux.w_le_u

theorem ext_cuw : IsExtTS [c, u, w] :=
  E.ext_of E.crux.ec E.one_c (E.crux.cy.trans E.crux.yu) E.crux.u_le_c

theorem ext_yuw : IsExtTS [y, u, w] :=
  E.ext_of E.crux.ey E.one_y E.crux.yu E.u_le_y

theorem lex_lt : SeqLexLT [c, u, w] [y, u, w] := List.Lex.rel E.crux.cy

/-! ### Theorem 3.36 fails -/

/-- **Theorem 3.36(3) fails**: `o` is not strictly `<lex`-monotone on `TS`. -/
theorem thm_3_36_3_fails :
    ¬ ∀ s v, IsExtTS s → IsExtTS v → (SeqLexLT s v ↔ evalO s < evalO v) := by
  intro H
  have k := (H _ _ E.ext_cuw E.ext_yuw).mp E.lex_lt
  rw [E.evalO_eq] at k
  exact lt_irrefl _ k

/-- **Theorem 3.36(2) fails**: `ts ∘ o` cannot be the identity on both sequences. -/
theorem thm_3_36_2_fails : ¬ ∀ s, IsExtTS s → tsExt (evalO s) = s := by
  intro H
  have k1 := H _ E.ext_cuw
  have k2 := H _ E.ext_yuw
  rw [E.evalO_eq, k2] at k1
  have k : y = c := (List.cons.inj k1).1
  exact (ne_of_lt E.crux.cy) k.symm

/-- **The full Theorem 3.36, in W20's exact shape, fails.** -/
theorem thm_3_36_full_fails : ¬ (
    (∀ s, IsExtTS s → Acc EvalCall s) ∧
    (∀ s, IsExtTS s → tsExt (evalO s) = s) ∧
    (∀ a, IsAddPrincipal a → evalO (tsExt a) = a) ∧
    (∀ s u, IsExtTS s → IsExtTS u → (SeqLexLT s u ↔ evalO s < evalO u)) ∧
    (∀ (r : List TSOrd) (β : TSOrd), r ≠ [] → IsExtTS (r ++ [β]) → ω < β →
      (∀ x < β, ∃ y, IsAddPrincipal y ∧ x < y ∧ y < β) →
      evalO (r ++ [β]) =
        sSup ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β}))) :=
  fun h => E.thm_3_36_2_fails h.2.1

end EvalConfig

#print axioms base_one_seg
#print axioms evalBase_one_of
#print axioms ne_evalRoot_of
#print axioms segmentMu_one_of
#print axioms EvalConfig.one_c
#print axioms EvalConfig.one_y
#print axioms EvalConfig.one_u
#print axioms EvalConfig.one_w
#print axioms EvalConfig.u_le_y
#print axioms EvalConfig.mnfHead_w
#print axioms EvalConfig.mnf_len_w
#print axioms EvalConfig.tsBase_1y
#print axioms EvalConfig.tsBase_cu
#print axioms EvalConfig.tsBase_yu
#print axioms EvalConfig.tsBase_uw
#print axioms EvalConfig.mts_yw
#print axioms EvalConfig.not_c2
#print axioms EvalConfig.not_c3
#print axioms EvalConfig.finalBlock
#print axioms EvalConfig.fourth_cuw
#print axioms EvalConfig.fourth_yuw
#print axioms EvalConfig.evalO_eq
#print axioms EvalConfig.ext_of
#print axioms EvalConfig.ext_cuw
#print axioms EvalConfig.ext_yuw
#print axioms EvalConfig.lex_lt
#print axioms EvalConfig.thm_3_36_3_fails
#print axioms EvalConfig.thm_3_36_2_fails
#print axioms EvalConfig.thm_3_36_full_fails
end LogicUnity.CrossRepo.Wilken2021
