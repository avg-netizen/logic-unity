import LogicUnity.CrossRepo.DotWilkenBridgeDisjointRankReflection
import LogicUnity.CrossRepo.RnTernaryVeblen
import LogicUnity.CrossRepo.DotWilkenBridgeTailAtomLanguage

/-!
# Ternary divisibility from disjoint linked fans with a native τ leaf

The term/cover rank induction is the repository's existing
RnTernaryVeblen engine replayed against Q rather than P.
The new leaf has an actual four-point native tail as its witness.
Its strict domination is supplied by TailAtomLanguage. This module
replays the general rank argument on the augmented grammar.
-/
namespace LogicUnity.CrossRepo.DotWilkenBridgeSeededDisjointRank
open RnTernaryVeblen
open DotWilkenBridgeTailAtomLanguage (TailHead tail_head_lt tail_head_mono tail_head_ex tail_head_dominates_old_terms)
open DotWilkenBridgeDisjointRankReflection (Q Q_alt_reflect Q_below_of_rowOne)
open Classical OriginalProblems.Patterns Ordinal Proofs.N61
open Order (IsNormal IsSuccLimit isNormal_iff)
open Alexander313.Carlson (coreBound)
open LogicUnity.TrackA
open LogicUnity.Lanes.AstraA (diagonal)
open LogicUnity.Lanes.AstraA6 (rangeHierarchy rangeHierarchy_zero rangeHierarchy_succ
  higherDerivative higherDerivative_step finiteVeblen_eq_rangeHierarchy
  mem_range_finiteVeblen_leading leadingCoordinates)
open LogicUnity.CrossRepo.FiniteArityVeblen (Sec V sec_props sec_zero base_fixes)
open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt lt_add_cases)
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnCodedMinima (codeValue_eq_canonical codeValue_valueIs)
open LogicUnity.CrossRepo.RnEncoderCore
open LogicUnity.CrossRepo.RnIndexOmegaOmega (idxBelow exists_lt_of_lt_idxBelow
  succ_valueIndex_le_idxBelow idxBelow_mono idxBelow_eq_valueIndex lt_root_of_canonical_lt
  idxBelow_lt_of_lt_root idxBelow_pos_of_pos)
open LogicUnity.CrossRepo.RnUnmarkedCore313 (unmarkedOrderType)
open scoped Ordinal

variable {rows : Rows}

set_option maxHeartbeats 3500000
set_option maxRecDepth 4000

/-! ### 3. `TTm`, `PatSucc`, `PatLim`, `Cov`, `PatBase`, `Pat`, and `Ex` preservation -/

/-- Ordinal terms below `φ(ω, 0, 0) = V (ω^·) [ω, 0] 0`:
- `nil`: `0`
- `zeroNode b r`: `ω ^ val b + val r`
- `baseNode j t k b r`: `tveb j (lvlOrd j t k) (val b) + val r` -/
inductive TTm where
  | nil : TTm
  | atom (r : TTm) : TTm
  | zeroNode (b r : TTm) : TTm
  | baseNode (j : ℕ) (t : TTm) (k : ℕ) (b r : TTm) : TTm

/-- Ordinal value of a `TTm` term. -/
noncomputable def val : TTm → Ord
  | .nil => 0
  | .atom r => phiOmega00+val r
  | .zeroNode b r => (ω : Ord) ^ val b + val r
  | .baseNode j t k b r =>
      let lvl := match j with
        | 0 => ((1 : Ord) + ω * val t) + (k : Ord)
        | _ + 1 => ω * val t + (k : Ord)
      tveb j lvl (val b) + val r

/-- Veblen level for `baseNode j t k`. -/
noncomputable def lvlOrd (j : ℕ) (t : TTm) (k : ℕ) : Ord :=
  match j with
  | 0 => ((1 : Ord) + ω * val t) + (k : Ord)
  | _ + 1 => ω * val t + (k : Ord)

theorem val_baseNode (j : ℕ) (t : TTm) (k : ℕ) (b r : TTm) :
    val (.baseNode j t k b r) = tveb j (lvlOrd j t k) (val b) + val r := by
  cases j <;> rfl

theorem lvlOrd_succ (j : ℕ) (t : TTm) (k : ℕ) :
    lvlOrd j t (k + 1) = lvlOrd j t k + 1 := by
  cases j <;> simp [lvlOrd, Nat.cast_succ, add_assoc]

theorem lvlOrd_pos_or_j_pos (j : ℕ) (t : TTm) (k : ℕ) :
    0 < j ∨ (0 : Ord) < lvlOrd j t k := by
  cases j with
  | zero => right; exact lt_of_lt_of_le (zero_lt_one.trans_le le_self_add) le_self_add
  | succ j' => left; exact Nat.succ_pos j'

theorem omega0_opow_tveb_lvl (j : ℕ) (t : TTm) (k : ℕ) (β : Ord) :
    (ω : Ord) ^ tveb j (lvlOrd j t k) β = tveb j (lvlOrd j t k) β :=
  omega0_opow_tveb j (lvlOrd_pos_or_j_pos j t k) β

theorem add_one_lt_tveb_lvl {j : ℕ} {t : TTm} {k : ℕ} {β γ : Ord} (h : β < γ) :
    tveb j (lvlOrd j t k) β + 1 < tveb j (lvlOrd j t k) γ := by
  have hlt : tveb j (lvlOrd j t k) β < tveb j (lvlOrd j t k) γ :=
    (isNormal_veblenWith (sec_normal j) _).strictMono h
  exact (isSuccLimit_of_opow_eq (omega0_opow_tveb_lvl j t k γ)).add_one_lt hlt

theorem val_pos_of_ne_nil : ∀ {t : TTm}, t ≠ .nil → (0 : Ord) < val t
  | .nil, h => (h rfl).elim
  | .atom r, _ => (Wilken2021.one_lt_of_eps omega0_opow_phiOmega00).pos.trans_le le_self_add
  | .zeroNode b _, _ => (opow_pos (val b) omega0_pos).trans_le le_self_add
  | .baseNode j t k b _, _ => by
    rw [val_baseNode]
    exact (tveb_pos j _ _).trans_le le_self_add

theorem lvlOrd_zero_of_ne_nil (j : ℕ) {t : TTm} (ht : t ≠ .nil) :
    lvlOrd j t 0 = ω * val t := by
  cases j with
  | zero =>
    simp only [lvlOrd, Nat.cast_zero, add_zero]
    exact one_add_omega0_mul_of_pos (val_pos_of_ne_nil ht)
  | succ j' =>
    simp [lvlOrd]

/-- Iterate `<₂`-extensions `k` times above a base relation `Q` on `(c, b)`. -/
def PatSucc (rows : Rows) (Q : Ord → Ord → Prop) : ℕ → Ord → Ord → Prop
  | 0, c, d => Q c d
  | k + 1, c, d => (∃ b, PatSucc rows Q k c b ∧ b < d) ∧ rows 2 c d

/-- Base `R₂`-pattern for `j` and limit-term `t`:
- `t = .nil`: `Q rows j c d`
- `t ≠ .nil`: `∃ γ, Q rows j c γ ∧ Cov_t γ d ∧ rows 1 γ d`. -/
def PatLim (rows : Rows) (j : ℕ) (t : TTm) (Cov_t : Ord → Ord → Prop) (c d : Ord) : Prop :=
  match t with
  | .nil => Q rows j c d
  | _ => ∃ γ, Q rows j c γ ∧ (Cov_t γ d ∧ rows 1 γ d)

/-- Covering relation `Cov rows t u y` by plain structural recursion on `TTm`. -/
def Cov (rows : Rows) : TTm → Ord → Ord → Prop
  | .nil, u, y => u ≤ y
  | .atom r, u, y => ∃ e, TailHead rows u e ∧ Cov rows r e y
  | .zeroNode b r, u, y =>
      ∃ z₁, (∃ x, u < x ∧ (Cov rows b x z₁ ∧ rows 1 x z₁)) ∧ Cov rows r z₁ y
  | .baseNode j t k b r, u, y =>
      ∃ e, (∃ c, u < c ∧
        (∃ d, PatSucc rows (PatLim rows j t (Cov rows t)) k c d ∧ Cov rows b d e) ∧
        rows 1 c e) ∧ Cov rows r e y

/-- Unified base `R₂`-pattern for `j`, term `t`, and finite successor `k`. -/
abbrev PatBase (rows : Rows) (j : ℕ) (t : TTm) (k : ℕ) (c d : Ord) : Prop :=
  PatSucc rows (PatLim rows j t (Cov rows t)) k c d

/-- Full pattern for `baseNode j t k b` at `(c, e)`. -/
def Pat (rows : Rows) (j : ℕ) (t : TTm) (k : ℕ) (b : TTm) (c e : Ord) : Prop :=
  (∃ d, PatBase rows j t k c d ∧ Cov rows b d e) ∧ rows 1 c e

theorem PatSucc.lt {Q : Ord → Ord → Prop} (hQ : ∀ {c d}, Q c d → c < d) :
    ∀ {k : ℕ} {c d : Ord}, PatSucc rows Q k c d → c < d
  | 0, _, _, h => hQ h
  | _ + 1, _, _, ⟨⟨_, hb, hbd⟩, _⟩ => (PatSucc.lt hQ hb).trans hbd

theorem PatSucc.rowOne (hR : presents (· ≤ 2) false rows) {Q : Ord → Ord → Prop}
    (hQ : ∀ {c d}, Q c d → rows 1 c d) :
    ∀ {k : ℕ} {c d : Ord}, PatSucc rows Q k c d → rows 1 c d
  | 0, _, _, h => hQ h
  | _ + 1, _, _, ⟨_, h2⟩ => rowOne_of_rowTwo hR h2

theorem PatSucc.ex {Q : Ord → Ord → Prop} (hQ : Ex rows Q) (hQle : ∀ {c d}, Q c d → c ≤ d) :
    ∀ k : ℕ, Ex rows (PatSucc rows Q k)
  | 0 => hQ
  | k + 1 =>
      ((PatSucc.ex hQ hQle k).comp Ex.lt (fun _ _ h => h.le)).guard (k := 2) (by decide)

theorem Cov.le_and_lt :
    ∀ (t : TTm) {u y : Ord}, Cov rows t u y → u ≤ y ∧ (t ≠ .nil → u < y) := by
  intro t
  induction t with
  | nil => intro u y h; exact ⟨h, fun hne => (hne rfl).elim⟩
  | atom r ih =>
    rintro u y ⟨e,T,C⟩
    have P := (tail_head_lt T).trans_le (ih C).1
    exact ⟨P.le,fun _=>P⟩
  | zeroNode b r ihb ihr =>
    rintro u y ⟨z₁, ⟨x, hux, hCb, _⟩, hCr⟩
    have hlt : u < y := hux.trans_le ((ihb hCb).1.trans (ihr hCr).1)
    exact ⟨hlt.le, fun _ => hlt⟩
  | baseNode j t k b r iht ihb ihr =>
    rintro u y ⟨e, ⟨c, huc, ⟨d, hd, hCb⟩, _⟩, hCr⟩
    have hlim_lt : ∀ {x z}, PatLim rows j t (Cov rows t) x z → x < z := by
      cases t with
      | nil => intro x z h; exact Q.lt h
      | atom _ =>
        rintro x z ⟨γ, hP, hCt, _⟩
        exact (Q.lt hP).trans ((iht hCt).2 (by simp))
      | zeroNode _ _ =>
        rintro x z ⟨γ, hP, hCt, _⟩
        exact (Q.lt hP).trans ((iht hCt).2 (by simp))
      | baseNode _ _ _ _ _ =>
        rintro x z ⟨γ, hP, hCt, _⟩
        exact (Q.lt hP).trans ((iht hCt).2 (by simp))
    have hcd : c < d := PatSucc.lt hlim_lt hd
    have hlt : u < y := huc.trans (hcd.trans_le ((ihb hCb).1.trans (ihr hCr).1))
    exact ⟨hlt.le, fun _ => hlt⟩

theorem Cov.le {t : TTm} {u y : Ord} (h : Cov rows t u y) : u ≤ y :=
  (Cov.le_and_lt t h).1

theorem Cov.lt_of_ne_nil {t : TTm} (ht : t ≠ .nil) {u y : Ord} (h : Cov rows t u y) : u < y :=
  (Cov.le_and_lt t h).2 ht

theorem PatLim.lt {j : ℕ} {t : TTm} {c d : Ord} (h : PatLim rows j t (Cov rows t) c d) : c < d := by
  cases t with
  | nil => exact Q.lt h
  | atom _ =>
    obtain ⟨γ, hP, hCt, _⟩ := h
    exact (Q.lt hP).trans (Cov.lt_of_ne_nil (by simp) hCt)
  | zeroNode _ _ =>
    obtain ⟨γ, hP, hCt, _⟩ := h
    exact (Q.lt hP).trans (Cov.lt_of_ne_nil (by simp) hCt)
  | baseNode _ _ _ _ _ =>
    obtain ⟨γ, hP, hCt, _⟩ := h
    exact (Q.lt hP).trans (Cov.lt_of_ne_nil (by simp) hCt)

theorem PatLim.rowOne (hR : presents (· ≤ 2) false rows) {j : ℕ} {t : TTm} {c d : Ord}
    (h : PatLim rows j t (Cov rows t) c d) : rows 1 c d := by
  cases t with
  | nil => exact Q.rowOne hR h
  | atom _ =>
    obtain ⟨γ, hP, _, h1γd⟩ := h
    exact (laws hR).trans (Q.rowOne hR hP) h1γd
  | zeroNode _ _ =>
    obtain ⟨γ, hP, _, h1γd⟩ := h
    exact (laws hR).trans (Q.rowOne hR hP) h1γd
  | baseNode _ _ _ _ _ =>
    obtain ⟨γ, hP, _, h1γd⟩ := h
    exact (laws hR).trans (Q.rowOne hR hP) h1γd

theorem PatLim.source_pos (hR : presents (· ≤ 2) false rows) {j : ℕ} {t : TTm} {c d : Ord}
    (h : PatLim rows j t (Cov rows t) c d) : (0 : Ord) < c := by
  cases t with
  | nil => exact (isSuccLimit_of_rowTwo_left hR (Q.lt h) (Q.rowTwo h)).pos
  | atom _ =>
    obtain ⟨γ, hP, _, _⟩ := h
    exact (isSuccLimit_of_rowTwo_left hR (Q.lt hP) (Q.rowTwo hP)).pos
  | zeroNode _ _ =>
    obtain ⟨γ, hP, _, _⟩ := h
    exact (isSuccLimit_of_rowTwo_left hR (Q.lt hP) (Q.rowTwo hP)).pos
  | baseNode _ _ _ _ _ =>
    obtain ⟨γ, hP, _, _⟩ := h
    exact (isSuccLimit_of_rowTwo_left hR (Q.lt hP) (Q.rowTwo hP)).pos

theorem PatBase.lt {j : ℕ} {t : TTm} {k : ℕ} {c d : Ord} (h : PatBase rows j t k c d) : c < d :=
  PatSucc.lt (fun h' => PatLim.lt h') h

theorem PatBase.rowOne (hR : presents (· ≤ 2) false rows) {j : ℕ} {t : TTm} {k : ℕ} {c d : Ord}
    (h : PatBase rows j t k c d) : rows 1 c d :=
  PatSucc.rowOne hR (fun h' => PatLim.rowOne hR h') h

theorem PatBase.source_pos (hR : presents (· ≤ 2) false rows) {j : ℕ} {t : TTm} {k : ℕ} {c d : Ord}
    (h : PatBase rows j t k c d) : (0 : Ord) < c := by
  induction k generalizing d with
  | zero => exact PatLim.source_pos hR h
  | succ k' ih =>
    obtain ⟨⟨b, hb, _⟩, _⟩ := h
    exact ih hb

theorem PatLim.ex_of_ex {j : ℕ} {t : TTm} (hC : Ex rows (Cov rows t)) :
    Ex rows (PatLim rows j t (Cov rows t)) := by
  cases t with
  | nil => exact Q.ex j
  | atom _ =>
    exact (Q.ex j).comp (hC.guard (k := 1) (by decide)) (fun _ _ h => h.1.le)
  | zeroNode _ _ =>
    exact (Q.ex j).comp (hC.guard (k := 1) (by decide)) (fun _ _ h => h.1.le)
  | baseNode _ _ _ _ _ =>
    exact (Q.ex j).comp (hC.guard (k := 1) (by decide)) (fun _ _ h => h.1.le)

theorem Cov.ex : ∀ t : TTm, Ex rows (Cov rows t)
  | .nil => Ex.le
  | .atom r => tail_head_ex.comp (Cov.ex r) (fun _ _ T=>T.le)
  | .zeroNode b r =>
      (Ex.lt.comp ((Cov.ex b).guard (k := 1) (by decide)) (fun _ _ h => h.1.le)).comp
        (Cov.ex r) (fun _ _ h => h.le)
  | .baseNode j t k b r =>
      let hPB : Ex rows (PatBase rows j t k) :=
        PatSucc.ex (PatLim.ex_of_ex (Cov.ex t)) (fun h => (PatLim.lt h).le) k
      (Ex.lt.comp
        ((hPB.comp (Cov.ex b) (fun _ _ h => h.le)).guard (k := 1) (by decide))
        (fun _ _ h => (PatBase.lt h.1.choose_spec.1).le.trans h.1.choose_spec.2.le)).comp
        (Cov.ex r) (fun _ _ h => h.le)

theorem Pat.ex (j : ℕ) (t : TTm) (k : ℕ) (b : TTm) : Ex rows (Pat rows j t k b) :=
  ((PatSucc.ex (PatLim.ex_of_ex (Cov.ex t)) (fun h => (PatLim.lt h).le) k).comp
    (Cov.ex b) (fun _ _ h => h.le)).guard (k := 1) (by decide)

/-! ### 4. Reflection, iteration, and `PatBase` helpers -/

theorem Cov.mono {t : TTm} {u₁ u₂ y : Ord} (hle : u₁ ≤ u₂) (h : Cov rows t u₂ y) :
    Cov rows t u₁ y := by
  cases t with
  | nil => exact hle.trans h
  | atom r =>
    obtain ⟨e,T,C⟩ := h
    exact ⟨e,tail_head_mono hle T,C⟩
  | zeroNode b r =>
    obtain ⟨z₁, ⟨x, hux, hCb, h1⟩, hCr⟩ := h
    exact ⟨z₁, ⟨x, lt_of_le_of_lt hle hux, hCb, h1⟩, hCr⟩
  | baseNode j t k b r =>
    obtain ⟨e, ⟨c, huc, ⟨d, hd, hCb⟩, h1⟩, hCr⟩ := h
    exact ⟨e, ⟨c, lt_of_le_of_lt hle huc, ⟨d, hd, hCb⟩, h1⟩, hCr⟩

theorem Cov.trans_nil {t : TTm} {u y y' : Ord} (h : Cov rows t u y) (hy : y ≤ y') :
    Cov rows t u y' := by
  induction t generalizing u y y' with
  | nil => exact h.trans hy
  | atom r ih =>
    obtain ⟨e,T,C⟩ := h
    exact ⟨e,T,ih C hy⟩
  | zeroNode b r _ ihr =>
    obtain ⟨z₁, h1, hCr⟩ := h
    exact ⟨z₁, h1, ihr hCr hy⟩
  | baseNode j t k b r _ _ ihr =>
    obtain ⟨e, h1, hCr⟩ := h
    exact ⟨e, h1, ihr hCr hy⟩

/-- Appending a `TTm` tail `r` to a `TTm` term `t`. -/
def appTm : TTm → TTm → TTm
  | .nil, r => r
  | .atom s,r => .atom (appTm s r)
  | .zeroNode b t', r => .zeroNode b (appTm t' r)
  | .baseNode j t₀ k b t', r => .baseNode j t₀ k b (appTm t' r)

theorem val_appTm : ∀ (t r : TTm), val (appTm t r) = val t + val r
  | .nil, r => by simp [appTm, val]
  | .atom s,r => by simp only [appTm,val,val_appTm s r,add_assoc]
  | .zeroNode b t', r => by simp [appTm, val, val_appTm t' r, add_assoc]
  | .baseNode j t₀ k b t', r => by
    simp only [appTm, val_baseNode, val_appTm t' r, add_assoc]

theorem Cov.app {t r : TTm} {u y z : Ord} (ht : Cov rows t u y) (hr : Cov rows r y z) :
    Cov rows (appTm t r) u z := by
  induction t generalizing u y with
  | nil => exact Cov.mono ht hr
  | atom s ih =>
    obtain ⟨e,T,C⟩ := ht
    exact ⟨e,T,ih C hr⟩
  | zeroNode b t' _ iht' =>
    obtain ⟨z₁, h1, hCt'⟩ := ht
    exact ⟨z₁, h1, iht' hCt' hr⟩
  | baseNode j t₀ k b t' _ _ iht' =>
    obtain ⟨e, h1, hCt'⟩ := ht
    exact ⟨e, h1, iht' hCt' hr⟩

/-- Reflecting a `Pat` witness below `c` using `rows 1 c e`. -/
theorem pat_reflect (hR : presents (· ≤ 2) false rows) {j : ℕ} {t b : TTm} {k : ℕ} {c e e' : Ord}
    (h1ce : rows 1 c e) (he'e : e' < e) (hP : Pat rows j t k b c e') :
    ∀ u < c, ∃ z < c, Cov rows (.baseNode j t k b .nil) u z := by
  intro u hu
  have hEx : Ex rows (fun a z => ∃ x, a < x ∧ Pat rows j t k b x z) :=
    Ex.lt.comp (Pat.ex j t k b)
      (fun _ _ h => (PatBase.lt h.1.choose_spec.1).le.trans h.1.choose_spec.2.le)
  obtain ⟨z, hzc, x, hux, hPx⟩ := hEx.reflect hR h1ce hu ⟨e', he'e, c, hu, hP⟩
  exact ⟨z, hzc, z, ⟨x, hux, hPx.1, hPx.2⟩, le_rfl⟩

/-- Adding `+ 1` (`zeroNode .nil .nil`) to any `Cov`-cofinal term below a limit ordinal `y`. -/
theorem cov_add_one_cofinal (hR : presents (· ≤ 2) false rows) {s : TTm} {y : Ord}
    (hy : IsSuccLimit y) (hC : ∀ u < y, ∃ z < y, Cov rows s u z) :
    ∀ u < y, ∃ z < y, Cov rows (appTm s (.zeroNode .nil .nil)) u z := by
  intro u hu
  obtain ⟨e, hey, hCs⟩ := hC u hu
  have hsucc : Order.succ e < y := hy.succ_lt hey
  refine ⟨Order.succ e, hsucc, hCs.app ?_⟩
  exact ⟨Order.succ e, ⟨Order.succ e, Order.lt_succ e, le_rfl, (laws hR).refl _⟩, le_rfl⟩

/-- Reflecting `Cov rows s c z` below `c` via `rows 1 c d` (for `zeroNode`). -/
theorem wrap_reflect (hR : presents (· ≤ 2) false rows) {s : TTm} {c d z : Ord}
    (h1cd : rows 1 c d) (hzd : z < d) (hCs : Cov rows s c z) :
    ∀ u < c, ∃ z' < c, ∃ x', u < x' ∧ Cov rows s x' z' ∧ rows 1 x' z' := by
  intro u hu
  have hcz1 : rows 1 c z := rowOne_between hR (by decide) hCs.le hzd.le h1cd
  have hEx : Ex rows (fun a z => ∃ x, a < x ∧ Cov rows s x z ∧ rows 1 x z) :=
    Ex.lt.comp ((Cov.ex s).guard (k := 1) (by decide)) (fun _ _ h => h.1.le)
  obtain ⟨z', hz'c, x', hux', hCx, hx'1⟩ := hEx.reflect hR h1cd hu ⟨z, hzd, c, hu, hCs, hcz1⟩
  exact ⟨z', hz'c, x', hux', hCx, hx'1⟩

theorem wrap_reflect_at (hR : presents (· ≤ 2) false rows) {s : TTm} {r c d z : Ord}
    (h1rd : rows 1 r d) (hrc : r ≤ c) (hzd : z < d) (hCs : Cov rows s c z)
    (h1cz : rows 1 c z) :
    ∀ u < r, ∃ z' < r, ∃ x', u < x' ∧ Cov rows s x' z' ∧ rows 1 x' z' := by
  intro u hu
  have hEx : Ex rows (fun a z => ∃ x, a < x ∧ Cov rows s x z ∧ rows 1 x z) :=
    Ex.lt.comp ((Cov.ex s).guard (k := 1) (by decide)) (fun _ _ h => h.1.le)
  obtain ⟨z', hz'r, x', hux', hCx, hx'1⟩ :=
    hEx.reflect hR h1rd hu ⟨z, hzd, c, hu.trans_le hrc, hCs, h1cz⟩
  exact ⟨z', hz'r, x', hux', hCx, hx'1⟩

/-- Iterating `baseNode j t k · .nil` `m` times over a seed `s`. -/
def iterBase (j : ℕ) (t : TTm) (k : ℕ) : ℕ → TTm → TTm
  | 0, s => s
  | m + 1, s => .baseNode j t k (iterBase j t k m s) .nil

theorem val_iterBase (j : ℕ) (t : TTm) (k : ℕ) (s : TTm) :
    ∀ m : ℕ, val (iterBase j t k m s) = (tveb j (lvlOrd j t k))^[m] (val s)
  | 0 => rfl
  | m + 1 => by
    rw [iterBase, val_baseNode, val, add_zero, Function.iterate_succ_apply',
      val_iterBase j t k s m]

/-- Iterating `baseNode j t k` cofinally below `c` and `d`, given `PatBase j t k c b₀`, `b₀ < d`,
and `rows 2 c d`. -/
theorem iterBase_cofinal (hR : presents (· ≤ 2) false rows) {j : ℕ} {t s : TTm} {k : ℕ}
    {c b₀ d : Ord} (hb₀ : PatBase rows j t k c b₀) (hb₀d : b₀ < d) (h2cd : rows 2 c d)
    (hs_c : ∀ u < c, ∃ z < c, Cov rows s u z)
    (hs_d : ∀ u < d, ∃ z < d, Cov rows s u z) :
    ∀ m : ℕ,
      (∀ u < c, ∃ z < c, Cov rows (iterBase j t k m s) u z) ∧
      (∀ u < d, ∃ z < d, Cov rows (iterBase j t k m s) u z)
  | 0 => ⟨hs_c, hs_d⟩
  | m + 1 => by
    obtain ⟨ihc, ihd⟩ := iterBase_cofinal hR hb₀ hb₀d h2cd hs_c hs_d m
    have hcd : c < d := (PatBase.lt hb₀).trans hb₀d
    have h1cd : rows 1 c d := rowOne_of_rowTwo hR h2cd
    obtain ⟨e, hed, hCe⟩ := ihd b₀ hb₀d
    have h1ce : rows 1 c e := rowOne_between hR (by decide) ((PatBase.lt hb₀).le.trans hCe.le) hed.le h1cd
    have hP : Pat rows j t k (iterBase j t k m s) c e := ⟨⟨b₀, hb₀, hCe⟩, h1ce⟩
    have hc_cof : ∀ u < c, ∃ z < c, Cov rows (iterBase j t k (m + 1) s) u z :=
      pat_reflect hR h1cd hed hP
    have hd_cof : ∀ u < d, ∃ z < d, Cov rows (iterBase j t k (m + 1) s) u z :=
      (Cov.ex _).lift hR h2cd hc_cof
    exact ⟨hc_cof, hd_cof⟩

/-- One diagonal step at index `j'`: maps `t` to a term of value `≥ tveb j' (val t) 0`. -/
def stepDiag (j' : ℕ) (t : TTm) : TTm :=
  match t with
  | .nil => match j' with
    | 0 => .zeroNode .nil .nil
    | _ + 1 => .baseNode j' .nil 0 .nil .nil
  | _ => .baseNode j' t 0 .nil .nil

/-- Iterating `stepDiag j'` `m` times from a seed `s`. -/
def iterDiag (j' : ℕ) : ℕ → TTm → TTm
  | 0, s => s
  | m + 1, s => stepDiag j' (iterDiag j' m s)

theorem tveb_le_val_stepDiag (j' : ℕ) (t : TTm) :
    tveb j' (val t) 0 ≤ val (stepDiag j' t) := by
  cases t with
  | nil =>
    cases j' with
    | zero =>
      simp [stepDiag, val, tveb_zero_eq_veblen]
    | succ j'' =>
      simp [stepDiag, val_baseNode, val, lvlOrd]
  | atom r =>
    have ht : (TTm.atom r) ≠ .nil := by simp
    simp only [stepDiag, val_baseNode, val, add_zero, lvlOrd_zero_of_ne_nil j' ht]
    have hle : val (.atom r) ≤ ω * val (.atom r) :=
      Ordinal.le_mul_right _ omega0_pos
    exact (isNormal_veblenWith_zero (sec_normal j') (sec_pos j')).monotone hle
  | zeroNode b r =>
    have ht : (TTm.zeroNode b r) ≠ .nil := by simp
    simp only [stepDiag, val_baseNode, val, add_zero, lvlOrd_zero_of_ne_nil j' ht]
    have hle : val (.zeroNode b r) ≤ ω * val (.zeroNode b r) :=
      Ordinal.le_mul_right _ omega0_pos
    exact (isNormal_veblenWith_zero (sec_normal j') (sec_pos j')).monotone hle
  | baseNode j₀ t₀ k₀ b₀ r₀ =>
    have ht : (TTm.baseNode j₀ t₀ k₀ b₀ r₀) ≠ .nil := by simp
    simp only [stepDiag, val_baseNode, val, add_zero, lvlOrd_zero_of_ne_nil j' ht]
    have hle : val (.baseNode j₀ t₀ k₀ b₀ r₀) ≤ ω * val (.baseNode j₀ t₀ k₀ b₀ r₀) :=
      Ordinal.le_mul_right _ omega0_pos
    exact (isNormal_veblenWith_zero (sec_normal j') (sec_pos j')).monotone hle

theorem val_stepDiag_lt_of_lt {j' : ℕ} {t : TTm} {x : Ord}
    (hx_opow : (ω : Ord) ^ x = x)
    (hx_fix : tveb j' x 0 = x)
    (ht : val t < x) : val (stepDiag j' t) < x := by
  have hf : IsNormal (fun α => tveb j' α 0) :=
    isNormal_veblenWith_zero (sec_normal j') (sec_pos j')
  have hxpos : (0 : Ord) < x := (isSuccLimit_of_opow_eq hx_opow).bot_lt
  cases t with
  | nil =>
    cases j' with
    | zero =>
      have h0 : val (stepDiag 0 .nil) = tveb 0 0 0 := by
        simp [stepDiag, val, tveb_zero_eq_veblen]
      rw [h0, ← hx_fix]; exact hf.strictMono hxpos
    | succ j'' =>
      have h0 : val (stepDiag (j'' + 1) .nil) = tveb (j'' + 1) 0 0 := by
        simp [stepDiag, val_baseNode, val, lvlOrd]
      rw [h0, ← hx_fix]; exact hf.strictMono hxpos
  | atom r =>
    have hne : (TTm.atom r) ≠ .nil := by simp
    simp only [stepDiag, val_baseNode, val, add_zero, lvlOrd_zero_of_ne_nil j' hne]
    rw [← hx_fix]
    exact hf.strictMono (omega0_mul_lt_of_opow_eq hx_opow ht)
  | zeroNode b r =>
    have hne : (TTm.zeroNode b r) ≠ .nil := by simp
    simp only [stepDiag, val_baseNode, val, add_zero, lvlOrd_zero_of_ne_nil j' hne]
    rw [← hx_fix]
    exact hf.strictMono (omega0_mul_lt_of_opow_eq hx_opow ht)
  | baseNode j₀ t₀ k₀ b₀ r₀ =>
    have hne : (TTm.baseNode j₀ t₀ k₀ b₀ r₀) ≠ .nil := by simp
    simp only [stepDiag, val_baseNode, val, add_zero, lvlOrd_zero_of_ne_nil j' hne]
    rw [← hx_fix]
    exact hf.strictMono (omega0_mul_lt_of_opow_eq hx_opow ht)

theorem iter_tveb_le_val_iterDiag (j' : ℕ) (s : TTm) :
    ∀ m : ℕ, (fun α => tveb j' α 0)^[m] (val s) ≤ val (iterDiag j' m s)
  | 0 => le_rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply', iterDiag]
    have ih := iter_tveb_le_val_iterDiag j' s m
    have hf : IsNormal (fun α => tveb j' α 0) :=
      isNormal_veblenWith_zero (sec_normal j') (sec_pos j')
    exact (hf.monotone ih).trans (tveb_le_val_stepDiag j' _)

theorem val_iterDiag_lt {j' : ℕ} {s : TTm} {x : Ord}
    (hx_opow : (ω : Ord) ^ x = x) (hx_fix : tveb j' x 0 = x) (hs : val s < x) :
    ∀ m : ℕ, val (iterDiag j' m s) < x
  | 0 => hs
  | m + 1 => val_stepDiag_lt_of_lt hx_opow hx_fix (val_iterDiag_lt hx_opow hx_fix hs m)

/-- Cofinal iteration of `stepDiag j'` below `c` from `Q rows (j' + 1) c d`. -/
theorem iterDiag_cofinal (hR : presents (· ≤ 2) false rows) {j' : ℕ} {s : TTm} {c d : Ord}
    (hP : Q rows (j' + 1) c d) (hs_c : ∀ u < c, ∃ z < c, Cov rows s u z) :
    ∀ m : ℕ, ∀ u < c, ∃ z < c, Cov rows (iterDiag j' m s) u z
  | 0, u, hu => hs_c u hu
  | m + 1, u, hu => by
    have ih := iterDiag_cofinal hR hP hs_c m
    obtain ⟨α, β, huα, hαβ, hβc, hPαβ, h1βc⟩ := Q_alt_reflect hR hP hu
    simp only [iterDiag]
    generalize ht : iterDiag j' m s = t
    cases t with
    | nil =>
      cases j' with
      | zero =>
        simp only [stepDiag]
        refine ⟨β, hβc, β, ⟨α, huα, hPαβ.1.le, Q.rowOne hR hPαβ⟩, le_rfl⟩
      | succ j'' =>
        simp only [stepDiag]
        refine ⟨β, hβc, β, ⟨α, huα, ⟨β, hPαβ, le_rfl⟩, Q.rowOne hR hPαβ⟩, le_rfl⟩
    | atom r =>
      obtain ⟨z, hzc, hCz⟩ := ih β hβc
      rw [ht] at hCz
      have h1βz : rows 1 β z := rowOne_between hR (by decide) hCz.le hzc.le h1βc
      have h1αz : rows 1 α z := (laws hR).trans (Q.rowOne hR hPαβ) h1βz
      simp only [stepDiag]
      refine ⟨z, hzc, z, ⟨α, huα, ⟨z, ⟨β, hPαβ, hCz, h1βz⟩, le_rfl⟩, h1αz⟩, le_rfl⟩
    | zeroNode b r =>
      obtain ⟨z, hzc, hCz⟩ := ih β hβc
      rw [ht] at hCz
      have h1βz : rows 1 β z := rowOne_between hR (by decide) hCz.le hzc.le h1βc
      have h1αz : rows 1 α z := (laws hR).trans (Q.rowOne hR hPαβ) h1βz
      simp only [stepDiag]
      refine ⟨z, hzc, z, ⟨α, huα, ⟨z, ⟨β, hPαβ, hCz, h1βz⟩, le_rfl⟩, h1αz⟩, le_rfl⟩
    | baseNode j₀ t₀ k₀ b₀ r₀ =>
      obtain ⟨z, hzc, hCz⟩ := ih β hβc
      rw [ht] at hCz
      have h1βz : rows 1 β z := rowOne_between hR (by decide) hCz.le hzc.le h1βc
      have h1αz : rows 1 α z := (laws hR).trans (Q.rowOne hR hPαβ) h1βz
      simp only [stepDiag]
      refine ⟨z, hzc, z, ⟨α, huα, ⟨z, ⟨β, hPαβ, hCz, h1βz⟩, le_rfl⟩, h1αz⟩, le_rfl⟩

/-- Reflecting `c <₂ γ` below `γ` above any `u < γ` using `γ <₁ d` (special case `j = 0`). -/
theorem exists_rowTwo_between_of_rowOne_above (hR : presents (· ≤ 2) false rows) {c γ d u : Ord}
    (hcγ : c < γ) (hγd : γ < d) (h2cγ : rows 2 c γ) (h1γd : rows 1 γ d) (hu : u < γ) :
    ∃ b' < γ, u < b' ∧ c < b' ∧ rows 2 c b' := by
  obtain ⟨b', hb'γ, hub', hP⟩ := Q_below_of_rowOne hR (j := 0) ⟨hcγ, h2cγ⟩ hγd h1γd hu
  exact ⟨b', hb'γ, hub', hP.1, hP.2⟩

/-- Extend any `PatBase rows j t' 0 c b₀` (`b₀ < γ`) by `m` `<₂`-steps strictly below `γ`,
given `Q rows j c γ` and `γ <₁ d`. -/
theorem patBase_extend_below (hR : presents (· ≤ 2) false rows) {j : ℕ} {t' : TTm}
    {c γ d b₀ : Ord} (hP : Q rows j c γ) (hγd : γ < d) (h1γd : rows 1 γ d)
    (hb₀γ : b₀ < γ) (hP₀ : PatBase rows j t' 0 c b₀) :
    ∀ m : ℕ, ∃ b < γ, PatBase rows j t' m c b
  | 0 => ⟨b₀, hb₀γ, hP₀⟩
  | m + 1 => by
    obtain ⟨b, hbγ, hPb⟩ := patBase_extend_below hR hP hγd h1γd hb₀γ hP₀ m
    obtain ⟨b', hb'γ, hbb', _, h2'⟩ :=
      exists_rowTwo_between_of_rowOne_above hR (Q.lt hP) hγd (Q.rowTwo hP) h1γd hbγ
    exact ⟨b', hb'γ, ⟨b, hPb, hbb'⟩, h2'⟩

/-- Given `Q rows j c γ`, `γ <₁ d`, and `Cov rows t' γ d'` (`d' < d`), build
`PatBase rows j t' m c b` strictly below `γ` for every `m : ℕ`. -/
theorem patBase_below_of_cov (hR : presents (· ≤ 2) false rows) {j : ℕ} {t' : TTm}
    {c γ d d' : Ord} (hP : Q rows j c γ) (hγd : γ < d) (h1γd : rows 1 γ d)
    (hd'd : d' < d) (hCt' : Cov rows t' γ d') (m : ℕ) :
    ∃ b < γ, PatBase rows j t' m c b := by
  have hb0 : ∃ b₀ < γ, PatBase rows j t' 0 c b₀ := by
    cases t' with
    | nil =>
      obtain ⟨b₀, hb₀γ, _, hPb₀⟩ := Q_below_of_rowOne hR hP hγd h1γd (Q.lt hP)
      exact ⟨b₀, hb₀γ, hPb₀⟩
    | atom r₁ =>
      have h1γd' : rows 1 γ d' := rowOne_between hR (by decide) hCt'.le hd'd.le h1γd
      have hPL : PatLim rows j (.atom r₁) (Cov rows (.atom r₁)) c d' :=
        ⟨γ, hP, hCt', h1γd'⟩
      exact (PatLim.ex_of_ex (Cov.ex (.atom r₁))).reflect hR h1γd (Q.lt hP) ⟨d', hd'd, hPL⟩
    | zeroNode b₁ r₁ =>
      have h1γd' : rows 1 γ d' := rowOne_between hR (by decide) hCt'.le hd'd.le h1γd
      have hPL : PatLim rows j (.zeroNode b₁ r₁) (Cov rows (.zeroNode b₁ r₁)) c d' :=
        ⟨γ, hP, hCt', h1γd'⟩
      exact (PatLim.ex_of_ex (Cov.ex (.zeroNode b₁ r₁))).reflect hR h1γd (Q.lt hP) ⟨d', hd'd, hPL⟩
    | baseNode j₁ t₁ k₁ b₁ r₁ =>
      have h1γd' : rows 1 γ d' := rowOne_between hR (by decide) hCt'.le hd'd.le h1γd
      have hPL : PatLim rows j (.baseNode j₁ t₁ k₁ b₁ r₁)
          (Cov rows (.baseNode j₁ t₁ k₁ b₁ r₁)) c d' := ⟨γ, hP, hCt', h1γd'⟩
      exact (PatLim.ex_of_ex (Cov.ex (.baseNode j₁ t₁ k₁ b₁ r₁))).reflect hR h1γd (Q.lt hP)
        ⟨d', hd'd, hPL⟩
  obtain ⟨b₀, hb₀γ, hP₀⟩ := hb0
  exact patBase_extend_below hR hP hγd h1γd hb₀γ hP₀ m

/-! ### 5. Unified Domination Lemma (`dom`) by plain structural induction on `TTm` -/

/-- Helper: repeating `zeroNode b` `n` times (value `ω ^ val b * n`). -/
def mulNatTm (b : TTm) : ℕ → TTm
  | 0 => .nil
  | n + 1 => .zeroNode b (mulNatTm b n)

theorem val_mulNatTm (b : TTm) : ∀ n : ℕ, val (mulNatTm b n) = (ω : Ord) ^ val b * (n : Ord)
  | 0 => by simp [mulNatTm, val]
  | n + 1 => by
    rw [mulNatTm, val, val_mulNatTm b n]
    calc (ω : Ord) ^ val b + (ω : Ord) ^ val b * (n : Ord)
        = (ω : Ord) ^ val b * (1 + (n : Ord)) := by rw [mul_add, mul_one]
      _ = (ω : Ord) ^ val b * ((n + 1 : ℕ) : Ord) := by
          congr 1; norm_cast; rw [Nat.add_comm]

/-- Helper: repeating `zeroNode b` cofinally below `y` given `zeroNode b .nil` cofinal below `y`. -/
theorem mulNatTm_cofinal {b : TTm} {y : Ord}
    (hC : ∀ u < y, ∃ z < y, Cov rows (.zeroNode b .nil) u z) :
    ∀ n : ℕ, ∀ u < y, ∃ z < y, Cov rows (mulNatTm b n) u z
  | 0, u, hu => ⟨u, hu, le_rfl⟩
  | n + 1, u, hu => by
    obtain ⟨z₁, hz₁y, hC1⟩ := hC u hu
    obtain ⟨z₂, hz₂y, hCn⟩ := mulNatTm_cofinal hC n z₁ hz₁y
    obtain ⟨w, h1, hwz₁⟩ := hC1
    exact ⟨z₂, hz₂y, w, h1, Cov.mono hwz₁ hCn⟩

/-- Helper for `zeroNode b r`: domination below `(ω : Ord) ^ val b`. -/
theorem dom_zeroNode (hR : presents (· ≤ 2) false rows) {b r : TTm} {u x z₁ y : Ord}
    (hux : u < x) (hCb : Cov rows b x z₁) (h1xz₁ : rows 1 x z₁) (hCr : Cov rows r z₁ y)
    (ihb : ∀ β < val b, ∃ s z, β ≤ val s ∧ val s < val b ∧ z < z₁ ∧ Cov rows s x z)
    {β : Ord} (hβ : β < (ω : Ord) ^ val b) :
    ∃ s z, β ≤ val s ∧ val s < (ω : Ord) ^ val b ∧ z < y ∧ Cov rows s u z := by
  have hxy : x ≤ y := hCb.le.trans hCr.le
  rcases eq_zero_or_pos (val b) with hb0 | hbpos
  · rw [hb0, opow_zero] at hβ
    have hβ0 : β = 0 := Order.lt_one_iff.1 hβ
    subst hβ0
    exact ⟨.nil, u, le_rfl, by rw [val, hb0, opow_zero]; exact zero_lt_one, hux.trans_le hxy, le_rfl⟩
  · have hsplit : ∃ ν < val b, ∃ n : ℕ, β < (ω : Ord) ^ ν * (n : Ord) := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit (val b) with h0 | ⟨ν, hν⟩ | hblim
      · exact (hbpos.ne' h0).elim
      · rw [← hν, Order.succ_eq_add_one, opow_add, opow_one] at hβ
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt (opow_pos ν omega0_pos).ne').1 hβ)
        refine ⟨ν, by rw [← hν]; exact Order.lt_succ ν, n + 1, ?_⟩
        have hlt : β < (ω : Ord) ^ ν * ((n : Ord) + 1) := by
          calc β = (ω : Ord) ^ ν * (β / (ω : Ord) ^ ν) + β % (ω : Ord) ^ ν :=
                (Ordinal.div_add_mod β _).symm
            _ < (ω : Ord) ^ ν * (β / (ω : Ord) ^ ν) + (ω : Ord) ^ ν :=
                (add_lt_add_iff_left _).2 (Ordinal.mod_lt β (opow_pos ν omega0_pos).ne')
            _ = (ω : Ord) ^ ν * (β / (ω : Ord) ^ ν + 1) := (mul_add_one _ _).symm
            _ = (ω : Ord) ^ ν * ((n : Ord) + 1) := by rw [hn]
        simpa [Nat.cast_succ] using hlt
      · by_contra hnot
        push Not at hnot
        have hle : (ω : Ord) ^ val b ≤ β :=
          (isNormal_iff.1 (isNormal_opow one_lt_omega0)).2 (val b) hblim β
            (fun ν hν => by simpa using hnot ν hν 1)
        exact hβ.not_ge hle
    obtain ⟨ν, hν, n, hn⟩ := hsplit
    obtain ⟨b', z', hνb', hb'b, hz'z₁, hCb'⟩ := ihb ν hν
    have hcof : ∀ w < x, ∃ z < x, Cov rows (.zeroNode b' .nil) w z := by
      intro w hw
      obtain ⟨z'', hz''x, x', hwx', hCx', h1x'⟩ := wrap_reflect hR h1xz₁ hz'z₁ hCb' w hw
      exact ⟨z'', hz''x, z'', ⟨x', hwx', hCx', h1x'⟩, le_rfl⟩
    obtain ⟨z, hzx, hCz⟩ := mulNatTm_cofinal hcof n u hux
    refine ⟨mulNatTm b' n, z, ?_, ?_, hzx.trans_le hxy, hCz⟩
    · rw [val_mulNatTm]
      exact hn.le.trans (mul_le_mul_left ((isNormal_opow one_lt_omega0).monotone hνb') _)
    · rw [val_mulNatTm]
      have hpow : (ω : Ord) ^ val b' * (n : Ord) < (ω : Ord) ^ val b' * ω :=
        (isNormal_mul_right (opow_pos (val b') omega0_pos)).strictMono (natCast_lt_omega0 n)
      calc (ω : Ord) ^ val b' * (n : Ord)
          < (ω : Ord) ^ val b' * ω := hpow
        _ = (ω : Ord) ^ (val b' + 1) := by rw [opow_add, opow_one]
        _ ≤ (ω : Ord) ^ val b := (isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hb'b)

/-- Helper for successor-level domination (`baseNode j t (k + 1) b r`). -/
theorem dom_base_succ (hR : presents (· ≤ 2) false rows) {j : ℕ} {t b r : TTm} {k : ℕ}
    {u c b₀ d e y : Ord}
    (huc : u < c) (hb₀ : PatBase rows j t k c b₀) (hb₀d : b₀ < d) (h2cd : rows 2 c d)
    (hCb : Cov rows b d e) (h1ce : rows 1 c e) (hCr : Cov rows r e y)
    (ihb : ∀ β < val b, ∃ s z, β ≤ val s ∧ val s < val b ∧ z < e ∧ Cov rows s d z)
    {β : Ord} (hβ : β < tveb j (lvlOrd j t (k + 1)) (val b)) :
    ∃ s z, β ≤ val s ∧ val s < tveb j (lvlOrd j t (k + 1)) (val b) ∧ z < y ∧ Cov rows s u z := by
  have hl : lvlOrd j t (k + 1) = lvlOrd j t k + 1 := lvlOrd_succ j t k
  have hlt : lvlOrd j t k < lvlOrd j t (k + 1) := by rw [hl]; exact lt_add_one _
  have hβ' : β < veblenWith (sec j) (lvlOrd j t k + 1) (val b) := by
    simpa [tveb, hl] using hβ
  have hcd : c < d := (PatBase.lt hb₀).trans hb₀d
  have hcy : c < y := (hcd.trans_le hCb.le).trans_le hCr.le
  rcases veblenWith_succ_split (sec_normal j) (lvlOrd j t k) (val b) β hβ' with
      ⟨m, hm⟩ | ⟨ν, hν, m, hm⟩
  · obtain ⟨z, hzc, hCz⟩ :=
      (iterBase_cofinal hR hb₀ hb₀d h2cd (s := .nil)
        (fun w hw => ⟨w, hw, le_rfl⟩) (fun w hw => ⟨w, hw, le_rfl⟩) m).1 u huc
    refine ⟨iterBase j t k m .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [val_iterBase, val]; exact hm.le
    · rw [val_iterBase, val]
      exact iterate_veblenWith_lt (sec_normal j) hlt (tveb_pos j _ _) m
  · obtain ⟨b', e', hνb', hb'b, he'e, hCb'⟩ := ihb ν hν
    have h1ce' : rows 1 c e' :=
      rowOne_between hR (by decide) (hcd.le.trans hCb'.le) he'e.le h1ce
    have hPb' : Pat rows j t (k + 1) b' c e' := ⟨⟨d, ⟨⟨b₀, hb₀, hb₀d⟩, h2cd⟩, hCb'⟩, h1ce'⟩
    have hnb'_c := pat_reflect hR h1ce he'e hPb'
    have hnb'_d := (Cov.ex _).lift hR h2cd hnb'_c
    have hs_c := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_left hR hcd h2cd) hnb'_c
    have hs_d := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_right hR hcd h2cd) hnb'_d
    set s0 : TTm := appTm (.baseNode j t (k + 1) b' .nil) (.zeroNode .nil .nil)
    obtain ⟨z, hzc, hCz⟩ := (iterBase_cofinal hR hb₀ hb₀d h2cd hs_c hs_d m).1 u huc
    have hs0_val : val s0 = tveb j (lvlOrd j t (k + 1)) (val b') + 1 := by
      rw [val_appTm, val_baseNode, val, val, val, opow_zero, add_zero, add_zero]
    refine ⟨iterBase j t k m s0, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [val_iterBase, hs0_val]
      have hmono : veblenWith (sec j) (lvlOrd j t k + 1) ν + 1 ≤
          tveb j (lvlOrd j t (k + 1)) (val b') + 1 := by
        rw [← hl]
        exact add_le_add_left ((isNormal_veblenWith (sec_normal j) _).monotone hνb') 1
      have hiter : ∀ i : ℕ, (tveb j (lvlOrd j t k))^[i]
            (veblenWith (sec j) (lvlOrd j t k + 1) ν + 1) ≤
          (tveb j (lvlOrd j t k))^[i] (tveb j (lvlOrd j t (k + 1)) (val b') + 1) := by
        intro i; induction i with
        | zero => exact hmono
        | succ i ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact (isNormal_veblenWith (sec_normal j) _).monotone ih
      exact hm.le.trans (hiter m)
    · rw [val_iterBase, hs0_val]
      exact iterate_veblenWith_lt (sec_normal j) hlt (add_one_lt_tveb_lvl hb'b) m

/-- Helper for `baseNode 0 .nil 0 b r` (`veblen 1 (val b) = ε_(val b)`). -/
theorem dom_base_zero_one (hR : presents (· ≤ 2) false rows) {b r : TTm} {u c d e y : Ord}
    (huc : u < c) (hcd : c < d) (h2cd : rows 2 c d) (hCb : Cov rows b d e)
    (h1ce : rows 1 c e) (hCr : Cov rows r e y)
    (ihb : ∀ β < val b, ∃ s z, β ≤ val s ∧ val s < val b ∧ z < e ∧ Cov rows s d z)
    {β : Ord} (hβ : β < tveb 0 (lvlOrd 0 .nil 0) (val b)) :
    ∃ s z, β ≤ val s ∧ val s < tveb 0 (lvlOrd 0 .nil 0) (val b) ∧ z < y ∧ Cov rows s u z := by
  have hl1 : lvlOrd 0 .nil 0 = 1 := by simp [lvlOrd, val]
  have hβ' : β < veblenWith F (0 + 1) (val b) := by
    simpa [tveb, sec_zero_eq, hl1] using hβ
  have hcy : c < y := (hcd.trans_le hCb.le).trans_le hCr.le
  have h1cd : rows 1 c d := rowOne_of_rowTwo hR h2cd
  -- Iterating `zeroNode · .nil` `m` times over seed `s`.
  let iterZero : ℕ → TTm → TTm := fun m s => Nat.rec s (fun _ acc => .zeroNode acc .nil) m
  have hval_iz : ∀ (s : TTm) (m : ℕ), val (iterZero m s) = F^[m] (val s) := by
    intro s m; induction m with
    | zero => rfl
    | succ m ih =>
      change val (.zeroNode (iterZero m s) .nil) = F^[m + 1] (val s)
      rw [val, val, add_zero, Function.iterate_succ_apply', ih]
  have hcof_iz : ∀ {s : TTm}, (∀ w < c, ∃ z < c, Cov rows s w z) →
      (∀ w < d, ∃ z < d, Cov rows s w z) →
      ∀ m : ℕ, (∀ w < c, ∃ z < c, Cov rows (iterZero m s) w z) ∧
               (∀ w < d, ∃ z < d, Cov rows (iterZero m s) w z) := by
    intro s hsc hsd m
    induction m with
    | zero => exact ⟨hsc, hsd⟩
    | succ m ih =>
      obtain ⟨_, ihd⟩ := ih
      obtain ⟨z, hzd, hCz⟩ := ihd c hcd
      have hc : ∀ w < c, ∃ z' < c, Cov rows (iterZero (m + 1) s) w z' := by
        intro w hw
        obtain ⟨z', hz'c, x', hwx', hCx', h1x'⟩ := wrap_reflect hR h1cd hzd hCz w hw
        exact ⟨z', hz'c, z', ⟨x', hwx', hCx', h1x'⟩, le_rfl⟩
      exact ⟨hc, (Cov.ex _).lift hR h2cd hc⟩
  rcases veblenWith_succ_split F_normal 0 (val b) β hβ' with ⟨m, hm⟩ | ⟨ν, hν, m, hm⟩
  · obtain ⟨z, hzc, hCz⟩ :=
      (hcof_iz (s := .nil) (fun w hw => ⟨w, hw, le_rfl⟩) (fun w hw => ⟨w, hw, le_rfl⟩) m).1 u huc
    refine ⟨iterZero m .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [hval_iz, val]; simpa [veblenWith_zero] using hm.le
    · rw [hval_iz, val]
      have h0 : F^[m] 0 = (veblenWith F 0)^[m] 0 := by simp [veblenWith_zero]
      rw [h0]
      have hpos1 : (0 : Ord) < veblenWith F 1 (val b) := by
        simpa [tveb, sec_zero_eq, hl1] using tveb_pos 0 (lvlOrd 0 .nil 0) (val b)
      simpa [tveb, sec_zero_eq, hl1] using
        iterate_veblenWith_lt F_normal zero_lt_one hpos1 m
  · obtain ⟨b', e', hνb', hb'b, he'e, hCb'⟩ := ihb ν hν
    have h1ce' : rows 1 c e' :=
      rowOne_between hR (by decide) (hcd.le.trans hCb'.le) he'e.le h1ce
    have hPb' : Pat rows 0 .nil 0 b' c e' := ⟨⟨d, ⟨hcd, h2cd⟩, hCb'⟩, h1ce'⟩
    have hnb'_c := pat_reflect hR h1ce he'e hPb'
    have hnb'_d := (Cov.ex _).lift hR h2cd hnb'_c
    have hs_c := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_left hR hcd h2cd) hnb'_c
    have hs_d := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_right hR hcd h2cd) hnb'_d
    set s0 : TTm := appTm (.baseNode 0 .nil 0 b' .nil) (.zeroNode .nil .nil)
    obtain ⟨z, hzc, hCz⟩ := (hcof_iz hs_c hs_d m).1 u huc
    have hs0_val : val s0 = tveb 0 (lvlOrd 0 .nil 0) (val b') + 1 := by
      rw [val_appTm, val_baseNode, val, val, val, opow_zero, add_zero, add_zero]
    refine ⟨iterZero m s0, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [hval_iz, hs0_val]
      have hmono : veblenWith F (0 + 1) ν + 1 ≤ tveb 0 (lvlOrd 0 .nil 0) (val b') + 1 := by
        simp only [tveb, sec_zero_eq, hl1, zero_add]
        exact add_le_add_left ((isNormal_veblenWith F_normal 1).monotone hνb') 1
      have hiter : ∀ i : ℕ, F^[i] (veblenWith F (0 + 1) ν + 1) ≤
          F^[i] (tveb 0 (lvlOrd 0 .nil 0) (val b') + 1) := by
        intro i; induction i with
        | zero => exact hmono
        | succ i ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact F_normal.monotone ih
      have hm' : β ≤ F^[m] (veblenWith F (0 + 1) ν + 1) := by
        simpa [veblenWith_zero] using hm.le
      exact hm'.trans (hiter m)
    · rw [hval_iz, hs0_val]
      have h0 : ∀ x, F^[m] x = (veblenWith F 0)^[m] x := by intro x; simp [veblenWith_zero]
      rw [h0]
      have hlt1 : veblenWith F 1 (val b') + 1 < veblenWith F 1 (val b) := by
        simpa [tveb, sec_zero_eq, hl1] using add_one_lt_tveb_lvl (j := 0) (t := .nil) (k := 0) hb'b
      simpa [tveb, sec_zero_eq, hl1] using
        iterate_veblenWith_lt F_normal zero_lt_one hlt1 m

/-- Helper for `baseNode (j' + 1) .nil 0 b r` (`sec (j' + 1) (val b) = deriv (tveb j' · 0) (val b)`). -/
theorem dom_base_diag (hR : presents (· ≤ 2) false rows) {j' : ℕ} {b r : TTm} {u c d e y : Ord}
    (huc : u < c) (hP : Q rows (j' + 1) c d) (hCb : Cov rows b d e)
    (h1ce : rows 1 c e) (hCr : Cov rows r e y)
    (ihb : ∀ β < val b, ∃ s z, β ≤ val s ∧ val s < val b ∧ z < e ∧ Cov rows s d z)
    {β : Ord} (hβ : β < tveb (j' + 1) (lvlOrd (j' + 1) .nil 0) (val b)) :
    ∃ s z, β ≤ val s ∧ val s < tveb (j' + 1) (lvlOrd (j' + 1) .nil 0) (val b) ∧
      z < y ∧ Cov rows s u z := by
  have hl0 : lvlOrd (j' + 1) .nil 0 = 0 := by simp [lvlOrd, val]
  have hf : IsNormal (fun α => tveb j' α 0) :=
    isNormal_veblenWith_zero (sec_normal j') (sec_pos j')
  have hval_eq : tveb (j' + 1) (lvlOrd (j' + 1) .nil 0) (val b) =
      deriv (fun α => tveb j' α 0) (val b) := by
    rw [hl0, tveb, veblenWith_zero, sec_succ_eq]
  have hx_opow : (ω : Ord) ^ (deriv (fun α => tveb j' α 0) (val b)) =
      deriv (fun α => tveb j' α 0) (val b) := by
    rw [← hval_eq]; exact omega0_opow_tveb_lvl (j' + 1) .nil 0 (val b)
  have hx_fix : tveb j' (deriv (fun α => tveb j' α 0) (val b)) 0 =
      deriv (fun α => tveb j' α 0) (val b) := deriv_fp hf (val b)
  have hcd : c < d := Q.lt hP
  have hcy : c < y := (hcd.trans_le hCb.le).trans_le hCr.le
  have hβ' : β < deriv (fun α => tveb j' α 0) (val b) := by rwa [← hval_eq]
  rcases deriv_split hf (val b) β hβ' with ⟨m, hm⟩ | ⟨ν, hν, m, hm⟩
  · obtain ⟨z, hzc, hCz⟩ :=
      iterDiag_cofinal hR hP (s := .nil) (fun w hw => ⟨w, hw, le_rfl⟩) m u huc
    refine ⟨iterDiag j' m .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · exact hm.le.trans (by simpa [val] using iter_tveb_le_val_iterDiag j' .nil m)
    · rw [hval_eq]
      exact val_iterDiag_lt hx_opow hx_fix
        (by rw [val]; exact (isSuccLimit_of_opow_eq hx_opow).bot_lt) m
  · obtain ⟨b', e', hνb', hb'b, he'e, hCb'⟩ := ihb ν hν
    have h1ce' : rows 1 c e' :=
      rowOne_between hR (by decide) (hcd.le.trans hCb'.le) he'e.le h1ce
    have hPb' : Pat rows (j' + 1) .nil 0 b' c e' := ⟨⟨d, hP, hCb'⟩, h1ce'⟩
    have hnb'_c := pat_reflect hR h1ce he'e hPb'
    have hs_c := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_left hR hcd (Q.rowTwo hP)) hnb'_c
    set s0 : TTm := appTm (.baseNode (j' + 1) .nil 0 b' .nil) (.zeroNode .nil .nil)
    obtain ⟨z, hzc, hCz⟩ := iterDiag_cofinal hR hP hs_c m u huc
    have hs0_val : val s0 = deriv (fun α => tveb j' α 0) (val b') + 1 := by
      rw [val_appTm, val_baseNode, val, val, val, opow_zero, add_zero, add_zero,
        hl0, tveb, veblenWith_zero, sec_succ_eq]
    refine ⟨iterDiag j' m s0, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · have hmono : deriv (fun α => tveb j' α 0) ν + 1 ≤ val s0 := by
        rw [hs0_val]
        exact add_le_add_left ((isNormal_deriv (fun α => tveb j' α 0)).monotone hνb') 1
      have hiter : ∀ i : ℕ, (fun α => tveb j' α 0)^[i] (deriv (fun α => tveb j' α 0) ν + 1) ≤
          (fun α => tveb j' α 0)^[i] (val s0) := by
        intro i; induction i with
        | zero => exact hmono
        | succ i ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact hf.monotone ih
      exact hm.le.trans ((hiter m).trans (iter_tveb_le_val_iterDiag j' s0 m))
    · rw [hval_eq]
      have hs0_lt : val s0 < deriv (fun α => tveb j' α 0) (val b) := by
        rw [hs0_val, ← hval_eq]
        simpa [hl0, tveb, veblenWith_zero, sec_succ_eq] using
          add_one_lt_tveb_lvl (j := j' + 1) (t := .nil) (k := 0) hb'b
      exact val_iterDiag_lt hx_opow hx_fix hs0_lt m

/-- Helper for limit-level domination (`baseNode j t 0 b r` with `t ≠ .nil`). -/
theorem dom_base_lim (hR : presents (· ≤ 2) false rows) {j : ℕ} {t b r : TTm} (ht : t ≠ .nil)
    {u c γ d e y : Ord}
    (huc : u < c) (hP : Q rows j c γ) (hCt : Cov rows t γ d) (h1γd : rows 1 γ d)
    (hCb : Cov rows b d e) (h1ce : rows 1 c e) (hCr : Cov rows r e y)
    (iht : ∀ α < val t, ∃ s z, α ≤ val s ∧ val s < val t ∧ z < d ∧ Cov rows s γ z)
    (ihb : ∀ β < val b, ∃ s z, β ≤ val s ∧ val s < val b ∧ z < e ∧ Cov rows s d z)
    {β : Ord} (hβ : β < tveb j (lvlOrd j t 0) (val b)) :
    ∃ s z, β ≤ val s ∧ val s < tveb j (lvlOrd j t 0) (val b) ∧ z < y ∧ Cov rows s u z := by
  have htpos : (0 : Ord) < val t := val_pos_of_ne_nil ht
  have hlam_eq : lvlOrd j t 0 = ω * val t := lvlOrd_zero_of_ne_nil j ht
  have hlam : IsSuccLimit (ω * val t) := isSuccLimit_mul_left isSuccLimit_omega0 htpos
  have hγd : γ < d := Cov.lt_of_ne_nil ht hCt
  have hcd : c < d := (Q.lt hP).trans hγd
  have hcy : c < y := (hcd.trans_le hCb.le).trans_le hCr.le
  have hβ' : β < veblenWith (sec j) (ω * val t) (val b) := by
    simpa [tveb, hlam_eq] using hβ
  have hlevel_lt : ∀ {α' : Ord} {t' : TTm} (hα' : α' < val t) (ht' : val t' < val t) (m : ℕ),
      lvlOrd j t' (m + 1) < ω * val t := by
    intro α' t' _ ht' m
    have h1 : lvlOrd j t' (m + 1) ≤ ω * val t' + ((m + 2 : ℕ) : Ord) := by
      cases j with
      | zero =>
        have h1' : (1 : Ord) + ω * val t' ≤ ω * val t' + 1 := by
          rcases eq_zero_or_pos (val t') with h0 | hp
          · simp [h0]
          · rw [one_add_omega0_mul_of_pos hp]; exact le_self_add
        calc ((1 : Ord) + ω * val t') + ((m + 1 : ℕ) : Ord)
            ≤ (ω * val t' + 1) + ((m + 1 : ℕ) : Ord) := add_le_add_left h1' _
          _ = ω * val t' + ((1 : Ord) + ((m + 1 : ℕ) : Ord)) := add_assoc _ _ _
          _ = ω * val t' + ((m + 2 : ℕ) : Ord) := by congr 1; norm_cast; omega
      | succ j' =>
        simp only [lvlOrd]
        exact add_le_add_right (by exact_mod_cast (show m + 1 ≤ m + 2 by omega)) _
    have hlt : ω * val t' + ((m + 2 : ℕ) : Ord) < ω * val t' + ω :=
      (add_lt_add_iff_left _).2 (natCast_lt_omega0 (m + 2))
    have hle : ω * val t' + ω ≤ ω * val t := by
      rw [← mul_add_one]
      exact mul_le_mul_right (Order.add_one_le_of_lt ht') ω
    exact h1.trans_lt (hlt.trans_le hle)
  have hξ_lt_lvl : ∀ {α' : Ord} {t' : TTm} (hα't' : α' ≤ val t') (m : ℕ),
      ω * α' + (m : Ord) < lvlOrd j t' (m + 1) := by
    intro α' t' hα't' m
    have h1 : ω * α' ≤ lvlOrd j t' 0 := by
      cases j with
      | zero =>
        simp only [lvlOrd, Nat.cast_zero, add_zero]
        exact (mul_le_mul_right hα't' ω).trans le_add_self
      | succ j' =>
        simp only [lvlOrd, Nat.cast_zero, add_zero]
        exact mul_le_mul_right hα't' ω
    have h2 : (m : Ord) < ((m + 1 : ℕ) : Ord) := by exact_mod_cast Nat.lt_succ_self m
    have h3 : lvlOrd j t' (m + 1) = lvlOrd j t' 0 + ((m + 1 : ℕ) : Ord) := by
      cases j <;> simp [lvlOrd]
    rw [h3]
    exact (add_le_add_left h1 (m : Ord)).trans_lt ((add_lt_add_iff_left _).2 h2)
  rcases veblenWith_limit_split (sec_normal j) hlam (val b) β hβ' with
      ⟨ξ, hξ, hβξ⟩ | ⟨ν, hν, ξ, hξ, hβξ⟩
  · obtain ⟨α', hα', m, rfl⟩ := lt_omega0_mul_split hξ
    obtain ⟨t', d', hα't', ht't, hd'd, hCt'⟩ := iht α' hα'
    obtain ⟨b', hb'γ, hPb'⟩ := patBase_below_of_cov hR hP hγd h1γd hd'd hCt' (m + 1)
    have h1cb' : rows 1 c b' := PatBase.rowOne hR hPb'
    have hP' : Pat rows j t' (m + 1) .nil c b' := ⟨⟨b', hPb', le_rfl⟩, h1cb'⟩
    obtain ⟨z, hzc, hCz⟩ := pat_reflect hR (Q.rowOne hR hP) hb'γ hP' u huc
    refine ⟨.baseNode j t' (m + 1) .nil .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [val_baseNode, val, add_zero]
      exact hβξ.le.trans ((isNormal_veblenWith_zero (sec_normal j) (sec_pos j)).monotone
        (hξ_lt_lvl hα't' m).le)
    · rw [val_baseNode, val, add_zero, hlam_eq]
      have hlt_l := hlevel_lt hα' ht't m
      have hfp : veblenWith (sec j) (lvlOrd j t' (m + 1)) (veblenWith (sec j) (ω * val t) (val b)) =
          veblenWith (sec j) (ω * val t) (val b) :=
        veblenWith_veblenWith_of_lt (sec_normal j) hlt_l (val b)
      have hpos : (0 : Ord) < veblenWith (sec j) (ω * val t) (val b) :=
        veblenWith_pos (sec_normal j) (sec_pos j)
      exact ((isNormal_veblenWith (sec_normal j) _).strictMono hpos).trans_eq hfp
  · obtain ⟨α', hα', m, rfl⟩ := lt_omega0_mul_split hξ
    obtain ⟨t', d', hα't', ht't, hd'd, hCt'⟩ := iht α' hα'
    obtain ⟨b', e', hνb', hb'b, he'e, hCb'⟩ := ihb ν hν
    obtain ⟨b₀, hb₀γ, hPb₀⟩ := patBase_below_of_cov hR hP hγd h1γd hd'd hCt' (m + 1)
    have h1ce' : rows 1 c e' :=
      rowOne_between hR (by decide) (hcd.le.trans hCb'.le) he'e.le h1ce
    have hPL : PatLim rows j t (Cov rows t) c d := by
      cases t with
      | nil => exact (ht rfl).elim
      | atom _ => exact ⟨γ, hP, hCt, h1γd⟩
      | zeroNode _ _ => exact ⟨γ, hP, hCt, h1γd⟩
      | baseNode _ _ _ _ _ => exact ⟨γ, hP, hCt, h1γd⟩
    have hPb' : Pat rows j t 0 b' c e' := ⟨⟨d, hPL, hCb'⟩, h1ce'⟩
    have hnb'_c := pat_reflect hR h1ce he'e hPb'
    have hnb'_γ := (Cov.ex _).lift hR (Q.rowTwo hP) hnb'_c
    have hs_γ := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_right hR (Q.lt hP) (Q.rowTwo hP))
      hnb'_γ
    set s0 : TTm := appTm (.baseNode j t 0 b' .nil) (.zeroNode .nil .nil)
    obtain ⟨e₀, he₀γ, hCs0⟩ := hs_γ b₀ hb₀γ
    have h1ce₀ : rows 1 c e₀ :=
      rowOne_between hR (by decide) ((PatBase.lt hPb₀).le.trans hCs0.le) he₀γ.le (Q.rowOne hR hP)
    have hPfinal : Pat rows j t' (m + 1) s0 c e₀ := ⟨⟨b₀, hPb₀, hCs0⟩, h1ce₀⟩
    obtain ⟨z, hzc, hCz⟩ := pat_reflect hR (Q.rowOne hR hP) he₀γ hPfinal u huc
    have hs0_val : val s0 = veblenWith (sec j) (ω * val t) (val b') + 1 := by
      rw [val_appTm, val_baseNode, val, val, val, opow_zero, add_zero, add_zero, tveb, hlam_eq]
    refine ⟨.baseNode j t' (m + 1) s0 .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [val_baseNode, val, add_zero, hs0_val]
      have harg : veblenWith (sec j) (ω * val t) ν + 1 ≤
          veblenWith (sec j) (ω * val t) (val b') + 1 :=
        add_le_add_left ((isNormal_veblenWith (sec_normal j) _).monotone hνb') 1
      have h1 : veblenWith (sec j) (ω * α' + (m : Ord)) (veblenWith (sec j) (ω * val t) ν + 1) ≤
          veblenWith (sec j) (lvlOrd j t' (m + 1)) (veblenWith (sec j) (ω * val t) ν + 1) := by
        have hlt_ξ := hξ_lt_lvl hα't' m
        have hle_right := (isNormal_veblenWith (sec_normal j) (lvlOrd j t' (m + 1))).strictMono.le_apply
          (x := veblenWith (sec j) (ω * val t) ν + 1)
        exact ((isNormal_veblenWith (sec_normal j) _).monotone hle_right).trans_eq
          (veblenWith_veblenWith_of_lt (sec_normal j) hlt_ξ _)
      exact hβξ.le.trans (h1.trans ((isNormal_veblenWith (sec_normal j) _).monotone harg))
    · rw [val_baseNode, val, add_zero, hs0_val, hlam_eq]
      have hlt_l := hlevel_lt hα' ht't m
      have hfp : veblenWith (sec j) (lvlOrd j t' (m + 1)) (veblenWith (sec j) (ω * val t) (val b)) =
          veblenWith (sec j) (ω * val t) (val b) :=
        veblenWith_veblenWith_of_lt (sec_normal j) hlt_l (val b)
      have hs0_lt : veblenWith (sec j) (ω * val t) (val b') + 1 <
          veblenWith (sec j) (ω * val t) (val b) := by
        simpa [tveb, hlam_eq] using add_one_lt_tveb_lvl (j := j) (t := t) (k := 0) hb'b
      exact ((isNormal_veblenWith (sec_normal j) _).strictMono hs0_lt).trans_eq hfp


def embedOld : DotWilkenBridgeDisjointRank.TTm → TTm
  | .nil => .nil
  | .zeroNode b r => .zeroNode (embedOld b) (embedOld r)
  | .baseNode j t k b r => .baseNode j (embedOld t) k (embedOld b) (embedOld r)

theorem embedOld_val (t : DotWilkenBridgeDisjointRank.TTm) :
    val (embedOld t)=DotWilkenBridgeDisjointRank.val t := by
  induction t with
  | nil => rfl
  | zeroNode b r B R => simp only [embedOld,val,DotWilkenBridgeDisjointRank.val,B,R]
  | baseNode j t k b r T B R =>
    cases j <;> simp only [embedOld,val,DotWilkenBridgeDisjointRank.val,T,B,R]

theorem embedOld_cov {R : Rows} (t : DotWilkenBridgeDisjointRank.TTm) :
    ∀ u e, DotWilkenBridgeDisjointRank.Cov R t u e → Cov R (embedOld t) u e := by
  induction t with
  | nil => exact fun _ _ H=>H
  | zeroNode b r B IR =>
    intro u e H
    obtain ⟨p,⟨x,X,Y,Z⟩,K⟩ := H
    exact ⟨p,⟨x,X,B _ _ Y,Z⟩,IR _ _ K⟩
  | baseNode j t k b r T B IR =>
    have Lim : ∀ c d, DotWilkenBridgeDisjointRank.PatLim R j t
        (DotWilkenBridgeDisjointRank.Cov R t) c d →
          PatLim R j (embedOld t) (Cov R (embedOld t)) c d := by
      cases t with
      | nil => exact fun _ _ H=>H
      | zeroNode c d =>
        rintro x y ⟨p,Q,H,L⟩
        exact ⟨p,Q,T _ _ H,L⟩
      | baseNode k c n d e =>
        rintro x y ⟨p,Q,H,L⟩
        exact ⟨p,Q,T _ _ H,L⟩
    have S : ∀ k c d, DotWilkenBridgeDisjointRank.PatBase R j t k c d →
        PatBase R j (embedOld t) k c d := by
      intro i
      induction i with
      | zero => exact Lim
      | succ i IH =>
        rintro c d ⟨⟨w,F,L⟩,E⟩
        exact ⟨⟨w,IH _ _ F,L⟩,E⟩
    intro u e H
    obtain ⟨p,⟨x,X,⟨y,Y,Z⟩,L⟩,K⟩ := H
    exact ⟨p,⟨x,X,⟨y,S _ _ _ Y,B _ _ Z⟩,L⟩,IR _ _ K⟩

/-- **Unified Domination Theorem (`dom`) by plain structural induction on `TTm`.** -/
theorem dom (hR : presents (· ≤ 2) false rows) :
    ∀ (t : TTm) (u y : Ord), Cov rows t u y →
      ∀ β < val t, ∃ s z, β ≤ val s ∧ val s < val t ∧ z < y ∧ Cov rows s u z := by
  intro t
  induction t with
  | nil =>
    intro u y _ β hβ
    exact absurd hβ (not_lt.2 zero_le)
  | atom r IH =>
    rintro u y ⟨e,T,C⟩ β B
    rcases lt_add_cases B with L|⟨γ,G,rfl⟩
    · obtain ⟨s,d,H,S,D,F⟩ := tail_head_dominates_old_terms hR T L
      exact ⟨embedOld s,d,H.trans_eq (embedOld_val s).symm,
        ((embedOld_val s).trans_lt S).trans_le le_self_add,D.trans_le C.le,embedOld_cov s _ _ F⟩
    · obtain ⟨s,d,H,S,D,C'⟩ := IH e y C γ G
      exact ⟨.atom s,d,(add_le_add_iff_left _).2 H,
        (add_lt_add_iff_left _).2 S,D,⟨e,T,C'⟩⟩
  | zeroNode b r ihb ihr =>
    rintro u y ⟨z₁, ⟨x, hux, hCb, h1xz₁⟩, hCr⟩ β hβ
    rcases lt_add_cases hβ with hβ1 | ⟨δ, hδ, rfl⟩
    · obtain ⟨s, z, hβs, hsv, hzy, hCs⟩ :=
        dom_zeroNode hR hux hCb h1xz₁ hCr (fun α hα => ihb x z₁ hCb α hα) hβ1
      exact ⟨s, z, hβs, hsv.trans_le le_self_add, hzy, hCs⟩
    · obtain ⟨s, z, hδs, hsv, hzy, hCs⟩ := ihr z₁ y hCr δ hδ
      exact ⟨.zeroNode b s, z,
        by rw [val]; exact add_le_add_right hδs _,
        by rw [val]; exact (add_lt_add_iff_left _).2 hsv,
        hzy, ⟨z₁, ⟨x, hux, hCb, h1xz₁⟩, hCs⟩⟩
  | baseNode j t k b r iht ihb ihr =>
    rintro u y ⟨e, ⟨c, huc, ⟨d, hPB, hCb⟩, h1ce⟩, hCr⟩ β hβ
    rw [val_baseNode] at hβ
    rcases lt_add_cases hβ with hβ1 | ⟨δ, hδ, rfl⟩
    · have hmain : ∃ s z, β ≤ val s ∧ val s < tveb j (lvlOrd j t k) (val b) ∧
          z < y ∧ Cov rows s u z := by
        cases k with
        | succ k' =>
          obtain ⟨⟨b₀, hb₀, hb₀d⟩, h2cd⟩ := hPB
          exact dom_base_succ hR huc hb₀ hb₀d h2cd hCb h1ce hCr
            (fun α hα => ihb d e hCb α hα) hβ1
        | zero =>
          cases t with
          | nil =>
            cases j with
            | zero =>
              exact dom_base_zero_one hR huc hPB.1 hPB.2 hCb h1ce hCr
                (fun α hα => ihb d e hCb α hα) hβ1
            | succ j' =>
              exact dom_base_diag hR huc hPB hCb h1ce hCr
                (fun α hα => ihb d e hCb α hα) hβ1
          | atom r₁ =>
            obtain ⟨γ, hPγ, hCt, h1γd⟩ := hPB
            exact dom_base_lim hR (by simp) huc hPγ hCt h1γd hCb h1ce hCr
              (fun α hα => iht γ d hCt α hα) (fun α hα => ihb d e hCb α hα) hβ1
          | zeroNode b₁ r₁ =>
            obtain ⟨γ, hPγ, hCt, h1γd⟩ := hPB
            exact dom_base_lim hR (by simp) huc hPγ hCt h1γd hCb h1ce hCr
              (fun α hα => iht γ d hCt α hα) (fun α hα => ihb d e hCb α hα) hβ1
          | baseNode j₁ t₁ k₁ b₁ r₁ =>
            obtain ⟨γ, hPγ, hCt, h1γd⟩ := hPB
            exact dom_base_lim hR (by simp) huc hPγ hCt h1γd hCb h1ce hCr
              (fun α hα => iht γ d hCt α hα) (fun α hα => ihb d e hCb α hα) hβ1
      obtain ⟨s, z, hβs, hsv, hzy, hCs⟩ := hmain
      exact ⟨s, z, hβs, by rw [val_baseNode]; exact hsv.trans_le le_self_add, hzy, hCs⟩
    · obtain ⟨s, z, hδs, hsv, hzy, hCs⟩ := ihr e y hCr δ hδ
      exact ⟨.baseNode j t k b s, z,
        by rw [val_baseNode]; exact add_le_add_right hδs _,
        by rw [val_baseNode]; exact (add_lt_add_iff_left _).2 hsv,
        hzy, ⟨e, ⟨c, huc, ⟨d, hPB, hCb⟩, h1ce⟩, hCs⟩⟩

/-! ### 6. Rank, `idxBelow`, `PatBase` divisibility, and `Q rows j` divisibility -/

/-- Every `Cov rows t x y` with `rows 1 x y` forces `(ω : Ord) ^ val t ∣ x`. -/
theorem rank (hR : presents (· ≤ 2) false rows) :
    ∀ β : Ord, ∀ t : TTm, val t = β → ∀ x y : Ord, rows 1 x y → Cov rows t x y →
      (ω : Ord) ^ β ∣ x := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro t ht x y h1xy hCt
    subst ht
    refine opow_dvd_of_forall_lt fun γ hγ => opow_succ_dvd_of_cofinal fun u hu => ?_
    obtain ⟨s, z, hγs, hsv, hzy, hCs⟩ := dom hR t x y hCt γ hγ
    obtain ⟨z', hz'x, x', hux', hCx', hx'1⟩ := wrap_reflect hR h1xy hzy hCs u hu
    exact ⟨x', hux', hCx'.le.trans_lt hz'x,
      (opow_dvd_opow ω hγs).trans (ih (val s) hsv s rfl x' z' hx'1 hCx')⟩

/-- Below `coreBound`, every `Cov rows t x y` with `rows 1 x y` forces
`(ω : Ord) ^ val t ∣ idxBelow x`. -/
theorem rank_idx (hR : presents (· ≤ 2) false rows) :
    ∀ β : Ord, ∀ t : TTm, val t = β → ∀ x y : Ord, x < coreBound →
      rows 1 x y → Cov rows t x y → (ω : Ord) ^ β ∣ idxBelow x := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro t ht x y hxcb h1xy hCt
    subst ht
    refine opow_dvd_of_forall_lt fun γ hγ => opow_succ_dvd_of_cofinal fun α hα => ?_
    obtain ⟨w, hwx, hαw⟩ := exists_lt_of_lt_idxBelow hα
    have hw_lt_rx : w.1 < root (rows 1) x := lt_root_of_canonical_lt hR hwx
    obtain ⟨s, z, hγs, hsv, hzy, hCs⟩ := dom hR t x y hCt γ hγ
    have h1xz : rows 1 x z := rowOne_between hR (by decide) hCs.le hzy.le h1xy
    have h1ry : rows 1 (root (rows 1) x) y := (laws hR).trans (root_mem (laws hR) x) h1xy
    obtain ⟨z', hz'r, x', hwx', hCx', hx'1⟩ :=
      wrap_reflect_at hR h1ry (root_le (laws hR) x) hzy hCs h1xz w.1 hw_lt_rx
    have hx'_lt_rx : x' < root (rows 1) x := hCx'.le.trans_lt hz'r
    have hx'_cb : x' < coreBound := (hx'_lt_rx.trans_le (root_le (laws hR) x)).trans hxcb
    refine ⟨idxBelow x', hαw.trans_le (succ_valueIndex_le_idxBelow hwx'),
      idxBelow_lt_of_lt_root hR hxcb hx'_lt_rx, ?_⟩
    exact (opow_dvd_opow ω hγs).trans (ih (val s) hsv s rfl x' z' hx'_cb hx'1 hCx')

/-- Every `PatBase rows j t k c d` has a `<₂`-target `d' ≤ d` (`c < d' ∧ rows 2 c d'`). -/
theorem PatBase.exists_rowTwo {j : ℕ} {t : TTm} {k : ℕ} {c d : Ord}
    (hP : PatBase rows j t k c d) : ∃ d' ≤ d, c < d' ∧ rows 2 c d' := by
  cases k with
  | succ k' =>
    exact ⟨d, le_rfl, PatBase.lt hP, hP.2⟩
  | zero =>
    cases t with
    | nil => exact ⟨d, le_rfl, Q.lt hP, Q.rowTwo hP⟩
    | atom _ =>
      obtain ⟨γ, hPγ, hCt, _⟩ := hP
      exact ⟨γ, hCt.le, Q.lt hPγ, Q.rowTwo hPγ⟩
    | zeroNode _ _ =>
      obtain ⟨γ, hPγ, hCt, _⟩ := hP
      exact ⟨γ, hCt.le, Q.lt hPγ, Q.rowTwo hPγ⟩
    | baseNode _ _ _ _ _ =>
      obtain ⟨γ, hPγ, hCt, _⟩ := hP
      exact ⟨γ, hCt.le, Q.lt hPγ, Q.rowTwo hPγ⟩

/-- Every `PatBase rows j t k c d` and `β < tveb j (lvlOrd j t k) 0` yields a term `s : TTm`
with `β ≤ val s` that is `Cov`-cofinal below `c`. -/
theorem patBase_cofinal_c (hR : presents (· ≤ 2) false rows) {j : ℕ} {t : TTm} {k : ℕ}
    {c d : Ord} (hP : PatBase rows j t k c d) {β : Ord} (hβ : β < tveb j (lvlOrd j t k) 0) :
    ∃ s : TTm, β ≤ val s ∧ ∀ u < c, ∃ z < c, Cov rows s u z := by
  cases k with
  | succ k' =>
    obtain ⟨⟨b₀, hb₀, hb₀d⟩, h2cd⟩ := hP
    have hl : lvlOrd j t (k' + 1) = lvlOrd j t k' + 1 := lvlOrd_succ j t k'
    have hβ' : β < veblenWith (sec j) (lvlOrd j t k' + 1) 0 := by
      simpa [tveb, hl] using hβ
    rcases veblenWith_succ_split (sec_normal j) (lvlOrd j t k') 0 β hβ' with
        ⟨m, hm⟩ | ⟨ν, hν, _⟩
    · refine ⟨iterBase j t k' m .nil, ?_, ?_⟩
      · rw [val_iterBase, val]; exact hm.le
      · exact (iterBase_cofinal hR hb₀ hb₀d h2cd (s := .nil)
          (fun w hw => ⟨w, hw, le_rfl⟩) (fun w hw => ⟨w, hw, le_rfl⟩) m).1
    · exact absurd hν (not_lt.2 zero_le)
  | zero =>
    cases t with
    | nil =>
      cases j with
      | zero =>
        have hl1 : lvlOrd 0 .nil 0 = 1 := by simp [lvlOrd, val]
        have hβ' : β < veblenWith F (0 + 1) 0 := by
          simpa [tveb, sec_zero_eq, hl1] using hβ
        have hcd : c < d := hP.1
        have h2cd : rows 2 c d := hP.2
        have h1cd : rows 1 c d := rowOne_of_rowTwo hR h2cd
        let iterZero : ℕ → TTm → TTm := fun m s => Nat.rec s (fun _ acc => .zeroNode acc .nil) m
        have hval_iz : ∀ (s : TTm) (m : ℕ), val (iterZero m s) = F^[m] (val s) := by
          intro s m; induction m with
          | zero => rfl
          | succ m ih =>
            change val (.zeroNode (iterZero m s) .nil) = F^[m + 1] (val s)
            rw [val, val, add_zero, Function.iterate_succ_apply', ih]
        have hcof_iz : ∀ m : ℕ,
            (∀ w < c, ∃ z < c, Cov rows (iterZero m .nil) w z) ∧
            (∀ w < d, ∃ z < d, Cov rows (iterZero m .nil) w z) := by
          intro m; induction m with
          | zero => exact ⟨fun w hw => ⟨w, hw, le_rfl⟩, fun w hw => ⟨w, hw, le_rfl⟩⟩
          | succ m ih =>
            obtain ⟨_, ihd⟩ := ih
            obtain ⟨z, hzd, hCz⟩ := ihd c hcd
            have hc : ∀ w < c, ∃ z' < c, Cov rows (iterZero (m + 1) .nil) w z' := by
              intro w hw
              obtain ⟨z', hz'c, x', hwx', hCx', h1x'⟩ := wrap_reflect hR h1cd hzd hCz w hw
              exact ⟨z', hz'c, z', ⟨x', hwx', hCx', h1x'⟩, le_rfl⟩
            exact ⟨hc, (Cov.ex _).lift hR h2cd hc⟩
        rcases veblenWith_succ_split F_normal 0 0 β hβ' with ⟨m, hm⟩ | ⟨ν, hν, _⟩
        · refine ⟨iterZero m .nil, ?_, (hcof_iz m).1⟩
          rw [hval_iz, val]; simpa [veblenWith_zero] using hm.le
        · exact absurd hν (not_lt.2 zero_le)
      | succ j' =>
        have hl0 : lvlOrd (j' + 1) .nil 0 = 0 := by simp [lvlOrd, val]
        have hf : IsNormal (fun α => tveb j' α 0) :=
          isNormal_veblenWith_zero (sec_normal j') (sec_pos j')
        have hβ' : β < deriv (fun α => tveb j' α 0) 0 := by
          simpa [hl0, tveb, veblenWith_zero, sec_succ_eq] using hβ
        rcases deriv_split hf 0 β hβ' with ⟨m, hm⟩ | ⟨ν, hν, _⟩
        · refine ⟨iterDiag j' m .nil, ?_, ?_⟩
          · exact hm.le.trans (by simpa [val] using iter_tveb_le_val_iterDiag j' .nil m)
          · exact iterDiag_cofinal hR hP (s := .nil) (fun w hw => ⟨w, hw, le_rfl⟩) m
        · exact absurd hν (not_lt.2 zero_le)
    | atom r₁ =>
      set t₀ : TTm := .atom r₁
      have ht₀ : t₀ ≠ .nil := by simp [t₀]
      obtain ⟨γ, hPγ, hCt, h1γd⟩ := hP
      have htpos : (0 : Ord) < val t₀ := val_pos_of_ne_nil ht₀
      have hlam_eq : lvlOrd j t₀ 0 = ω * val t₀ := lvlOrd_zero_of_ne_nil j ht₀
      have hlam : IsSuccLimit (ω * val t₀) := isSuccLimit_mul_left isSuccLimit_omega0 htpos
      have hγd : γ < d := Cov.lt_of_ne_nil ht₀ hCt
      have hβ' : β < veblenWith (sec j) (ω * val t₀) 0 := by
        simpa [tveb, hlam_eq] using hβ
      rcases veblenWith_limit_split (sec_normal j) hlam 0 β hβ' with ⟨ξ, hξ, hβξ⟩ | ⟨ν, hν, _⟩
      · obtain ⟨α', hα', m, rfl⟩ := lt_omega0_mul_split hξ
        obtain ⟨t', d', hα't', _, hd'd, hCt'⟩ := dom hR t₀ γ d hCt α' hα'
        obtain ⟨b', hb'γ, hPb'⟩ := patBase_below_of_cov hR hPγ hγd h1γd hd'd hCt' (m + 1)
        have hP' : Pat rows j t' (m + 1) .nil c b' := ⟨⟨b', hPb', le_rfl⟩, PatBase.rowOne hR hPb'⟩
        refine ⟨.baseNode j t' (m + 1) .nil .nil, ?_, pat_reflect hR (Q.rowOne hR hPγ) hb'γ hP'⟩
        rw [val_baseNode, val, add_zero]
        have hξ_lt : ω * α' + (m : Ord) < lvlOrd j t' (m + 1) := by
          have h1 : ω * α' ≤ lvlOrd j t' 0 := by
            cases j with
            | zero =>
              simp only [lvlOrd, Nat.cast_zero, add_zero]
              exact (mul_le_mul_right hα't' ω).trans le_add_self
            | succ j' =>
              simp only [lvlOrd, Nat.cast_zero, add_zero]
              exact mul_le_mul_right hα't' ω
          have h2 : (m : Ord) < ((m + 1 : ℕ) : Ord) := by exact_mod_cast Nat.lt_succ_self m
          have h3 : lvlOrd j t' (m + 1) = lvlOrd j t' 0 + ((m + 1 : ℕ) : Ord) := by
            cases j <;> simp [lvlOrd]
          rw [h3]
          exact (add_le_add_left h1 (m : Ord)).trans_lt ((add_lt_add_iff_left _).2 h2)
        exact hβξ.le.trans ((isNormal_veblenWith_zero (sec_normal j) (sec_pos j)).monotone hξ_lt.le)
      · exact absurd hν (not_lt.2 zero_le)
    | zeroNode b₁ r₁ =>
      set t₀ : TTm := .zeroNode b₁ r₁
      have ht₀ : t₀ ≠ .nil := by simp [t₀]
      obtain ⟨γ, hPγ, hCt, h1γd⟩ := hP
      have htpos : (0 : Ord) < val t₀ := val_pos_of_ne_nil ht₀
      have hlam_eq : lvlOrd j t₀ 0 = ω * val t₀ := lvlOrd_zero_of_ne_nil j ht₀
      have hlam : IsSuccLimit (ω * val t₀) := isSuccLimit_mul_left isSuccLimit_omega0 htpos
      have hγd : γ < d := Cov.lt_of_ne_nil ht₀ hCt
      have hβ' : β < veblenWith (sec j) (ω * val t₀) 0 := by
        simpa [tveb, hlam_eq] using hβ
      rcases veblenWith_limit_split (sec_normal j) hlam 0 β hβ' with ⟨ξ, hξ, hβξ⟩ | ⟨ν, hν, _⟩
      · obtain ⟨α', hα', m, rfl⟩ := lt_omega0_mul_split hξ
        obtain ⟨t', d', hα't', _, hd'd, hCt'⟩ := dom hR t₀ γ d hCt α' hα'
        obtain ⟨b', hb'γ, hPb'⟩ := patBase_below_of_cov hR hPγ hγd h1γd hd'd hCt' (m + 1)
        have hP' : Pat rows j t' (m + 1) .nil c b' := ⟨⟨b', hPb', le_rfl⟩, PatBase.rowOne hR hPb'⟩
        refine ⟨.baseNode j t' (m + 1) .nil .nil, ?_, pat_reflect hR (Q.rowOne hR hPγ) hb'γ hP'⟩
        rw [val_baseNode, val, add_zero]
        have hξ_lt : ω * α' + (m : Ord) < lvlOrd j t' (m + 1) := by
          have h1 : ω * α' ≤ lvlOrd j t' 0 := by
            cases j with
            | zero =>
              simp only [lvlOrd, Nat.cast_zero, add_zero]
              exact (mul_le_mul_right hα't' ω).trans le_add_self
            | succ j' =>
              simp only [lvlOrd, Nat.cast_zero, add_zero]
              exact mul_le_mul_right hα't' ω
          have h2 : (m : Ord) < ((m + 1 : ℕ) : Ord) := by exact_mod_cast Nat.lt_succ_self m
          have h3 : lvlOrd j t' (m + 1) = lvlOrd j t' 0 + ((m + 1 : ℕ) : Ord) := by
            cases j <;> simp [lvlOrd]
          rw [h3]
          exact (add_le_add_left h1 (m : Ord)).trans_lt ((add_lt_add_iff_left _).2 h2)
        exact hβξ.le.trans ((isNormal_veblenWith_zero (sec_normal j) (sec_pos j)).monotone hξ_lt.le)
      · exact absurd hν (not_lt.2 zero_le)
    | baseNode j₁ t₁ k₁ b₁ r₁ =>
      set t₀ : TTm := .baseNode j₁ t₁ k₁ b₁ r₁
      have ht₀ : t₀ ≠ .nil := by simp [t₀]
      obtain ⟨γ, hPγ, hCt, h1γd⟩ := hP
      have htpos : (0 : Ord) < val t₀ := val_pos_of_ne_nil ht₀
      have hlam_eq : lvlOrd j t₀ 0 = ω * val t₀ := lvlOrd_zero_of_ne_nil j ht₀
      have hlam : IsSuccLimit (ω * val t₀) := isSuccLimit_mul_left isSuccLimit_omega0 htpos
      have hγd : γ < d := Cov.lt_of_ne_nil ht₀ hCt
      have hβ' : β < veblenWith (sec j) (ω * val t₀) 0 := by
        simpa [tveb, hlam_eq] using hβ
      rcases veblenWith_limit_split (sec_normal j) hlam 0 β hβ' with ⟨ξ, hξ, hβξ⟩ | ⟨ν, hν, _⟩
      · obtain ⟨α', hα', m, rfl⟩ := lt_omega0_mul_split hξ
        obtain ⟨t', d', hα't', _, hd'd, hCt'⟩ := dom hR t₀ γ d hCt α' hα'
        obtain ⟨b', hb'γ, hPb'⟩ := patBase_below_of_cov hR hPγ hγd h1γd hd'd hCt' (m + 1)
        have hP' : Pat rows j t' (m + 1) .nil c b' := ⟨⟨b', hPb', le_rfl⟩, PatBase.rowOne hR hPb'⟩
        refine ⟨.baseNode j t' (m + 1) .nil .nil, ?_, pat_reflect hR (Q.rowOne hR hPγ) hb'γ hP'⟩
        rw [val_baseNode, val, add_zero]
        have hξ_lt : ω * α' + (m : Ord) < lvlOrd j t' (m + 1) := by
          have h1 : ω * α' ≤ lvlOrd j t' 0 := by
            cases j with
            | zero =>
              simp only [lvlOrd, Nat.cast_zero, add_zero]
              exact (mul_le_mul_right hα't' ω).trans le_add_self
            | succ j' =>
              simp only [lvlOrd, Nat.cast_zero, add_zero]
              exact mul_le_mul_right hα't' ω
          have h2 : (m : Ord) < ((m + 1 : ℕ) : Ord) := by exact_mod_cast Nat.lt_succ_self m
          have h3 : lvlOrd j t' (m + 1) = lvlOrd j t' 0 + ((m + 1 : ℕ) : Ord) := by
            cases j <;> simp [lvlOrd]
          rw [h3]
          exact (add_le_add_left h1 (m : Ord)).trans_lt ((add_lt_add_iff_left _).2 h2)
        exact hβξ.le.trans ((isNormal_veblenWith_zero (sec_normal j) (sec_pos j)).monotone hξ_lt.le)
      · exact absurd hν (not_lt.2 zero_le)

/-- Every `PatBase rows j t k c d` satisfies `tveb j (lvlOrd j t k) 0 ∣ c`. -/
theorem veblen_dvd_patBase (hR : presents (· ≤ 2) false rows) {j : ℕ} {t : TTm} {k : ℕ}
    {c d : Ord} (hP : PatBase rows j t k c d) : tveb j (lvlOrd j t k) 0 ∣ c := by
  rw [← omega0_opow_tveb_lvl j t k 0]
  obtain ⟨d', _, hcd', h2cd'⟩ := PatBase.exists_rowTwo hP
  have h1cd' : rows 1 c d' := rowOne_of_rowTwo hR h2cd'
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
  obtain ⟨s, hβs, hcof⟩ := patBase_cofinal_c hR hP hβ
  obtain ⟨z, hzd', hCs⟩ := (Cov.ex s).lift hR h2cd' hcof c hcd'
  obtain ⟨z', hz'c, x', hux', hCx', hx'1⟩ := wrap_reflect hR h1cd' hzd' hCs u hu
  exact ⟨x', hux', hCx'.le.trans_lt hz'c,
    (opow_dvd_opow ω hβs).trans (rank hR _ s rfl x' z' hx'1 hCx')⟩

/-- Every `PatBase rows j t k c d` satisfies `tveb j (lvlOrd j t k) 0 ≤ c`. -/
theorem veblen_le_patBase (hR : presents (· ≤ 2) false rows) {j : ℕ} {t : TTm} {k : ℕ}
    {c d : Ord} (hP : PatBase rows j t k c d) : tveb j (lvlOrd j t k) 0 ≤ c :=
  Ordinal.le_of_dvd (PatBase.source_pos hR hP).ne' (veblen_dvd_patBase hR hP)

/-- Below `coreBound`, every `PatBase rows j t k c d` satisfies
`tveb j (lvlOrd j t k) 0 ∣ idxBelow c`. -/
theorem veblen_dvd_idxBelow_patBase (hR : presents (· ≤ 2) false rows) {j : ℕ} {t : TTm} {k : ℕ}
    {c d : Ord} (hc : c < coreBound) (hP : PatBase rows j t k c d) :
    tveb j (lvlOrd j t k) 0 ∣ idxBelow c := by
  rw [← omega0_opow_tveb_lvl j t k 0]
  obtain ⟨d', _, hcd', h2cd'⟩ := PatBase.exists_rowTwo hP
  have h1cd' : rows 1 c d' := rowOne_of_rowTwo hR h2cd'
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun α hα => ?_
  obtain ⟨w, hwc, hαw⟩ := exists_lt_of_lt_idxBelow hα
  have hw_lt_rc : w.1 < root (rows 1) c := lt_root_of_canonical_lt hR hwc
  obtain ⟨s, hβs, hcof⟩ := patBase_cofinal_c hR hP hβ
  obtain ⟨z, hzd', hCs⟩ := (Cov.ex s).lift hR h2cd' hcof c hcd'
  have hcz1 : rows 1 c z := rowOne_between hR (by decide) hCs.le hzd'.le h1cd'
  have hrd1 : rows 1 (root (rows 1) c) d' := (laws hR).trans (root_mem (laws hR) c) h1cd'
  obtain ⟨z', hz'r, x', hwx', hCx', hx'1⟩ :=
    wrap_reflect_at hR hrd1 (root_le (laws hR) c) hzd' hCs hcz1 w.1 hw_lt_rc
  have hx'_lt_rc : x' < root (rows 1) c := hCx'.le.trans_lt hz'r
  have hx'_cb : x' < coreBound := (hx'_lt_rc.trans_le (root_le (laws hR) c)).trans hc
  refine ⟨idxBelow x', hαw.trans_le (succ_valueIndex_le_idxBelow hwx'),
    idxBelow_lt_of_lt_root hR hc hx'_lt_rc, ?_⟩
  exact (opow_dvd_opow ω hβs).trans (rank_idx hR _ s rfl x' z' hx'_cb hx'1 hCx')

/-- Every `Q rows (j + 1) c d` satisfies `sec (j + 1) 0 ∣ c`. -/
theorem sec_dvd_Q (hR : presents (· ≤ 2) false rows) {j : ℕ} {c d : Ord}
    (hP : Q rows (j + 1) c d) : sec (j + 1) 0 ∣ c := by
  have h := veblen_dvd_patBase hR (j := j + 1) (t := .nil) (k := 0) hP
  simpa [lvlOrd, val, tveb, veblenWith_zero] using h

/-- Below `coreBound`, every `Q rows (j + 1) c d` satisfies `sec (j + 1) 0 ∣ idxBelow c`. -/
theorem sec_dvd_idxBelow_Q (hR : presents (· ≤ 2) false rows) {j : ℕ} {c d : Ord}
    (hc : c < coreBound) (hP : Q rows (j + 1) c d) : sec (j + 1) 0 ∣ idxBelow c := by
  have h := veblen_dvd_idxBelow_patBase hR (j := j + 1) (t := .nil) (k := 0) hc hP
  simpa [lvlOrd, val, tveb, veblenWith_zero] using h

#print axioms dom
#print axioms rank_idx
#print axioms veblen_dvd_idxBelow_patBase
#print axioms sec_dvd_idxBelow_Q
end LogicUnity.CrossRepo.DotWilkenBridgeSeededDisjointRank
