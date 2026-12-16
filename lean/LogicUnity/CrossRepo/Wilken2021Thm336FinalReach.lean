import LogicUnity.CrossRepo.Wilken2021Thm336Rest
import LogicUnity.CrossRepo.Wilken2021EvalLoc
/-!
# W20 — Def. 3.35 case 4.2: the structure of `mts` and of the pivot block

Notation: `n₀ > 0` is the pivot, `σ = α_{n₀-1}` its base, `γ = γ_{n₀,m-1}` the second-to-last
entry of the pivot block `tsσ(a)`, and `mts_γ(β₁) = (γ₁ = γ, …, γ_m, β₁)`.

* `loc_pos_eps`: a localization point of positive index below the end is an epsilon above the
  base. So every interior point of a `CovPath` is an epsilon.
* `covPath_last`, `covPath_ref`, `mts_split`: a `CovPath` from `γ` to `β₁` is
  `(γ, …, γ_m)⌢(β₁)`. Its body continues every reference chain ending in `γ`, and
  `β₁ ≤ µ_{γ_m}`. This gives the guard of `sk_{β₁}(γ_m)`.
* `refEnd_suffix`, `refEnd_rebase`, `refEnd_muWalk`: reference chains can be cut, moved to a
  higher base (with `muBase_between`), and read as µ-walks.
* `pivot_facts`: a block `tsσ(a)` of length `> 1` ends in `(…, γ, a)` with `γ ∈ E ∩ (σ, a)`,
  `a ≤ µσ_γ`, and `ts_γ(a) = (a)` (W17 `tsBase_step_single`).
* `reach_cov`: Lemma 3.32 of [Wilken 2021] in the direction used here. If `ts_γ(β₁)`'s chain,
  read from `γ`, is a µ-walk, then `mts_γ(β₁)` reaches `β₁` (W15 `mts_shortest`).
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021

/-! ### Localization points -/

/-- A localization point of positive index below the end is an epsilon above the base. -/
theorem loc_pos_eps {a b : TSOrd} (ha : IsE1 a) (A : IsTheta0 (baseΩ a) b) {i : ℕ}
    (h1 : 1 ≤ i) (hl : i < locLen (baseΩ a) b) :
    IsEps (loc (baseΩ a) b i) ∧ a < loc (baseΩ a) b i := by
  have L := baseLadder ha
  have dd := lvl_loc_lt L A h1 hl
  obtain ⟨e', gt⟩ := eps_of_argD_ne_zero L (loc_isTheta0 L A h1) (ne_of_gt (zero_le.trans_lt dd))
  rw [baseΩ_zero] at gt
  exact ⟨e', gt⟩

theorem theta_self {a : TSOrd} (ea : IsEps a) : IsTheta0 (baseΩ a) a :=
  evalTheta (.inr ea) (epsP₁₉ ea) le_rfl (lt_infOp (.inr ea))

theorem infOp_of_between {T g : TSOrd} (ht : IsE1 T) (eg : IsEps g) (Tg : T < g)
    (gu : g < infOp T) : infOp g = infOp T :=
  infOp_eq_of_mem_Ico ht (.inr eg) Tg.le gu

/-! ### The shape of µ-coverings -/

theorem covPath_getLast {t a : TSOrd} : ∀ {b s}, CovPath t a b s → s.getLast? = some b := by
  intro b s p
  cases p with
  | start => rfl
  | step => simp

theorem covPath_le {t a : TSOrd} (ha : IsE1 a) :
    ∀ {b s}, CovPath t a b s → IsTheta0 (baseΩ a) b → ∀ y ∈ s, y ≤ b := by
  intro b s p
  induction p with
  | start => intro _ y hy; rw [List.mem_singleton.mp hy]
  | @step b i s hi hm p ih =>
    intro hb y hy
    have L := baseLadder ha
    have lt := loc_lt_of_lt_locLen L hb hi
    rcases List.mem_append.mp hy with k | k
    · have hx : IsTheta0 (baseΩ a) (loc (baseΩ a) b i) := by
        rcases Nat.eq_zero_or_pos i with h0 | h1
        · subst h0
          rw [loc_zero, baseΩ_zero]
          rw [loc_zero, baseΩ_zero] at lt
          exact evalTheta ha ⟨L.principal_zero, L.zero_pos.ne'⟩ le_rfl (lt_infOp ha)
        · exact loc_isTheta0 L hb h1
      exact (ih hx y k).trans lt.le
    · rw [List.mem_singleton.mp k]

/-- The last edge of a `CovPath` from `a` to `b > a`. -/
theorem covPath_last {t a b : TSOrd} {s : List TSOrd} (ha : IsE1 a) (hA : IsTheta0 (baseΩ a) a)
    (hb : IsTheta0 (baseΩ a) b) (p : CovPath t a b s) (ab : a < b) :
    ∃ M x, s = M ++ [b] ∧ CovPath t a x M ∧ x < b ∧ b ≤ muBase t x ∧
      (x = a ∨ (IsEps x ∧ a < x)) ∧ IsTheta0 (baseΩ a) x := by
  cases p with
  | start => exact absurd ab (lt_irrefl _)
  | @step _ i s hi hm p =>
    have L := baseLadder ha
    refine ⟨s, _, rfl, p, loc_lt_of_lt_locLen L hb hi, hm, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with h0 | h1
      · left; rw [h0, loc_zero, baseΩ_zero]
      · right; exact loc_pos_eps ha hb h1 hi
    · rcases Nat.eq_zero_or_pos i with h0 | h1
      · rw [h0, loc_zero, baseΩ_zero]; exact hA
      · exact loc_isTheta0 L hb h1

/-- The body of a `CovPath` continues every reference chain ending in its start. -/
theorem covPath_ref {t a : TSOrd} (ea : IsEps a) :
    ∀ {b s}, CovPath t a b s → IsTheta0 (baseΩ a) b → b < infOp t → (b = a ∨ IsEps b) →
      ∀ c0, RefEnd t (c0 ++ [a]) a → ∃ s', s = a :: s' ∧ RefEnd t (c0 ++ a :: s') b := by
  intro b s p
  induction p with
  | start => intro _ _ _ c0 R; exact ⟨[], rfl, by simpa using R⟩
  | @step b i s hi hm p ih =>
    intro hb bu hbe c0 R
    have ha : IsE1 a := .inr ea
    have L := baseLadder ha
    have lt := loc_lt_of_lt_locLen L hb hi
    have facts : IsTheta0 (baseΩ a) (loc (baseΩ a) b i) ∧
        (loc (baseΩ a) b i = a ∨ IsEps (loc (baseΩ a) b i)) ∧ a ≤ loc (baseΩ a) b i := by
      rcases Nat.eq_zero_or_pos i with h0 | h1
      · subst h0
        rw [loc_zero, baseΩ_zero]
        exact ⟨theta_self ea, .inl rfl, le_rfl⟩
      · obtain ⟨e1, g1⟩ := loc_pos_eps ha hb h1 hi
        exact ⟨loc_isTheta0 L hb h1, .inr e1, g1.le⟩
    obtain ⟨s', rfl, R'⟩ := ih facts.1 (lt.trans bu) facts.2.1 c0 R
    have eb : IsEps b := hbe.resolve_left (fun e => by
      have k := facts.2.2.trans_lt lt
      rw [e] at k
      exact absurd k (lt_irrefl _))
    refine ⟨s' ++ [b], by simp, ?_⟩
    have k := RefEnd.step R' lt eb bu hm
    simpa using k

/-- **The shape of `mts_γ(β₁)`** when it reaches `β₁`: `(γ, …, γ_m)⌢(β₁)` with
`γ_m ∈ E ∩ (τ, β₁)`, `β₁ ≤ µ_{γ_m}`, and the body continues every chain ending in `γ`. -/
theorem mts_split {T g b : TSOrd} (ht : IsE1 T) (eg : IsEps g) (Tg : T < g) (gb : g < b)
    (pb : IsAddPrincipal b) (bu : b < infOp T) (hc : CovPath T g b (mts T g b)) :
    ∃ M y, mts T g b = M ++ [b] ∧ M.head? = some g ∧ M.getLast? = some y ∧ y < b ∧
      b ≤ muBase T y ∧ IsEps y ∧ T < y ∧ y < infOp T ∧ (∀ z ∈ M, z < b) ∧
      ∀ c0, RefEnd T (c0 ++ [g]) g → RefEnd T (c0 ++ M) y := by
  have hg : IsE1 g := .inr eg
  have gu : g < infOp T := gb.trans bu
  have bu' : b < infOp g := by rw [infOp_of_between ht eg Tg gu]; exact bu
  have hb : IsTheta0 (baseΩ g) b := evalTheta hg pb gb.le bu'
  obtain ⟨M, y, eM, p, yb, bm, ye, hy⟩ := covPath_last hg (theta_self eg) hb hc gb
  have yu : y < infOp T := yb.trans bu
  have ey : IsEps y := ye.elim (fun e => e ▸ eg) (fun h => h.1)
  have gy : g ≤ y := ye.elim (fun e => e.ge) (fun h => h.2.le)
  have R0 : RefEnd T ([] ++ [g]) g := by simpa using RefEnd.first Tg eg gu
  obtain ⟨s', hs', _⟩ := covPath_ref eg p hy yu (ye.imp id (fun h => h.1)) [] R0
  refine ⟨M, y, eM, by rw [hs']; rfl, covPath_getLast p, yb, bm, ey, Tg.trans_le gy, yu,
    fun z hz => (covPath_le hg p hy z hz).trans_lt yb, fun c0 R => ?_⟩
  obtain ⟨s'', hs'', R'⟩ := covPath_ref eg p hy yu (ye.imp id (fun h => h.1)) c0 R
  rw [hs'']; exact R'

/-! ### Reference chains -/

/-- Nonempty suffixes of reference chains are reference chains. -/
theorem refEnd_suffix {t : TSOrd} (c1 : List TSOrd) :
    ∀ (c2 : List TSOrd) {a : TSOrd}, RefEnd t (c1 ++ c2) a → c2 ≠ [] → RefEnd t c2 a := by
  intro c2
  induction c2 using List.reverseRecOn with
  | nil => intro a _ h; exact absurd rfl h
  | append_singleton c2 y ih =>
    intro a R _
    rw [← List.append_assoc] at R
    have ea : a = y := by
      have k := R.facts.1
      rw [List.getLast?_concat] at k
      exact (Option.some.inj k).symm
    subst ea
    by_cases h : c2 = []
    · subst h
      obtain ⟨_, ta, ey, yu, _⟩ := R.facts
      simpa using RefEnd.first ta ey yu
    · have hc : c1 ++ c2 ≠ [] := by simp [h]
      obtain ⟨e, R', ye, ey, yu, ym⟩ := R.snoc_inv hc
      exact RefEnd.step (ih R' h) ye ey yu ym

/-- A reference chain above `τ` whose entries lie above `γ ∈ E ∩ (τ, τ^∞)` is one above `γ`. -/
theorem refEnd_rebase {T g : TSOrd} (ht : IsE1 T) (eg : IsEps g) (Tg : T < g)
    (gu : g < infOp T) : ∀ {s a}, RefEnd T s a → (∀ y ∈ s.head?, g < y) → RefEnd g s a := by
  intro s a R
  induction R with
  | @first a ta ea au =>
    intro h
    exact .first (h a (by simp)) ea (by rw [infOp_of_between ht eg Tg gu]; exact au)
  | @step s a b R ab eb bu bm ih =>
    intro h
    have hs : ∀ y ∈ s.head?, g < y := by
      intro y hy
      apply h
      obtain ⟨z, w, rfl⟩ := List.exists_cons_of_ne_nil R.ne_nil
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      simp [hy]
    have R' := ih hs
    have ga := R'.facts.2.1
    obtain ⟨_, _, ea, au, _⟩ := R.facts
    refine .step R' ab eb (by rw [infOp_of_between ht eg Tg gu]; exact bu) ?_
    rw [← muBase_between ht eg ea Tg ga au]
    exact bm

/-- A reference chain, entered from `g` by a µ-edge, is a µ-walk from `g`. -/
theorem refEnd_muWalk {T : TSOrd} : ∀ {s a}, RefEnd T s a →
    ∀ g y, s.head? = some y → g < y → y ≤ muBase T g → MuWalk T g a (g :: s) := by
  intro s a R
  induction R with
  | @first a _ _ _ =>
    intro g y hy gy ym
    simp only [List.head?_cons, Option.some.injEq] at hy
    subst hy
    simpa using MuWalk.step (MuWalk.start (t := T) (a := g)) gy ym
  | @step s a b R ab _ _ bm ih =>
    intro g y hy gy ym
    obtain ⟨z, w, rfl⟩ := List.exists_cons_of_ne_nil R.ne_nil
    have k := ih g y (by simpa using hy) gy ym
    simpa using MuWalk.step k ab bm

/-! ### The pivot block -/

/-- **The pivot block** `tsσ(a)` of length `> 1` ends in `(…, γ, a)` with `γ ∈ E ∩ (σ, a)`,
`a ≤ µσ_γ`, and `ts_γ(a) = (a)`. -/
theorem pivot_facts {σ a : TSOrd} (hσ : IsE1 σ) (pa : IsAddPrincipal a) (ma : IsMultPrincipal a)
    (σa : σ ≤ a) (au : a < infOp σ) (h : 1 < (tsBase σ a).length) :
    ∃ w, tsBase σ a = w ++ [evalLast (tsBase σ a).dropLast, a] ∧
      IsEps (evalLast (tsBase σ a).dropLast) ∧ σ < evalLast (tsBase σ a).dropLast ∧
      evalLast (tsBase σ a).dropLast < a ∧ tsBase (evalLast (tsBase σ a).dropLast) a = [a] ∧
      a ≤ muBase σ (evalLast (tsBase σ a).dropLast) := by
  obtain ⟨_, H2, _, ⟨r, z, Er, _, Br⟩, H5⟩ := lemma_3_21_full hσ pa σa au
  obtain ⟨last, pre⟩ := H2 ma
  obtain ⟨s', hs'⟩ := List.getLast?_eq_some_iff.mp last
  have ne : s' ≠ [] := by
    rintro rfl
    rw [hs'] at h
    simp at h
  obtain ⟨w, γ, rfl⟩ : ∃ w γ, s' = w ++ [γ] := by
    rcases List.eq_nil_or_concat s' with h0 | ⟨w, γ, h0⟩
    · exact absurd h0 ne
    · exact ⟨w, γ, by rw [h0, List.concat_eq_append]⟩
  have eγ : evalLast (tsBase σ a).dropLast = γ := by
    rw [hs']; simp [evalLast]
  rw [eγ]
  have hr : r = w ++ [γ] := by
    rw [hs'] at Er; exact (List.append_singleton_inj.mp Er).1.symm
  obtain ⟨eg, σg, ga⟩ := Br γ (by rw [hr]; simp)
  have Eγ : tsBase σ γ = w ++ [γ] := pre w γ (by rw [hs']; exact List.prefix_append _ _)
  have am : a ≤ muBase σ γ := (H5 w γ a (by rw [hs']; simp)).1
  have E : tsBase σ a = tsBase σ γ ++ [a] := by rw [Eγ, hs']
  refine ⟨w, by rw [hs']; simp, eg, σg, ga, ?_, am⟩
  exact tsBase_step_single hσ eg σg pa ma ga au E

/-! ### Reachability (Lemma 3.32, the direction used in case 4.2) -/

/-- **`mts_γ(β₁)` reaches `β₁`** as soon as `(γ)⌢tsγ(β₁)` is a µ-walk. -/
theorem reach_cov {T g b : TSOrd} (ht : IsE1 T) (eg : IsEps g) (Tg : T < g) (gb : g < b)
    (pb : IsAddPrincipal b) (bu : b < infOp T)
    (W : MuWalk T g b (g :: tsMult g b)) : CovPath T g b (mts T g b) := by
  have hg : IsE1 g := .inr eg
  have bu' : b < infOp g := by rw [infOp_of_between ht eg Tg (gb.trans bu)]; exact bu
  have hb : IsTheta0 (baseΩ g) b := evalTheta hg pb gb.le bu'
  have sub : g :: tsMult g b ⊆ locList g b := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), by rw [loc_zero, baseΩ_zero]⟩
    · exact ((maxCandidate_iff hg hb).mp (tsMult_maxCov hg hb gb).1).1.subset hy
  exact (mts_shortest hg hb (W.toCov hg hb sub)).1

#print axioms loc_pos_eps
#print axioms theta_self
#print axioms infOp_of_between
#print axioms covPath_getLast
#print axioms covPath_le
#print axioms covPath_last
#print axioms covPath_ref
#print axioms mts_split
#print axioms refEnd_suffix
#print axioms refEnd_rebase
#print axioms refEnd_muWalk
#print axioms pivot_facts
#print axioms reach_cov
end LogicUnity.CrossRepo.Wilken2021
