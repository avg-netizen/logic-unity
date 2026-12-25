import LogicUnity.CrossRepo.GeminiMeasBothOmega

/-!
# Undecidability and uncomputable minimal copies for 3-mover patterns with sums along ω

This module resolves the bounded-mover undecidability threshold sub-item of Row 21 of
`BLOCKED-OPUS56.md` (Stage 3, one measure, `MainMeasBoth.JPat`, `N:measure-small-class` §1/§3):

In `GeminiMeasBothOmega`, `compilePat S` uses `1 + #add + 3 * #mul` movers (unbounded in `S`).
`N:measure-small-class` proved (by hand) that `1` mover is decidable along `ω`, and noted that
some fixed number `K` of movers is undecidable without computing `K`, leaving `2, ..., K-1` open.

Here we construct a uniform, explicit many-one reduction `compile3 : DiophSys → Σ n, JPat n`
using **exactly 3 movers** (`(compile3 S).2.movs.length = 3`, using only `<`, `+`, `Closed`, `1`,
`Ind`, and positive mover facts — no `Fx.mul` and no negative mover facts) and prove:

* `compile3_movs_length`: `(compilePat3 S).movs.length = 3` for every `DiophSys S`.
* `compile3_no_mul_no_neg_mov`: no `Fx.mul` and no negative mover facts.
* `compile3_sound`: soundness over every well-founded linear order `I`.
* `compile3_complete_nat`: completeness along `ℕ`.
* `compile3_iff_nat` and `compile3_iff_ord`: `S.HasPosSol` iff `(compilePat3 S)` occurs along `ℕ`,
  and equivalently along `Set.Iio α` for every infinite ordinal `α ≥ ω`.
* `decidable_three_movers_occ_implies_h10`, `min_list_three_movers_implies_h10`,
  `candidate_space_three_movers_implies_h10`: deciding occurrence, listing minimal copies, or
  bounding candidate copies for `JPat` with `movs.length ≤ 3` along `ω` decides `DiophSys.HasPosSol`.

This pins the undecidability threshold to `K ≤ 3`, leaving only `2` movers open.
-/

namespace LogicUnity.CrossRepo.GeminiMeasThreeMovers

open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt ren)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainMeasExp
open LogicUnity.CrossRepo.MainMeasBoth
open LogicUnity.CrossRepo.GeminiMeasBothOmega

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ### Piecewise-linear strictly monotone maps on `ℕ` -/

section PiecewiseMono

/-- A non-empty linear segment mapping `[s, e)` via `x ↦ t + (x - s) * d`. -/
structure Seg where
  s : ℕ
  e : ℕ
  t : ℕ
  d : ℕ

/-- Evaluate a list of segments starting from `(prevX, prevY)`. -/
def evalSegs (prevX prevY : ℕ) : List Seg → ℕ → ℕ
  | [], x => prevY + (x - prevX)
  | seg :: rest, x =>
    if x < seg.s then prevY + (x - prevX)
    else if x < seg.e then seg.t + (x - seg.s) * seg.d
    else evalSegs (seg.e - 1) (seg.t + (seg.e - 1 - seg.s) * seg.d) rest x

/-- Validity invariant ensuring `evalSegs prevX prevY segs` is strictly monotone on `x ≥ prevX`
and agrees with every `seg ∈ segs` on `[seg.s, seg.e)`. -/
def SegsOk (minX prevX prevY : ℕ) : List Seg → Prop
  | [] => True
  | seg :: rest =>
    minX ≤ seg.s ∧
    prevX ≤ seg.s ∧
    seg.s < seg.e ∧
    1 ≤ seg.d ∧
    prevY + (seg.s - prevX) ≤ seg.t ∧
    SegsOk seg.e (seg.e - 1) (seg.t + (seg.e - 1 - seg.s) * seg.d) rest

private theorem evalSegs_gt {minX prevX prevY : ℕ} :
    ∀ {segs : List Seg}, SegsOk minX prevX prevY segs → ∀ {y : ℕ}, prevX < y →
      prevY < evalSegs prevX prevY segs y
  | [], _, y, hy => by simp [evalSegs]; omega
  | seg :: rest, ⟨_, hpx, hse, hd, ht, hrest⟩, y, hy => by
    simp only [evalSegs]
    split_ifs with h1 h2
    · omega
    · by_cases hlt : prevX < seg.s
      · have : 0 ≤ (y - seg.s) * seg.d := Nat.zero_le _
        omega
      · have hys : 1 ≤ y - seg.s := by omega
        have hmul : 1 ≤ (y - seg.s) * seg.d := Nat.mul_le_mul hys hd
        omega
    · have hgt : seg.e - 1 < y := by omega
      have hrec := evalSegs_gt hrest hgt
      have : prevY ≤ seg.t + (seg.e - 1 - seg.s) * seg.d := by omega
      omega

private theorem evalSegs_strictMono_ge {minX prevX prevY : ℕ} :
    ∀ {segs : List Seg}, SegsOk minX prevX prevY segs →
      ∀ {x y : ℕ}, prevX ≤ x → x < y →
        evalSegs prevX prevY segs x < evalSegs prevX prevY segs y
  | [], _, x, y, hx, hxy => by simp [evalSegs]; omega
  | seg :: rest, ⟨_, hpx, hse, hd, ht, hrest⟩, x, y, hx, hxy => by
    simp only [evalSegs]
    split_ifs with hx1 hy1 hy2 hx2 hy3 hy4
    · omega
    · have : 0 ≤ (y - seg.s) * seg.d := Nat.zero_le _
      omega
    · have hrec := evalSegs_gt (y := y) hrest (by omega)
      have : 0 ≤ (seg.e - 1 - seg.s) * seg.d := Nat.zero_le _
      omega
    · omega
    · have hlt : x - seg.s < y - seg.s := by omega
      have hmul : (x - seg.s) * seg.d < (y - seg.s) * seg.d :=
        Nat.mul_lt_mul_of_pos_right hlt (by omega)
      omega
    · have hrec := evalSegs_gt (y := y) hrest (by omega)
      have hle : (x - seg.s) * seg.d ≤ (seg.e - 1 - seg.s) * seg.d :=
        Nat.mul_le_mul_right seg.d (by omega)
      omega
    · omega
    · omega
    · exact evalSegs_strictMono_ge hrest (by omega) hxy

private theorem evalSegs_strictMono {segs : List Seg} (hok : SegsOk 0 0 0 segs) :
    StrictMono (evalSegs 0 0 segs) :=
  fun _ _ hxy => evalSegs_strictMono_ge hok (Nat.zero_le _) hxy

private theorem segsOk_minX_le {minX prevX prevY : ℕ} :
    ∀ {segs : List Seg}, SegsOk minX prevX prevY segs →
      ∀ {seg : Seg}, seg ∈ segs → minX ≤ seg.s
  | [], _, _, hmem => absurd hmem List.not_mem_nil
  | hd :: rest, ⟨hmx, _, hse, _, _, hrest⟩, seg, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hmx
    · exact le_trans (le_trans hmx hse.le) (segsOk_minX_le hrest hmem')

private theorem evalSegs_mem {minX prevX prevY : ℕ} :
    ∀ {segs : List Seg}, SegsOk minX prevX prevY segs →
      ∀ {seg : Seg}, seg ∈ segs → ∀ {x : ℕ}, seg.s ≤ x → x < seg.e →
        evalSegs prevX prevY segs x = seg.t + (x - seg.s) * seg.d
  | [], _, _, hmem, _, _, _ => absurd hmem List.not_mem_nil
  | hd :: rest, ⟨_, _, hse, _, _, hrest⟩, seg, hmem, x, hxs, hxe => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [evalSegs, not_lt.mpr hxs, hxe, ↓reduceIte]
    · have hge : hd.e ≤ seg.s := segsOk_minX_le hrest hmem'
      simp only [evalSegs, not_lt.mpr (by omega : hd.s ≤ x), not_lt.mpr (by omega : hd.e ≤ x),
        ↓reduceIte]
      exact evalSegs_mem hrest hmem' hxs hxe

private theorem evalSegs_ge_all {minX prevX prevY : ℕ} :
    ∀ {segs : List Seg}, SegsOk minX prevX prevY segs →
      ∀ {x : ℕ}, (∀ seg ∈ segs, seg.e ≤ x) →
        evalSegs prevX prevY segs x ≥ prevY + (x - prevX) := by
  intro segs hok x hx
  induction segs generalizing minX prevX prevY with
  | nil => simp [evalSegs]
  | cons hd rest ih =>
    rcases hok with ⟨_, hpx, hse, hd1, ht, hrest⟩
    have hde : hd.e ≤ x := hx hd List.mem_cons_self
    simp only [evalSegs, not_lt.mpr (by omega : hd.s ≤ x), not_lt.mpr hde, ↓reduceIte]
    have hrec := ih hrest (fun s hs => hx s (List.mem_cons_of_mem _ hs))
    have : (hd.e - 1 - hd.s) * hd.d ≥ hd.e - 1 - hd.s :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- Append lemma for `SegsOk`: if `l1` is valid and its final endpoint `(lastX, lastY)`
satisfies the transition into `l2`, then `l1 ++ l2` is valid. -/
private def lastState (minX prevX prevY : ℕ) : List Seg → ℕ × ℕ × ℕ
  | [] => (minX, prevX, prevY)
  | seg :: rest =>
    lastState seg.e (seg.e - 1) (seg.t + (seg.e - 1 - seg.s) * seg.d) rest

private theorem segsOk_append {minX prevX prevY : ℕ} :
    ∀ {l1 l2 : List Seg},
      SegsOk minX prevX prevY l1 →
      (let st := lastState minX prevX prevY l1
       SegsOk st.1 st.2.1 st.2.2 l2) →
      SegsOk minX prevX prevY (l1 ++ l2)
  | [], _, _, h2 => h2
  | _ :: _, _, ⟨h1, h2, h3, h4, h5, hrest⟩, htail =>
    ⟨h1, h2, h3, h4, h5, segsOk_append hrest htail⟩

private theorem segsOk_weaken {m1 m2 p1 p2 y1 y2 : ℕ} {segs : List Seg}
    (hm : m2 ≤ m1) (hp : p2 ≤ p1) (hy : ∀ s, m1 ≤ s → y2 + (s - p2) ≤ y1 + (s - p1))
    (hok : SegsOk m1 p1 y1 segs) : SegsOk m2 p2 y2 segs := by
  cases segs with
  | nil => trivial
  | cons seg rest =>
    rcases hok with ⟨h1, h2, h3, h4, h5, hrest⟩
    exact ⟨le_trans hm h1, le_trans hp h2, h3, h4, le_trans (hy seg.s h1) h5, hrest⟩

end PiecewiseMono

/-! ### Local normal-form and orbit-list lemmas -/

section LocalHelpers

variable {I : Type v} [LinearOrder I]

private theorem put_length_le (a : Nm I) : ∀ K : Tm I, (put nlt a K).length ≤ K.length + 1
  | [] => le_rfl
  | b :: K' => by simp only [put]; split <;> simp

private theorem put_eq_cons_of_length_eq (a : Nm I) :
    ∀ {K : Tm I}, (put nlt a K).length = K.length + 1 → put nlt a K = a :: K
  | [], _ => rfl
  | b :: K', h => by
    simp only [put] at h ⊢
    split at h
    · simp at h
    · rename_i hlt; simp [hlt]

private theorem nrm_length_le : ∀ L : Tm I, (nrm L).length ≤ L.length
  | [] => le_rfl
  | a :: L => (put_length_le (nf a) (nrm L)).trans (Nat.add_le_add_right (nrm_length_le L) 1)

private theorem nrm_eq_self_of_length_eq :
    ∀ {K : Tm I}, (∀ t ∈ K, nf t = t) → (nrm K).length = K.length → nrm K = K
  | [], _, _ => rfl
  | a :: K', hnf, hlen => by
    have ha : nf a = a := hnf a List.mem_cons_self
    have hK' : ∀ t ∈ K', nf t = t := fun t ht => hnf t (List.mem_cons_of_mem _ ht)
    have h1 : (put nlt a (nrm K')).length ≤ (nrm K').length + 1 := put_length_le a (nrm K')
    have h2 : (nrm K').length ≤ K'.length := nrm_length_le K'
    have hlen' : (put nlt a (nrm K')).length = K'.length + 1 := by simpa [nrm, ha] using hlen
    have hKlen : (nrm K').length = K'.length := by omega
    have hKe : nrm K' = K' := nrm_eq_self_of_length_eq hK' hKlen
    change put nlt (nf a) (nrm K') = a :: K'
    rw [ha, hKe]
    exact put_eq_cons_of_length_eq a (by simpa [hKe] using hlen')

private theorem nf_ren {J : Type*} (σ : I → J) (t : Nm I) : nf (ren σ t) = ren σ (nf t) := by
  obtain ⟨_ | i, l⟩ := t <;> rfl

private theorem nlt_ren_strict {J : Type*} [LinearOrder J] {σ : I → J} (hσ : StrictMono σ)
    (a b : Nm I) : nlt (ren σ a) (ren σ b) = nlt a b :=
  MainMeasExp.nlt_ren (B := fun _ => True) (fun _ _ _ _ h => hσ h) (fun _ _ => trivial) (fun _ _ => trivial)

private theorem put_ren {J : Type*} [LinearOrder J] {σ : I → J} (hσ : StrictMono σ) (a : Nm I) :
    ∀ K : Tm I, put nlt (ren σ a) (K.map (ren σ)) = (put nlt a K).map (ren σ)
  | [] => rfl
  | b :: K' => by simp only [List.map_cons, put, nlt_ren_strict hσ]; split <;> simp

private theorem nrm_ren {J : Type*} [LinearOrder J] {σ : I → J} (hσ : StrictMono σ) :
    ∀ L : Tm I, nrm (L.map (ren σ)) = (nrm L).map (ren σ)
  | [] => rfl
  | a :: L => by
    change put nlt (nf (ren σ a)) (nrm (L.map (ren σ))) = (put nlt (nf a) (nrm L)).map (ren σ)
    rw [nf_ren, nrm_ren hσ L, put_ren hσ]

private theorem nrm_idem_tm (L : Tm I) : nrm (nrm L) = nrm L := by
  have r₁ := isRegular_aleph_one.{0}
  have h₁ := aleph0_lt_aleph_one.{0}
  exact ((nrm_iff (nrm L)).mpr ⟨fun t ht => by
    obtain ⟨u, -, rfl⟩ := nrm_mem ht; exact nf_idem u, by
    obtain ⟨s, g⟩ := fine_nonempty r₁ h₁ (supp L)
    exact (nrm_spec h₁ g fun t ht => over_supp L ht).2.1⟩)

private theorem nlt_seed_ge {i j : I} (h : j ≤ i) :
    nlt (some i, ([] : List ℕ)) (some j, []) = false := by
  simp only [nlt, not_lt.mpr h, decide_false, Bool.false_or]
  by_cases he : i = j
  · subst he; simp [MainMeasCalc.norm, MainMeasCalc.ltL]
  · simp [he]

private theorem nlt_asym (a b : Nm I) (h : nlt a b = true) : nlt b a = false := by
  obtain ⟨_ | i, l1⟩ := a <;> obtain ⟨_ | j, l2⟩ := b
  · simp only [nlt] at h ⊢
    exact Bool.eq_false_iff.mpr fun h2 =>
      lt_asymm ((MainMeasCalc.ltL_iff.{0} (MainMeasCalc.norm_dec l1) (MainMeasCalc.norm_dec l2)).mp h)
        ((MainMeasCalc.ltL_iff.{0} (MainMeasCalc.norm_dec l2) (MainMeasCalc.norm_dec l1)).mp h2)
  · simp [nlt]
  · simp [nlt] at h
  · simp only [nlt] at h ⊢
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [not_lt.mpr hij.le, hij.ne']
    · simp only [lt_irrefl, decide_false, decide_true, Bool.false_or, Bool.true_and] at h ⊢
      exact Bool.eq_false_iff.mpr fun h2 =>
        lt_asymm ((MainMeasCalc.ltL_iff.{0} (MainMeasCalc.norm_dec l1) (MainMeasCalc.norm_dec l2)).mp h)
          ((MainMeasCalc.ltL_iff.{0} (MainMeasCalc.norm_dec l2) (MainMeasCalc.norm_dec l1)).mp h2)
    · simp [not_lt.mpr hji.le, hji.ne'] at h

private theorem orbitList_length (σ : I → I) (a : I) : ∀ k, (orbitList σ a k).length = k
  | 0 => rfl
  | k + 1 => by simp [orbitList, orbitList_length σ a k]

private theorem orbitList_map_append (σ : I → I) (a : I) :
    ∀ k, (orbitList σ a k).map (ren σ) ++ [(some a, [])] = (some (σ^[k] a), []) :: orbitList σ a k
  | 0 => rfl
  | k + 1 => by
    simp only [orbitList, List.map_cons, List.cons_append, ren, Option.map_some]
    rw [orbitList_map_append σ a k, ← Function.iterate_succ_apply' σ k a]

private theorem orbitList_append (σ : I → I) (a : I) (m : ℕ) :
    ∀ n, orbitList σ (σ^[m] a) n ++ orbitList σ a m = orbitList σ a (m + n)
  | 0 => rfl
  | n + 1 => by
    simp only [orbitList, List.cons_append, ← Function.iterate_add_apply, Nat.add_comm n m]
    rw [orbitList_append σ a m n]
    rfl

private theorem orbitList_mem_nf (σ : I → I) (a : I) :
    ∀ k, ∀ t ∈ orbitList σ a k, nf t = t
  | 0, _, ht => absurd ht List.not_mem_nil
  | k + 1, t, ht => by
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · exact orbitList_mem_nf σ a k t ht

private theorem strictMono_iterate {σ : I → I} (hσ : StrictMono σ) {a : I} (ha : a < σ a) :
    StrictMono (fun k => σ^[k] a) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply' σ (k + 1), Function.iterate_succ_apply' σ k]
    exact hσ (by rwa [← Function.iterate_succ_apply' σ k])

private theorem orbitList_nrm {σ : I → I} (hσ : StrictMono σ) {a : I} (ha : a < σ a) :
    ∀ k, nrm (orbitList σ a k) = orbitList σ a k
  | 0 => rfl
  | k + 1 => by
    have hmono := strictMono_iterate hσ ha
    rw [nrm_iff]
    refine ⟨orbitList_mem_nf σ a (k + 1), ?_⟩
    clear ha
    induction k with
    | zero => simp [orbitList, Down]
    | succ k ih =>
      refine List.pairwise_cons.mpr ⟨fun t ht => ?_, ih⟩
      have hmem : ∀ m, ∀ u ∈ orbitList σ a m, ∃ r < m, u = (some (σ^[r] a), []) := by
        intro m
        induction m with
        | zero => intro _ hu; exact absurd hu List.not_mem_nil
        | succ m ihm =>
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact ⟨m, Nat.lt_succ_self m, rfl⟩
          · obtain ⟨r, hr, rfl⟩ := ihm u hu
            exact ⟨r, Nat.lt_succ_of_lt hr, rfl⟩
      obtain ⟨r, hr, rfl⟩ := hmem (k + 1) t ht
      exact nlt_seed_ge (hmono hr).le

private theorem orbitList_eq_of_eq (σ : I → I) (a : I) :
    ∀ (L : Tm I) (b : I),
      (some b, ([] : List ℕ)) :: L = L.map (ren σ) ++ [(some a, [])] →
      L = orbitList σ a L.length ∧ b = σ^[L.length] a
  | [], b, h => by
    simp only [List.map_nil, List.nil_append, List.cons.injEq, Prod.mk.injEq, Option.some.injEq] at h
    exact ⟨rfl, h.1.1⟩
  | t :: L', b, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨o, l⟩ := t
    cases o with
    | none => simp [ren] at h1
    | some s' =>
      simp only [ren, Option.map_some, Prod.mk.injEq, Option.some.injEq] at h1
      obtain ⟨hs', hl⟩ := h1
      subst hl
      obtain ⟨hL', hb'⟩ := orbitList_eq_of_eq σ a L' s' h2
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons, orbitList]; rw [← hb', ← hL']
      · simp only [List.length_cons, Function.iterate_succ_apply', ← hb', hs']

private theorem map_orbitList_eq_imp {σ τ : I → I} {a b : I} :
    ∀ {k : ℕ}, (orbitList σ a k).map (ren τ) = orbitList σ b k →
      ∀ r < k, τ (σ^[r] a) = σ^[r] b
  | 0, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | k + 1, h, r, hr => by
    simp only [orbitList, List.map_cons, ren, Option.map_some, List.cons.injEq,
      Prod.mk.injEq, Option.some.injEq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact map_orbitList_eq_imp h.2 r hlt
    · exact h.1.1

private theorem iter_add_nat (d a : ℕ) : ∀ k, ((· + d)^[k]) a = a + k * d
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iter_add_nat d a k]
    ring

private theorem orbitList_map_congr {σ τ : ℕ → ℕ} {a b : ℕ} :
    ∀ {k : ℕ} {f : ℕ → ℕ},
      (∀ r < k, f (σ^[r] a) = τ^[r] b) →
      (orbitList σ a k).map (ren f) = orbitList τ b k
  | 0, _, _ => rfl
  | k + 1, f, hf => by
    simp only [orbitList, List.map_cons, ren, Option.map_some, List.cons.injEq,
      Prod.mk.injEq, Option.some.injEq, and_true]
    exact ⟨hf k (Nat.lt_succ_self k),
      orbitList_map_congr fun r hr => hf r (Nat.lt_succ_of_lt hr)⟩

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

private theorem seed_of_facts {p : (plus r h).Iter I}
    (hc : Closed r h p) (hi : Ind r h p) (ho : p ≠ pt r h [(none, [])]) :
    ∃ s : I, p = pt r h [(some s, [])] := by
  rcases (closed_iff r h p).mp hc with rfl | rfl | ⟨s, rfl⟩
  · have := (ind_name r h ([] : Tm I)).mp hi; simp [nrm] at this
  · exact absurd rfl ho
  · exact ⟨s, (pt_seed r h s).symm⟩

private theorem seed_lt_iff {a b : I} :
    pt r h [(some a, [])] < pt r h [(some b, [])] ↔ a < b := by
  rw [← cmp_iff r h]
  simp [MainMeasSum.cmp, nrm, put, nf, ltG_cons, ltG_nil, nlt, MainMeasCalc.norm, MainMeasCalc.ltL]

private theorem nrm_singleton_seed (i : I) : nrm [(some i, ([] : List ℕ))] = [(some i, [])] := rfl

private theorem pt_lt_seed_head {L : Tm I} {b : I} (hL : nrm L = L)
    (hlt : pt r h L < pt r h [(some b, [])]) :
    nrm ((some b, []) :: L) = (some b, []) :: L := by
  cases L with
  | nil => rfl
  | cons t L' =>
    have hcmp : MainMeasSum.cmp (t :: L') [(some b, [])] = true := (cmp_iff r h _ _).mpr hlt
    simp only [MainMeasSum.cmp, hL, nrm_singleton_seed, ltG_cons, ltG_nil, Bool.false_eq_true,
      and_false, or_false] at hcmp
    have hge : nlt (some b, ([] : List ℕ)) t = false := nlt_asym t (some b, []) hcmp
    change put nlt (some b, []) (nrm (t :: L')) = (some b, []) :: t :: L'
    rw [hL]
    simp [put, hge]

private theorem strictMono_id_le [WellFoundedLT I] {σ : I → I} (hσ : StrictMono σ) (x : I) :
    x ≤ σ x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_contra hlt
    have hx : σ x < x := not_le.mp hlt
    exact (not_le.mpr (hσ hx)) (ih (σ x) hx)

private theorem orbit_sound [WellFoundedLT I]
    {σ : I → I} (hσ : StrictMono σ) {sa sb : I} {x : (plus r h).Iter I}
    (hab : pt r h [(some sa, [])] < pt r h [(some sb, [])])
    (hxb : x < pt r h [(some sb, [])])
    (heq : iadd r h (pt r h [(some sb, [])]) x =
           iadd r h ((plus r h).ext hσ x) (pt r h [(some sa, [])])) :
    ∃ k : ℕ, 0 < k ∧ x = pt r h (orbitList σ sa k) ∧ sb = σ^[k] sa ∧ sa < σ sa := by
  obtain ⟨L0, rfl⟩ := all_named r h x
  set L := nrm L0
  have hL : nrm L = L := nrm_idem_tm L0
  have hpt : pt r h L0 = pt r h L := (pt_eq_iff r h L0 L).mpr hL.symm
  rw [hpt] at hxb heq ⊢
  have hab' : sa < sb := (seed_lt_iff r h).mp hab
  rw [iadd_pt, ext_name r h hσ, iadd_pt, pt_eq_iff r h] at heq
  have hhead : nrm ([(some sb, [])] ++ L) = (some sb, []) :: L := pt_lt_seed_head r h hL hxb
  rw [hhead] at heq
  have hKnf : ∀ t ∈ L.map (ren σ) ++ [(some sa, [])], nf t = t := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      rw [nf_ren, ((nrm_iff L).mp hL).1 u hu]
    · simp only [List.mem_singleton] at ht; subst ht; rfl
  have hKlen : (nrm (L.map (ren σ) ++ [(some sa, [])])).length =
      (L.map (ren σ) ++ [(some sa, [])]).length := by
    rw [← heq]; simp
  have hKnrm : nrm (L.map (ren σ) ++ [(some sa, [])]) = L.map (ren σ) ++ [(some sa, [])] :=
    nrm_eq_self_of_length_eq hKnf hKlen
  rw [hKnrm] at heq
  obtain ⟨hLo, hsb⟩ := orbitList_eq_of_eq σ sa L sb heq
  have hkpos : 0 < L.length := by
    by_contra hk0
    have hk : L.length = 0 := by omega
    rw [hk] at hsb
    exact (ne_of_lt hab') hsb.symm
  have hsa_lt : sa < σ sa := by
    refine lt_of_le_of_ne (strictMono_id_le hσ sa) fun hfix => ?_
    have hiter : ∀ m, σ^[m] sa = sa := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, hfix.symm]
    rw [hiter] at hsb
    exact (ne_of_lt hab') hsb.symm
  exact ⟨L.length, hkpos, congrArg (pt r h) hLo, hsb, hsa_lt⟩

private theorem ext_length_eq {σ : I → I} (hσ : StrictMono σ) {L L' : Tm I}
    (he : (plus r h).ext hσ (pt r h L) = pt r h L') :
    (nrm L).length = (nrm L').length := by
  rw [ext_name r h hσ, pt_eq_iff r h, nrm_ren hσ] at he
  have := congrArg List.length he
  simpa using this

private theorem seedFacts_ok {n : ℕ} (v : Fin n → Tm ℕ) (p : Fin n) (s : ℕ)
    (hp : v p = [(some s, [])]) :
    ∀ f ∈ seedFacts p, fholds r h (fun a => pt r h (v a)) f.1 ↔ f.2 = true := by
  intro f hf
  simp only [seedFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · simp only [fholds, holds, hp, iff_true]
    exact (closed_iff r h _).mpr (Or.inr (Or.inr ⟨s, pt_seed r h s⟩))
  · simp only [fholds, hp, iff_true]
    rw [ind_name]; rfl
  · simp only [fholds, holds, hp, Bool.false_eq_true, iff_false]
    intro heq
    rw [pt_eq_iff r h] at heq
    simp [nrm, put, nf] at heq

private theorem orbitFacts_ok {n : ℕ} (v : Fin n → Tm ℕ) (a b x y w : Fin n)
    (step sa k : ℕ) (hstep : 0 < step) (hk : 0 < k)
    (ha : v a = [(some sa, [])])
    (hb : v b = [(some (sa + k * step), [])])
    (hx : v x = orbitList (· + step) sa k)
    (hy : v y = orbitList (· + step) (sa + step) k)
    (hw : v w = (some (sa + k * step), []) :: orbitList (· + step) sa k) :
    ∀ f ∈ orbitFacts a b x y w, fholds r h (fun i => pt r h (v i)) f.1 ↔ f.2 = true := by
  have hsm : StrictMono (· + step) := fun _ _ hlt => Nat.add_lt_add_right hlt step
  have hsa : sa < sa + step := by omega
  have hxnrm : nrm (orbitList (· + step) sa k) = orbitList (· + step) sa k :=
    orbitList_nrm hsm hsa k
  have hxb_lt : pt r h (orbitList (· + step) sa k) < pt r h [(some (sa + k * step), [])] := by
    rw [← cmp_iff r h]
    cases k with
    | zero => omega
    | succ k' =>
      rw [MainMeasSum.cmp, hxnrm, nrm_singleton_seed]
      simp only [orbitList, ltG_cons, ltG_nil, Bool.false_eq_true, and_false, or_false,
        nlt, iter_add_nat]
      have : sa + k' * step < sa + (k' + 1) * step := by nlinarith
      simp [this]
  intro f hf
  simp only [orbitFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · simp only [fholds, holds, ha, hb, iff_true]
    exact (seed_lt_iff r h).mpr (by nlinarith)
  · simp only [fholds, holds, hx, hb, iff_true]
    exact hxb_lt
  · simp only [fholds, holds, hb, hx, hw, iff_true]
    rw [iadd_pt, pt_eq_iff r h]
    simp only [List.singleton_append]
  · simp only [fholds, holds, hy, ha, hw, iff_true]
    rw [iadd_pt, pt_eq_iff r h]
    have hmap : orbitList (· + step) (sa + step) k =
        (orbitList (· + step) sa k).map (ren (· + step)) := by
      symm
      exact orbitList_map_congr fun m _ => by simp only [iter_add_nat]; ring
    rw [hmap, orbitList_map_append, iter_add_nat]

end LocalHelpers

/-! ### The 3-mover compiler `compile3` -/

section Compiler3

/-- Number of points in `compilePat3 S`:
- `(3*E + 1) * V * 5` pre-bank points `P(d, r)` (`a, b, x, y, w`),
- `(2*E + 3) * V * 5` post-bank points `Q(d, r)` (`a, b, x, y, w`),
- `21 * E` equation gadget points. -/
def comp3Size (S : DiophSys) : ℕ :=
  (3 * S.eqs.length + 1) * S.vars * 5 +
  (2 * S.eqs.length + 3) * S.vars * 5 +
  21 * S.eqs.length

private def prePt (S : DiophSys) (d : Fin (3 * S.eqs.length + 1)) (r : Fin S.vars) (off : Fin 5) :
    Fin (comp3Size S) :=
  ⟨(d.val * S.vars + r.val) * 5 + off.val, by
    have h1 : d.val * S.vars + r.val < (3 * S.eqs.length + 1) * S.vars := by
      calc d.val * S.vars + r.val
          < d.val * S.vars + S.vars := Nat.add_lt_add_left r.isLt _
        _ = (d.val + 1) * S.vars := by ring
        _ ≤ (3 * S.eqs.length + 1) * S.vars := Nat.mul_le_mul_right _ d.isLt
    unfold comp3Size; omega⟩

private def postPt (S : DiophSys) (d : Fin (2 * S.eqs.length + 3)) (r : Fin S.vars) (off : Fin 5) :
    Fin (comp3Size S) :=
  ⟨(3 * S.eqs.length + 1) * S.vars * 5 + (d.val * S.vars + r.val) * 5 + off.val, by
    have h1 : d.val * S.vars + r.val < (2 * S.eqs.length + 3) * S.vars := by
      calc d.val * S.vars + r.val
          < d.val * S.vars + S.vars := Nat.add_lt_add_left r.isLt _
        _ = (d.val + 1) * S.vars := by ring
        _ ≤ (2 * S.eqs.length + 3) * S.vars := Nat.mul_le_mul_right _ d.isLt
    unfold comp3Size; omega⟩

private def eq3Pt (S : DiophSys) (e : Fin S.eqs.length) (off : Fin 21) : Fin (comp3Size S) :=
  ⟨(3 * S.eqs.length + 1) * S.vars * 5 + (2 * S.eqs.length + 3) * S.vars * 5 +
      21 * e.val + off.val, by
    unfold comp3Size; omega⟩

/-- Facts for a 5-point orbit cell `(a, b, x, y, w)`. -/
def cellFacts {n : ℕ} (a b x y w : Fin n) : List (Fx n × Bool) :=
  seedFacts a ++ seedFacts b ++ orbitFacts a b x y w

/-- Facts contributed by equation `e` in `compilePat3`. -/
def eq3Facts (S : DiophSys) (e : Fin S.eqs.length) : List (Fx (comp3Size S) × Bool) :=
  match S.eqs[e] with
  | .one i =>
      [(.ind (prePt S ⟨0, by omega⟩ i 2), true)]
  | .add _ _ _ =>
      seedFacts (eq3Pt S e 0) ++ seedFacts (eq3Pt S e 1) ++
      seedFacts (eq3Pt S e 2) ++ seedFacts (eq3Pt S e 3) ++
      orbitFacts (eq3Pt S e 0) (eq3Pt S e 1) (eq3Pt S e 4) (eq3Pt S e 5) (eq3Pt S e 6) ++
      orbitFacts (eq3Pt S e 1) (eq3Pt S e 2) (eq3Pt S e 7) (eq3Pt S e 8) (eq3Pt S e 9) ++
      orbitFacts (eq3Pt S e 2) (eq3Pt S e 3) (eq3Pt S e 10) (eq3Pt S e 11) (eq3Pt S e 12) ++
      [(.base (.sum (eq3Pt S e 7) (eq3Pt S e 4) (eq3Pt S e 13)), true)]
  | .mul _ _ _ =>
      seedFacts (eq3Pt S e 0) ++ seedFacts (eq3Pt S e 1) ++
      seedFacts (eq3Pt S e 2) ++ seedFacts (eq3Pt S e 3) ++
      orbitFacts (eq3Pt S e 0) (eq3Pt S e 1) (eq3Pt S e 4) (eq3Pt S e 5) (eq3Pt S e 6) ++
      orbitFacts (eq3Pt S e 1) (eq3Pt S e 2) (eq3Pt S e 7) (eq3Pt S e 8) (eq3Pt S e 9) ++
      orbitFacts (eq3Pt S e 0) (eq3Pt S e 3) (eq3Pt S e 10) (eq3Pt S e 11) (eq3Pt S e 12) ++
      orbitFacts (eq3Pt S e 0) (eq3Pt S e 1) (eq3Pt S e 13) (eq3Pt S e 14) (eq3Pt S e 15) ++
      [(.base (.sum (eq3Pt S e 7) (eq3Pt S e 4) (eq3Pt S e 17)), true),
       (.base (.sum (eq3Pt S e 16) (eq3Pt S e 10) (eq3Pt S e 17)), true)]

/-- Mover 0 (`σ`): base orbit step across pre-bank, post-bank, and equation `σ`-orbits. -/
def movSigma (S : DiophSys) : List (Fin (comp3Size S) × Fin (comp3Size S) × Bool) :=
  (List.finRange (3 * S.eqs.length + 1)).flatMap (fun d =>
    (List.finRange S.vars).map (fun r => (prePt S d r 2, prePt S d r 3, true))) ++
  (List.finRange (2 * S.eqs.length + 3)).flatMap (fun d =>
    (List.finRange S.vars).map (fun r => (postPt S d r 2, postPt S d r 3, true))) ++
  (List.finRange S.eqs.length).flatMap (fun e =>
    match S.eqs[e] with
    | .one _ => []
    | .add _ _ _ =>
        [(eq3Pt S e 4, eq3Pt S e 5, true),
         (eq3Pt S e 7, eq3Pt S e 8, true),
         (eq3Pt S e 10, eq3Pt S e 11, true)]
    | .mul _ _ _ =>
        [(eq3Pt S e 4, eq3Pt S e 5, true),
         (eq3Pt S e 7, eq3Pt S e 8, true),
         (eq3Pt S e 10, eq3Pt S e 11, true)])

/-- Mover 1 (`τ`): pre-bank chain, `add` comparison, `mul` stride/orbit, and post-bank readout. -/
def movTau (S : DiophSys) : List (Fin (comp3Size S) × Fin (comp3Size S) × Bool) :=
  (List.finRange (3 * S.eqs.length)).flatMap (fun d =>
    (List.finRange S.vars).map (fun r =>
      (prePt S ⟨d.val, by omega⟩ r 2, prePt S ⟨d.val + 1, by omega⟩ r 2, true))) ++
  (List.finRange S.eqs.length).flatMap (fun e =>
    match S.eqs[e] with
    | .one _ => []
    | .add _ _ _ =>
        [(eq3Pt S e 13, eq3Pt S e 10, true)]
    | .mul _ j k =>
        [(eq3Pt S e 4, eq3Pt S e 16, true),
         (eq3Pt S e 13, eq3Pt S e 14, true),
         (eq3Pt S e 18, postPt S ⟨2 + e.val, by omega⟩ k 2, true),
         (eq3Pt S e 20, postPt S ⟨3 + S.eqs.length + e.val, by omega⟩ j 2, true)])

/-- Mover 2 (`μ`): pre-bank to Region 2 dispatch, Region 2→3→4 transport, and post-bank chain. -/
def movMu (S : DiophSys) : List (Fin (comp3Size S) × Fin (comp3Size S) × Bool) :=
  (List.finRange S.vars).map (fun r =>
    (prePt S ⟨3 * S.eqs.length, by omega⟩ r 2, postPt S ⟨0, by omega⟩ r 2, true)) ++
  (List.finRange (2 * S.eqs.length + 2)).flatMap (fun d =>
    (List.finRange S.vars).map (fun r =>
      (postPt S ⟨d.val, by omega⟩ r 2, postPt S ⟨d.val + 1, by omega⟩ r 2, true))) ++
  (List.finRange S.eqs.length).flatMap (fun e =>
    match S.eqs[e] with
    | .one _ => []
    | .add i j k =>
        [(prePt S ⟨3 * e.val, by omega⟩ i 2, eq3Pt S e 4, true),
         (prePt S ⟨3 * e.val + 1, by omega⟩ j 2, eq3Pt S e 7, true),
         (prePt S ⟨3 * e.val + 2, by omega⟩ k 2, eq3Pt S e 10, true)]
    | .mul i j _ =>
        [(prePt S ⟨3 * e.val, by omega⟩ i 2, eq3Pt S e 13, true),
         (prePt S ⟨3 * e.val + 1, by omega⟩ j 2, eq3Pt S e 7, true),
         (eq3Pt S e 4, eq3Pt S e 18, true),
         (eq3Pt S e 10, eq3Pt S e 19, true),
         (eq3Pt S e 19, eq3Pt S e 20, true)])

/-- The 3-mover `JPat` compiled from a positive-integer Diophantine system `S`. -/
def compilePat3 (S : DiophSys) : JPat (comp3Size S) where
  facts :=
    (List.finRange (3 * S.eqs.length + 1)).flatMap (fun d =>
      (List.finRange S.vars).flatMap (fun r =>
        cellFacts (prePt S d r 0) (prePt S d r 1) (prePt S d r 2)
          (prePt S d r 3) (prePt S d r 4))) ++
    (List.finRange (2 * S.eqs.length + 3)).flatMap (fun d =>
      (List.finRange S.vars).flatMap (fun r =>
        cellFacts (postPt S d r 0) (postPt S d r 1) (postPt S d r 2)
          (postPt S d r 3) (postPt S d r 4))) ++
    (List.finRange S.eqs.length).flatMap (eq3Facts S)
  movs := [movSigma S, movTau S, movMu S]

/-- Packaged 3-mover reduction `DiophSys → Σ n, JPat n`. -/
def compile3 (S : DiophSys) : Σ n, JPat n := ⟨comp3Size S, compilePat3 S⟩

/-- Every compiled pattern `compilePat3 S` uses **exactly 3 movers**. -/
theorem compile3_movs_length (S : DiophSys) : (compilePat3 S).movs.length = 3 := rfl

private theorem seedFacts_no_mul {n : ℕ} (p : Fin n) :
    ∀ f ∈ seedFacts p, ∀ j a b, f.1 ≠ .mul j a b := by
  intro f hf j a b
  simp only [seedFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> simp

private theorem orbitFacts_no_mul {n : ℕ} (a b x y w : Fin n) :
    ∀ f ∈ orbitFacts a b x y w, ∀ j p q, f.1 ≠ .mul j p q := by
  intro f hf j p q
  simp only [orbitFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> simp

private theorem cellFacts_no_mul {n : ℕ} (a b x y w : Fin n) :
    ∀ f ∈ cellFacts a b x y w, ∀ j p q, f.1 ≠ .mul j p q := by
  intro f hf j p q
  simp only [cellFacts, List.mem_append] at hf
  rcases hf with (hf | hf) | hf
  · exact seedFacts_no_mul _ _ hf _ _ _
  · exact seedFacts_no_mul _ _ hf _ _ _
  · exact orbitFacts_no_mul _ _ _ _ _ _ hf _ _ _

/-- `compilePat3 S` uses no `Fx.mul` facts and no negative mover facts. -/
theorem compile3_no_mul_no_neg_mov (S : DiophSys) :
    (∀ f ∈ (compilePat3 S).facts, ∀ j a b, f.1 ≠ .mul j a b) ∧
    (∀ l ∈ (compilePat3 S).movs, ∀ q ∈ l, q.2.2 = true) := by
  constructor
  · intro f hf j a b
    simp only [compilePat3, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hf
    rcases hf with (⟨_, _, hf⟩ | ⟨_, _, hf⟩) | ⟨e, hf⟩
    · exact cellFacts_no_mul _ _ _ _ _ _ hf _ _ _
    · exact cellFacts_no_mul _ _ _ _ _ _ hf _ _ _
    · unfold eq3Facts at hf
      cases hcase : S.eqs[e] with
      | one i =>
        rw [hcase] at hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl; simp
      | add i j' k =>
        rw [hcase] at hf; simp only [List.mem_append] at hf
        rcases hf with ((((((hf | hf) | hf) | hf) | hf) | hf) | hf) | hf
        · exact seedFacts_no_mul _ _ hf _ _ _
        · exact seedFacts_no_mul _ _ hf _ _ _
        · exact seedFacts_no_mul _ _ hf _ _ _
        · exact seedFacts_no_mul _ _ hf _ _ _
        · exact orbitFacts_no_mul _ _ _ _ _ _ hf _ _ _
        · exact orbitFacts_no_mul _ _ _ _ _ _ hf _ _ _
        · exact orbitFacts_no_mul _ _ _ _ _ _ hf _ _ _
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl; simp
      | mul i j' k =>
        rw [hcase] at hf; simp only [List.mem_append] at hf
        rcases hf with (((((((hf | hf) | hf) | hf) | hf) | hf) | hf) | hf) | hf
        · exact seedFacts_no_mul _ _ hf _ _ _
        · exact seedFacts_no_mul _ _ hf _ _ _
        · exact seedFacts_no_mul _ _ hf _ _ _
        · exact seedFacts_no_mul _ _ hf _ _ _
        · exact orbitFacts_no_mul _ _ _ _ _ _ hf _ _ _
        · exact orbitFacts_no_mul _ _ _ _ _ _ hf _ _ _
        · exact orbitFacts_no_mul _ _ _ _ _ _ hf _ _ _
        · exact orbitFacts_no_mul _ _ _ _ _ _ hf _ _ _
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl <;> simp
  · intro l hl q hq
    simp only [compilePat3, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · simp only [movSigma, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and] at hq
      rcases hq with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨e, hq⟩
      · rfl
      · rfl
      · cases hcase : S.eqs[e] with
        | one _ => rw [hcase] at hq; simp at hq
        | add _ _ _ =>
          rw [hcase] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> rfl
        | mul _ _ _ =>
          rw [hcase] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> rfl
    · simp only [movTau, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and] at hq
      rcases hq with ⟨_, _, rfl⟩ | ⟨e, hq⟩
      · rfl
      · cases hcase : S.eqs[e] with
        | one _ => rw [hcase] at hq; simp at hq
        | add _ _ _ =>
          rw [hcase] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl; rfl
        | mul _ _ _ =>
          rw [hcase] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> rfl
    · simp only [movMu, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and] at hq
      rcases hq with (⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨e, hq⟩
      · rfl
      · rfl
      · cases hcase : S.eqs[e] with
        | one _ => rw [hcase] at hq; simp at hq
        | add _ _ _ =>
          rw [hcase] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> rfl
        | mul _ _ _ =>
          rw [hcase] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl

end Compiler3

/-! ### Soundness of `compile3` over any well-founded linear order -/

section Soundness3

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
variable {I : Type v} [LinearOrder I] [WellFoundedLT I]

private theorem cop_seed {n : ℕ} {P : JPat n} {x : Fin n → (plus r h).Iter I}
    (hcop : JCop r h P x) (p : Fin n) (hsub : ∀ f ∈ seedFacts p, f ∈ P.facts) :
    ∃ s : I, x p = pt r h [(some s, [])] := by
  have hf := fun f (hm : f ∈ seedFacts p) => hcop.1 f (hsub f hm)
  have hc : Closed r h (x p) := (hf (.base (.closed p), true) (by simp [seedFacts])).mpr rfl
  have hi : Ind r h (x p) := (hf (.ind p, true) (by simp [seedFacts])).mpr rfl
  have ho : x p ≠ pt r h [(none, [])] := by
    intro heq
    have := (hf (.base (.one p), false) (by simp [seedFacts])).mp heq
    simp at this
  exact seed_of_facts r h hc hi ho

private theorem cop_orbit {n : ℕ} {P : JPat n} {x : Fin n → (plus r h).Iter I}
    (hcop : JCop r h P x) {σ : I → I} (hσ : StrictMono σ)
    (a b px py pw : Fin n) {sa sb : I}
    (ha : x a = pt r h [(some sa, [])]) (hb : x b = pt r h [(some sb, [])])
    (hsub : ∀ f ∈ orbitFacts a b px py pw, f ∈ P.facts)
    (hmov : (plus r h).ext hσ (x px) = x py) :
    ∃ k : ℕ, 0 < k ∧ x px = pt r h (orbitList σ sa k) ∧ sb = σ^[k] sa ∧ sa < σ sa := by
  have hf := fun f (hm : f ∈ orbitFacts a b px py pw) => hcop.1 f (hsub f hm)
  have hab : pt r h [(some sa, [])] < pt r h [(some sb, [])] := by
    rw [← ha, ← hb]
    exact (hf (.base (.lt a b), true) (by simp [orbitFacts])).mpr rfl
  have hxb : x px < pt r h [(some sb, [])] := by
    rw [← hb]
    exact (hf (.base (.lt px b), true) (by simp [orbitFacts])).mpr rfl
  have hsum1 : iadd r h (x b) (x px) = x pw :=
    (hf (.base (.sum b px pw), true) (by simp [orbitFacts])).mpr rfl
  have hsum2 : iadd r h (x py) (x a) = x pw :=
    (hf (.base (.sum py a pw), true) (by simp [orbitFacts])).mpr rfl
  have heq : iadd r h (pt r h [(some sb, [])]) (x px) =
      iadd r h ((plus r h).ext hσ (x px)) (pt r h [(some sa, [])]) := by
    rw [← hb, ← ha, hmov, hsum1, hsum2]
  exact orbit_sound r h hσ hab hxb heq

private theorem cop_cell {n : ℕ} {P : JPat n} {x : Fin n → (plus r h).Iter I}
    (hcop : JCop r h P x) {σ : I → I} (hσ : StrictMono σ)
    (a b px py pw : Fin n)
    (hsub : ∀ f ∈ cellFacts a b px py pw, f ∈ P.facts)
    (hmov : (plus r h).ext hσ (x px) = x py) :
    ∃ sa sb k, 0 < k ∧ x a = pt r h [(some sa, [])] ∧ x b = pt r h [(some sb, [])] ∧
      x px = pt r h (orbitList σ sa k) ∧ sb = σ^[k] sa ∧ sa < σ sa := by
  obtain ⟨sa, hsa⟩ := cop_seed r h hcop a (fun f hf => hsub f (by simp [cellFacts, hf]))
  obtain ⟨sb, hsb⟩ := cop_seed r h hcop b (fun f hf => hsub f (by simp [cellFacts, hf]))
  obtain ⟨k, hk, hx, hsb_eq, hlt⟩ := cop_orbit r h hcop hσ a b px py pw hsa hsb
    (fun f hf => hsub f (by simp [cellFacts, hf])) hmov
  exact ⟨sa, sb, k, hk, hsa, hsb, hx, hsb_eq, hlt⟩

private theorem ext_orbit_length_eq {σ₁ σ₂ μ : I → I}
    (hσ₁ : StrictMono σ₁) (hσ₂ : StrictMono σ₂) (hμ : StrictMono μ)
    {a₁ a₂ : I} {k₁ k₂ : ℕ} (ha₁ : a₁ < σ₁ a₁) (ha₂ : a₂ < σ₂ a₂)
    (heq : (plus r h).ext hμ (pt r h (orbitList σ₁ a₁ k₁)) = pt r h (orbitList σ₂ a₂ k₂)) :
    k₁ = k₂ := by
  have hl := ext_length_eq r h hμ heq
  rw [orbitList_nrm hσ₁ ha₁, orbitList_nrm hσ₂ ha₂, orbitList_length, orbitList_length] at hl
  exact hl

/-- **Soundness of `compile3`**: if `compilePat3 S` has a copy over any well-founded linear order
`I`, then `S` has a positive-integer solution. -/
theorem compile3_sound (S : DiophSys) (x : Fin (comp3Size S) → (plus r h).Iter I)
    (hcop : JCop r h (compilePat3 S) x) : S.HasPosSol := by
  -- Extract the 3 movers σ, τ, μ
  obtain ⟨σ, hσ, hσ_ok⟩ := hcop.2 (movSigma S) (by simp [compilePat3])
  obtain ⟨τ, hτ, hτ_ok⟩ := hcop.2 (movTau S) (by simp [compilePat3])
  obtain ⟨μ, hμ, hμ_ok⟩ := hcop.2 (movMu S) (by simp [compilePat3])
  -- Helper: mover equalities
  have hσ_eq : ∀ {p q}, (p, q, true) ∈ movSigma S → (plus r h).ext hσ (x p) = x q :=
    fun hm => (hσ_ok _ hm).mpr rfl
  have hτ_eq : ∀ {p q}, (p, q, true) ∈ movTau S → (plus r h).ext hτ (x p) = x q :=
    fun hm => (hτ_ok _ hm).mpr rfl
  have hμ_eq : ∀ {p q}, (p, q, true) ∈ movMu S → (plus r h).ext hμ (x p) = x q :=
    fun hm => (hμ_ok _ hm).mpr rfl
  -- Pre-bank cells
  have hpre : ∀ (d : Fin (3 * S.eqs.length + 1)) (i : Fin S.vars),
      ∃ sa k, 0 < k ∧ x (prePt S d i 2) = pt r h (orbitList σ sa k) ∧ sa < σ sa := by
    intro d i
    obtain ⟨sa, _, k, hk, _, _, hx, _, hlt⟩ := cop_cell r h hcop hσ
      (a := prePt S d i 0) (b := prePt S d i 1) (px := prePt S d i 2)
      (py := prePt S d i 3) (pw := prePt S d i 4)
      (fun f hf => by
        simp only [compilePat3, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        exact Or.inl (Or.inl ⟨d, i, hf⟩))
      (hσ_eq (by
        simp only [movSigma, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_finRange, true_and]
        exact Or.inl (Or.inl ⟨d, i, rfl⟩)))
    exact ⟨sa, k, hk, hx, hlt⟩
  -- Post-bank cells
  have hpost : ∀ (d : Fin (2 * S.eqs.length + 3)) (i : Fin S.vars),
      ∃ sa k, 0 < k ∧ x (postPt S d i 2) = pt r h (orbitList σ sa k) ∧ sa < σ sa := by
    intro d i
    obtain ⟨sa, _, k, hk, _, _, hx, _, hlt⟩ := cop_cell r h hcop hσ
      (a := postPt S d i 0) (b := postPt S d i 1) (px := postPt S d i 2)
      (py := postPt S d i 3) (pw := postPt S d i 4)
      (fun f hf => by
        simp only [compilePat3, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        exact Or.inl (Or.inr ⟨d, i, hf⟩))
      (hσ_eq (by
        simp only [movSigma, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_finRange, true_and]
        exact Or.inl (Or.inr ⟨d, i, rfl⟩)))
    exact ⟨sa, k, hk, hx, hlt⟩
  -- Define valuation v i from pre-bank slice 0
  choose preSa preK hpreK_pos hpre_x hpre_lt using hpre
  choose postSa postK hpostK_pos hpost_x hpost_lt using hpost
  let v : Fin S.vars → ℕ := fun i => preK ⟨0, by omega⟩ i
  -- Pre-bank length invariance along τ
  have hpreK_eq : ∀ (d : Fin (3 * S.eqs.length + 1)) (i : Fin S.vars), preK d i = v i := by
    intro ⟨d, hd⟩ i
    induction d with
    | zero => rfl
    | succ d ih =>
      have hstep : (plus r h).ext hτ (x (prePt S ⟨d, by omega⟩ i 2)) =
          x (prePt S ⟨d + 1, hd⟩ i 2) := hτ_eq (by
        simp only [movTau, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_finRange, true_and]
        exact Or.inl ⟨⟨d, by omega⟩, i, rfl⟩)
      rw [hpre_x ⟨d, by omega⟩ i, hpre_x ⟨d + 1, hd⟩ i] at hstep
      have heq := ext_orbit_length_eq r h hσ hσ hτ
        (hpre_lt ⟨d, by omega⟩ i) (hpre_lt ⟨d + 1, hd⟩ i) hstep
      exact heq.symm.trans (ih (by omega))
  -- Post-bank length invariance along μ
  have hpostK0 : ∀ i : Fin S.vars, postK ⟨0, by omega⟩ i = v i := by
    intro i
    have hstep : (plus r h).ext hμ (x (prePt S ⟨3 * S.eqs.length, by omega⟩ i 2)) =
        x (postPt S ⟨0, by omega⟩ i 2) := hμ_eq (by
      simp only [movMu, List.mem_append, List.mem_map, List.mem_finRange, true_and]
      exact Or.inl (Or.inl ⟨i, rfl⟩))
    rw [hpre_x _ i, hpost_x _ i] at hstep
    have heq := ext_orbit_length_eq r h hσ hσ hμ (hpre_lt _ i) (hpost_lt _ i) hstep
    exact heq.symm.trans (hpreK_eq ⟨3 * S.eqs.length, by omega⟩ i)
  have hpostK_eq : ∀ (d : Fin (2 * S.eqs.length + 3)) (i : Fin S.vars), postK d i = v i := by
    intro ⟨d, hd⟩ i
    induction d with
    | zero => exact hpostK0 i
    | succ d ih =>
      have hstep : (plus r h).ext hμ (x (postPt S ⟨d, by omega⟩ i 2)) =
          x (postPt S ⟨d + 1, hd⟩ i 2) := hμ_eq (by
        simp only [movMu, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_finRange, true_and]
        exact Or.inl (Or.inr ⟨⟨d, by omega⟩, i, rfl⟩))
      rw [hpost_x ⟨d, by omega⟩ i, hpost_x ⟨d + 1, hd⟩ i] at hstep
      have heq := ext_orbit_length_eq r h hσ hσ hμ
        (hpost_lt ⟨d, by omega⟩ i) (hpost_lt ⟨d + 1, hd⟩ i) hstep
      exact heq.symm.trans (ih (by omega))
  -- Now verify every equation in S.eqs
  refine ⟨v, fun i => hpreK_pos ⟨0, by omega⟩ i, fun eq heq => ?_⟩
  obtain ⟨e, rfl⟩ := List.mem_iff_get.mp heq
  have hfacts_e : ∀ f ∈ eq3Facts S e, f ∈ (compilePat3 S).facts := fun f hf => by
    simp only [compilePat3, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
    exact Or.inr ⟨e, hf⟩
  have hget : S.eqs[e] = S.eqs.get e := rfl
  cases hcase : S.eqs.get e with
  | one i =>
    have hcase' : S.eqs[e] = .one i := hcase
    have hind : Ind r h (x (prePt S ⟨0, by omega⟩ i 2)) := by
      have hm : (.ind (prePt S ⟨0, by omega⟩ i 2), true) ∈ eq3Facts S e := by
        simp [eq3Facts, hcase']
      exact (hcop.1 _ (hfacts_e _ hm)).mpr rfl
    rw [hpre_x ⟨0, by omega⟩ i, ind_name r h,
      orbitList_nrm hσ (hpre_lt ⟨0, by omega⟩ i), orbitList_length] at hind
    exact hind
  | add i j k =>
    have hcase' : S.eqs[e] = .add i j k := hcase
    have hf_e : ∀ f ∈ eq3Facts S e, f ∈ (compilePat3 S).facts := hfacts_e
    have hσ_e : ∀ p q, (p, q, true) ∈
        [(eq3Pt S e 4, eq3Pt S e 5, true),
         (eq3Pt S e 7, eq3Pt S e 8, true),
         (eq3Pt S e 10, eq3Pt S e 11, true)] → (plus r h).ext hσ (x p) = x q := fun _ _ hm =>
      hσ_eq (by
        simp only [movSigma, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        exact Or.inr ⟨e, by rw [hcase']; exact hm⟩)
    obtain ⟨sa, hsa⟩ := cop_seed r h hcop (eq3Pt S e 0) (fun f hf => hf_e f (by simp [eq3Facts, hcase', hf]))
    obtain ⟨sb, hsb⟩ := cop_seed r h hcop (eq3Pt S e 1) (fun f hf => hf_e f (by simp [eq3Facts, hcase', hf]))
    obtain ⟨sc, hsc⟩ := cop_seed r h hcop (eq3Pt S e 2) (fun f hf => hf_e f (by simp [eq3Facts, hcase', hf]))
    obtain ⟨sd, hsd⟩ := cop_seed r h hcop (eq3Pt S e 3) (fun f hf => hf_e f (by simp [eq3Facts, hcase', hf]))
    obtain ⟨kA, _, hxA, hsb_eq, hsa_lt⟩ := cop_orbit r h hcop hσ
      (eq3Pt S e 0) (eq3Pt S e 1) (eq3Pt S e 4) (eq3Pt S e 5) (eq3Pt S e 6) hsa hsb
      (fun f hf => hf_e f (by simp [eq3Facts, hcase', hf])) (hσ_e _ _ (by simp))
    obtain ⟨kB, _, hxB, hsc_eq, hsb_lt⟩ := cop_orbit r h hcop hσ
      (eq3Pt S e 1) (eq3Pt S e 2) (eq3Pt S e 7) (eq3Pt S e 8) (eq3Pt S e 9) hsb hsc
      (fun f hf => hf_e f (by simp [eq3Facts, hcase', hf])) (hσ_e _ _ (by simp))
    obtain ⟨kC, _, hxC, _, hsc_lt⟩ := cop_orbit r h hcop hσ
      (eq3Pt S e 2) (eq3Pt S e 3) (eq3Pt S e 10) (eq3Pt S e 11) (eq3Pt S e 12) hsc hsd
      (fun f hf => hf_e f (by simp [eq3Facts, hcase', hf])) (hσ_e _ _ (by simp))
    -- Match kA = v i, kB = v j, kC = v k via μ
    have hμ_e : ∀ p q, (p, q, true) ∈
        [(prePt S ⟨3 * e.val, by omega⟩ i 2, eq3Pt S e 4, true),
         (prePt S ⟨3 * e.val + 1, by omega⟩ j 2, eq3Pt S e 7, true),
         (prePt S ⟨3 * e.val + 2, by omega⟩ k 2, eq3Pt S e 10, true)] →
        (plus r h).ext hμ (x p) = x q := fun _ _ hm =>
      hμ_eq (by
        simp only [movMu, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        exact Or.inr ⟨e, by rw [hcase']; exact hm⟩)
    have hkA : v i = kA := by
      have h1 := hμ_e (prePt S ⟨3 * e.val, by omega⟩ i 2) (eq3Pt S e 4) (by simp)
      rw [hpre_x _ i, hxA] at h1
      exact (hpreK_eq _ i).symm.trans (ext_orbit_length_eq r h hσ hσ hμ (hpre_lt _ i) hsa_lt h1)
    have hkB : v j = kB := by
      have h1 := hμ_e (prePt S ⟨3 * e.val + 1, by omega⟩ j 2) (eq3Pt S e 7) (by simp)
      rw [hpre_x _ j, hxB] at h1
      exact (hpreK_eq _ j).symm.trans (ext_orbit_length_eq r h hσ hσ hμ (hpre_lt _ j) hsb_lt h1)
    have hkC : v k = kC := by
      have h1 := hμ_e (prePt S ⟨3 * e.val + 2, by omega⟩ k 2) (eq3Pt S e 10) (by simp)
      rw [hpre_x _ k, hxC] at h1
      exact (hpreK_eq _ k).symm.trans (ext_orbit_length_eq r h hσ hσ hμ (hpre_lt _ k) hsc_lt h1)
    -- sAB = xB + xA = orbitList σ sa (kA + kB), and τ(sAB) = xC
    have hsAB : x (eq3Pt S e 13) = pt r h (orbitList σ sa (kA + kB)) := by
      have hsum : iadd r h (x (eq3Pt S e 7)) (x (eq3Pt S e 4)) = x (eq3Pt S e 13) :=
        (hcop.1 (.base (.sum (eq3Pt S e 7) (eq3Pt S e 4) (eq3Pt S e 13)), true)
          (hf_e _ (by simp [eq3Facts, hcase']))).mpr rfl
      rw [← hsum, hxB, hxA, iadd_pt, hsb_eq, orbitList_append]
    have hτ_ab : (plus r h).ext hτ (x (eq3Pt S e 13)) = x (eq3Pt S e 10) := hτ_eq (by
      simp only [movTau, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
      exact Or.inr ⟨e, by rw [hcase']; simp⟩)
    rw [hsAB, hxC] at hτ_ab
    have hlen := ext_orbit_length_eq r h hσ hσ hτ hsa_lt hsc_lt hτ_ab
    change v i + v j = v k
    omega
  | mul i j k =>
    have hcase' : S.eqs[e] = .mul i j k := hcase
    have hf_e : ∀ f ∈ eq3Facts S e, f ∈ (compilePat3 S).facts := hfacts_e
    have hσ_e : ∀ p q, (p, q, true) ∈
        [(eq3Pt S e 4, eq3Pt S e 5, true),
         (eq3Pt S e 7, eq3Pt S e 8, true),
         (eq3Pt S e 10, eq3Pt S e 11, true)] → (plus r h).ext hσ (x p) = x q := fun _ _ hm =>
      hσ_eq (by
        simp only [movSigma, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        exact Or.inr ⟨e, by rw [hcase']; exact hm⟩)
    have hτ_e : ∀ p q, (p, q, true) ∈
        [(eq3Pt S e 4, eq3Pt S e 16, true),
         (eq3Pt S e 13, eq3Pt S e 14, true),
         (eq3Pt S e 18, postPt S ⟨2 + e.val, by omega⟩ k 2, true),
         (eq3Pt S e 20, postPt S ⟨3 + S.eqs.length + e.val, by omega⟩ j 2, true)] →
        (plus r h).ext hτ (x p) = x q := fun _ _ hm =>
      hτ_eq (by
        simp only [movTau, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        exact Or.inr ⟨e, by rw [hcase']; exact hm⟩)
    have hμ_e : ∀ p q, (p, q, true) ∈
        [(prePt S ⟨3 * e.val, by omega⟩ i 2, eq3Pt S e 13, true),
         (prePt S ⟨3 * e.val + 1, by omega⟩ j 2, eq3Pt S e 7, true),
         (eq3Pt S e 4, eq3Pt S e 18, true),
         (eq3Pt S e 10, eq3Pt S e 19, true),
         (eq3Pt S e 19, eq3Pt S e 20, true)] →
        (plus r h).ext hμ (x p) = x q := fun _ _ hm =>
      hμ_eq (by
        simp only [movMu, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        exact Or.inr ⟨e, by rw [hcase']; exact hm⟩)
    obtain ⟨sa, hsa⟩ := cop_seed r h hcop (eq3Pt S e 0) (fun f hf => hf_e f (by simp [eq3Facts, hcase', hf]))
    obtain ⟨sb, hsb⟩ := cop_seed r h hcop (eq3Pt S e 1) (fun f hf => hf_e f (by simp [eq3Facts, hcase', hf]))
    obtain ⟨sd, hsd⟩ := cop_seed r h hcop (eq3Pt S e 2) (fun f hf => hf_e f (by simp [eq3Facts, hcase', hf]))
    obtain ⟨sw, hsw⟩ := cop_seed r h hcop (eq3Pt S e 3) (fun f hf => hf_e f (by simp [eq3Facts, hcase', hf]))
    obtain ⟨kY, hkY_pos, hxY, hsb_σ, hsa_σ⟩ := cop_orbit r h hcop hσ
      (eq3Pt S e 0) (eq3Pt S e 1) (eq3Pt S e 4) (eq3Pt S e 5) (eq3Pt S e 6) hsa hsb
      (fun f hf => hf_e f (by simp [eq3Facts, hcase', hf])) (hσ_e _ _ (by simp))
    obtain ⟨kX, hkX_pos, hxX, _, hsb_σ'⟩ := cop_orbit r h hcop hσ
      (eq3Pt S e 1) (eq3Pt S e 2) (eq3Pt S e 7) (eq3Pt S e 8) (eq3Pt S e 9) hsb hsd
      (fun f hf => hf_e f (by simp [eq3Facts, hcase', hf])) (hσ_e _ _ (by simp))
    obtain ⟨kW, hkW_pos, hxW, _, _⟩ := cop_orbit r h hcop hσ
      (eq3Pt S e 0) (eq3Pt S e 3) (eq3Pt S e 10) (eq3Pt S e 11) (eq3Pt S e 12) hsa hsw
      (fun f hf => hf_e f (by simp [eq3Facts, hcase', hf])) (hσ_e _ _ (by simp))
    obtain ⟨kZ, hkZ_pos, hxZ, hsb_τ, hsa_τ⟩ := cop_orbit r h hcop hτ
      (eq3Pt S e 0) (eq3Pt S e 1) (eq3Pt S e 13) (eq3Pt S e 14) (eq3Pt S e 15) hsa hsb
      (fun f hf => hf_e f (by simp [eq3Facts, hcase', hf])) (hτ_e _ _ (by simp))
    -- Lengths: kZ = v i, kX = v j, kY = v k, kW = v j
    have hkZ : v i = kZ := by
      have h1 := hμ_e (prePt S ⟨3 * e.val, by omega⟩ i 2) (eq3Pt S e 13) (by simp)
      rw [hpre_x _ i, hxZ] at h1
      exact (hpreK_eq _ i).symm.trans (ext_orbit_length_eq r h hσ hτ hμ (hpre_lt _ i) hsa_τ h1)
    have hkX : v j = kX := by
      have h1 := hμ_e (prePt S ⟨3 * e.val + 1, by omega⟩ j 2) (eq3Pt S e 7) (by simp)
      rw [hpre_x _ j, hxX] at h1
      exact (hpreK_eq _ j).symm.trans (ext_orbit_length_eq r h hσ hσ hμ (hpre_lt _ j) hsb_σ' h1)
    have hkY : kY = v k := by
      obtain ⟨LY', hLY'⟩ := all_named r h (x (eq3Pt S e 18))
      have h1 := hμ_e (eq3Pt S e 4) (eq3Pt S e 18) (by simp)
      have h2 := hτ_e (eq3Pt S e 18) (postPt S ⟨2 + e.val, by omega⟩ k 2) (by simp)
      rw [hxY, ← hLY'] at h1
      rw [← hLY', hpost_x _ k] at h2
      have hl1 := ext_length_eq r h hμ h1
      have hl2 := ext_length_eq r h hτ h2
      rw [orbitList_nrm hσ hsa_σ, orbitList_length] at hl1
      rw [orbitList_nrm hσ (hpost_lt _ k), orbitList_length] at hl2
      exact hl1.trans (hl2.trans (hpostK_eq _ k))
    have hkW : kW = v j := by
      obtain ⟨LW', hLW'⟩ := all_named r h (x (eq3Pt S e 19))
      obtain ⟨LU, hLU⟩ := all_named r h (x (eq3Pt S e 20))
      have h1 := hμ_e (eq3Pt S e 10) (eq3Pt S e 19) (by simp)
      have h2 := hμ_e (eq3Pt S e 19) (eq3Pt S e 20) (by simp)
      have h3 := hτ_e (eq3Pt S e 20) (postPt S ⟨3 + S.eqs.length + e.val, by omega⟩ j 2) (by simp)
      rw [hxW, ← hLW'] at h1
      rw [← hLW', ← hLU] at h2
      rw [← hLU, hpost_x _ j] at h3
      have hl1 := ext_length_eq r h hμ h1
      have hl2 := ext_length_eq r h hμ h2
      have hl3 := ext_length_eq r h hτ h3
      rw [orbitList_nrm hσ hsa_σ, orbitList_length] at hl1
      rw [orbitList_nrm hσ (hpost_lt _ j), orbitList_length] at hl3
      exact hl1.trans (hl2.trans (hl3.trans (hpostK_eq _ j)))
    -- Sum equation: xX + xY = sMul = tY + xW where tY = τ(xY)
    have hsum1 : iadd r h (x (eq3Pt S e 7)) (x (eq3Pt S e 4)) = x (eq3Pt S e 17) :=
      (hcop.1 (.base (.sum (eq3Pt S e 7) (eq3Pt S e 4) (eq3Pt S e 17)), true)
        (hf_e _ (by simp [eq3Facts, hcase']))).mpr rfl
    have hsum2 : iadd r h (x (eq3Pt S e 16)) (x (eq3Pt S e 10)) = x (eq3Pt S e 17) :=
      (hcop.1 (.base (.sum (eq3Pt S e 16) (eq3Pt S e 10) (eq3Pt S e 17)), true)
        (hf_e _ (by simp [eq3Facts, hcase']))).mpr rfl
    have htY : x (eq3Pt S e 16) = (plus r h).ext hτ (x (eq3Pt S e 4)) :=
      (hτ_e (eq3Pt S e 4) (eq3Pt S e 16) (by simp)).symm
    have heq_sum : iadd r h (x (eq3Pt S e 7)) (x (eq3Pt S e 4)) =
        iadd r h ((plus r h).ext hτ (x (eq3Pt S e 4))) (x (eq3Pt S e 10)) := by
      rw [hsum1, ← htY, hsum2]
    rw [hxX, hxY, hxW, ext_name r h hτ, iadd_pt, iadd_pt, pt_eq_iff r h] at heq_sum
    rw [hsb_σ, orbitList_append, orbitList_nrm hσ hsa_σ] at heq_sum
    have hnf_rhs : ∀ t ∈ (orbitList σ sa kY).map (ren τ) ++ orbitList σ sa kW, nf t = t := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        rw [nf_ren, orbitList_mem_nf σ sa kY u hu]
      · exact orbitList_mem_nf σ sa kW t ht
    have hlen_rhs : (nrm ((orbitList σ sa kY).map (ren τ) ++ orbitList σ sa kW)).length =
        ((orbitList σ sa kY).map (ren τ) ++ orbitList σ sa kW).length := by
      rw [← heq_sum]
      simp only [List.length_append, List.length_map, orbitList_length]
      omega
    have hnrm_rhs := nrm_eq_self_of_length_eq hnf_rhs hlen_rhs
    rw [hnrm_rhs] at heq_sum
    have hsplit : orbitList σ sa (kY + kX) = orbitList σ (σ^[kW] sa) kY ++ orbitList σ sa kW := by
      rw [orbitList_append]
      congr 1; omega
    rw [hsplit] at heq_sum
    have hmap_eq : (orbitList σ sa kY).map (ren τ) = orbitList σ (σ^[kW] sa) kY :=
      (List.append_cancel_right heq_sum).symm
    have hτ_step : ∀ m < kY, τ (σ^[m] sa) = σ^[m + kW] sa := by
      intro m hm
      have h1 := map_orbitList_eq_imp hmap_eq m hm
      rw [← Function.iterate_add_apply] at h1
      exact h1
    have hτ_iter : ∀ m, m * kW ≤ kY → τ^[m] sa = σ^[m * kW] sa := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm1 : m * kW < kY := by nlinarith
        rw [Function.iterate_succ_apply', ih hm1.le, hτ_step (m * kW) hm1]
        congr 1; ring
    have hmono_σ := strictMono_iterate hσ hsa_σ
    have hmono_τ := strictMono_iterate hτ hsa_τ
    have hmul_eq : kZ * kW = kY := by
      rcases lt_trichotomy (kZ * kW) kY with hlt | heq | hgt
      · exfalso
        have h1 : τ^[kZ] sa = σ^[kZ * kW] sa := hτ_iter kZ hlt.le
        have h2 : σ^[kZ * kW] sa < σ^[kY] sa := hmono_σ hlt
        rw [← hsb_τ] at h1
        rw [← hsb_σ] at h2
        rw [← h1] at h2
        exact lt_irrefl _ h2
      · exact heq
      · exfalso
        set m := kY / kW
        have hm_le : m * kW ≤ kY := Nat.div_mul_le_self kY kW
        have hm_lt_kZ : m < kZ := by
          by_contra hge
          have : kZ * kW ≤ m * kW := Nat.mul_le_mul_right kW (not_lt.mp hge)
          omega
        have hlt_succ : kY < (m + 1) * kW := by
          have := Nat.lt_div_mul_add (a := kY) hkW_pos
          dsimp only [m]
          linarith
        have hτm : τ^[m] sa = σ^[m * kW] sa := hτ_iter m hm_le
        by_cases hdiv : m * kW = kY
        · rw [hdiv, ← hsb_σ, hsb_τ] at hτm
          exact (ne_of_lt (hmono_τ hm_lt_kZ)) hτm
        · have hm_lt : m * kW < kY := lt_of_le_of_ne hm_le hdiv
          have hτm1 : τ^[m + 1] sa = σ^[(m + 1) * kW] sa := by
            rw [Function.iterate_succ_apply', hτm, hτ_step (m * kW) hm_lt]
            congr 1; ring
          have h1 : σ^[kY] sa < σ^[(m + 1) * kW] sa := hmono_σ hlt_succ
          have h2 : τ^[m + 1] sa ≤ τ^[kZ] sa := hmono_τ.monotone (Nat.succ_le_of_lt hm_lt_kZ)
          rw [← hτm1, ← hsb_σ, hsb_τ] at h1
          exact not_lt_of_ge h2 h1
    change v i * v j = v k
    rw [hkZ, ← hkW, ← hkY]
    exact hmul_eq

end Soundness3

/-! ### Completeness of `compile3` along `ℕ` -/

section Completeness3

private theorem segsOk_flatMap_finRange_aux (N : ℕ) (f : Fin N → List Seg)
    (Inv : ℕ → ℕ × ℕ × ℕ → Prop) :
    ∀ (k : ℕ), k ≤ N → ∀ (st : ℕ × ℕ × ℕ),
      Inv k st →
      (∀ (j : Fin N) (s : ℕ × ℕ × ℕ), k ≤ j.val → Inv j.val s →
        SegsOk s.1 s.2.1 s.2.2 (f j) ∧
        Inv (j.val + 1) (lastState s.1 s.2.1 s.2.2 (f j))) →
      let segs := ((List.finRange N).drop k).flatMap f
      SegsOk st.1 st.2.1 st.2.2 segs ∧
      Inv N (lastState st.1 st.2.1 st.2.2 segs) := by
  intro k _
  induction hd : N - k generalizing k with
  | zero =>
    intro st hst _
    have hkN : k = N := by omega
    subst hkN
    simp [List.drop_eq_nil_of_le]
    exact ⟨trivial, hst⟩
  | succ d ih =>
    intro st hst hstep
    have hklt : k < N := by omega
    have hdrop : (List.finRange N).drop k = ⟨k, hklt⟩ :: (List.finRange N).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hklt])]
      simp
    have hstep_k := hstep ⟨k, hklt⟩ st le_rfl hst
    have hrec := ih (k + 1) (by omega) (by omega)
      (lastState st.1 st.2.1 st.2.2 (f ⟨k, hklt⟩)) hstep_k.2
      (fun j s hj hs => hstep j s (by omega) hs)
    have hlast_app : ∀ (mX pX pY : ℕ) (l1 l2 : List Seg),
        lastState mX pX pY (l1 ++ l2) =
        let st1 := lastState mX pX pY l1
        lastState st1.1 st1.2.1 st1.2.2 l2 := by
      intro mX pX pY l1 l2
      induction l1 generalizing mX pX pY with
      | nil => rfl
      | cons seg rest ih1 => exact ih1 _ _ _
    simp only [hdrop, List.flatMap_cons]
    refine ⟨segsOk_append hstep_k.1 hrec.1, ?_⟩
    rw [hlast_app]
    exact hrec.2

private theorem segsOk_flatMap_finRange {N : ℕ} (f : Fin N → List Seg)
    (Inv : ℕ → ℕ × ℕ × ℕ → Prop)
    (st0 : ℕ × ℕ × ℕ) (h0 : Inv 0 st0)
    (hstep : ∀ (j : Fin N) (s : ℕ × ℕ × ℕ), Inv j.val s →
      SegsOk s.1 s.2.1 s.2.2 (f j) ∧
      Inv (j.val + 1) (lastState s.1 s.2.1 s.2.2 (f j))) :
    SegsOk st0.1 st0.2.1 st0.2.2 ((List.finRange N).flatMap f) ∧
    Inv N (lastState st0.1 st0.2.1 st0.2.2 ((List.finRange N).flatMap f)) := by
  simpa using segsOk_flatMap_finRange_aux N f Inv 0 (Nat.zero_le N) st0 h0
    (fun j s _ hs => hstep j s hs)

/-- Layout parameters for a positive solution `v` of `S`. -/
private structure L3 (S : DiophSys) (v : Fin S.vars → ℕ) where
  hv_pos : ∀ i, 0 < v i
  hv_eq : ∀ e ∈ S.eqs, e.Holds v

namespace L3

variable {S : DiophSys} {v : Fin S.vars → ℕ}

def B (S : DiophSys) (v : Fin S.vars → ℕ) : ℕ := 1 + Finset.univ.sum v
def C (S : DiophSys) (v : Fin S.vars → ℕ) : ℕ := 4 * B S v
def S_slice (S : DiophSys) (v : Fin S.vars → ℕ) : ℕ := (S.vars + 1) * C S v
def W1 (S : DiophSys) (v : Fin S.vars → ℕ) : ℕ := (3 * S.eqs.length + 1) * S_slice S v
def step (S : DiophSys) (v : Fin S.vars → ℕ) (e : ℕ) : ℕ :=
  (2 * S_slice S v + 1) * (2 * B S v) ^ e
def K2 (S : DiophSys) (v : Fin S.vars → ℕ) : ℕ :=
  W1 S v + 4 * B S v * step S v S.eqs.length
def eqBase (S : DiophSys) (v : Fin S.vars → ℕ) (e : ℕ) : ℕ :=
  W1 S v + e * K2 S v
def q0Base (S : DiophSys) (v : Fin S.vars → ℕ) : ℕ :=
  eqBase S v S.eqs.length + W1 S v
def S_Q (S : DiophSys) (v : Fin S.vars → ℕ) : ℕ :=
  S_slice S v * step S v S.eqs.length
def D_mu (S : DiophSys) (v : Fin S.vars → ℕ) : ℕ :=
  q0Base S v + S_Q S v
def qEnd (S : DiophSys) (v : Fin S.vars → ℕ) : ℕ :=
  q0Base S v + (2 * S.eqs.length + 3) * D_mu S v + S_Q S v

theorem B_pos (S : DiophSys) (v : Fin S.vars → ℕ) : 1 ≤ B S v := by
  unfold B; omega

theorem v_lt_B (S : DiophSys) (v : Fin S.vars → ℕ) (i : Fin S.vars) : v i < B S v := by
  unfold B
  have hle : v i ≤ Finset.univ.sum v :=
    Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem C_ge_4 (S : DiophSys) (v : Fin S.vars → ℕ) : 4 ≤ C S v := by
  unfold C; have := B_pos S v; omega

theorem S_slice_ge_4 (S : DiophSys) (v : Fin S.vars → ℕ) : 4 ≤ S_slice S v := by
  unfold S_slice; have := C_ge_4 S v; nlinarith

theorem W1_ge_4 (S : DiophSys) (v : Fin S.vars → ℕ) : 4 ≤ W1 S v := by
  unfold W1; have := S_slice_ge_4 S v; nlinarith

theorem step_pos (S : DiophSys) (v : Fin S.vars → ℕ) (e : ℕ) : 1 ≤ step S v e := by
  unfold step
  have hB := B_pos S v
  have hpow : 1 ≤ (2 * B S v) ^ e := Nat.one_le_pow e (2 * B S v) (by omega)
  nlinarith

theorem step_ge_2S (S : DiophSys) (v : Fin S.vars → ℕ) (e : ℕ) :
    2 * S_slice S v + 1 ≤ step S v e := by
  unfold step
  have hB := B_pos S v
  have hpow : 1 ≤ (2 * B S v) ^ e := Nat.one_le_pow e (2 * B S v) (by omega)
  nlinarith

theorem step_succ (S : DiophSys) (v : Fin S.vars → ℕ) (e : ℕ) :
    step S v (e + 1) = (2 * B S v) * step S v e := by
  unfold step; rw [pow_succ]; ring

theorem step_mono (S : DiophSys) (v : Fin S.vars → ℕ) {e1 e2 : ℕ} (h : e1 ≤ e2) :
    step S v e1 ≤ step S v e2 := by
  unfold step
  have hB := B_pos S v
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)

theorem step_mul_pow (S : DiophSys) (v : Fin S.vars → ℕ) {e : ℕ} (he : e ≤ S.eqs.length) :
    step S v e * (2 * B S v) ^ (S.eqs.length - e) = step S v S.eqs.length := by
  unfold step
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le he]

theorem eqBase_step_le (S : DiophSys) (v : Fin S.vars → ℕ) (e : Fin S.eqs.length) :
    eqBase S v e.val + 4 * B S v * step S v e.val ≤ eqBase S v (e.val + 1) := by
  unfold eqBase K2
  have h1 : step S v e.val ≤ step S v S.eqs.length := step_mono S v e.isLt.le
  have h2 : 4 * B S v * step S v e.val ≤ 4 * B S v * step S v S.eqs.length :=
    Nat.mul_le_mul_left _ h1
  nlinarith

theorem eqBase_lt_q0Base (S : DiophSys) (v : Fin S.vars → ℕ) (e : Fin S.eqs.length) :
    eqBase S v e.val + 4 * B S v * step S v e.val < q0Base S v := by
  have h1 := eqBase_step_le S v e
  have h2 : eqBase S v (e.val + 1) ≤ eqBase S v S.eqs.length := by
    unfold eqBase; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ e.isLt) _
  have hW := W1_ge_4 S v
  unfold q0Base; omega

theorem stepE_le_SQ (S : DiophSys) (v : Fin S.vars → ℕ) :
    step S v S.eqs.length ≤ S_Q S v := by
  unfold S_Q; have := S_slice_ge_4 S v; nlinarith

theorem eq3_cell_lt (S : DiophSys) (v : Fin S.vars → ℕ) (i : Fin S.vars) :
    i.val * C S v + C S v ≤ S_slice S v := by
  unfold S_slice
  calc i.val * C S v + C S v = (i.val + 1) * C S v := by ring
    _ ≤ (S.vars + 1) * C S v := Nat.mul_le_mul_right _ (by omega)

/-- Cell term helper for a 5-point orbit `(a, b, x, y, w)` at `base` with step `st` and length `k`. -/
def cellTm (base st k : ℕ) : Fin 5 → Tm ℕ
  | ⟨0, _⟩ => [(some base, [])]
  | ⟨1, _⟩ => [(some (base + k * st), [])]
  | ⟨2, _⟩ => orbitList (· + st) base k
  | ⟨3, _⟩ => orbitList (· + st) (base + st) k
  | ⟨4, _⟩ => (some (base + k * st), []) :: orbitList (· + st) base k

/-- Equation term helper for equation `e` at offset `off : Fin 21`. -/
def eq3Tm (S : DiophSys) (v : Fin S.vars → ℕ) (e : Fin S.eqs.length) (off : Fin 21) : Tm ℕ :=
  let base := eqBase S v e.val
  let st := step S v e.val
  match S.eqs[e] with
  | .one _ => []
  | .add i j k =>
    let sa := base
    let sb := base + v i * st
    let sc := base + (v i + v j) * st
    let sd := base + (v i + v j + v k) * st
    match off.val with
    | 0 => [(some sa, [])]
    | 1 => [(some sb, [])]
    | 2 => [(some sc, [])]
    | 3 => [(some sd, [])]
    | 4 => orbitList (· + st) sa (v i)
    | 5 => orbitList (· + st) (sa + st) (v i)
    | 6 => (some sb, []) :: orbitList (· + st) sa (v i)
    | 7 => orbitList (· + st) sb (v j)
    | 8 => orbitList (· + st) (sb + st) (v j)
    | 9 => (some sc, []) :: orbitList (· + st) sb (v j)
    | 10 => orbitList (· + st) sc (v k)
    | 11 => orbitList (· + st) (sc + st) (v k)
    | 12 => (some sd, []) :: orbitList (· + st) sc (v k)
    | 13 => orbitList (· + st) sa (v i + v j)
    | _ => []
  | .mul i j k =>
    let sa := base
    let sb := base + v k * st
    let sd := base + (v k + v j) * st
    let sw := base + v j * st
    match off.val with
    | 0 => [(some sa, [])]
    | 1 => [(some sb, [])]
    | 2 => [(some sd, [])]
    | 3 => [(some sw, [])]
    | 4 => orbitList (· + st) sa (v k)
    | 5 => orbitList (· + st) (sa + st) (v k)
    | 6 => (some sb, []) :: orbitList (· + st) sa (v k)
    | 7 => orbitList (· + st) sb (v j)
    | 8 => orbitList (· + st) (sb + st) (v j)
    | 9 => (some sd, []) :: orbitList (· + st) sb (v j)
    | 10 => orbitList (· + st) sa (v j)
    | 11 => orbitList (· + st) (sa + st) (v j)
    | 12 => (some sw, []) :: orbitList (· + st) sa (v j)
    | 13 => orbitList (· + v j * st) sa (v i)
    | 14 => orbitList (· + v j * st) (sa + v j * st) (v i)
    | 15 => (some sb, []) :: orbitList (· + v j * st) sa (v i)
    | 16 => orbitList (· + st) sw (v k)
    | 17 => orbitList (· + st) sa (v k + v j)
    | 18 => orbitList (· + st) (sa + D_mu S v) (v k)
    | 19 => orbitList (· + st) (sa + D_mu S v) (v j)
    | 20 => orbitList (· + st) (sa + 2 * D_mu S v) (v j)
    | _ => []

/-- Full name assignment `Fin (comp3Size S) → Tm ℕ` for completeness along `ℕ`. -/
def mkVal (S : DiophSys) (v : Fin S.vars → ℕ) (p : Fin (comp3Size S)) : Tm ℕ :=
  let preN := (3 * S.eqs.length + 1) * S.vars * 5
  let postN := (2 * S.eqs.length + 3) * S.vars * 5
  if h1 : p.val < preN then
    let cell := p.val / 5
    let off : Fin 5 := ⟨p.val % 5, Nat.mod_lt _ (by omega)⟩
    let d := cell / S.vars
    let r := cell % S.vars
    if hr : r < S.vars then
      cellTm (d * S_slice S v + r * C S v) 1 (v ⟨r, hr⟩) off
    else []
  else if h2 : p.val < preN + postN then
    let q := p.val - preN
    let cell := q / 5
    let off : Fin 5 := ⟨q % 5, Nat.mod_lt _ (by omega)⟩
    let d := cell / S.vars
    let r := cell % S.vars
    if hr : r < S.vars then
      cellTm (q0Base S v + d * D_mu S v + r * C S v * step S v S.eqs.length)
        (step S v S.eqs.length) (v ⟨r, hr⟩) off
    else []
  else
    let q := p.val - (preN + postN)
    let e := q / 21
    let off : Fin 21 := ⟨q % 21, Nat.mod_lt _ (by omega)⟩
    if he : e < S.eqs.length then
      eq3Tm S v ⟨e, he⟩ off
    else []

theorem mkVal_prePt (S : DiophSys) (v : Fin S.vars → ℕ)
    (d : Fin (3 * S.eqs.length + 1)) (r : Fin S.vars) (off : Fin 5) :
    mkVal S v (prePt S d r off) =
      cellTm (d.val * S_slice S v + r.val * C S v) 1 (v r) off := by
  have hV : 0 < S.vars := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hcell : d.val * S.vars + r.val < (3 * S.eqs.length + 1) * S.vars := by
    calc d.val * S.vars + r.val
        < d.val * S.vars + S.vars := Nat.add_lt_add_left r.isLt _
      _ = (d.val + 1) * S.vars := by ring
      _ ≤ (3 * S.eqs.length + 1) * S.vars := Nat.mul_le_mul_right _ d.isLt
  have hlt : (d.val * S.vars + r.val) * 5 + off.val < (3 * S.eqs.length + 1) * S.vars * 5 := by
    omega
  have hdiv5 : ((d.val * S.vars + r.val) * 5 + off.val) / 5 = d.val * S.vars + r.val := by
    rw [Nat.mul_comm _ 5, Nat.mul_add_div (by omega), Nat.div_eq_of_lt off.isLt, Nat.add_zero]
  have hmod5 : ((d.val * S.vars + r.val) * 5 + off.val) % 5 = off.val := by
    rw [Nat.mul_comm _ 5, Nat.mul_add_mod, Nat.mod_eq_of_lt off.isLt]
  have hdivV : (d.val * S.vars + r.val) / S.vars = d.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hV, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  have hmodV : (d.val * S.vars + r.val) % S.vars = r.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  unfold mkVal
  simp only [prePt, hlt, ↓reduceDIte, hdiv5, hmod5, hdivV, hmodV, r.isLt, Fin.eta]

theorem mkVal_postPt (S : DiophSys) (v : Fin S.vars → ℕ)
    (d : Fin (2 * S.eqs.length + 3)) (r : Fin S.vars) (off : Fin 5) :
    mkVal S v (postPt S d r off) =
      cellTm (q0Base S v + d.val * D_mu S v + r.val * C S v * step S v S.eqs.length)
        (step S v S.eqs.length) (v r) off := by
  have hV : 0 < S.vars := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hcell : d.val * S.vars + r.val < (2 * S.eqs.length + 3) * S.vars := by
    calc d.val * S.vars + r.val
        < d.val * S.vars + S.vars := Nat.add_lt_add_left r.isLt _
      _ = (d.val + 1) * S.vars := by ring
      _ ≤ (2 * S.eqs.length + 3) * S.vars := Nat.mul_le_mul_right _ d.isLt
  have h1 : ¬ ((3 * S.eqs.length + 1) * S.vars * 5 + (d.val * S.vars + r.val) * 5 + off.val <
      (3 * S.eqs.length + 1) * S.vars * 5) := by omega
  have h2 : (3 * S.eqs.length + 1) * S.vars * 5 + (d.val * S.vars + r.val) * 5 + off.val <
      (3 * S.eqs.length + 1) * S.vars * 5 + (2 * S.eqs.length + 3) * S.vars * 5 := by omega
  have hsub : (3 * S.eqs.length + 1) * S.vars * 5 + (d.val * S.vars + r.val) * 5 + off.val -
      (3 * S.eqs.length + 1) * S.vars * 5 = (d.val * S.vars + r.val) * 5 + off.val := by omega
  have hdiv5 : ((d.val * S.vars + r.val) * 5 + off.val) / 5 = d.val * S.vars + r.val := by
    rw [Nat.mul_comm _ 5, Nat.mul_add_div (by omega), Nat.div_eq_of_lt off.isLt, Nat.add_zero]
  have hmod5 : ((d.val * S.vars + r.val) * 5 + off.val) % 5 = off.val := by
    rw [Nat.mul_comm _ 5, Nat.mul_add_mod, Nat.mod_eq_of_lt off.isLt]
  have hdivV : (d.val * S.vars + r.val) / S.vars = d.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hV, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  have hmodV : (d.val * S.vars + r.val) % S.vars = r.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  unfold mkVal
  simp only [postPt, h1, h2, ↓reduceDIte, hsub, hdiv5, hmod5, hdivV, hmodV, r.isLt, Fin.eta]

theorem mkVal_eq3Pt (S : DiophSys) (v : Fin S.vars → ℕ)
    (e : Fin S.eqs.length) (off : Fin 21) :
    mkVal S v (eq3Pt S e off) = eq3Tm S v e off := by
  have h1 : ¬ ((3 * S.eqs.length + 1) * S.vars * 5 + (2 * S.eqs.length + 3) * S.vars * 5 +
      21 * e.val + off.val < (3 * S.eqs.length + 1) * S.vars * 5) := by omega
  have h2 : ¬ ((3 * S.eqs.length + 1) * S.vars * 5 + (2 * S.eqs.length + 3) * S.vars * 5 +
      21 * e.val + off.val <
      (3 * S.eqs.length + 1) * S.vars * 5 + (2 * S.eqs.length + 3) * S.vars * 5) := by omega
  have hsub : (3 * S.eqs.length + 1) * S.vars * 5 + (2 * S.eqs.length + 3) * S.vars * 5 +
      21 * e.val + off.val -
      ((3 * S.eqs.length + 1) * S.vars * 5 + (2 * S.eqs.length + 3) * S.vars * 5) =
      21 * e.val + off.val := by omega
  have hdiv21 : (21 * e.val + off.val) / 21 = e.val := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt off.isLt, Nat.add_zero]
  have hmod21 : (21 * e.val + off.val) % 21 = off.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt off.isLt]
  unfold mkVal
  simp only [eq3Pt, h1, h2, ↓reduceDIte, hsub, hdiv21, hmod21, e.isLt, Fin.eta]

end L3

namespace L3

variable {S : DiophSys} {v : Fin S.vars → ℕ}

/-- Applying `evalSegs 0 0 segs` to an orbit lying inside `seg ∈ segs` produces the linearly
mapped orbit. -/
private theorem evalSegs_orbit_eq {segs : List Seg} (hok : SegsOk 0 0 0 segs)
    {seg : Seg} (hmem : seg ∈ segs) {a b st st' k : ℕ}
    (hst : 0 < st) (hlo : seg.s ≤ a) (hhi : a + k * st ≤ seg.e)
    (hb : b = seg.t + (a - seg.s) * seg.d) (hst' : st' = st * seg.d) :
    (orbitList (· + st) a k).map (ren (evalSegs 0 0 segs)) = orbitList (· + st') b k := by
  refine orbitList_map_congr fun m hm => ?_
  rw [iter_add_nat, iter_add_nat]
  have h1 : seg.s ≤ a + m * st := by omega
  have h2 : a + m * st < seg.e := by
    have : m * st + st ≤ k * st := by
      have : (m + 1) * st ≤ k * st := Nat.mul_le_mul_right st hm
      linarith
    omega
  rw [evalSegs_mem hok hmem h1 h2, hb, hst']
  have hsub : a + m * st - seg.s = (a - seg.s) + m * st := by omega
  rw [hsub]; ring

/-- Helper for `ext hσ (pt (orbitList ...)) = pt (orbitList ...)` via `evalSegs_orbit_eq`. -/
private theorem ext_evalSegs_orbit {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
    {segs : List Seg} (hok : SegsOk 0 0 0 segs)
    {s e t d : ℕ} (hmem : Seg.mk s e t d ∈ segs) {a b st st' k : ℕ}
    (hst : 0 < st) (hlo : s ≤ a) (hhi : a + k * st ≤ e)
    (hb : b = t + (a - s) * d) (hst' : st' = st * d) :
    (plus r h).ext (evalSegs_strictMono hok) (pt r h (orbitList (· + st) a k)) =
      pt r h (orbitList (· + st') b k) := by
  rw [ext_name r h (evalSegs_strictMono hok),
    evalSegs_orbit_eq hok hmem hst hlo hhi hb hst']

/-! #### Mover 0 (`σ`) segments -/

def segsSigmaEq (S : DiophSys) (v : Fin S.vars → ℕ) (e : Fin S.eqs.length) : List Seg :=
  [⟨eqBase S v e.val, eqBase S v e.val + 4 * B S v * step S v e.val,
    eqBase S v e.val + step S v e.val, 1⟩]

def segsSigma (S : DiophSys) (v : Fin S.vars → ℕ) : List Seg :=
  [⟨0, W1 S v, 1, 1⟩] ++
  (List.finRange S.eqs.length).flatMap (segsSigmaEq S v) ++
  [⟨q0Base S v, qEnd S v, q0Base S v + step S v S.eqs.length, 1⟩]

theorem segsSigma_ok (S : DiophSys) (v : Fin S.vars → ℕ) :
    SegsOk 0 0 0 (segsSigma S v) := by
  have hW1 := W1_ge_4 S v
  have hst0 := step_pos S v 0
  have hstE := step_pos S v S.eqs.length
  have h1 : SegsOk 0 0 0 [⟨0, W1 S v, 1, 1⟩] := by
    dsimp only [SegsOk]; exact ⟨le_rfl, le_rfl, by omega, le_rfl, by omega, trivial⟩
  have hchain := segsOk_flatMap_finRange (segsSigmaEq S v)
    (fun k st => st.1 ≤ eqBase S v k ∧ st.2.1 ≤ st.1 ∧ st.2.2 ≤ st.2.1 + step S v k)
    (lastState 0 0 0 [⟨0, W1 S v, 1, 1⟩])
    (by
      simp only [lastState, eqBase, Nat.zero_mul, Nat.add_zero]
      exact ⟨le_rfl, by omega, by omega⟩)
    (fun e st ⟨h1, h2, h3⟩ => by
      have hB := B_pos S v
      have hste := step_pos S v e.val
      have hle_next := eqBase_step_le S v e
      have hst_mono : step S v e.val ≤ step S v (e.val + 1) := step_mono S v (by omega)
      have h4B : 1 ≤ 4 * B S v * step S v e.val := Nat.mul_pos (by omega) hste
      refine ⟨?_, ?_⟩
      · dsimp only [segsSigmaEq, SegsOk]
        refine ⟨h1, le_trans h2 h1, by omega, le_rfl, ?_, trivial⟩
        omega
      · dsimp only [segsSigmaEq, lastState]
        rw [Nat.mul_one]
        refine ⟨hle_next, by omega, ?_⟩
        omega)
  have htail : let st := lastState 0 0 0 ([⟨0, W1 S v, 1, 1⟩] ++
        (List.finRange S.eqs.length).flatMap (segsSigmaEq S v))
      SegsOk st.1 st.2.1 st.2.2 [⟨q0Base S v, qEnd S v, q0Base S v + step S v S.eqs.length, 1⟩] := by
    have hlast_app : ∀ (mX pX pY : ℕ) (l1 l2 : List Seg),
        lastState mX pX pY (l1 ++ l2) =
        let st1 := lastState mX pX pY l1
        lastState st1.1 st1.2.1 st1.2.2 l2 := by
      intro mX pX pY l1 l2
      induction l1 generalizing mX pX pY with
      | nil => rfl
      | cons seg rest ih => exact ih _ _ _
    rw [hlast_app]
    obtain ⟨hmX, hpX, hpY⟩ := hchain.2
    have hq0 : eqBase S v S.eqs.length ≤ q0Base S v := by unfold q0Base; omega
    have hqEnd : q0Base S v < qEnd S v := by
      have hSQ : 1 ≤ S_Q S v := Nat.mul_pos (by have := S_slice_ge_4 S v; omega) hstE
      unfold qEnd; omega
    dsimp only [SegsOk]
    refine ⟨le_trans hmX hq0, le_trans hpX (le_trans hmX hq0), hqEnd, le_rfl, ?_, trivial⟩
    omega
  unfold segsSigma
  exact segsOk_append (segsOk_append h1 hchain.1) htail

/-! #### Mover 1 (`τ`) segments -/

def segsTauR2 (S : DiophSys) (v : Fin S.vars → ℕ) (e : Fin S.eqs.length) : List Seg :=
  match S.eqs[e] with
  | .one _ => []
  | .add i j _ =>
      [⟨eqBase S v e.val, eqBase S v e.val + (v i + v j) * step S v e.val,
        eqBase S v e.val + (v i + v j) * step S v e.val, 1⟩]
  | .mul _ j k =>
      [⟨eqBase S v e.val, eqBase S v e.val + v k * step S v e.val,
        eqBase S v e.val + v j * step S v e.val, 1⟩]

def segsTauR3 (S : DiophSys) (v : Fin S.vars → ℕ) (e : Fin S.eqs.length) : List Seg :=
  match S.eqs[e] with
  | .mul _ _ k =>
      [⟨eqBase S v e.val + D_mu S v,
        eqBase S v e.val + D_mu S v + v k * step S v e.val,
        q0Base S v + (2 + e.val) * D_mu S v + k.val * C S v * step S v S.eqs.length,
        (2 * B S v) ^ (S.eqs.length - e.val)⟩]
  | _ => []

def segsTauR4 (S : DiophSys) (v : Fin S.vars → ℕ) (e : Fin S.eqs.length) : List Seg :=
  match S.eqs[e] with
  | .mul _ j _ =>
      [⟨eqBase S v e.val + 2 * D_mu S v,
        eqBase S v e.val + 2 * D_mu S v + v j * step S v e.val,
        q0Base S v + (3 + S.eqs.length + e.val) * D_mu S v + j.val * C S v * step S v S.eqs.length,
        (2 * B S v) ^ (S.eqs.length - e.val)⟩]
  | _ => []

def segsTau (S : DiophSys) (v : Fin S.vars → ℕ) : List Seg :=
  [⟨0, W1 S v, S_slice S v, 1⟩] ++
  (List.finRange S.eqs.length).flatMap (segsTauR2 S v) ++
  (List.finRange S.eqs.length).flatMap (segsTauR3 S v) ++
  (List.finRange S.eqs.length).flatMap (segsTauR4 S v)

private theorem lastState_append (mX pX pY : ℕ) (l1 l2 : List Seg) :
    lastState mX pX pY (l1 ++ l2) =
    let st1 := lastState mX pX pY l1
    lastState st1.1 st1.2.1 st1.2.2 l2 := by
  induction l1 generalizing mX pX pY with
  | nil => rfl
  | cons seg rest ih => exact ih _ _ _

theorem segsTau_ok (L : L3 S v) : SegsOk 0 0 0 (segsTau S v) := by
  have hW1 := W1_ge_4 S v
  have hB := B_pos S v
  have h1 : SegsOk 0 0 0 [⟨0, W1 S v, S_slice S v, 1⟩] := by
    dsimp only [SegsOk]; exact ⟨le_rfl, le_rfl, by omega, le_rfl, by omega, trivial⟩
  -- Part 2: Region 2
  have hR2 := segsOk_flatMap_finRange (segsTauR2 S v)
    (fun k st => st.1 ≤ eqBase S v k ∧ st.2.1 ≤ st.1 ∧ st.2.2 ≤ st.2.1 + step S v k)
    (lastState 0 0 0 [⟨0, W1 S v, S_slice S v, 1⟩])
    (by
      simp only [lastState, eqBase, Nat.zero_mul, Nat.add_zero]
      have := step_ge_2S S v 0
      exact ⟨le_rfl, by omega, by omega⟩)
    (fun e st ⟨hm, hp, hy⟩ => by
      have hste := step_pos S v e.val
      have hle_next := eqBase_step_le S v e
      have hst_succ := step_succ S v e.val
      have hst_mono := step_mono S v (Nat.le_succ e.val)
      have heq_mono : eqBase S v e.val ≤ eqBase S v (e.val + 1) := by
        unfold eqBase; rw [Nat.succ_mul]; omega
      unfold segsTauR2
      cases hcase : S.eqs[e] with
      | one _ =>
        exact ⟨trivial, le_trans hm heq_mono, hp,
          le_trans hy (Nat.add_le_add_left hst_mono _)⟩
      | add i j _ =>
        have hvi := L.hv_pos i; have hvj := L.hv_pos j
        have hviB := v_lt_B S v i; have hvjB := v_lt_B S v j
        have hsum_pos : 1 ≤ v i + v j := by omega
        have hsum_le : v i + v j ≤ 2 * B S v := by omega
        have h1 : (v i + v j) * step S v e.val ≤ 4 * B S v * step S v e.val :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : step S v e.val ≤ (v i + v j) * step S v e.val :=
          Nat.le_mul_of_pos_left _ hsum_pos
        have h3 : (v i + v j) * step S v e.val ≤ step S v (e.val + 1) := by
          rw [hst_succ]; exact Nat.mul_le_mul_right _ hsum_le
        refine ⟨?_, ?_⟩
        · dsimp only [SegsOk]
          exact ⟨hm, le_trans hp hm, by omega, le_rfl, by omega, trivial⟩
        · dsimp only [lastState]
          exact ⟨by omega, by omega, by omega⟩
      | mul _ j k =>
        have hvj := L.hv_pos j; have hvk := L.hv_pos k
        have hvjB := v_lt_B S v j; have hvkB := v_lt_B S v k
        have h1 : v k * step S v e.val ≤ 4 * B S v * step S v e.val :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : step S v e.val ≤ v j * step S v e.val := Nat.le_mul_of_pos_left _ hvj
        have h2k : 1 ≤ v k * step S v e.val := Nat.mul_pos hvk hste
        have h3 : v j * step S v e.val ≤ step S v (e.val + 1) := by
          rw [hst_succ]; exact Nat.mul_le_mul_right _ (by omega)
        refine ⟨?_, ?_⟩
        · dsimp only [SegsOk]
          exact ⟨hm, le_trans hp hm, by omega, le_rfl, by omega, trivial⟩
        · dsimp only [lastState]
          exact ⟨by omega, by omega, by omega⟩)
  -- Part 3: Region 3
  set st2 := lastState 0 0 0 ([⟨0, W1 S v, S_slice S v, 1⟩] ++
    (List.finRange S.eqs.length).flatMap (segsTauR2 S v))
  have hst2_eq : st2 = lastState (lastState 0 0 0 [⟨0, W1 S v, S_slice S v, 1⟩]).1
      (lastState 0 0 0 [⟨0, W1 S v, S_slice S v, 1⟩]).2.1
      (lastState 0 0 0 [⟨0, W1 S v, S_slice S v, 1⟩]).2.2
      ((List.finRange S.eqs.length).flatMap (segsTauR2 S v)) := lastState_append _ _ _ _ _
  have hR3 := segsOk_flatMap_finRange (segsTauR3 S v)
    (fun k st => st.1 ≤ eqBase S v k + D_mu S v ∧ st.2.1 ≤ st.1 ∧
      st.2.2 + (q0Base S v + D_mu S v - st.2.1) ≤ q0Base S v + (2 + k) * D_mu S v)
    st2
    (by
      rw [hst2_eq]
      obtain ⟨hm, hp, hy⟩ := hR2.2
      have hq0 : eqBase S v S.eqs.length ≤ q0Base S v := by unfold q0Base; omega
      have hstE_D : step S v S.eqs.length ≤ D_mu S v :=
        le_trans (stepE_le_SQ S v) (by unfold D_mu; omega)
      have hD_ge : q0Base S v ≤ D_mu S v := by unfold D_mu; omega
      refine ⟨by omega, hp, ?_⟩
      omega)
    (fun e st ⟨hm, hp, hy⟩ => by
      have hste := step_pos S v e.val
      have hle_next := eqBase_step_le S v e
      have hlt_q0 := eqBase_lt_q0Base S v e
      have hd_pos : 1 ≤ (2 * B S v) ^ (S.eqs.length - e.val) :=
        Nat.one_le_pow _ _ (by omega)
      have heq_mono : eqBase S v e.val ≤ eqBase S v (e.val + 1) := by
        unfold eqBase; rw [Nat.succ_mul]; omega
      have hD_step : (2 + (e.val + 1)) * D_mu S v = (2 + e.val) * D_mu S v + D_mu S v := by ring
      unfold segsTauR3
      cases hcase : S.eqs[e] with
      | one _ =>
        dsimp only [SegsOk, lastState]
        exact ⟨trivial, by omega, hp, by omega⟩
      | add _ _ _ =>
        dsimp only [SegsOk, lastState]
        exact ⟨trivial, by omega, hp, by omega⟩
      | mul _ _ k =>
        have hvk := L.hv_pos k
        have hvkB := v_lt_B S v k
        have hlen_pos : 1 ≤ v k * step S v e.val := Nat.mul_pos hvk hste
        have hlen_le : v k * step S v e.val ≤ 4 * B S v * step S v e.val :=
          Nat.mul_le_mul_right _ (by omega)
        have hpow := step_mul_pow S v e.isLt.le
        have hprod_le : (v k * step S v e.val - 1) * (2 * B S v) ^ (S.eqs.length - e.val) ≤
            v k * step S v S.eqs.length := by
          calc (v k * step S v e.val - 1) * (2 * B S v) ^ (S.eqs.length - e.val)
              ≤ (v k * step S v e.val) * (2 * B S v) ^ (S.eqs.length - e.val) :=
                Nat.mul_le_mul_right _ (Nat.sub_le _ _)
            _ = v k * (step S v e.val * (2 * B S v) ^ (S.eqs.length - e.val)) := by ring
            _ = v k * step S v S.eqs.length := by rw [hpow]
        have hk_SQ : k.val * C S v * step S v S.eqs.length + v k * step S v S.eqs.length ≤
            S_Q S v := by
          have h1 : k.val * C S v + v k ≤ S_slice S v := by
            have := eq3_cell_lt S v k; unfold C at *; omega
          unfold S_Q
          calc k.val * C S v * step S v S.eqs.length + v k * step S v S.eqs.length
              = (k.val * C S v + v k) * step S v S.eqs.length := by ring
            _ ≤ S_slice S v * step S v S.eqs.length := Nat.mul_le_mul_right _ h1
        refine ⟨?_, ?_⟩
        · dsimp only [SegsOk]
          refine ⟨hm, le_trans hp hm, by omega, hd_pos, ?_, trivial⟩
          have hs_le : eqBase S v e.val + D_mu S v ≤ q0Base S v + D_mu S v := by omega
          omega
        · dsimp only [lastState]
          refine ⟨by omega, by omega, ?_⟩
          have hsub_le : q0Base S v + D_mu S v -
              (eqBase S v e.val + D_mu S v + v k * step S v e.val - 1) ≤ q0Base S v := by omega
          have hD : D_mu S v = q0Base S v + S_Q S v := rfl
          have hsub2 : eqBase S v e.val + D_mu S v + v k * step S v e.val - 1 -
              (eqBase S v e.val + D_mu S v) = v k * step S v e.val - 1 := by omega
          rw [hsub2]
          omega)
  -- Part 4: Region 4
  set st3 := lastState 0 0 0 ([⟨0, W1 S v, S_slice S v, 1⟩] ++
    (List.finRange S.eqs.length).flatMap (segsTauR2 S v) ++
    (List.finRange S.eqs.length).flatMap (segsTauR3 S v))
  have hst3_eq : st3 = lastState st2.1 st2.2.1 st2.2.2
      ((List.finRange S.eqs.length).flatMap (segsTauR3 S v)) := lastState_append _ _ _ _ _
  have hR4 := segsOk_flatMap_finRange (segsTauR4 S v)
    (fun k st => st.1 ≤ eqBase S v k + 2 * D_mu S v ∧ st.2.1 ≤ st.1 ∧
      st.2.2 + (q0Base S v + 2 * D_mu S v - st.2.1) ≤ q0Base S v + (3 + S.eqs.length + k) * D_mu S v)
    st3
    (by
      rw [hst3_eq]
      obtain ⟨hm, hp, hy⟩ := hR3.2
      have hq0 : eqBase S v S.eqs.length ≤ q0Base S v := by unfold q0Base; omega
      have hD : q0Base S v ≤ D_mu S v := by unfold D_mu; omega
      have hD_step : (3 + S.eqs.length + 0) * D_mu S v =
          (2 + S.eqs.length) * D_mu S v + D_mu S v := by ring
      refine ⟨by omega, hp, ?_⟩
      omega)
    (fun e st ⟨hm, hp, hy⟩ => by
      have hste := step_pos S v e.val
      have hle_next := eqBase_step_le S v e
      have hlt_q0 := eqBase_lt_q0Base S v e
      have hd_pos : 1 ≤ (2 * B S v) ^ (S.eqs.length - e.val) :=
        Nat.one_le_pow _ _ (by omega)
      have heq_mono : eqBase S v e.val ≤ eqBase S v (e.val + 1) := by
        unfold eqBase; rw [Nat.succ_mul]; omega
      have hD_step : (3 + S.eqs.length + (e.val + 1)) * D_mu S v =
          (3 + S.eqs.length + e.val) * D_mu S v + D_mu S v := by ring
      unfold segsTauR4
      cases hcase : S.eqs[e] with
      | one _ =>
        dsimp only [SegsOk, lastState]
        exact ⟨trivial, by omega, hp, by omega⟩
      | add _ _ _ =>
        dsimp only [SegsOk, lastState]
        exact ⟨trivial, by omega, hp, by omega⟩
      | mul _ j _ =>
        have hvj := L.hv_pos j
        have hvjB := v_lt_B S v j
        have hlen_pos : 1 ≤ v j * step S v e.val := Nat.mul_pos hvj hste
        have hlen_le : v j * step S v e.val ≤ 4 * B S v * step S v e.val :=
          Nat.mul_le_mul_right _ (by omega)
        have hpow := step_mul_pow S v e.isLt.le
        have hprod_le : (v j * step S v e.val - 1) * (2 * B S v) ^ (S.eqs.length - e.val) ≤
            v j * step S v S.eqs.length := by
          calc (v j * step S v e.val - 1) * (2 * B S v) ^ (S.eqs.length - e.val)
              ≤ (v j * step S v e.val) * (2 * B S v) ^ (S.eqs.length - e.val) :=
                Nat.mul_le_mul_right _ (Nat.sub_le _ _)
            _ = v j * (step S v e.val * (2 * B S v) ^ (S.eqs.length - e.val)) := by ring
            _ = v j * step S v S.eqs.length := by rw [hpow]
        have hj_SQ : j.val * C S v * step S v S.eqs.length + v j * step S v S.eqs.length ≤
            S_Q S v := by
          have h1 : j.val * C S v + v j ≤ S_slice S v := by
            have := eq3_cell_lt S v j; unfold C at *; omega
          unfold S_Q
          calc j.val * C S v * step S v S.eqs.length + v j * step S v S.eqs.length
              = (j.val * C S v + v j) * step S v S.eqs.length := by ring
            _ ≤ S_slice S v * step S v S.eqs.length := Nat.mul_le_mul_right _ h1
        refine ⟨?_, ?_⟩
        · dsimp only [SegsOk]
          refine ⟨hm, le_trans hp hm, by omega, hd_pos, ?_, trivial⟩
          have hs_le : eqBase S v e.val + 2 * D_mu S v ≤ q0Base S v + 2 * D_mu S v := by omega
          omega
        · dsimp only [lastState]
          refine ⟨by omega, by omega, ?_⟩
          have hsub_le : q0Base S v + 2 * D_mu S v -
              (eqBase S v e.val + 2 * D_mu S v + v j * step S v e.val - 1) ≤ q0Base S v := by omega
          have hD : D_mu S v = q0Base S v + S_Q S v := rfl
          have hsub2 : eqBase S v e.val + 2 * D_mu S v + v j * step S v e.val - 1 -
              (eqBase S v e.val + 2 * D_mu S v) = v j * step S v e.val - 1 := by omega
          rw [hsub2]
          omega)
  unfold segsTau
  exact segsOk_append (segsOk_append (segsOk_append h1 hR2.1) hR3.1) hR4.1

/-! #### Mover 2 (`μ`) segments -/

def segsMuEq (S : DiophSys) (v : Fin S.vars → ℕ) (e : Fin S.eqs.length) : List Seg :=
  match S.eqs[e] with
  | .one _ => []
  | .add i j k =>
      [⟨(3 * e.val) * S_slice S v + i.val * C S v,
        (3 * e.val) * S_slice S v + i.val * C S v + v i,
        eqBase S v e.val, step S v e.val⟩,
       ⟨(3 * e.val + 1) * S_slice S v + j.val * C S v,
        (3 * e.val + 1) * S_slice S v + j.val * C S v + v j,
        eqBase S v e.val + v i * step S v e.val, step S v e.val⟩,
       ⟨(3 * e.val + 2) * S_slice S v + k.val * C S v,
        (3 * e.val + 2) * S_slice S v + k.val * C S v + v k,
        eqBase S v e.val + (v i + v j) * step S v e.val, step S v e.val⟩]
  | .mul i j k =>
      [⟨(3 * e.val) * S_slice S v + i.val * C S v,
        (3 * e.val) * S_slice S v + i.val * C S v + v i,
        eqBase S v e.val, v j * step S v e.val⟩,
       ⟨(3 * e.val + 1) * S_slice S v + j.val * C S v,
        (3 * e.val + 1) * S_slice S v + j.val * C S v + v j,
        eqBase S v e.val + v k * step S v e.val, step S v e.val⟩]

def segsMu (S : DiophSys) (v : Fin S.vars → ℕ) : List Seg :=
  (List.finRange S.eqs.length).flatMap (segsMuEq S v) ++
  [⟨3 * S.eqs.length * S_slice S v, W1 S v, q0Base S v, step S v S.eqs.length⟩,
   ⟨W1 S v, qEnd S v, W1 S v + D_mu S v, 1⟩]

theorem segsMu_ok (L : L3 S v) : SegsOk 0 0 0 (segsMu S v) := by
  have hW1 := W1_ge_4 S v
  have hS := S_slice_ge_4 S v
  have hB := B_pos S v
  have hpart1 := segsOk_flatMap_finRange (segsMuEq S v)
    (fun k st => st.1 ≤ 3 * k * S_slice S v ∧ st.2.1 ≤ st.1 ∧
      st.2.2 + (W1 S v - st.2.1) ≤ eqBase S v k)
    (0, 0, 0)
    (by simp [eqBase])
    (fun e st ⟨hm, hp, hy⟩ => by
      have hste := step_pos S v e.val
      have hste2S := step_ge_2S S v e.val
      have hle_next := eqBase_step_le S v e
      have hslice_le : (3 * e.val + 3) * S_slice S v ≤ W1 S v := by
        unfold W1; exact Nat.mul_le_mul_right _ (by omega)
      have hs01 : (3 * e.val + 1) * S_slice S v = 3 * e.val * S_slice S v + S_slice S v := by ring
      have hs12 : (3 * e.val + 2) * S_slice S v = (3 * e.val + 1) * S_slice S v + S_slice S v := by ring
      have hs23 : 3 * (e.val + 1) * S_slice S v = (3 * e.val + 2) * S_slice S v + S_slice S v := by ring
      have hs3_eq : (3 * e.val + 3) * S_slice S v = 3 * (e.val + 1) * S_slice S v := by ring
      have heq_mono : eqBase S v e.val ≤ eqBase S v (e.val + 1) := by
        unfold eqBase; rw [Nat.succ_mul]; omega
      have hK2 : eqBase S v e.val + 4 * B S v * step S v e.val + W1 S v ≤
          eqBase S v (e.val + 1) := by
        have hst_le : 4 * B S v * step S v e.val ≤ 4 * B S v * step S v S.eqs.length :=
          Nat.mul_le_mul_left _ (step_mono S v e.isLt.le)
        have hK2_def : K2 S v = W1 S v + 4 * B S v * step S v S.eqs.length := rfl
        unfold eqBase; rw [Nat.add_mul, Nat.one_mul]; omega
      have hholds := L.hv_eq S.eqs[e] (List.getElem_mem e.isLt)
      unfold segsMuEq
      cases hcase : S.eqs[e] with
      | one _ =>
        dsimp only [SegsOk, lastState]
        exact ⟨trivial, by omega, hp, by omega⟩
      | add i j k =>
        have hvi := L.hv_pos i; have hvj := L.hv_pos j; have hvk := L.hv_pos k
        have hviB := v_lt_B S v i; have hvjB := v_lt_B S v j; have hvkB := v_lt_B S v k
        have hiC := eq3_cell_lt S v i; have hjC := eq3_cell_lt S v j; have hkC := eq3_cell_lt S v k
        have hviC : v i ≤ C S v := by unfold C; omega
        have hvjC : v j ≤ C S v := by unfold C; omega
        have hvkC : v k ≤ C S v := by unfold C; omega
        have hs1_le : 3 * e.val * S_slice S v + i.val * C S v ≤ W1 S v := by omega
        have he1_le : 3 * e.val * S_slice S v + i.val * C S v + v i ≤
            (3 * e.val + 1) * S_slice S v + j.val * C S v := by omega
        have he2_le : (3 * e.val + 1) * S_slice S v + j.val * C S v + v j ≤
            (3 * e.val + 2) * S_slice S v + k.val * C S v := by omega
        have he3_le : (3 * e.val + 2) * S_slice S v + k.val * C S v + v k ≤
            3 * (e.val + 1) * S_slice S v := by omega
        have hgap1 : (3 * e.val + 1) * S_slice S v + j.val * C S v -
            (3 * e.val * S_slice S v + i.val * C S v + v i - 1) ≤ 2 * S_slice S v := by omega
        have hgap2 : (3 * e.val + 2) * S_slice S v + k.val * C S v -
            ((3 * e.val + 1) * S_slice S v + j.val * C S v + v j - 1) ≤ 2 * S_slice S v := by omega
        have hsub1 : 3 * e.val * S_slice S v + i.val * C S v + v i - 1 -
            (3 * e.val * S_slice S v + i.val * C S v) = v i - 1 := by omega
        have hsub2 : (3 * e.val + 1) * S_slice S v + j.val * C S v + v j - 1 -
            ((3 * e.val + 1) * S_slice S v + j.val * C S v) = v j - 1 := by omega
        have hsub3 : (3 * e.val + 2) * S_slice S v + k.val * C S v + v k - 1 -
            ((3 * e.val + 2) * S_slice S v + k.val * C S v) = v k - 1 := by omega
        refine ⟨?_, ?_⟩
        · dsimp only [SegsOk]
          refine ⟨by omega, by omega, by omega, hste, by omega,
            ⟨he1_le, by omega, by omega, hste, ?_,
              ⟨he2_le, by omega, by omega, hste, ?_, trivial⟩⟩⟩
          · rw [hsub1]
            have : (v i - 1) * step S v e.val + step S v e.val = v i * step S v e.val := by
              cases h : v i with | zero => omega | succ n => simp [Nat.succ_mul]
            omega
          · rw [hsub2]
            have : (v j - 1) * step S v e.val + step S v e.val = v j * step S v e.val := by
              cases h : v j with | zero => omega | succ n => simp [Nat.succ_mul]
            have : (v i + v j) * step S v e.val = v i * step S v e.val + v j * step S v e.val := by
              ring
            omega
        · dsimp only [lastState]
          rw [hsub3]
          refine ⟨he3_le, by omega, ?_⟩
          have h3B : (v i + v j) * step S v e.val + (v k - 1) * step S v e.val ≤
              4 * B S v * step S v e.val := by
            have : v i + v j + (v k - 1) ≤ 4 * B S v := by omega
            calc (v i + v j) * step S v e.val + (v k - 1) * step S v e.val
                = (v i + v j + (v k - 1)) * step S v e.val := by ring
              _ ≤ 4 * B S v * step S v e.val := Nat.mul_le_mul_right _ this
          omega
      | mul i j k =>
        rw [hcase] at hholds
        change v i * v j = v k at hholds
        have hvi := L.hv_pos i; have hvj := L.hv_pos j; have hvk := L.hv_pos k
        have hviB := v_lt_B S v i; have hvjB := v_lt_B S v j; have hvkB := v_lt_B S v k
        have hiC := eq3_cell_lt S v i; have hjC := eq3_cell_lt S v j
        have hviC : v i ≤ C S v := by unfold C; omega
        have hvjC : v j ≤ C S v := by unfold C; omega
        have hs1_le : 3 * e.val * S_slice S v + i.val * C S v ≤ W1 S v := by omega
        have he1_le : 3 * e.val * S_slice S v + i.val * C S v + v i ≤
            (3 * e.val + 1) * S_slice S v + j.val * C S v := by omega
        have he2_le : (3 * e.val + 1) * S_slice S v + j.val * C S v + v j ≤
            3 * (e.val + 1) * S_slice S v := by omega
        have hgap1 : (3 * e.val + 1) * S_slice S v + j.val * C S v -
            (3 * e.val * S_slice S v + i.val * C S v + v i - 1) ≤ 2 * S_slice S v := by omega
        have hsub1 : 3 * e.val * S_slice S v + i.val * C S v + v i - 1 -
            (3 * e.val * S_slice S v + i.val * C S v) = v i - 1 := by omega
        have hsub2 : (3 * e.val + 1) * S_slice S v + j.val * C S v + v j - 1 -
            ((3 * e.val + 1) * S_slice S v + j.val * C S v) = v j - 1 := by omega
        have hd1 : 1 ≤ v j * step S v e.val := Nat.mul_pos hvj hste
        refine ⟨?_, ?_⟩
        · dsimp only [SegsOk]
          refine ⟨by omega, by omega, by omega, hd1, by omega,
            ⟨he1_le, by omega, by omega, hste, ?_, trivial⟩⟩
          rw [hsub1]
          have hmul_id : (v i - 1) * (v j * step S v e.val) + v j * step S v e.val =
              v k * step S v e.val := by
            rw [← hholds]
            cases h : v i with | zero => omega | succ n => simp [Nat.succ_mul]; ring
          have hvj_step : step S v e.val ≤ v j * step S v e.val := Nat.le_mul_of_pos_left _ hvj
          omega
        · dsimp only [lastState]
          rw [hsub2]
          refine ⟨he2_le, by omega, ?_⟩
          have h2B : v k * step S v e.val + (v j - 1) * step S v e.val ≤
              4 * B S v * step S v e.val := by
            have : v k + (v j - 1) ≤ 4 * B S v := by omega
            calc v k * step S v e.val + (v j - 1) * step S v e.val
                = (v k + (v j - 1)) * step S v e.val := by ring
              _ ≤ 4 * B S v * step S v e.val := Nat.mul_le_mul_right _ this
          omega)
  -- Part 2: P(3E) ↦ Q(0) and [W1, qEnd) ↦ + D_mu
  have hpart2 : let st := lastState 0 0 0 ((List.finRange S.eqs.length).flatMap (segsMuEq S v))
      SegsOk st.1 st.2.1 st.2.2
        [⟨3 * S.eqs.length * S_slice S v, W1 S v, q0Base S v, step S v S.eqs.length⟩,
         ⟨W1 S v, qEnd S v, W1 S v + D_mu S v, 1⟩] := by
    obtain ⟨hm, hp, hy⟩ := hpart1.2
    dsimp only at hm hp hy
    have hstE := step_pos S v S.eqs.length
    have hW1_eq : W1 S v = 3 * S.eqs.length * S_slice S v + S_slice S v := by
      unfold W1; ring
    have hq0_ge : eqBase S v S.eqs.length ≤ q0Base S v := by unfold q0Base; omega
    have hqEnd_gt : W1 S v < qEnd S v := by
      unfold qEnd q0Base eqBase; omega
    have hsub_s : W1 S v - 1 - 3 * S.eqs.length * S_slice S v = S_slice S v - 1 := by omega
    dsimp only [SegsOk]
    refine ⟨hm, le_trans hp hm, by omega, hstE, by omega,
      ⟨le_rfl, by omega, hqEnd_gt, le_rfl, ?_, trivial⟩⟩
    rw [hsub_s]
    have hSQ_eq : (S_slice S v - 1) * step S v S.eqs.length + step S v S.eqs.length =
        S_Q S v := by
      unfold S_Q
      cases h : S_slice S v with | zero => omega | succ n => simp [Nat.succ_mul]
    have hD : D_mu S v = q0Base S v + S_Q S v := rfl
    omega
  unfold segsMu
  exact segsOk_append hpart1.1 hpart2

end L3

/-- **Completeness of `compile3` along `ℕ`**: every positive solution of `S` yields a copy of
`compilePat3 S` along `ℕ`. -/
theorem compile3_complete_nat {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (S : DiophSys)
    (hsol : S.HasPosSol) :
    ∃ x : Fin (comp3Size S) → (plus r h).Iter ℕ, JCop r h (compilePat3 S) x := by
  obtain ⟨v, hv_pos, hv_eq⟩ := hsol
  let L : L3 S v := ⟨hv_pos, hv_eq⟩
  let val : Fin (comp3Size S) → Tm ℕ := L3.mkVal S v
  refine ⟨fun p => pt r h (val p), ?_, ?_⟩
  · -- Part 1: verify all facts in (compilePat3 S).facts
    intro f hf
    simp only [compilePat3, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hf
    rcases hf with (⟨d, i, hf⟩ | ⟨d, i, hf⟩) | ⟨e, hf⟩
    · -- Pre-bank cell (d, i)
      simp only [cellFacts, List.mem_append] at hf
      rcases hf with (hf | hf) | hf
      · exact seedFacts_ok r h val _ _ (by simp [val, L3.mkVal_prePt, L3.cellTm]; rfl) f hf
      · exact seedFacts_ok r h val _ _ (by simp [val, L3.mkVal_prePt, L3.cellTm]; rfl) f hf
      · exact orbitFacts_ok r h val _ _ _ _ _ 1 _ (v i) (by omega) (hv_pos i)
          (by simp [val, L3.mkVal_prePt, L3.cellTm]; rfl)
          (by simp [val, L3.mkVal_prePt, L3.cellTm])
          (by simp [val, L3.mkVal_prePt, L3.cellTm])
          (by simp [val, L3.mkVal_prePt, L3.cellTm])
          (by simp [val, L3.mkVal_prePt, L3.cellTm]) f hf
    · -- Post-bank cell (d, i)
      simp only [cellFacts, List.mem_append] at hf
      rcases hf with (hf | hf) | hf
      · exact seedFacts_ok r h val _ _ (by simp [val, L3.mkVal_postPt, L3.cellTm]; rfl) f hf
      · exact seedFacts_ok r h val _ _ (by simp [val, L3.mkVal_postPt, L3.cellTm]; rfl) f hf
      · exact orbitFacts_ok r h val _ _ _ _ _ (L3.step S v S.eqs.length) _ (v i)
          (L3.step_pos S v S.eqs.length) (hv_pos i)
          (by simp [val, L3.mkVal_postPt, L3.cellTm]; rfl)
          (by simp [val, L3.mkVal_postPt, L3.cellTm])
          (by simp [val, L3.mkVal_postPt, L3.cellTm])
          (by simp [val, L3.mkVal_postPt, L3.cellTm])
          (by simp [val, L3.mkVal_postPt, L3.cellTm]) f hf
    · -- Equation e facts
      have hholds := hv_eq S.eqs[e] (List.getElem_mem e.isLt)
      unfold eq3Facts at hf
      cases hcase : S.eqs[e] with
      | one i =>
        rw [hcase] at hf hholds
        change v i = 1 at hholds
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf
        simp only [fholds, val, L3.mkVal_prePt, L3.cellTm, hholds, orbitList, iff_true]
        rw [ind_name]; rfl
      | add i j k =>
        rw [hcase] at hf hholds
        change v i + v j = v k at hholds
        have hste := L3.step_pos S v e.val
        simp only [List.mem_append] at hf
        rcases hf with ((((((hf | hf) | hf) | hf) | hf) | hf) | hf) | hf
        · exact seedFacts_ok r h val _ _ (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; rfl) f hf
        · exact seedFacts_ok r h val _ _ (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; rfl) f hf
        · exact seedFacts_ok r h val _ _ (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; rfl) f hf
        · exact seedFacts_ok r h val _ _ (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; rfl) f hf
        · exact orbitFacts_ok r h val _ _ _ _ _ (L3.step S v e.val) _ (v i) hste (hv_pos i)
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; rfl)
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase])
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase])
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase])
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]) f hf
        · exact orbitFacts_ok r h val _ _ _ _ _ (L3.step S v e.val) _ (v j) hste (hv_pos j)
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; rfl)
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; ring)
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase])
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase])
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; ring) f hf
        · exact orbitFacts_ok r h val _ _ _ _ _ (L3.step S v e.val) _ (v k) hste (hv_pos k)
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; rfl)
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; ring)
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase])
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase])
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; ring) f hf
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          subst hf
          simp only [fholds, holds, val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase, iff_true]
          rw [iadd_pt, pt_eq_iff r h]
          change nrm (orbitList (· + L3.step S v e.val)
              (L3.eqBase S v e.val + v i * L3.step S v e.val) (v j) ++
              orbitList (· + L3.step S v e.val) (L3.eqBase S v e.val) (v i)) =
            nrm (orbitList (· + L3.step S v e.val) (L3.eqBase S v e.val) (v i + v j))
          have hiter : L3.eqBase S v e.val + v i * L3.step S v e.val =
              ((· + L3.step S v e.val)^[v i]) (L3.eqBase S v e.val) := (iter_add_nat _ _ _).symm
          rw [hiter, orbitList_append]
      | mul i j k =>
        rw [hcase] at hf hholds
        change v i * v j = v k at hholds
        have hste := L3.step_pos S v e.val
        have hvj := hv_pos j
        simp only [List.mem_append] at hf
        rcases hf with (((((((hf | hf) | hf) | hf) | hf) | hf) | hf) | hf) | hf
        · exact seedFacts_ok r h val _ _ (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; rfl) f hf
        · exact seedFacts_ok r h val _ _ (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; rfl) f hf
        · exact seedFacts_ok r h val _ _ (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; rfl) f hf
        · exact seedFacts_ok r h val _ _ (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; rfl) f hf
        · exact orbitFacts_ok r h val _ _ _ _ _ (L3.step S v e.val) _ (v k) hste (hv_pos k)
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; rfl)
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase])
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase])
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase])
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]) f hf
        · exact orbitFacts_ok r h val _ _ _ _ _ (L3.step S v e.val) _ (v j) hste hvj
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; rfl)
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; ring)
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase])
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase])
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; ring) f hf
        · exact orbitFacts_ok r h val _ _ _ _ _ (L3.step S v e.val) _ (v j) hste hvj
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; rfl)
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase])
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase])
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase])
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]) f hf
        · exact orbitFacts_ok r h val _ _ _ _ _ (v j * L3.step S v e.val) _ (v i)
            (by nlinarith) (hv_pos i)
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]; rfl)
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase, ← hholds, mul_assoc])
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase])
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase])
            (by simp [val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase, ← hholds, mul_assoc]) f hf
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · simp only [fholds, holds, val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase, iff_true]
            rw [iadd_pt, pt_eq_iff r h]
            change nrm (orbitList (· + L3.step S v e.val)
                (L3.eqBase S v e.val + v k * L3.step S v e.val) (v j) ++
                orbitList (· + L3.step S v e.val) (L3.eqBase S v e.val) (v k)) =
              nrm (orbitList (· + L3.step S v e.val) (L3.eqBase S v e.val) (v k + v j))
            have hiter : L3.eqBase S v e.val + v k * L3.step S v e.val =
                ((· + L3.step S v e.val)^[v k]) (L3.eqBase S v e.val) := (iter_add_nat _ _ _).symm
            rw [hiter, orbitList_append]
          · simp only [fholds, holds, val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase, iff_true]
            rw [iadd_pt, pt_eq_iff r h]
            change nrm (orbitList (· + L3.step S v e.val)
                (L3.eqBase S v e.val + v j * L3.step S v e.val) (v k) ++
                orbitList (· + L3.step S v e.val) (L3.eqBase S v e.val) (v j)) =
              nrm (orbitList (· + L3.step S v e.val) (L3.eqBase S v e.val) (v k + v j))
            have hiter : L3.eqBase S v e.val + v j * L3.step S v e.val =
                ((· + L3.step S v e.val)^[v j]) (L3.eqBase S v e.val) := (iter_add_nat _ _ _).symm
            rw [hiter, orbitList_append, Nat.add_comm (v j) (v k)]
  · -- Part 2: verify the 3 movers [movSigma, movTau, movMu]
    intro l hl
    simp only [compilePat3, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · -- Mover 0: σ
      have hok := L3.segsSigma_ok S v
      refine ⟨evalSegs 0 0 (L3.segsSigma S v), evalSegs_strictMono hok, fun q hq => ?_⟩
      simp only [movSigma, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and] at hq
      rcases hq with (⟨d, i, rfl⟩ | ⟨d, i, rfl⟩) | ⟨e, hq⟩
      · -- Pre-bank cell
        simp only [iff_true, val, L3.mkVal_prePt, L3.cellTm]
        have hiC := L3.eq3_cell_lt S v i
        have hviC : v i ≤ L3.C S v := by have := L3.v_lt_B S v i; unfold L3.C; omega
        have hhi : d.val * L3.S_slice S v + i.val * L3.C S v + v i * 1 ≤ L3.W1 S v := by
          have : (d.val + 1) * L3.S_slice S v ≤ L3.W1 S v := by
            unfold L3.W1; exact Nat.mul_le_mul_right _ d.isLt
          nlinarith
        have hmem : Seg.mk 0 (L3.W1 S v) 1 1 ∈ L3.segsSigma S v := by simp [L3.segsSigma]
        exact L3.ext_evalSegs_orbit r h hok hmem (by omega)
          (Nat.zero_le _) hhi (by omega) (by ring)
      · -- Post-bank cell
        simp only [iff_true, val, L3.mkVal_postPt, L3.cellTm]
        have hiC := L3.eq3_cell_lt S v i
        have hviC : v i ≤ L3.C S v := by have := L3.v_lt_B S v i; unfold L3.C; omega
        have hstE := L3.step_pos S v S.eqs.length
        have hhi : L3.q0Base S v + d.val * L3.D_mu S v +
            i.val * L3.C S v * L3.step S v S.eqs.length + v i * L3.step S v S.eqs.length ≤
            L3.qEnd S v := by
          have h1 : (i.val * L3.C S v + v i) * L3.step S v S.eqs.length ≤ L3.S_Q S v := by
            unfold L3.S_Q; exact Nat.mul_le_mul_right _ (by omega)
          have h2 : d.val * L3.D_mu S v ≤ (2 * S.eqs.length + 3) * L3.D_mu S v :=
            Nat.mul_le_mul_right _ d.isLt.le
          unfold L3.qEnd; nlinarith
        have hmem : Seg.mk (L3.q0Base S v) (L3.qEnd S v)
            (L3.q0Base S v + L3.step S v S.eqs.length) 1 ∈ L3.segsSigma S v := by
          simp [L3.segsSigma]
        exact L3.ext_evalSegs_orbit r h hok hmem hstE
          (by omega) hhi (by omega) (by ring)
      · -- Equation e σ-orbits
        have hmem_e : ⟨L3.eqBase S v e.val,
            L3.eqBase S v e.val + 4 * L3.B S v * L3.step S v e.val,
            L3.eqBase S v e.val + L3.step S v e.val, 1⟩ ∈ L3.segsSigma S v := by
          simp only [L3.segsSigma, L3.segsSigmaEq, List.mem_append, List.mem_flatMap,
            List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
          exact Or.inl (Or.inr ⟨e, rfl⟩)
        have hste := L3.step_pos S v e.val
        cases hcase : S.eqs[e] with
        | one _ => rw [hcase] at hq; simp at hq
        | add i j k =>
          rw [hcase] at hq
          have hviB := L3.v_lt_B S v i; have hvjB := L3.v_lt_B S v j; have hvkB := L3.v_lt_B S v k
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · simp only [iff_true, val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]
            exact L3.ext_evalSegs_orbit r h hok hmem_e hste le_rfl (by nlinarith)
              (by omega) (by ring)
          · simp only [iff_true, val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]
            exact L3.ext_evalSegs_orbit r h hok hmem_e hste (by omega) (by nlinarith)
              (by omega) (by ring)
          · simp only [iff_true, val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]
            exact L3.ext_evalSegs_orbit r h hok hmem_e hste (by omega) (by nlinarith)
              (by omega) (by ring)
        | mul i j k =>
          rw [hcase] at hq
          have hvjB := L3.v_lt_B S v j; have hvkB := L3.v_lt_B S v k
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · simp only [iff_true, val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]
            exact L3.ext_evalSegs_orbit r h hok hmem_e hste le_rfl (by nlinarith)
              (by omega) (by ring)
          · simp only [iff_true, val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]
            exact L3.ext_evalSegs_orbit r h hok hmem_e hste (by omega) (by nlinarith)
              (by omega) (by ring)
          · simp only [iff_true, val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]
            exact L3.ext_evalSegs_orbit r h hok hmem_e hste le_rfl (by nlinarith)
              (by omega) (by ring)
    · -- Mover 1: τ
      have hok := L3.segsTau_ok L
      refine ⟨evalSegs 0 0 (L3.segsTau S v), evalSegs_strictMono hok, fun q hq => ?_⟩
      simp only [movTau, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and] at hq
      rcases hq with ⟨d, i, rfl⟩ | ⟨e, hq⟩
      · -- Pre-bank chain
        simp only [iff_true, val, L3.mkVal_prePt, L3.cellTm]
        have hiC := L3.eq3_cell_lt S v i
        have hviC : v i ≤ L3.C S v := by have := L3.v_lt_B S v i; unfold L3.C; omega
        have hhi : d.val * L3.S_slice S v + i.val * L3.C S v + v i * 1 ≤ L3.W1 S v := by
          have : (d.val + 1) * L3.S_slice S v ≤ L3.W1 S v := by
            unfold L3.W1; exact Nat.mul_le_mul_right _ (by omega)
          nlinarith
        have hmem : Seg.mk 0 (L3.W1 S v) (L3.S_slice S v) 1 ∈ L3.segsTau S v := by
          simp [L3.segsTau]
        exact L3.ext_evalSegs_orbit r h hok hmem (by omega)
          (Nat.zero_le _) hhi (by simp; ring) (by ring)
      · -- Equation e τ-pairs
        have hholds := hv_eq S.eqs[e] (List.getElem_mem e.isLt)
        have hste := L3.step_pos S v e.val
        cases hcase : S.eqs[e] with
        | one _ => rw [hcase] at hq; simp at hq
        | add i j k =>
          rw [hcase] at hq hholds
          change v i + v j = v k at hholds
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          subst hq
          have hmem : Seg.mk (L3.eqBase S v e.val)
              (L3.eqBase S v e.val + (v i + v j) * L3.step S v e.val)
              (L3.eqBase S v e.val + (v i + v j) * L3.step S v e.val) 1 ∈ L3.segsTau S v := by
            simp only [L3.segsTau, L3.segsTauR2, List.mem_append, List.mem_flatMap,
              List.mem_finRange, true_and]
            exact Or.inl (Or.inl (Or.inr ⟨e, by rw [hcase]; simp⟩))
          simp only [iff_true, val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase, hholds]
          exact L3.ext_evalSegs_orbit r h hok hmem hste le_rfl (by rw [hholds])
            (by simp [hholds]) (by ring)
        | mul i j k =>
          rw [hcase] at hq hholds
          change v i * v j = v k at hholds
          have hpow := L3.step_mul_pow S v e.isLt.le
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · -- xY ↦ tY
            have hmem : Seg.mk (L3.eqBase S v e.val)
                (L3.eqBase S v e.val + v k * L3.step S v e.val)
                (L3.eqBase S v e.val + v j * L3.step S v e.val) 1 ∈ L3.segsTau S v := by
              simp only [L3.segsTau, L3.segsTauR2, List.mem_append, List.mem_flatMap,
                List.mem_finRange, true_and]
              exact Or.inl (Or.inl (Or.inr ⟨e, by rw [hcase]; simp⟩))
            simp only [iff_true, val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]
            exact L3.ext_evalSegs_orbit r h hok hmem hste le_rfl le_rfl (by simp) (by ring)
          · -- xZ ↦ yZ
            have hmem : Seg.mk (L3.eqBase S v e.val)
                (L3.eqBase S v e.val + v k * L3.step S v e.val)
                (L3.eqBase S v e.val + v j * L3.step S v e.val) 1 ∈ L3.segsTau S v := by
              simp only [L3.segsTau, L3.segsTauR2, List.mem_append, List.mem_flatMap,
                List.mem_finRange, true_and]
              exact Or.inl (Or.inl (Or.inr ⟨e, by rw [hcase]; simp⟩))
            simp only [iff_true, val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]
            have hvj := hv_pos j
            exact L3.ext_evalSegs_orbit r h hok hmem (by nlinarith) le_rfl
              (by rw [← hholds, mul_assoc]) (by simp) (by ring)
          · -- xY' ↦ Q(2 + e, k).x
            have hmem : Seg.mk (L3.eqBase S v e.val + L3.D_mu S v)
                (L3.eqBase S v e.val + L3.D_mu S v + v k * L3.step S v e.val)
                (L3.q0Base S v + (2 + e.val) * L3.D_mu S v +
                  k.val * L3.C S v * L3.step S v S.eqs.length)
                ((2 * L3.B S v) ^ (S.eqs.length - e.val)) ∈ L3.segsTau S v := by
              simp only [L3.segsTau, L3.segsTauR3, List.mem_append, List.mem_flatMap,
                List.mem_finRange, true_and]
              exact Or.inl (Or.inr ⟨e, by rw [hcase]; simp⟩)
            simp only [iff_true, val, L3.mkVal_eq3Pt, L3.mkVal_postPt, L3.eq3Tm, L3.cellTm, hcase]
            exact L3.ext_evalSegs_orbit r h hok hmem hste le_rfl le_rfl (by simp) hpow.symm
          · -- xU ↦ Q(3 + E + e, j).x
            have hmem : Seg.mk (L3.eqBase S v e.val + 2 * L3.D_mu S v)
                (L3.eqBase S v e.val + 2 * L3.D_mu S v + v j * L3.step S v e.val)
                (L3.q0Base S v + (3 + S.eqs.length + e.val) * L3.D_mu S v +
                  j.val * L3.C S v * L3.step S v S.eqs.length)
                ((2 * L3.B S v) ^ (S.eqs.length - e.val)) ∈ L3.segsTau S v := by
              simp only [L3.segsTau, L3.segsTauR4, List.mem_append, List.mem_flatMap,
                List.mem_finRange, true_and]
              exact Or.inr ⟨e, by rw [hcase]; simp⟩
            simp only [iff_true, val, L3.mkVal_eq3Pt, L3.mkVal_postPt, L3.eq3Tm, L3.cellTm, hcase]
            exact L3.ext_evalSegs_orbit r h hok hmem hste le_rfl le_rfl (by simp) hpow.symm
    · -- Mover 2: μ
      have hok := L3.segsMu_ok L
      have hmem_shift : Seg.mk (L3.W1 S v) (L3.qEnd S v) (L3.W1 S v + L3.D_mu S v) 1 ∈
          L3.segsMu S v := by simp [L3.segsMu]
      refine ⟨evalSegs 0 0 (L3.segsMu S v), evalSegs_strictMono hok, fun q hq => ?_⟩
      simp only [movMu, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and] at hq
      rcases hq with (⟨i, rfl⟩ | ⟨d, i, rfl⟩) | ⟨e, hq⟩
      · -- P(3E, i) ↦ Q(0, i)
        simp only [iff_true, val, L3.mkVal_prePt, L3.mkVal_postPt, L3.cellTm]
        have hiC := L3.eq3_cell_lt S v i
        have hviC : v i ≤ L3.C S v := by have := L3.v_lt_B S v i; unfold L3.C; omega
        have hhi : 3 * S.eqs.length * L3.S_slice S v + i.val * L3.C S v + v i * 1 ≤ L3.W1 S v := by
          unfold L3.W1; nlinarith
        have hmem : Seg.mk (3 * S.eqs.length * L3.S_slice S v) (L3.W1 S v)
            (L3.q0Base S v) (L3.step S v S.eqs.length) ∈ L3.segsMu S v := by simp [L3.segsMu]
        exact L3.ext_evalSegs_orbit r h hok hmem (by omega)
          (by omega) hhi
          (by
            have hsub : 3 * S.eqs.length * L3.S_slice S v + i.val * L3.C S v -
                3 * S.eqs.length * L3.S_slice S v = i.val * L3.C S v := by omega
            rw [hsub]; ring)
          (by ring)
      · -- Q(d, i) ↦ Q(d + 1, i)
        simp only [iff_true, val, L3.mkVal_postPt, L3.cellTm]
        have hstE := L3.step_pos S v S.eqs.length
        have hiC := L3.eq3_cell_lt S v i
        have hviC : v i ≤ L3.C S v := by have := L3.v_lt_B S v i; unfold L3.C; omega
        have hlo : L3.W1 S v ≤ L3.q0Base S v + d.val * L3.D_mu S v +
            i.val * L3.C S v * L3.step S v S.eqs.length := by
          unfold L3.q0Base L3.eqBase; omega
        have hhi : L3.q0Base S v + d.val * L3.D_mu S v +
            i.val * L3.C S v * L3.step S v S.eqs.length + v i * L3.step S v S.eqs.length ≤
            L3.qEnd S v := by
          have h1 : (i.val * L3.C S v + v i) * L3.step S v S.eqs.length ≤ L3.S_Q S v := by
            unfold L3.S_Q; exact Nat.mul_le_mul_right _ (by omega)
          have h2 : d.val * L3.D_mu S v ≤ (2 * S.eqs.length + 3) * L3.D_mu S v :=
            Nat.mul_le_mul_right _ (by omega)
          unfold L3.qEnd; nlinarith
        exact L3.ext_evalSegs_orbit r h hok hmem_shift hstE hlo hhi
          (by
            have : (d.val + 1) * L3.D_mu S v = d.val * L3.D_mu S v + L3.D_mu S v := by ring
            omega)
          (by ring)
      · -- Equation e μ-pairs
        have hste := L3.step_pos S v e.val
        have hW1_le : L3.W1 S v ≤ L3.eqBase S v e.val := by unfold L3.eqBase; omega
        have hlt_q0 := L3.eqBase_lt_q0Base S v e
        cases hcase : S.eqs[e] with
        | one _ => rw [hcase] at hq; simp at hq
        | add i j k =>
          rw [hcase] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · have hmem : Seg.mk ((3 * e.val) * L3.S_slice S v + i.val * L3.C S v)
                ((3 * e.val) * L3.S_slice S v + i.val * L3.C S v + v i)
                (L3.eqBase S v e.val) (L3.step S v e.val) ∈ L3.segsMu S v := by
              simp only [L3.segsMu, L3.segsMuEq, List.mem_append, List.mem_flatMap,
                List.mem_finRange, true_and]
              exact Or.inl ⟨e, by rw [hcase]; simp⟩
            simp only [iff_true, val, L3.mkVal_prePt, L3.mkVal_eq3Pt, L3.cellTm, L3.eq3Tm, hcase]
            exact L3.ext_evalSegs_orbit r h hok hmem (by omega) le_rfl (by omega)
              (by simp) (by ring)
          · have hmem : Seg.mk ((3 * e.val + 1) * L3.S_slice S v + j.val * L3.C S v)
                ((3 * e.val + 1) * L3.S_slice S v + j.val * L3.C S v + v j)
                (L3.eqBase S v e.val + v i * L3.step S v e.val) (L3.step S v e.val) ∈
                L3.segsMu S v := by
              simp only [L3.segsMu, L3.segsMuEq, List.mem_append, List.mem_flatMap,
                List.mem_finRange, true_and]
              exact Or.inl ⟨e, by rw [hcase]; simp⟩
            simp only [iff_true, val, L3.mkVal_prePt, L3.mkVal_eq3Pt, L3.cellTm, L3.eq3Tm, hcase]
            exact L3.ext_evalSegs_orbit r h hok hmem (by omega) le_rfl (by omega)
              (by simp) (by ring)
          · have hmem : Seg.mk ((3 * e.val + 2) * L3.S_slice S v + k.val * L3.C S v)
                ((3 * e.val + 2) * L3.S_slice S v + k.val * L3.C S v + v k)
                (L3.eqBase S v e.val + (v i + v j) * L3.step S v e.val) (L3.step S v e.val) ∈
                L3.segsMu S v := by
              simp only [L3.segsMu, L3.segsMuEq, List.mem_append, List.mem_flatMap,
                List.mem_finRange, true_and]
              exact Or.inl ⟨e, by rw [hcase]; simp⟩
            simp only [iff_true, val, L3.mkVal_prePt, L3.mkVal_eq3Pt, L3.cellTm, L3.eq3Tm, hcase]
            exact L3.ext_evalSegs_orbit r h hok hmem (by omega) le_rfl (by omega)
              (by simp) (by ring)
        | mul i j k =>
          rw [hcase] at hq
          have hvjB := L3.v_lt_B S v j; have hvkB := L3.v_lt_B S v k
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl
          · -- P(3e, i) ↦ xZ
            have hmem : Seg.mk ((3 * e.val) * L3.S_slice S v + i.val * L3.C S v)
                ((3 * e.val) * L3.S_slice S v + i.val * L3.C S v + v i)
                (L3.eqBase S v e.val) (v j * L3.step S v e.val) ∈ L3.segsMu S v := by
              simp only [L3.segsMu, L3.segsMuEq, List.mem_append, List.mem_flatMap,
                List.mem_finRange, true_and]
              exact Or.inl ⟨e, by rw [hcase]; simp⟩
            simp only [iff_true, val, L3.mkVal_prePt, L3.mkVal_eq3Pt, L3.cellTm, L3.eq3Tm, hcase]
            exact L3.ext_evalSegs_orbit r h hok hmem (by omega) le_rfl (by omega)
              (by simp) (by ring)
          · -- P(3e + 1, j) ↦ xX
            have hmem : Seg.mk ((3 * e.val + 1) * L3.S_slice S v + j.val * L3.C S v)
                ((3 * e.val + 1) * L3.S_slice S v + j.val * L3.C S v + v j)
                (L3.eqBase S v e.val + v k * L3.step S v e.val) (L3.step S v e.val) ∈
                L3.segsMu S v := by
              simp only [L3.segsMu, L3.segsMuEq, List.mem_append, List.mem_flatMap,
                List.mem_finRange, true_and]
              exact Or.inl ⟨e, by rw [hcase]; simp⟩
            simp only [iff_true, val, L3.mkVal_prePt, L3.mkVal_eq3Pt, L3.cellTm, L3.eq3Tm, hcase]
            exact L3.ext_evalSegs_orbit r h hok hmem (by omega) le_rfl (by omega)
              (by simp) (by ring)
          · -- xY ↦ xY' (shift by + D_mu)
            simp only [iff_true, val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]
            have hhi : L3.eqBase S v e.val + v k * L3.step S v e.val ≤ L3.qEnd S v := by
              unfold L3.qEnd; nlinarith
            exact L3.ext_evalSegs_orbit r h hok hmem_shift hste hW1_le hhi
              (by omega) (by ring)
          · -- xW ↦ xW' (shift by + D_mu)
            simp only [iff_true, val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]
            have hhi : L3.eqBase S v e.val + v j * L3.step S v e.val ≤ L3.qEnd S v := by
              unfold L3.qEnd; nlinarith
            exact L3.ext_evalSegs_orbit r h hok hmem_shift hste hW1_le hhi
              (by omega) (by ring)
          · -- xW' ↦ xU (shift by + D_mu)
            simp only [iff_true, val, L3.mkVal_eq3Pt, L3.eq3Tm, hcase]
            have hhi : L3.eqBase S v e.val + L3.D_mu S v + v j * L3.step S v e.val ≤
                L3.qEnd S v := by
              unfold L3.qEnd; nlinarith
            exact L3.ext_evalSegs_orbit r h hok hmem_shift hste (by omega) hhi
              (by omega) (by ring)

end Completeness3

/-! ### Main equivalences and H10 corollaries for `movs.length ≤ 3` -/

section MainResults3

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- `S` has a positive-integer solution iff the 3-mover pattern `compilePat3 S` occurs along `ω`. -/
theorem compile3_iff_nat (S : DiophSys) :
    S.HasPosSol ↔ ∃ x : Fin (comp3Size S) → (plus r h).Iter ℕ, JCop r h (compilePat3 S) x :=
  ⟨compile3_complete_nat r h S, fun ⟨x, hx⟩ => compile3_sound r h S x hx⟩

/-- `S` has a positive-integer solution iff the 3-mover pattern `compilePat3 S` occurs along
`Set.Iio α` for any infinite ordinal `α ≥ ω`. -/
theorem compile3_iff_ord (S : DiophSys) {α : Ordinal.{v}} (hα : ω ≤ α) :
    S.HasPosSol ↔
      ∃ x : Fin (comp3Size S) → (plus r h).Iter (Set.Iio α), JCop r h (compilePat3 S) x := by
  constructor
  · intro hsol
    exact jcop_nat_to_ord r h hα (compile3_complete_nat r h S hsol)
  · rintro ⟨x, hx⟩
    exact compile3_sound r h S x hx

/-- Any decision procedure for occurrence of 3-mover patterns (`P.movs.length ≤ 3`) along `ω`
decides `DiophSys.HasPosSol` (Hilbert's 10th Problem). -/
def decidable_three_movers_occ_implies_h10
    (hdec : ∀ (n : ℕ) (P : JPat n), P.movs.length ≤ 3 →
      Decidable (∃ x : Fin n → (plus r h).Iter ℕ, JCop r h P x)) :
    ∀ S : DiophSys, Decidable S.HasPosSol := fun S =>
  @decidable_of_iff' _ _ (compile3_iff_nat r h S)
    (hdec (comp3Size S) (compilePat3 S) (by rw [compile3_movs_length]))

/-- Any procedure that lists the minimal copies of every 3-mover pattern (`P.movs.length ≤ 3`)
along `ω` decides `DiophSys.HasPosSol` (Hilbert's 10th Problem). -/
def min_list_three_movers_implies_h10
    (listMin : ∀ (n : ℕ) (P : JPat n), P.movs.length ≤ 3 → List (Fin n → Tm ℕ))
    (hlist : ∀ (n : ℕ) (P : JPat n) (hm : P.movs.length ≤ 3) (x : Fin n → (plus r h).Iter ℕ),
      Minimal (JCop r h P) x ↔ ∃ v ∈ listMin n P hm, x = fun a => pt r h (v a)) :
    ∀ S : DiophSys, Decidable S.HasPosSol := fun S => by
  have hm : (compilePat3 S).movs.length ≤ 3 := by rw [compile3_movs_length]
  have hiff : S.HasPosSol ↔ listMin (comp3Size S) (compilePat3 S) hm ≠ [] := by
    rw [compile3_iff_nat r h S, occurs_iff_exists_minimal r h (compilePat3 S)]
    constructor
    · rintro ⟨x, hx⟩ hnil
      obtain ⟨v, hv, _⟩ := (hlist _ _ hm x).mp hx
      rw [hnil] at hv
      exact List.not_mem_nil hv
    · intro hne
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
      exact ⟨fun a => pt r h (v a), (hlist _ _ hm _).mpr ⟨v, hv, rfl⟩⟩
  exact decidable_of_iff' _ hiff

/-- Any computable enumeration of candidate tuples for 3-mover patterns (`P.movs.length ≤ 3`)
guaranteed to contain a copy whenever one exists decides `DiophSys.HasPosSol` (H10). -/
def candidate_space_three_movers_implies_h10
    (cands : ∀ (n : ℕ) (P : JPat n), P.movs.length ≤ 3 → List (Fin n → Tm ℕ))
    (hcands : ∀ (n : ℕ) (P : JPat n) (hm : P.movs.length ≤ 3),
      (∃ x : Fin n → (plus r h).Iter ℕ, JCop r h P x) →
      ∃ v ∈ cands n P hm, JCop r h P (fun a => pt r h (v a))) :
    ∀ S : DiophSys, Decidable S.HasPosSol := fun S => by
  have hm : (compilePat3 S).movs.length ≤ 3 := by rw [compile3_movs_length]
  haveI : ∀ v : Fin (comp3Size S) → Tm ℕ,
      Decidable (JCop r h (compilePat3 S) (fun a => pt r h (v a))) :=
    jcopTupleDecidable r h (compilePat3 S)
  have hiff : S.HasPosSol ↔
      ∃ v ∈ cands (comp3Size S) (compilePat3 S) hm,
        JCop r h (compilePat3 S) (fun a => pt r h (v a)) := by
    rw [compile3_iff_nat r h S]
    exact ⟨hcands _ _ hm, fun ⟨v, _, hv⟩ => ⟨_, hv⟩⟩
  exact decidable_of_iff' _ hiff

end MainResults3

#print axioms compile3_movs_length
#print axioms compile3_no_mul_no_neg_mov
#print axioms compile3_sound
#print axioms compile3_complete_nat
#print axioms compile3_iff_nat
#print axioms compile3_iff_ord
#print axioms decidable_three_movers_occ_implies_h10
#print axioms min_list_three_movers_implies_h10
#print axioms candidate_space_three_movers_implies_h10

end LogicUnity.CrossRepo.GeminiMeasThreeMovers
