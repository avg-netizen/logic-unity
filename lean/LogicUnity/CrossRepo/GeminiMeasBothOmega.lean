import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothPat
import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpProg
import LogicUnity.CrossRepo.RoadCrossRootMainMeasMovOrd
import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumOrder

/-!
# Undecidability and minimal copies for patterns with order, sums, and moving maps along ω

This module resolves open question #1 of `movers-sums` (Stage 3, one measure, `MainMeasBoth.JPat`):
whether occurrence along `ω` is decidable and whether a computable program lists the minimal copies
along `ω`.

Main results:
* `compile : DiophSys → Σ n, JPat n`: an explicit, constructive many-one reduction from solvability
  of positive-integer Diophantine systems (`v i = 1`, `v i + v j = v k`, `v i * v j = v k`) to
  `JPat` occurrence, using only `<`, `+`, `Closed`, `1`, `Ind`, and positive mover facts (no
  `Fx.mul` and no negative mover facts).
* `compile_iff_nat` and `compile_iff_ord`: `S.HasPosSol` holds iff `(compile S).2` has a copy along
  `ℕ`, and equivalently along `Set.Iio α` for every infinite ordinal `α ≥ ω`.
* `minimal_copies_finite` and `occurs_iff_exists_minimal`: by Dickson's lemma / `WellFoundedLT`,
  every `JPat n` has finitely many minimal copies along any well-founded linear order `I` (in
  particular `ℕ`), and every copy lies above a minimal copy.
* `jcop_tuple_decidable`: for any fixed tuple of names `v : Fin n → Tm ℕ`, `JCop r h P (pt ∘ v)`
  is decidable, placing `JPat` occurrence along `ω` in `Σ⁰₁` (hence `Σ⁰₁`-complete given MRDP).
* `decidable_occ_implies_h10`, `min_list_implies_h10`: deciding `JPat` occurrence along `ω`, or
  listing minimal copies along `ω`, decides `DiophSys.HasPosSol` (Hilbert's 10th Problem).
-/

namespace LogicUnity.CrossRepo.GeminiMeasBothOmega

open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt ren)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainMeasExp
open LogicUnity.CrossRepo.MainMeasBoth

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ### Normal-form and orbit-list lemmas -/

section NormalForm

variable {I : Type v} [LinearOrder I]

private theorem put_length_le (a : Nm I) : ∀ K : Tm I, (put nlt a K).length ≤ K.length + 1
  | [] => le_rfl
  | b :: K' => by
    simp only [put]
    split <;> simp

private theorem put_eq_cons_of_length_eq (a : Nm I) :
    ∀ {K : Tm I}, (put nlt a K).length = K.length + 1 → put nlt a K = a :: K
  | [], _ => rfl
  | b :: K', h => by
    simp only [put] at h ⊢
    split at h
    · simp at h
    · rename_i hlt
      simp [hlt]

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
    have hlen' : (put nlt a (nrm K')).length = K'.length + 1 := by
      simpa [nrm, ha] using hlen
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
  | b :: K' => by
    simp only [List.map_cons, put, nlt_ren_strict hσ]
    split <;> simp

private theorem nrm_ren {J : Type*} [LinearOrder J] {σ : I → J} (hσ : StrictMono σ) :
    ∀ L : Tm I, nrm (L.map (ren σ)) = (nrm L).map (ren σ)
  | [] => rfl
  | a :: L => by
    change put nlt (nf (ren σ a)) (nrm (L.map (ren σ))) = (put nlt (nf a) (nrm L)).map (ren σ)
    rw [nf_ren, nrm_ren hσ L, put_ren hσ]

private theorem nrm_idem_tm (L : Tm I) : nrm (nrm L) = nrm L := by
  have r₁ := isRegular_aleph_one.{0}
  have h₁ := aleph0_lt_aleph_one.{0}
  exact (pt_eq_iff r₁ h₁ (nrm L) L).mp ((pt_eq_iff r₁ h₁ (nrm L) L).mpr (by
    -- directly via nrm_iff
    exact ((nrm_iff (nrm L)).mpr ⟨fun t ht => by
      obtain ⟨u, -, rfl⟩ := nrm_mem ht; exact nf_idem u, by
      obtain ⟨s, g⟩ := fine_nonempty r₁ h₁ (supp L)
      exact (nrm_spec h₁ g fun t ht => over_supp L ht).2.1⟩)))

private theorem nrm_singleton_seed (i : I) : nrm [(some i, ([] : List ℕ))] = [(some i, [])] := rfl

private theorem nlt_seed_lt {i j : I} (h : i < j) :
    nlt (some i, ([] : List ℕ)) (some j, []) = true := by
  simp [nlt, h]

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

/-- Descending orbit list `[(σ^(k-1) a), ..., (σ a), a]`. -/
def orbitList (σ : I → I) (a : I) : ℕ → Tm I
  | 0 => []
  | k + 1 => (some (σ^[k] a), []) :: orbitList σ a k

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

private theorem orbitList_map_comm {σ τ : I → I} (a : I) :
    ∀ k, (orbitList σ a k).map (ren τ) = (orbitList σ a k).map (fun t => ren τ t) := fun _ => rfl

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

/-- Solving the list equation `(some b, []) :: L = L.map (ren σ) ++ [(some a, [])]`. -/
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
      · simp only [List.length_cons, orbitList]
        rw [← hb', ← hL']
      · simp only [List.length_cons, Function.iterate_succ_apply', ← hb', hs']

/-- Extracting pointwise values of `τ` on an orbit from a list equality. -/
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

end NormalForm

/-! ### Semantic lemmas for seeds and orbit gadgets -/

section OrbitSemantics

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

private theorem seed_of_facts {p : (plus r h).Iter I}
    (hc : Closed r h p) (hi : Ind r h p) (ho : p ≠ pt r h [(none, [])]) :
    ∃ s : I, p = pt r h [(some s, [])] := by
  rcases (closed_iff r h p).mp hc with rfl | rfl | ⟨s, rfl⟩
  · have := (ind_name r h ([] : Tm I)).mp hi
    simp [nrm] at this
  · exact absurd rfl ho
  · exact ⟨s, (pt_seed r h s).symm⟩

private theorem seed_lt_iff {a b : I} :
    pt r h [(some a, [])] < pt r h [(some b, [])] ↔ a < b := by
  rw [← cmp_iff r h]
  simp [MainMeasSum.cmp, nrm, put, nf, ltG_cons, ltG_nil, nlt, MainMeasCalc.norm, MainMeasCalc.ltL]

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

/-- Core soundness lemma for the orbit gadget: if `a < b`, `x < b`, and `b + x = σ(x) + a`
with `a, b` seeds and `σ` strictly monotone on a well-founded linear order `I`, then `x` is a
nonempty orbit sum `orbitList σ a k` (`k ≥ 1`), `b = σ^[k] a`, and `a < σ a`. -/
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
    · simp only [List.mem_singleton] at ht
      subst ht; rfl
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

/-- Moving a point by any `StrictMono` shift preserves the length of its normal form. -/
private theorem ext_length_eq {σ : I → I} (hσ : StrictMono σ) {L L' : Tm I}
    (he : (plus r h).ext hσ (pt r h L) = pt r h L') :
    (nrm L).length = (nrm L').length := by
  rw [ext_name r h hσ, pt_eq_iff r h, nrm_ren hσ] at he
  have := congrArg List.length he
  simpa using this

end OrbitSemantics

/-! ### Positive-integer Diophantine systems and the reduction `compile` -/

/-- Atomic positive-integer Diophantine equation over `V` variables. -/
inductive DiophEq (V : ℕ) where
  | one (i : Fin V)
  | add (i j k : Fin V)
  | mul (i j k : Fin V)
  deriving DecidableEq

/-- A system of positive-integer Diophantine equations. -/
structure DiophSys where
  vars : ℕ
  eqs : List (DiophEq vars)

/-- Truth of an atomic equation under a valuation `v : Fin V → ℕ`. -/
def DiophEq.Holds {V : ℕ} (v : Fin V → ℕ) : DiophEq V → Prop
  | .one i => v i = 1
  | .add i j k => v i + v j = v k
  | .mul i j k => v i * v j = v k

/-- Solvability of a Diophantine system in positive integers `ℕ⁺` (Hilbert's 10th Problem). -/
def DiophSys.HasPosSol (S : DiophSys) : Prop :=
  ∃ v : Fin S.vars → ℕ, (∀ i, 0 < v i) ∧ ∀ e ∈ S.eqs, e.Holds v

section Compiler

/-- Number of points in `compile S`. -/
def compSize (S : DiophSys) : ℕ := 1 + 4 * S.vars + 9 * S.eqs.length

private def a0Idx (S : DiophSys) : Fin (compSize S) := ⟨0, by unfold compSize; omega⟩
private def bIdx (S : DiophSys) (i : Fin S.vars) : Fin (compSize S) :=
  ⟨1 + 4 * i.val, by unfold compSize; omega⟩
private def xIdx (S : DiophSys) (i : Fin S.vars) : Fin (compSize S) :=
  ⟨1 + 4 * i.val + 1, by unfold compSize; omega⟩
private def yIdx (S : DiophSys) (i : Fin S.vars) : Fin (compSize S) :=
  ⟨1 + 4 * i.val + 2, by unfold compSize; omega⟩
private def wIdx (S : DiophSys) (i : Fin S.vars) : Fin (compSize S) :=
  ⟨1 + 4 * i.val + 3, by unfold compSize; omega⟩
private def eqPt (S : DiophSys) (e : Fin S.eqs.length) (off : Fin 9) : Fin (compSize S) :=
  ⟨1 + 4 * S.vars + 9 * e.val + off.val, by unfold compSize; omega⟩

/-- Facts asserting that point `p` is a seed: closed, indecomposable, and not `1`. -/
def seedFacts {n : ℕ} (p : Fin n) : List (Fx n × Bool) :=
  [(.base (.closed p), true), (.ind p, true), (.base (.one p), false)]

/-- Facts asserting the orbit relation `a < b`, `x < b`, `b + x = w`, `y + a = w`. -/
def orbitFacts {n : ℕ} (a b x y w : Fin n) : List (Fx n × Bool) :=
  [(.base (.lt a b), true), (.base (.lt x b), true),
   (.base (.sum b x w), true), (.base (.sum y a w), true)]

/-- Facts contributed by equation `e` at slot `idx`. -/
def eqFacts (S : DiophSys) (idx : Fin S.eqs.length) : List (Fx (compSize S) × Bool) :=
  match S.eqs[idx] with
  | .one i => [(.ind (xIdx S i), true)]
  | .add i _ k =>
      orbitFacts (bIdx S i) (bIdx S k) (eqPt S idx 0) (eqPt S idx 1) (eqPt S idx 2)
  | .mul _ j k =>
      seedFacts (eqPt S idx 0) ++
      orbitFacts (bIdx S k) (eqPt S idx 0) (eqPt S idx 1) (eqPt S idx 2) (eqPt S idx 3) ++
      [(.base (.sum (eqPt S idx 1) (xIdx S k) (eqPt S idx 5)), true),
       (.base (.sum (eqPt S idx 4) (xIdx S j) (eqPt S idx 5)), true)] ++
      orbitFacts (a0Idx S) (bIdx S k) (eqPt S idx 6) (eqPt S idx 7) (eqPt S idx 8)

/-- Shared base-mover pairs contributed by equation `idx`. -/
def eqBaseMov (S : DiophSys) (idx : Fin S.eqs.length) :
    List (Fin (compSize S) × Fin (compSize S) × Bool) :=
  match S.eqs[idx] with
  | .one _ => []
  | .add _ _ _ => [(eqPt S idx 0, eqPt S idx 1, true)]
  | .mul _ _ _ => [(eqPt S idx 1, eqPt S idx 2, true)]

/-- Fresh movers contributed by equation `idx`. -/
def eqExtraMovs (S : DiophSys) (idx : Fin S.eqs.length) :
    List (List (Fin (compSize S) × Fin (compSize S) × Bool)) :=
  match S.eqs[idx] with
  | .one _ => []
  | .add _ j _ => [[(xIdx S j, eqPt S idx 0, true)]]
  | .mul i j k =>
      [[(xIdx S j, eqPt S idx 1, true)],
       [(xIdx S k, eqPt S idx 4, true), (eqPt S idx 6, eqPt S idx 7, true)],
       [(xIdx S i, eqPt S idx 6, true)]]

/-- The compiled `JPat` pattern for a positive-integer Diophantine system `S`. -/
def compilePat (S : DiophSys) : JPat (compSize S) where
  facts :=
    seedFacts (a0Idx S) ++
    (List.finRange S.vars).flatMap (fun i =>
      seedFacts (bIdx S i) ++ orbitFacts (a0Idx S) (bIdx S i) (xIdx S i) (yIdx S i) (wIdx S i)) ++
    (List.finRange S.eqs.length).flatMap (eqFacts S)
  movs :=
    ((List.finRange S.vars).map (fun i => (xIdx S i, yIdx S i, true)) ++
     (List.finRange S.eqs.length).flatMap (eqBaseMov S)) ::
    (List.finRange S.eqs.length).flatMap (eqExtraMovs S)

/-- Packaged reduction `DiophSys → Σ n, JPat n`. -/
def compile (S : DiophSys) : Σ n, JPat n := ⟨compSize S, compilePat S⟩

/-- `compilePat S` uses no `Fx.mul` facts and no negative mover facts. -/
theorem compilePat_no_mul_no_neg_mov (S : DiophSys) :
    (∀ f ∈ (compilePat S).facts, ∀ j a b, f.1 ≠ .mul j a b) ∧
    (∀ l ∈ (compilePat S).movs, ∀ q ∈ l, q.2.2 = true) := by
  constructor
  · intro f hf j a b
    simp only [compilePat, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hf
    rcases hf with (hf | ⟨i, hf⟩) | ⟨idx, hf⟩
    · simp only [seedFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp
    · simp only [seedFacts, orbitFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> simp
    · unfold eqFacts at hf
      cases hcase : S.eqs[idx] with
      | one i =>
        rw [hcase] at hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl; simp
      | add i j' k =>
        rw [hcase] at hf
        simp only [orbitFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> simp
      | mul i j' k =>
        rw [hcase] at hf
        simp only [List.mem_append, seedFacts, orbitFacts, List.mem_cons, List.not_mem_nil,
          or_false] at hf
        rcases hf with (((rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl)) |
          (rfl | rfl | rfl | rfl) <;> simp
  · intro l hl q hq
    simp only [compilePat, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hl
    rcases hl with rfl | ⟨idx, hl⟩
    · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_flatMap] at hq
      rcases hq with ⟨i, rfl⟩ | ⟨idx, hq⟩
      · rfl
      · unfold eqBaseMov at hq
        cases hcase : S.eqs[idx] with
        | one _ => rw [hcase] at hq; simp at hq
        | add _ _ _ => rw [hcase] at hq; simp at hq; subst hq; rfl
        | mul _ _ _ => rw [hcase] at hq; simp at hq; subst hq; rfl
    · unfold eqExtraMovs at hl
      cases hcase : S.eqs[idx] with
      | one i => rw [hcase] at hl; simp at hl
      | add i j' k =>
        rw [hcase] at hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq; rfl
      | mul i j' k =>
        rw [hcase] at hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl

end Compiler

/-! ### Soundness of `compile` over every well-founded linear order -/

section Soundness

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

private theorem cop_seed {n : ℕ} {P : List (Fx n × Bool)} {x : Fin n → (plus r h).Iter I}
    (hx : Cop r h P x) {p : Fin n} (hsub : ∀ f ∈ seedFacts p, f ∈ P) :
    ∃ s : I, x p = pt r h [(some s, [])] := by
  have hc : Closed r h (x p) :=
    (hx (.base (.closed p), true) (hsub _ (by simp [seedFacts]))).mpr rfl
  have hi : Ind r h (x p) :=
    (hx (.ind p, true) (hsub _ (by simp [seedFacts]))).mpr rfl
  have ho : x p ≠ pt r h [(none, [])] := by
    intro heq
    have := (hx (.base (.one p), false) (hsub _ (by simp [seedFacts]))).mp heq
    simp at this
  exact seed_of_facts r h hc hi ho

private theorem cop_orbit [WellFoundedLT I] {n : ℕ} {P : List (Fx n × Bool)}
    {x : Fin n → (plus r h).Iter I} (hx : Cop r h P x)
    {a b px py pw : Fin n} (hsub : ∀ f ∈ orbitFacts a b px py pw, f ∈ P)
    {sa sb : I} (ha : x a = pt r h [(some sa, [])]) (hb : x b = pt r h [(some sb, [])])
    {σ : I → I} (hσ : StrictMono σ) (hm : (plus r h).ext hσ (x px) = x py) :
    ∃ k : ℕ, 0 < k ∧ x px = pt r h (orbitList σ sa k) ∧ sb = σ^[k] sa ∧ sa < σ sa := by
  have hab : x a < x b :=
    (hx (.base (.lt a b), true) (hsub _ (by simp [orbitFacts]))).mpr rfl
  have hxb : x px < x b :=
    (hx (.base (.lt px b), true) (hsub _ (by simp [orbitFacts]))).mpr rfl
  have h1 : iadd r h (x b) (x px) = x pw :=
    (hx (.base (.sum b px pw), true) (hsub _ (by simp [orbitFacts]))).mpr rfl
  have h2 : iadd r h (x py) (x a) = x pw :=
    (hx (.base (.sum py a pw), true) (hsub _ (by simp [orbitFacts]))).mpr rfl
  rw [ha, hb] at hab
  rw [hb] at hxb
  have heq : iadd r h (pt r h [(some sb, [])]) (x px) =
      iadd r h ((plus r h).ext hσ (x px)) (pt r h [(some sa, [])]) := by
    rw [← hb, h1, ← h2, hm, ha]
  exact orbit_sound r h hσ hab hxb heq

/-- **Soundness**: any copy of `compilePat S` in `(plus r h).Iter I` (for any well-founded linear
order `I`) yields a positive-integer solution to `S`. -/
theorem compile_sound [WellFoundedLT I] (S : DiophSys)
    {x : Fin (compSize S) → (plus r h).Iter I} (hx : JCop r h (compilePat S) x) :
    S.HasPosSol := by
  obtain ⟨hcop, hmovs⟩ := hx
  -- Extract base seed s0
  obtain ⟨s0, hs0⟩ := cop_seed r h hcop (p := a0Idx S) (fun f hf => by
    simp [compilePat, hf])
  -- Extract shared base mover σ
  obtain ⟨σ, hσ, hσ_ok⟩ := hmovs
    ((List.finRange S.vars).map (fun i => (xIdx S i, yIdx S i, true)) ++
     (List.finRange S.eqs.length).flatMap (eqBaseMov S)) (by simp [compilePat])
  -- Extract variable values v i > 0, orbits, and seeds b_i = σ^[v i] s0
  have hvar : ∀ i : Fin S.vars, ∃ k : ℕ, 0 < k ∧
      x (xIdx S i) = pt r h (orbitList σ s0 k) ∧
      x (bIdx S i) = pt r h [(some (σ^[k] s0), [])] ∧
      s0 < σ s0 := by
    intro i
    obtain ⟨sbi, hsbi⟩ := cop_seed r h hcop (p := bIdx S i) (fun f hf => by
      simp only [compilePat, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
      exact .inl (.inr ⟨i, .inl hf⟩))
    have hmi : (plus r h).ext hσ (x (xIdx S i)) = x (yIdx S i) :=
      (hσ_ok (xIdx S i, yIdx S i, true) (by
        simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
        exact .inl ⟨i, rfl⟩)).mpr rfl
    obtain ⟨k, hk, hxk, hsbk, hs0lt⟩ := cop_orbit r h hcop
      (a := a0Idx S) (b := bIdx S i) (px := xIdx S i) (py := yIdx S i) (pw := wIdx S i)
      (fun f hf => by
        simp only [compilePat, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        exact .inl (.inr ⟨i, .inr hf⟩))
      hs0 hsbi hσ hmi
    exact ⟨k, hk, hxk, by rw [hsbi, hsbk], hs0lt⟩
  choose v hvpos hvx hvb hvlt using hvar
  refine ⟨v, hvpos, fun e he => ?_⟩
  obtain ⟨idx, hidx_lt, hidx⟩ := List.getElem_of_mem he
  let eIdx : Fin S.eqs.length := ⟨idx, hidx_lt⟩
  have hget : S.eqs[eIdx] = e := hidx
  have hmem_eq : ∀ f ∈ eqFacts S eIdx, f ∈ (compilePat S).facts := fun f hf => by
    simp only [compilePat, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
    exact .inr ⟨eIdx, hf⟩
  cases hcase : S.eqs[eIdx] with
  | one i =>
    rw [← hget, hcase]
    have hind : Ind r h (x (xIdx S i)) :=
      (hcop (.ind (xIdx S i), true) (hmem_eq _ (by simp [eqFacts, hcase]))).mpr rfl
    rw [hvx i, ind_name r h, orbitList_nrm hσ (hvlt i), orbitList_length] at hind
    exact hind
  | add i j k =>
    rw [← hget, hcase]
    have hσ_mono : StrictMono (fun m => σ^[m] s0) := strictMono_iterate hσ (hvlt i)
    have hmu_mem : [(xIdx S j, eqPt S eIdx 0, true)] ∈ (compilePat S).movs := by
      simp only [compilePat, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and]
      exact .inr ⟨eIdx, by simp [eqExtraMovs, hcase]⟩
    obtain ⟨μ, hμ, hμ_ok⟩ := hmovs _ hmu_mem
    have hμ_eq : (plus r h).ext hμ (x (xIdx S j)) = x (eqPt S eIdx 0) :=
      (hμ_ok _ List.mem_cons_self).mpr rfl
    have hσ_u : (plus r h).ext hσ (x (eqPt S eIdx 0)) = x (eqPt S eIdx 1) :=
      (hσ_ok (eqPt S eIdx 0, eqPt S eIdx 1, true) (by
        simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        exact .inr ⟨eIdx, by simp [eqBaseMov, hcase]⟩)).mpr rfl
    obtain ⟨m, hmpos, hxu, hbk, hbi_lt⟩ := cop_orbit r h hcop
      (a := bIdx S i) (b := bIdx S k) (px := eqPt S eIdx 0) (py := eqPt S eIdx 1)
      (pw := eqPt S eIdx 2)
      (fun f hf => hmem_eq f (by simp [eqFacts, hcase, hf]))
      (hvb i) (hvb k) hσ hσ_u
    rw [hvx j, hxu] at hμ_eq
    have hlen := ext_length_eq r h hμ hμ_eq
    rw [orbitList_nrm hσ (hvlt j), orbitList_nrm hσ hbi_lt, orbitList_length, orbitList_length] at hlen
    rw [← hlen, ← Function.iterate_add_apply, Nat.add_comm] at hbk
    exact (hσ_mono.injective hbk).symm
  | mul i j k =>
    rw [← hget, hcase]
    have hσ_mono : StrictMono (fun m => σ^[m] s0) := strictMono_iterate hσ (hvlt i)
    -- Seed d = eqPt 0
    obtain ⟨sd, hsd⟩ := cop_seed r h hcop (p := eqPt S eIdx 0) (fun f hf =>
      hmem_eq f (by simp [eqFacts, hcase, hf]))
    -- Orbit (σ, b_k, d, Xe)
    have hσ_xe : (plus r h).ext hσ (x (eqPt S eIdx 1)) = x (eqPt S eIdx 2) :=
      (hσ_ok (eqPt S eIdx 1, eqPt S eIdx 2, true) (by
        simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        exact .inr ⟨eIdx, by simp [eqBaseMov, hcase]⟩)).mpr rfl
    obtain ⟨m, -, hxe, -, hbk_lt⟩ := cop_orbit r h hcop
      (a := bIdx S k) (b := eqPt S eIdx 0) (px := eqPt S eIdx 1) (py := eqPt S eIdx 2)
      (pw := eqPt S eIdx 3)
      (fun f hf => hmem_eq f (by simp [eqFacts, hcase, hf]))
      (hvb k) hsd hσ hσ_xe
    -- Mover μ: X_j ↦ Xe gives m = v j
    obtain ⟨μ, hμ, hμ_ok⟩ := hmovs [(xIdx S j, eqPt S eIdx 1, true)] (by
      simp only [compilePat, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and]
      exact .inr ⟨eIdx, by simp [eqExtraMovs, hcase]⟩)
    have hμ_eq : (plus r h).ext hμ (x (xIdx S j)) = x (eqPt S eIdx 1) :=
      (hμ_ok _ List.mem_cons_self).mpr rfl
    rw [hvx j, hxe] at hμ_eq
    have hm_eq : v j = m := by
      have hlen := ext_length_eq r h hμ hμ_eq
      rw [orbitList_nrm hσ (hvlt j), orbitList_nrm hσ hbk_lt,
        orbitList_length, orbitList_length] at hlen
      exact hlen
    subst hm_eq
    -- Mover τ: X_k ↦ Tk and Z ↦ Z'
    obtain ⟨τ, hτ, hτ_ok⟩ := hmovs
      [(xIdx S k, eqPt S eIdx 4, true), (eqPt S eIdx 6, eqPt S eIdx 7, true)] (by
        simp only [compilePat, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and]
        exact .inr ⟨eIdx, by simp [eqExtraMovs, hcase]⟩)
    have hτ_tk : (plus r h).ext hτ (x (xIdx S k)) = x (eqPt S eIdx 4) :=
      (hτ_ok (xIdx S k, eqPt S eIdx 4, true) (by simp)).mpr rfl
    have hτ_z : (plus r h).ext hτ (x (eqPt S eIdx 6)) = x (eqPt S eIdx 7) :=
      (hτ_ok (eqPt S eIdx 6, eqPt S eIdx 7, true) (by simp)).mpr rfl
    -- Sums: Xe + X_k = Wmul = Tk + X_j
    have hsum1 : iadd r h (x (eqPt S eIdx 1)) (x (xIdx S k)) = x (eqPt S eIdx 5) :=
      (hcop (.base (.sum (eqPt S eIdx 1) (xIdx S k) (eqPt S eIdx 5)), true)
        (hmem_eq _ (by simp [eqFacts, hcase]))).mpr rfl
    have hsum2 : iadd r h (x (eqPt S eIdx 4)) (x (xIdx S j)) = x (eqPt S eIdx 5) :=
      (hcop (.base (.sum (eqPt S eIdx 4) (xIdx S j) (eqPt S eIdx 5)), true)
        (hmem_eq _ (by simp [eqFacts, hcase]))).mpr rfl
    have hsum_eq : iadd r h (x (eqPt S eIdx 1)) (x (xIdx S k)) =
        iadd r h (x (eqPt S eIdx 4)) (x (xIdx S j)) := hsum1.trans hsum2.symm
    rw [← hτ_tk, hxe, hvx k, hvx j, ext_name r h hτ, iadd_pt, iadd_pt, pt_eq_iff r h] at hsum_eq
    rw [orbitList_append σ s0 (v k) (v j), orbitList_nrm hσ (hvlt k)] at hsum_eq
    have hRnf : ∀ t ∈ (orbitList σ s0 (v k)).map (ren τ) ++ orbitList σ s0 (v j), nf t = t := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        rw [nf_ren, orbitList_mem_nf σ s0 (v k) u hu]
      · exact orbitList_mem_nf σ s0 (v j) t ht
    have hRlen : (nrm ((orbitList σ s0 (v k)).map (ren τ) ++ orbitList σ s0 (v j))).length =
        ((orbitList σ s0 (v k)).map (ren τ) ++ orbitList σ s0 (v j)).length := by
      rw [← hsum_eq]
      simp [orbitList_length]
    rw [nrm_eq_self_of_length_eq hRnf hRlen] at hsum_eq
    have hsum_eq' : orbitList σ (σ^[v j] s0) (v k) ++ orbitList σ s0 (v j) =
        (orbitList σ s0 (v k)).map (ren τ) ++ orbitList σ s0 (v j) := by
      rw [orbitList_append σ s0 (v j) (v k), Nat.add_comm (v j) (v k)]
      exact hsum_eq
    have hτ_list : (orbitList σ s0 (v k)).map (ren τ) = orbitList σ (σ^[v j] s0) (v k) :=
      (List.append_cancel_right hsum_eq').symm
    have hτ_step : ∀ q < v k, τ (σ^[q] s0) = σ^[q + v j] s0 := by
      intro q hq
      rw [map_orbitList_eq_imp hτ_list q hq, ← Function.iterate_add_apply]
    -- Orbit (τ, a0, b_k, Z) + mover ν: X_i ↦ Z
    obtain ⟨p, -, hxz, hbk_τ, hs0_τ⟩ := cop_orbit r h hcop
      (a := a0Idx S) (b := bIdx S k) (px := eqPt S eIdx 6) (py := eqPt S eIdx 7)
      (pw := eqPt S eIdx 8)
      (fun f hf => hmem_eq f (by simp [eqFacts, hcase, hf]))
      hs0 (hvb k) hτ hτ_z
    obtain ⟨ν, hν, hν_ok⟩ := hmovs [(xIdx S i, eqPt S eIdx 6, true)] (by
      simp only [compilePat, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and]
      exact .inr ⟨eIdx, by simp [eqExtraMovs, hcase]⟩)
    have hν_eq : (plus r h).ext hν (x (xIdx S i)) = x (eqPt S eIdx 6) :=
      (hν_ok _ List.mem_cons_self).mpr rfl
    rw [hvx i, hxz] at hν_eq
    have hp_eq : v i = p := by
      have hlen := ext_length_eq r h hν hν_eq
      rw [orbitList_nrm hσ (hvlt i), orbitList_nrm hτ hs0_τ,
        orbitList_length, orbitList_length] at hlen
      exact hlen
    subst hp_eq
    -- Induct on q ≤ v i to show τ^[q] s0 = σ^[q * v j] s0 and (q < v i → q * v j < v k)
    have hτ_mono : StrictMono (fun q => τ^[q] s0) := strictMono_iterate hτ hs0_τ
    have hind_q : ∀ q ≤ v i, τ^[q] s0 = σ^[q * v j] s0 ∧ (q < v i → q * v j < v k) := by
      intro q
      induction q with
      | zero =>
        intro _
        exact ⟨by simp, fun _ => by simpa using hvpos k⟩
      | succ q ih =>
        intro hq
        obtain ⟨heq_q, hlt_q⟩ := ih (Nat.le_of_succ_le hq)
        have hqvk : q * v j < v k := hlt_q (Nat.lt_of_succ_le hq)
        have hstep : τ^[q + 1] s0 = σ^[(q + 1) * v j] s0 := by
          rw [Function.iterate_succ_apply', heq_q, hτ_step (q * v j) hqvk, Nat.succ_mul]
        refine ⟨hstep, fun hqlt => ?_⟩
        have hlt_ord : σ^[(q + 1) * v j] s0 < σ^[v k] s0 := by
          rw [← hstep, hbk_τ]
          exact hτ_mono hqlt
        exact hσ_mono.lt_iff_lt.mp hlt_ord
    have hfinal : σ^[v i * v j] s0 = σ^[v k] s0 :=
      (hind_q (v i) le_rfl).1.symm.trans hbk_τ.symm
    exact hσ_mono.injective hfinal

end Soundness

/-! ### Completeness along `ℕ` and lifting to all infinite ordinals `α ≥ ω` -/

section Completeness

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

private theorem seedFacts_ok {I : Type v} [LinearOrder I] {n : ℕ}
    {x : Fin n → (plus r h).Iter I} {p : Fin n} {s : I}
    (hp : x p = pt r h [(some s, [])]) :
    ∀ f ∈ seedFacts p, fholds r h x f.1 ↔ f.2 = true := by
  intro f hf
  simp only [seedFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · simp only [fholds, holds, iff_true, hp]
    exact closed_base r h (some s)
  · simp only [fholds, hp, ind_name r h, nrm_singleton_seed, List.length_singleton]
  · simp only [fholds, holds, Bool.false_eq_true, iff_false, hp]
    intro heq
    have := (pt_eq_iff r h _ _).mp heq
    simp [nrm, put, nf] at this

private theorem orbitList_map_shift {I : Type v} (σ : I → I) (a : I) :
    ∀ k, (orbitList σ a k).map (ren σ) = orbitList σ (σ a) k
  | 0 => rfl
  | k + 1 => by
    simp only [orbitList, List.map_cons, ren, Option.map_some, ← Function.iterate_succ_apply' σ k a,
      Function.iterate_succ_apply σ k a]
    rw [orbitList_map_shift σ a k]

private theorem orbitList_lt_top {I : Type v} [LinearOrder I] {σ : I → I} (hσ : StrictMono σ)
    {a : I} (ha : a < σ a) {k : ℕ} (hk : 0 < k) :
    pt r h (orbitList σ a k) < pt r h [(some (σ^[k] a), [])] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [← cmp_iff r h]
  have hn : nrm (orbitList σ a (m + 1)) = orbitList σ a (m + 1) := orbitList_nrm hσ ha (m + 1)
  rw [MainMeasSum.cmp, hn, nrm_singleton_seed, orbitList, ltG_cons]
  left
  exact nlt_seed_lt (strictMono_iterate hσ ha (Nat.lt_succ_self m))

private theorem orbitFacts_ok {I : Type v} [LinearOrder I] {n : ℕ}
    {x : Fin n → (plus r h).Iter I} {pa pb px py pw : Fin n}
    {σ : I → I} (hσ : StrictMono σ) {a : I} (ha : a < σ a) {k : ℕ} (hk : 0 < k)
    (hpa : x pa = pt r h [(some a, [])])
    (hpb : x pb = pt r h [(some (σ^[k] a), [])])
    (hpx : x px = pt r h (orbitList σ a k))
    (hpy : x py = pt r h (orbitList σ (σ a) k))
    (hpw : x pw = pt r h (orbitList σ a (k + 1))) :
    ∀ f ∈ orbitFacts pa pb px py pw, fholds r h x f.1 ↔ f.2 = true := by
  intro f hf
  simp only [orbitFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · simp only [fholds, holds, iff_true, hpa, hpb, seed_lt_iff r h]
    exact strictMono_iterate hσ ha hk
  · simp only [fholds, holds, iff_true, hpx, hpb]
    exact orbitList_lt_top r h hσ ha hk
  · simp only [fholds, holds, iff_true, hpb, hpx, hpw, iadd_pt]
    rfl
  · simp only [fholds, holds, iff_true, hpy, hpa, hpw, iadd_pt]
    rw [← orbitList_map_shift σ a k, orbitList_map_append σ a k]
    rfl

private theorem iter_add_nat (d a : ℕ) : ∀ k : ℕ, (· + d)^[k] a = a + k * d
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iter_add_nat d a k]
    ring

private theorem orbitList_add_shift (d a b : ℕ) :
    ∀ k : ℕ, (orbitList (· + 1) a k).map (ren (· + b)) = orbitList (· + 1) (a + b) k
  | 0 => rfl
  | k + 1 => by
    simp only [orbitList, List.map_cons, ren, Option.map_some, iter_add_nat, Nat.mul_one]
    rw [orbitList_add_shift d a b k, show a + k + b = a + b + k by omega]

private theorem orbitList_mul_shift (d : ℕ) :
    ∀ k : ℕ, (orbitList (· + 1) 0 k).map (ren (· * d)) = orbitList (· + d) 0 k
  | 0 => rfl
  | k + 1 => by
    simp only [orbitList, List.map_cons, ren, Option.map_some, iter_add_nat, Nat.mul_one,
      Nat.zero_add]
    rw [orbitList_mul_shift d k]

/-- Explicit assignment of points in `(plus r h).Iter ℕ` witnessing `compilePat S` from `v`. -/
noncomputable def witnessNat (S : DiophSys) (v : Fin S.vars → ℕ) (p : Fin (compSize S)) :
    (plus r h).Iter ℕ :=
  if h0 : p.val = 0 then
    pt r h [(some 0, [])]
  else if hvar : p.val < 1 + 4 * S.vars then
    let i : Fin S.vars := ⟨(p.val - 1) / 4, by omega⟩
    match (p.val - 1) % 4 with
    | 0 => pt r h [(some (v i), [])]
    | 1 => pt r h (orbitList (· + 1) 0 (v i))
    | 2 => pt r h (orbitList (· + 1) 1 (v i))
    | _ => pt r h (orbitList (· + 1) 0 (v i + 1))
  else
    let idx : Fin S.eqs.length := ⟨(p.val - (1 + 4 * S.vars)) / 9, by
      have := p.isLt; unfold compSize at this; omega⟩
    let off := (p.val - (1 + 4 * S.vars)) % 9
    match S.eqs[idx] with
    | .one _ => pt r h []
    | .add i j _ =>
      match off with
      | 0 => pt r h (orbitList (· + 1) (v i) (v j))
      | 1 => pt r h (orbitList (· + 1) (v i + 1) (v j))
      | 2 => pt r h (orbitList (· + 1) (v i) (v j + 1))
      | _ => pt r h []
    | .mul i j k =>
      match off with
      | 0 => pt r h [(some (v k + v j), [])]
      | 1 => pt r h (orbitList (· + 1) (v k) (v j))
      | 2 => pt r h (orbitList (· + 1) (v k + 1) (v j))
      | 3 => pt r h (orbitList (· + 1) (v k) (v j + 1))
      | 4 => pt r h (orbitList (· + 1) (v j) (v k))
      | 5 => pt r h (orbitList (· + 1) 0 (v k + v j))
      | 6 => pt r h (orbitList (· + v j) 0 (v i))
      | 7 => pt r h (orbitList (· + v j) (v j) (v i))
      | _ => pt r h (orbitList (· + v j) 0 (v i + 1))

private theorem witnessNat_a0 (S : DiophSys) (v : Fin S.vars → ℕ) :
    witnessNat r h S v (a0Idx S) = pt r h [(some 0, [])] := by
  simp [witnessNat, a0Idx]

private theorem witnessNat_bIdx (S : DiophSys) (v : Fin S.vars → ℕ) (i : Fin S.vars) :
    witnessNat r h S v (bIdx S i) = pt r h [(some (v i), [])] := by
  have h1 : (bIdx S i).val ≠ 0 := by simp [bIdx]
  have h2 : (bIdx S i).val < 1 + 4 * S.vars := by simp [bIdx]
  have h3 : ((bIdx S i).val - 1) / 4 = i.val := by simp [bIdx]
  have h4 : ((bIdx S i).val - 1) % 4 = 0 := by simp [bIdx]
  simp [witnessNat, h1, h2, h3, h4]

private theorem witnessNat_xIdx (S : DiophSys) (v : Fin S.vars → ℕ) (i : Fin S.vars) :
    witnessNat r h S v (xIdx S i) = pt r h (orbitList (· + 1) 0 (v i)) := by
  have h1 : (xIdx S i).val ≠ 0 := by simp [xIdx]
  have h2 : (xIdx S i).val < 1 + 4 * S.vars := by simp [xIdx]; omega
  have h3 : ((xIdx S i).val - 1) / 4 = i.val := by simp [xIdx]; omega
  have h4 : ((xIdx S i).val - 1) % 4 = 1 := by simp [xIdx]
  simp [witnessNat, h1, h2, h3, h4]

private theorem witnessNat_yIdx (S : DiophSys) (v : Fin S.vars → ℕ) (i : Fin S.vars) :
    witnessNat r h S v (yIdx S i) = pt r h (orbitList (· + 1) 1 (v i)) := by
  have h1 : (yIdx S i).val ≠ 0 := by simp [yIdx]
  have h2 : (yIdx S i).val < 1 + 4 * S.vars := by simp [yIdx]; omega
  have h3 : ((yIdx S i).val - 1) / 4 = i.val := by simp [yIdx]; omega
  have h4 : ((yIdx S i).val - 1) % 4 = 2 := by simp [yIdx]; omega
  simp [witnessNat, h1, h2, h3, h4]

private theorem witnessNat_wIdx (S : DiophSys) (v : Fin S.vars → ℕ) (i : Fin S.vars) :
    witnessNat r h S v (wIdx S i) = pt r h (orbitList (· + 1) 0 (v i + 1)) := by
  have h1 : (wIdx S i).val ≠ 0 := by simp [wIdx]
  have h2 : (wIdx S i).val < 1 + 4 * S.vars := by simp [wIdx]; omega
  have h3 : ((wIdx S i).val - 1) / 4 = i.val := by simp [wIdx]; omega
  have h4 : ((wIdx S i).val - 1) % 4 = 3 := by simp [wIdx]; omega
  simp [witnessNat, h1, h2, h3, h4]

private theorem witnessNat_eqPt (S : DiophSys) (v : Fin S.vars → ℕ)
    (idx : Fin S.eqs.length) (off : Fin 9) :
    witnessNat r h S v (eqPt S idx off) =
      match S.eqs[idx] with
      | .one _ => pt r h []
      | .add i j _ =>
        match off.val with
        | 0 => pt r h (orbitList (· + 1) (v i) (v j))
        | 1 => pt r h (orbitList (· + 1) (v i + 1) (v j))
        | 2 => pt r h (orbitList (· + 1) (v i) (v j + 1))
        | _ => pt r h []
      | .mul i j k =>
        match off.val with
        | 0 => pt r h [(some (v k + v j), [])]
        | 1 => pt r h (orbitList (· + 1) (v k) (v j))
        | 2 => pt r h (orbitList (· + 1) (v k + 1) (v j))
        | 3 => pt r h (orbitList (· + 1) (v k) (v j + 1))
        | 4 => pt r h (orbitList (· + 1) (v j) (v k))
        | 5 => pt r h (orbitList (· + 1) 0 (v k + v j))
        | 6 => pt r h (orbitList (· + v j) 0 (v i))
        | 7 => pt r h (orbitList (· + v j) (v j) (v i))
        | _ => pt r h (orbitList (· + v j) 0 (v i + 1)) := by
  have h1 : (eqPt S idx off).val ≠ 0 := by simp [eqPt]
  have h2 : ¬ (eqPt S idx off).val < 1 + 4 * S.vars := by simp [eqPt]; omega
  have h3 : ((eqPt S idx off).val - (1 + 4 * S.vars)) / 9 = idx.val := by
    simp [eqPt]; omega
  have h4 : ((eqPt S idx off).val - (1 + 4 * S.vars)) % 9 = off.val := by
    simp [eqPt]; omega
  simp only [witnessNat, h1, h2, ↓reduceDIte, h3, h4]

/-- **Completeness along `ℕ`**: every positive-integer solution to `S` yields a copy of
`compilePat S` along `ℕ`. -/
theorem compile_complete_nat (S : DiophSys) (hsol : S.HasPosSol) :
    ∃ x : Fin (compSize S) → (plus r h).Iter ℕ, JCop r h (compilePat S) x := by
  obtain ⟨v, hvpos, heqs⟩ := hsol
  refine ⟨witnessNat r h S v, ?_, ?_⟩
  · -- Check all facts
    intro f hf
    have hsucc : StrictMono (fun n : ℕ => n + 1) := fun _ _ h => Nat.add_lt_add_right h 1
    simp only [compilePat, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hf
    rcases hf with (hf | ⟨i, hf⟩) | ⟨idx, hf⟩
    · exact seedFacts_ok r h (witnessNat_a0 r h S v) f hf
    · rcases hf with hf | hf
      · exact seedFacts_ok r h (witnessNat_bIdx r h S v i) f hf
      · exact orbitFacts_ok r h hsucc (Nat.lt_succ_self 0) (hvpos i)
          (witnessNat_a0 r h S v)
          (by rw [witnessNat_bIdx, iter_add_nat]; simp)
          (witnessNat_xIdx r h S v i)
          (witnessNat_yIdx r h S v i)
          (witnessNat_wIdx r h S v i) f hf
    · have hhold : S.eqs[idx].Holds v := heqs S.eqs[idx] (List.getElem_mem idx.isLt)
      unfold eqFacts at hf
      cases hcase : S.eqs[idx] with
      | one i =>
        rw [hcase] at hf hhold
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf
        simp only [fholds, iff_true, witnessNat_xIdx, ind_name r h,
          orbitList_nrm hsucc (Nat.lt_succ_self 0), orbitList_length]
        exact hhold
      | add i j k =>
        rw [hcase] at hf hhold
        exact orbitFacts_ok r h hsucc (Nat.lt_succ_self (v i)) (hvpos j)
          (witnessNat_bIdx r h S v i)
          (by rw [witnessNat_bIdx, iter_add_nat, Nat.mul_one]; exact congrArg (fun m => pt r h [(some m, [])]) hhold.symm)
          (by simp [witnessNat_eqPt, hcase])
          (by simp [witnessNat_eqPt, hcase])
          (by simp [witnessNat_eqPt, hcase]) f hf
      | mul i j k =>
        rw [hcase] at hf hhold
        have hstep : StrictMono (fun n : ℕ => n + v j) := fun _ _ h => Nat.add_lt_add_right h (v j)
        simp only [List.mem_append] at hf
        rcases hf with ((hf | hf) | hf) | hf
        · exact seedFacts_ok r h (s := v k + v j) (by simp [witnessNat_eqPt, hcase]) f hf
        · exact orbitFacts_ok r h hsucc (Nat.lt_succ_self (v k)) (hvpos j)
            (witnessNat_bIdx r h S v k)
            (by simp [witnessNat_eqPt, hcase, iter_add_nat])
            (by simp [witnessNat_eqPt, hcase])
            (by simp [witnessNat_eqPt, hcase])
            (by simp [witnessNat_eqPt, hcase]) f hf
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · simp only [fholds, holds, iff_true, witnessNat_eqPt, witnessNat_xIdx, hcase]
            change iadd r h (pt r h (orbitList (· + 1) (v k) (v j)))
              (pt r h (orbitList (· + 1) 0 (v k))) = pt r h (orbitList (· + 1) 0 (v k + v j))
            rw [iadd_pt]
            have h1 : orbitList (· + 1) (v k) (v j) ++ orbitList (· + 1) 0 (v k) =
                orbitList (· + 1) 0 (v k + v j) := by
              have := orbitList_append (· + 1) 0 (v k) (v j)
              simpa [iter_add_nat] using this
            rw [h1]
          · simp only [fholds, holds, iff_true, witnessNat_eqPt, witnessNat_xIdx, hcase]
            change iadd r h (pt r h (orbitList (· + 1) (v j) (v k)))
              (pt r h (orbitList (· + 1) 0 (v j))) = pt r h (orbitList (· + 1) 0 (v k + v j))
            rw [iadd_pt]
            have h1 : orbitList (· + 1) (v j) (v k) ++ orbitList (· + 1) 0 (v j) =
                orbitList (· + 1) 0 (v k + v j) := by
              have := orbitList_append (· + 1) 0 (v j) (v k)
              rw [Nat.add_comm (v j) (v k)] at this
              simpa [iter_add_nat] using this
            rw [h1]
        · exact orbitFacts_ok r h hstep (by simpa using hvpos j) (hvpos i)
            (witnessNat_a0 r h S v)
            (by rw [witnessNat_bIdx, iter_add_nat, Nat.zero_add]; exact congrArg (fun m => pt r h [(some m, [])]) hhold.symm)
            (by simp [witnessNat_eqPt, hcase])
            (by simp [witnessNat_eqPt, hcase])
            (by simp [witnessNat_eqPt, hcase]) f hf
  · -- Check all movers
    intro l hl
    have hsucc : StrictMono (fun n : ℕ => n + 1) := fun _ _ h => Nat.add_lt_add_right h 1
    simp only [compilePat, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hl
    rcases hl with rfl | ⟨idx, hl⟩
    · refine ⟨(· + 1), hsucc, fun q hq => ?_⟩
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_flatMap] at hq
      rcases hq with ⟨i, rfl⟩ | ⟨idx, hq⟩
      · simp only [witnessNat_xIdx, witnessNat_yIdx, ext_name r h hsucc, orbitList_map_shift]
      · unfold eqBaseMov at hq
        cases hcase : S.eqs[idx] with
        | one _ => simp [hcase] at hq
        | add i j k =>
          rw [hcase] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          subst hq
          simp [witnessNat_eqPt, hcase, ext_name r h hsucc, orbitList_map_shift]
        | mul i j k =>
          rw [hcase] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          subst hq
          simp [witnessNat_eqPt, hcase, ext_name r h hsucc, orbitList_map_shift]
    · unfold eqExtraMovs at hl
      cases hcase : S.eqs[idx] with
      | one _ => simp [hcase] at hl
      | add i j k =>
        rw [hcase] at hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl
        have hμ : StrictMono (fun n : ℕ => n + v i) := fun _ _ h => Nat.add_lt_add_right h (v i)
        refine ⟨(· + v i), hμ, fun q hq => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        simp [witnessNat_xIdx, witnessNat_eqPt, hcase, ext_name r h hμ,
          orbitList_add_shift 1 0 (v i) (v j)]
      | mul i j k =>
        rw [hcase] at hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · have hμ : StrictMono (fun n : ℕ => n + v k) := fun _ _ h => Nat.add_lt_add_right h (v k)
          refine ⟨(· + v k), hμ, fun q hq => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          subst hq
          simp [witnessNat_xIdx, witnessNat_eqPt, hcase, ext_name r h hμ,
            orbitList_add_shift 1 0 (v k) (v j)]
        · have hτ : StrictMono (fun n : ℕ => n + v j) := fun _ _ h => Nat.add_lt_add_right h (v j)
          refine ⟨(· + v j), hτ, fun q hq => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · simp [witnessNat_xIdx, witnessNat_eqPt, hcase, ext_name r h hτ,
              orbitList_add_shift 1 0 (v j) (v k)]
          · simp [witnessNat_eqPt, hcase, ext_name r h hτ, orbitList_map_shift]
        · have hν : StrictMono (fun n : ℕ => n * v j) :=
            fun _ _ h => Nat.mul_lt_mul_of_pos_right h (hvpos j)
          refine ⟨(· * v j), hν, fun q hq => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          subst hq
          simp [witnessNat_xIdx, witnessNat_eqPt, hcase, ext_name r h hν, orbitList_mul_shift]

/-- Lifting any `StrictMono σ : ℕ → ℕ` to a `StrictMono` map on `Set.Iio α` for `ω ≤ α`
(acting as `σ` on finite ordinals `< ω` and fixing all ordinals `≥ ω`). -/
private noncomputable def liftOrd {α : Ordinal.{v}} (hα : ω ≤ α) (σ : ℕ → ℕ)
    (x : Set.Iio α) : Set.Iio α :=
  if hx : x.1 < ω then
    ⟨((σ (Classical.choose (lt_omega0.mp hx)) : ℕ) : Ordinal.{v}),
      lt_of_lt_of_le (natCast_lt_omega0 _) hα⟩
  else
    x

private theorem liftOrd_natCast {α : Ordinal.{v}} (hα : ω ≤ α) (σ : ℕ → ℕ) (n : ℕ) :
    liftOrd hα σ ⟨(n : Ordinal.{v}), lt_of_lt_of_le (natCast_lt_omega0 n) hα⟩ =
      ⟨((σ n : ℕ) : Ordinal.{v}), lt_of_lt_of_le (natCast_lt_omega0 (σ n)) hα⟩ := by
  have hx : (n : Ordinal.{v}) < ω := natCast_lt_omega0 n
  simp only [liftOrd, hx, ↓reduceDIte]
  have hspec : (n : Ordinal.{v}) = ((Classical.choose (lt_omega0.mp hx) : ℕ) : Ordinal.{v}) :=
    Classical.choose_spec (lt_omega0.mp hx)
  have heq : Classical.choose (lt_omega0.mp hx) = n := Nat.cast_injective hspec.symm
  exact Subtype.ext (congrArg (fun k : ℕ => ((σ k : ℕ) : Ordinal.{v})) heq)

private theorem liftOrd_strictMono {α : Ordinal.{v}} (hα : ω ≤ α) {σ : ℕ → ℕ}
    (hσ : StrictMono σ) : StrictMono (liftOrd hα σ) := by
  intro x y hxy
  by_cases hx : x.1 < ω
  · by_cases hy : y.1 < ω
    · simp only [liftOrd, hx, hy, ↓reduceDIte, Subtype.mk_lt_mk, Nat.cast_lt]
      have hspecx : x.1 = ((Classical.choose (lt_omega0.mp hx) : ℕ) : Ordinal.{v}) :=
        Classical.choose_spec (lt_omega0.mp hx)
      have hspecy : y.1 = ((Classical.choose (lt_omega0.mp hy) : ℕ) : Ordinal.{v}) :=
        Classical.choose_spec (lt_omega0.mp hy)
      have hlt : ((Classical.choose (lt_omega0.mp hx) : ℕ) : Ordinal.{v}) <
          ((Classical.choose (lt_omega0.mp hy) : ℕ) : Ordinal.{v}) := by
        rw [← hspecx, ← hspecy]; exact hxy
      exact hσ (Nat.cast_lt.mp hlt)
    · simp only [liftOrd, hx, hy, ↓reduceDIte]
      change ((σ (Classical.choose (lt_omega0.mp hx)) : ℕ) : Ordinal.{v}) < y.1
      exact lt_of_lt_of_le (natCast_lt_omega0 _) (not_lt.mp hy)
  · have hy : ¬ y.1 < ω := fun h => hx (lt_trans hxy h)
    simp only [liftOrd, hx, hy, ↓reduceDIte]
    exact hxy

/-- Any pattern occurring along `ℕ` occurs along `Set.Iio α` for every infinite ordinal `α ≥ ω`. -/
theorem jcop_nat_to_ord {α : Ordinal.{v}} (hα : ω ≤ α) {n : ℕ} {P : JPat n}
    (hx : ∃ x : Fin n → (plus r h).Iter ℕ, JCop r h P x) :
    ∃ y : Fin n → (plus r h).Iter (Set.Iio α), JCop r h P y := by
  obtain ⟨x, hcop, hmovs⟩ := hx
  choose K hK using fun a => all_named r h (x a)
  let emb : ℕ → Set.Iio α := fun k => ⟨(k : Ordinal.{v}), lt_of_lt_of_le (natCast_lt_omega0 k) hα⟩
  have hemb : StrictMono emb := fun _ _ hlt => Subtype.mk_lt_mk.mpr (Nat.cast_lt.mpr hlt)
  refine ⟨fun a => pt r h ((K a).map (ren emb)), ?_, ?_⟩
  · have halk := alk_names r h hemb K
    intro f hf
    have heq : (fun a => pt r h (K a)) = x := funext hK
    rw [heq] at halk
    have hiff := halk f.1 (by rcases f.1 with _ | _ | _ <;> trivial)
    exact hiff.symm.trans (hcop f hf)
  · intro l hl
    obtain ⟨σ, hσ, hσ_ok⟩ := hmovs l hl
    refine ⟨liftOrd hα σ, liftOrd_strictMono hα hσ, fun q hq => ?_⟩
    rw [ext_name r h (liftOrd_strictMono hα hσ), ren_comp]
    have hcomp : (K q.1).map (ren (liftOrd hα σ ∘ emb)) = ((K q.1).map (ren σ)).map (ren emb) := by
      rw [ren_comp]
      refine ren_congr fun t _ i _ => ?_
      exact liftOrd_natCast hα σ i
    rw [hcomp, ren_eq r h hemb, ← ext_name r h hσ, hK q.1, hK q.2.1]
    exact hσ_ok q hq

/-- **Exact many-one reduction along `ℕ`**: `S` has a positive-integer solution iff
`compilePat S` has a copy along `ℕ`. -/
theorem compile_iff_nat (S : DiophSys) :
    S.HasPosSol ↔ ∃ x : Fin (compSize S) → (plus r h).Iter ℕ, JCop r h (compilePat S) x :=
  ⟨compile_complete_nat r h S, fun ⟨_, hx⟩ => compile_sound r h S hx⟩

/-- **Exact many-one reduction along every infinite ordinal `α ≥ ω`**: `S` has a positive-integer
solution iff `compilePat S` has a copy along `Set.Iio α`. -/
theorem compile_iff_ord {α : Ordinal.{v}} (hα : ω ≤ α) (S : DiophSys) :
    S.HasPosSol ↔ ∃ x : Fin (compSize S) → (plus r h).Iter (Set.Iio α), JCop r h (compilePat S) x :=
  ⟨fun hsol => jcop_nat_to_ord r h hα (compile_complete_nat r h S hsol),
   fun ⟨_, hx⟩ => compile_sound r h S hx⟩

end Completeness

/-! ### Minimal copies along well-founded linear orders (Dickson's lemma) -/

section MinimalCopies

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v}
  [LinearOrder I] [WellFoundedLT I]

/-- Along every well-founded linear order `I` (in particular `ℕ`), every `JPat n` has finitely many
minimal copies, and every copy lies above a minimal copy. -/
theorem minimal_copies_finite {n : ℕ} (P : JPat n) :
    {x : Fin n → (plus r h).Iter I | Minimal (JCop r h P) x}.Finite ∧
    ∀ x : Fin n → (plus r h).Iter I, JCop r h P x →
      ∃ y ≤ x, Minimal (JCop r h P) y := by
  haveI : WellFoundedLT ((plus r h).Iter I) := (plus r h).wellFounded (plus_common r h)
  exact ⟨WellQuasiOrderedLE.finite_of_isAntichain (setOf_minimal_antichain _),
    fun x hx => exists_minimal_le_of_wellFoundedLT _ x hx⟩

/-- Occurrence along `I` is equivalent to the existence of a minimal copy along `I`. -/
theorem occurs_iff_exists_minimal {n : ℕ} (P : JPat n) :
    (∃ x : Fin n → (plus r h).Iter I, JCop r h P x) ↔
    (∃ x : Fin n → (plus r h).Iter I, Minimal (JCop r h P) x) :=
  ⟨fun ⟨x, hx⟩ => let ⟨y, _, hy⟩ := (minimal_copies_finite r h P).2 x hx; ⟨y, hy⟩,
   fun ⟨x, hx⟩ => ⟨x, hx.prop⟩⟩

end MinimalCopies

/-! ### Fixed-tuple decidability along `ω` (Σ⁰₁ upper bound) -/

section FixedTupleDecidable

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- Boolean check for whether a normal form represents a closed point (`0`, `1`, or a seed). -/
def isClosedTm (L : Tm ℕ) : Bool :=
  match L with
  | [] => true
  | [(_, [])] => true
  | _ => false

/-- Decidable check for `fholds` on a fixed tuple of names `v : Fin n → Tm ℕ`. -/
def fholdsTm {n : ℕ} (v : Fin n → Tm ℕ) : Fx n → Prop
  | .base (.lt a b) => MainMeasSum.cmp (v a) (v b) = true
  | .base (.sum a b c) => nrm (v a ++ v b) = nrm (v c)
  | .base (.closed a) => isClosedTm (nrm (v a)) = true
  | .base (.one a) => nrm (v a) = [(none, [])]
  | .ind a => (nrm (v a)).length = 1
  | .mul j a b => mulN j (v a) = nrm (v b)

instance {n : ℕ} (v : Fin n → Tm ℕ) (f : Fx n) : Decidable (fholdsTm v f) := by
  cases f with
  | base f =>
    cases f <;> unfold fholdsTm <;> infer_instance
  | ind a => unfold fholdsTm; infer_instance
  | mul j a b => unfold fholdsTm; infer_instance

private theorem fholdsTm_iff {n : ℕ} (v : Fin n → Tm ℕ) (f : Fx n) :
    fholdsTm v f ↔ fholds r h (fun a => pt r h (v a)) f := by
  cases f with
  | base f =>
    cases f with
    | lt a b => exact cmp_iff r h (v a) (v b)
    | sum a b c =>
      simp only [fholdsTm, fholds, holds, iadd_pt, pt_eq_iff r h]
    | closed a =>
      simp only [fholdsTm, fholds, holds, closed_iff r h]
      constructor
      · intro hc
        cases hn : nrm (v a) with
        | nil =>
          left; exact (pt_eq_iff r h (v a) []).mpr hn
        | cons t L =>
          rw [hn] at hc
          cases L with
          | nil =>
            obtain ⟨o, l⟩ := t
            cases l with
            | nil =>
              cases o with
              | none =>
                right; left; exact (pt_eq_iff r h (v a) [(none, [])]).mpr hn
              | some i =>
                right; right; refine ⟨i, ?_⟩
                rw [← pt_seed r h i]
                exact (pt_eq_iff r h (v a) [(some i, [])]).mpr hn
            | cons _ _ => simp [isClosedTm] at hc
          | cons _ _ => simp [isClosedTm] at hc
      · rintro (he | he | ⟨i, he⟩)
        · have hn : nrm (v a) = [] := (pt_eq_iff r h (v a) []).mp he
          rw [hn]; rfl
        · have hn : nrm (v a) = [(none, [])] := (pt_eq_iff r h (v a) [(none, [])]).mp he
          rw [hn]; rfl
        · rw [← pt_seed r h i] at he
          have hn : nrm (v a) = [(some i, [])] := (pt_eq_iff r h (v a) [(some i, [])]).mp he
          rw [hn]; rfl
    | one a =>
      simp only [fholdsTm, fholds, holds, pt_eq_iff r h]
      rfl
  | ind a => exact (ind_name r h (v a)).symm
  | mul j a b =>
    simp only [fholdsTm, fholds]
    rw [imul_name r h j (v a), pt_eq_iff r h, nrm_mulN]

/-- Seed upper bound `B` for a finite tuple of names `v : Fin n → Tm ℕ`. -/
def tupleBound {n : ℕ} (v : Fin n → Tm ℕ) : ℕ :=
  (Finset.univ.biUnion fun a : Fin n => supp (nrm (v a))).sup id + 1

private theorem lt_tupleBound {n : ℕ} (v : Fin n → Tm ℕ) {a : Fin n} {t : Nm ℕ}
    (ht : t ∈ nrm (v a)) {i : ℕ} (hi : t.1 = some i) : i < tupleBound v := by
  have hmem : i ∈ Finset.univ.biUnion (fun a : Fin n => supp (nrm (v a))) :=
    Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, over_supp (nrm (v a)) ht i hi⟩
  have hle : i ≤ (Finset.univ.biUnion fun a : Fin n => supp (nrm (v a))).sup id :=
    Finset.le_sup (f := id) hmem
  unfold tupleBound
  omega

/-- Extend a `Fin B → Fin (2 * B)` function to `ℕ → ℕ` by `i ↦ 2 * B + i` above `B`. -/
def extFinMap {B : ℕ} (f : Fin B → Fin (2 * B)) (i : ℕ) : ℕ :=
  if hi : i < B then (f ⟨i, hi⟩).val else 2 * B + i

private theorem extFinMap_strictMono {B : ℕ} {f : Fin B → Fin (2 * B)} (hf : StrictMono f) :
    StrictMono (extFinMap f) := by
  intro i j hij
  by_cases hj : j < B
  · have hi : i < B := lt_trans hij hj
    simp only [extFinMap, hi, hj, ↓reduceDIte]
    exact hf (show (⟨i, hi⟩ : Fin B) < ⟨j, hj⟩ from hij)
  · by_cases hi : i < B
    · simp only [extFinMap, hi, hj, ↓reduceDIte]
      exact lt_of_lt_of_le (f ⟨i, hi⟩).isLt (Nat.le_add_right _ _)
    · simp only [extFinMap, hi, hj, ↓reduceDIte]
      omega

private theorem ren_eq_cap {B : ℕ} {σ : ℕ → ℕ}
    {L L' : Tm ℕ}
    (hL : ∀ t ∈ L, ∀ i, t.1 = some i → i < B)
    (hL' : ∀ t ∈ L', ∀ j, t.1 = some j → j < B) :
    (L.map (ren (fun i => if σ i < B then σ i else B + i)) = L') ↔ (L.map (ren σ) = L') := by
  induction L generalizing L' with
  | nil => simp
  | cons t L ih =>
    cases L' with
    | nil => simp
    | cons u L' =>
      simp only [List.map_cons, List.cons.injEq]
      refine and_congr ?_ (ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
        (fun x hx => hL' x (List.mem_cons_of_mem _ hx)))
      obtain ⟨_ | i, l1⟩ := t <;> obtain ⟨_ | j, l2⟩ := u
      · simp [ren]
      · simp [ren]
      · simp [ren]
      · have hj : j < B := hL' (some j, l2) List.mem_cons_self j rfl
        simp only [ren, Option.map_some, Prod.mk.injEq, Option.some.injEq]
        refine and_congr_left fun _ => ?_
        by_cases hlt : σ i < B
        · simp [hlt]
        · have hne1 : B + i ≠ j := by omega
          have hne2 : σ i ≠ j := by omega
          simp [hlt, hne1, hne2]

/-- Existence of a `StrictMono σ : ℕ → ℕ` satisfying a mover list `l` on `v` reduces to a finite
search over `Fin (tupleBound v) → Fin (2 * tupleBound v)`. -/
theorem exists_mover_iff_fin {n : ℕ} (v : Fin n → Tm ℕ) (l : List (Fin n × Fin n × Bool)) :
    (∃ (σ : ℕ → ℕ) (hσ : StrictMono σ),
      ∀ q ∈ l, (plus r h).ext hσ (pt r h (v q.1)) = pt r h (v q.2.1) ↔ q.2.2 = true) ↔
    (∃ f : Fin (tupleBound v) → Fin (2 * tupleBound v), (∀ i j, i < j → f i < f j) ∧
      ∀ q ∈ l, (nrm (v q.1)).map (ren (extFinMap f)) = nrm (v q.2.1) ↔ q.2.2 = true) := by
  set B := tupleBound v
  constructor
  · rintro ⟨σ, hσ, hok⟩
    let σ' : ℕ → ℕ := fun i => if σ i < B then σ i else B + i
    have hσ' : StrictMono σ' := by
      intro i j hij
      by_cases hj : σ j < B
      · have hi : σ i < B := lt_trans (hσ hij) hj
        simp only [σ', hi, hj, ↓reduceIte]
        exact hσ hij
      · by_cases hi : σ i < B
        · simp only [σ', hi, hj, ↓reduceIte]
          omega
        · simp only [σ', hi, hj, ↓reduceIte]
          omega
    let f : Fin B → Fin (2 * B) := fun i => ⟨σ' i.val, by
      dsimp only [σ']
      split_ifs <;> omega⟩
    have hf : ∀ i j, i < j → f i < f j := fun i j hij => hσ' hij
    refine ⟨f, hf, fun q hq => ?_⟩
    have hq' := hok q hq
    rw [ext_name r h hσ, pt_eq_iff r h, nrm_ren hσ] at hq'
    have hcongr : (nrm (v q.1)).map (ren (extFinMap f)) = (nrm (v q.1)).map (ren σ') := by
      refine ren_congr fun t ht i hi => ?_
      have hiB : i < B := lt_tupleBound v ht hi
      simp [extFinMap, hiB, f]
    rw [hcongr, ren_eq_cap (B := B) (σ := σ)
      (fun t ht i hi => lt_tupleBound v ht hi) (fun t ht j hj => lt_tupleBound v ht hj)]
    exact hq'
  · rintro ⟨f, hf, hok⟩
    refine ⟨extFinMap f, extFinMap_strictMono hf, fun q hq => ?_⟩
    rw [ext_name r h (extFinMap_strictMono hf), pt_eq_iff r h, nrm_ren (extFinMap_strictMono hf)]
    exact hok q hq

/-- **Fixed-tuple decidability along `ω`**: for any pattern `P : JPat n` and any fixed tuple of
names `v : Fin n → Tm ℕ`, `JCop r h P (fun a => pt r h (v a))` is decidable. -/
def jcopTupleDecidable {n : ℕ} (P : JPat n) (v : Fin n → Tm ℕ) :
    Decidable (JCop r h P (fun a => pt r h (v a))) := by
  have hiff : JCop r h P (fun a => pt r h (v a)) ↔
      (∀ f ∈ P.facts, fholdsTm v f.1 ↔ f.2 = true) ∧
      (∀ l ∈ P.movs, ∃ f : Fin (tupleBound v) → Fin (2 * tupleBound v),
        (∀ i j, i < j → f i < f j) ∧
        ∀ q ∈ l, (nrm (v q.1)).map (ren (extFinMap f)) = nrm (v q.2.1) ↔ q.2.2 = true) := by
    refine and_congr ?_ ?_
    · exact forall₂_congr fun f _ => iff_congr (fholdsTm_iff r h v f.1).symm Iff.rfl
    · exact forall₂_congr fun l _ => exists_mover_iff_fin r h v l
  haveI : ∀ l : List (Fin n × Fin n × Bool),
      Decidable (∃ f : Fin (tupleBound v) → Fin (2 * tupleBound v),
        (∀ i j, i < j → f i < f j) ∧
        ∀ q ∈ l, (nrm (v q.1)).map (ren (extFinMap f)) = nrm (v q.2.1) ↔ q.2.2 = true) :=
    fun _ => Fintype.decidableExistsFintype
  exact decidable_of_iff' _ hiff

end FixedTupleDecidable

/-! ### Reduction corollaries for occurrence and minimal-copy listing along `ω` -/

section Consequences

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- Any decision procedure for `JPat` occurrence along `ω` decides `DiophSys.HasPosSol` (H10). -/
def decidable_occ_implies_h10
    (hdec : ∀ (n : ℕ) (P : JPat n), Decidable (∃ x : Fin n → (plus r h).Iter ℕ, JCop r h P x)) :
    ∀ S : DiophSys, Decidable S.HasPosSol := fun S =>
  decidable_of_iff' _ (compile_iff_nat r h S)

/-- Any procedure that lists the minimal copies of every `JPat` along `ω` decides
`DiophSys.HasPosSol` (H10). -/
def min_list_implies_h10
    (listMin : ∀ (n : ℕ), JPat n → List (Fin n → Tm ℕ))
    (hlist : ∀ (n : ℕ) (P : JPat n) (x : Fin n → (plus r h).Iter ℕ),
      Minimal (JCop r h P) x ↔ ∃ v ∈ listMin n P, x = fun a => pt r h (v a)) :
    ∀ S : DiophSys, Decidable S.HasPosSol := fun S => by
  have hiff : S.HasPosSol ↔ listMin (compSize S) (compilePat S) ≠ [] := by
    rw [compile_iff_nat r h S, occurs_iff_exists_minimal r h (compilePat S)]
    constructor
    · rintro ⟨x, hx⟩ hnil
      obtain ⟨v, hv, _⟩ := (hlist _ _ x).mp hx
      rw [hnil] at hv
      exact List.not_mem_nil hv
    · intro hne
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
      exact ⟨fun a => pt r h (v a), (hlist _ _ _).mpr ⟨v, hv, rfl⟩⟩
  exact decidable_of_iff' _ hiff

/-- Any computable enumeration of candidate tuples guaranteed to contain a copy whenever one exists
(e.g., any computable bound on minimal copy size/height) decides `DiophSys.HasPosSol` (H10). -/
def candidate_space_implies_h10
    (cands : ∀ (n : ℕ), JPat n → List (Fin n → Tm ℕ))
    (hcands : ∀ (n : ℕ) (P : JPat n),
      (∃ x : Fin n → (plus r h).Iter ℕ, JCop r h P x) →
      ∃ v ∈ cands n P, JCop r h P (fun a => pt r h (v a))) :
    ∀ S : DiophSys, Decidable S.HasPosSol := fun S => by
  haveI : ∀ v : Fin (compSize S) → Tm ℕ, Decidable (JCop r h (compilePat S) (fun a => pt r h (v a))) :=
    jcopTupleDecidable r h (compilePat S)
  have hiff : S.HasPosSol ↔
      ∃ v ∈ cands (compSize S) (compilePat S),
        JCop r h (compilePat S) (fun a => pt r h (v a)) := by
    rw [compile_iff_nat r h S]
    exact ⟨hcands _ _, fun ⟨v, _, hv⟩ => ⟨_, hv⟩⟩
  exact decidable_of_iff' _ hiff

end Consequences

#print axioms compilePat_no_mul_no_neg_mov
#print axioms compile_sound
#print axioms compile_complete_nat
#print axioms jcop_nat_to_ord
#print axioms compile_iff_nat
#print axioms compile_iff_ord
#print axioms minimal_copies_finite
#print axioms occurs_iff_exists_minimal
#print axioms exists_mover_iff_fin
#print axioms jcopTupleDecidable
#print axioms decidable_occ_implies_h10
#print axioms min_list_implies_h10
#print axioms candidate_space_implies_h10

end LogicUnity.CrossRepo.GeminiMeasBothOmega
