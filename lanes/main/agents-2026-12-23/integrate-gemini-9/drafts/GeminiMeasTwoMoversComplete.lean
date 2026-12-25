import LogicUnity.CrossRepo.GeminiMeasBothOmega

/-!
# Undecidability and uncomputable minimal copies for 2-mover patterns with sums along ω

This module resolves the open 2-mover sub-item of Row 21 (`BLOCKED-OPUS56.md`,
`measure-small-class/NOTE.md`, Queue target `ONE MEASURE (b)`): together with the decidability
result for 1-mover patterns (`measure-small-class`), it establishes the sharp mover-count
threshold along `ω` (and every infinite ordinal `α ≥ ω`):
* `≤ 1` mover: decidable occurrence and computable minimal-copy list along `ω`;
* `2` movers: `DiophSys.HasPosSol` (Hilbert's 10th Problem) reduces uniformly to `JPat` occurrence
  using **exactly 2 movers** (`movs.length = 2`), with no `Fx.mul` and no negative mover facts.

Main results:
* `compile2Pat (S : DiophSys) : JPat (comp2Size S)` with `(compile2Pat S).movs.length = 2`,
  no `Fx.mul`, and no negative mover facts (`compile2Pat_two_movers`, `compile2Pat_no_mul_no_neg_mov`).
* `compile2_sound`: any copy of `compile2Pat S` over any well-founded linear order `I` yields
  `S.HasPosSol`.
* `compile2_complete_nat`: any positive-integer solution to `S` yields a copy of `compile2Pat S`
  along `ℕ` (`ω`).
* `compile2_iff_nat`, `compile2_iff_ord`: `S.HasPosSol` iff `compile2Pat S` occurs along `ℕ`,
  and equivalently along `Set.Iio α` for every infinite ordinal `α ≥ ω`.
* `decidable_occ_two_movers_implies_h10`, `min_list_two_movers_implies_h10`,
  `candidate_space_two_movers_implies_h10`: deciding occurrence, listing minimal copies, or
  enumerating a candidate space for 2-mover patterns along `ω` decides `DiophSys.HasPosSol`.
-/

namespace LogicUnity.CrossRepo.GeminiMeasTwoMoversComplete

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

/-! ### Section 1: Normal-form, orbit, addition, and multiplication soundness lemmas -/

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

private theorem nlt_to_seed_iff (t : Nm I) (s : I) :
    nlt t (some s, ([] : List ℕ)) = true ↔
      match t.1 with | none => True | some u => u < s := by
  obtain ⟨_ | u, l⟩ := t
  · simp [nlt]
  · simp only [nlt]
    by_cases hlt : u < s
    · simp [hlt]
    · by_cases heq : u = s
      · subst heq
        simp only [lt_irrefl, decide_false, decide_true, Bool.false_or, Bool.true_and]
        have hnil : MainMeasCalc.ltL (MainMeasCalc.norm l) [] = false := by
          cases MainMeasCalc.norm l <;> rfl
        simpa [MainMeasCalc.norm] using hnil
      · simp [hlt, heq]

private theorem not_nlt_to_seed_iff (t : Nm I) (s : I) :
    nlt t (some s, ([] : List ℕ)) = false ↔ ∃ u : I, t.1 = some u ∧ s ≤ u := by
  rw [Bool.eq_false_iff, ne_eq, nlt_to_seed_iff]
  obtain ⟨_ | u, l⟩ := t
  · simp
  · simp [not_lt]

private theorem nlt_trans_seed {a b : Nm I} {s : I}
    (hab : nlt a b = false) (hbs : nlt b (some s, ([] : List ℕ)) = false) :
    nlt a (some s, ([] : List ℕ)) = false := by
  obtain ⟨u, hu, hsu⟩ := (not_nlt_to_seed_iff b s).mp hbs
  rw [not_nlt_to_seed_iff]
  obtain ⟨_ | v, l1⟩ := a
  · obtain ⟨o, l2⟩ := b
    simp only at hu; subst hu
    simp [nlt] at hab
  · obtain ⟨o, l2⟩ := b
    simp only at hu; subst hu
    refine ⟨v, rfl, ?_⟩
    by_contra hlt
    have hv : v < u := lt_of_lt_of_le (not_le.mp hlt) hsu
    simp [nlt, hv] at hab

private theorem put_all_ge_seed {s : I} (a : Nm I) {K : Tm I} (hK : K ≠ [])
    (hall : ∀ t ∈ K, nlt t (some s, ([] : List ℕ)) = false) :
    ∀ t ∈ put nlt a K, nlt t (some s, ([] : List ℕ)) = false := by
  cases K with
  | nil => exact absurd rfl hK
  | cons b K' =>
    simp only [put]
    split
    · exact hall
    · rename_i hge
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact nlt_trans_seed (Bool.eq_false_iff.mpr hge) (hall b List.mem_cons_self)
      · exact hall t ht

private theorem put_ne_nil (a : Nm I) (K : Tm I) : put nlt a K ≠ [] := by
  cases K with
  | nil => simp [put]
  | cons b K' =>
    simp only [put]
    split <;> simp

private theorem nrm_append_all_ge_seed {s : I} (L : Tm I) {R : Tm I} (hR : R ≠ [])
    (hall : ∀ t ∈ nrm R, nlt t (some s, ([] : List ℕ)) = false) :
    ∀ t ∈ nrm (L ++ R), nlt t (some s, ([] : List ℕ)) = false := by
  induction L with
  | nil => simpa using hall
  | cons a L' ih =>
    have hne : nrm (L' ++ R) ≠ [] := by
      cases h : L' ++ R with
      | nil => exact absurd (List.append_eq_nil_iff.mp h).2 hR
      | cons b K' => exact put_ne_nil _ _
    exact put_all_ge_seed (nf a) hne ih

private theorem nrm_append_eq_of_ge {A B : Tm I}
    (hA : nrm A = A) (hB : nrm B = B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, nlt a b = false) :
    nrm (A ++ B) = A ++ B := by
  rw [nrm_iff]
  refine ⟨fun t ht => ?_, ?_⟩
  · rcases List.mem_append.mp ht with ht | ht
    · exact ((nrm_iff A).mp hA).1 t ht
    · exact ((nrm_iff B).mp hB).1 t ht
  · exact List.pairwise_append.mpr ⟨((nrm_iff A).mp hA).2, ((nrm_iff B).mp hB).2, hsep⟩

private theorem strictMono_iterate {σ : I → I} (hσ : StrictMono σ) {a : I} (ha : a < σ a) :
    StrictMono (fun k => σ^[k] a) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply' σ (k + 1), Function.iterate_succ_apply' σ k]
    exact hσ (by rwa [← Function.iterate_succ_apply' σ k])

private theorem orbitList_length (σ : I → I) (a : I) : ∀ k, (orbitList σ a k).length = k
  | 0 => rfl
  | k + 1 => by simp [orbitList, orbitList_length σ a k]

private theorem orbitList_mem (σ : I → I) (a : I) :
    ∀ k, ∀ t ∈ orbitList σ a k, ∃ r < k, t = (some (σ^[r] a), [])
  | 0, _, ht => absurd ht List.not_mem_nil
  | k + 1, t, ht => by
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨k, Nat.lt_succ_self k, rfl⟩
    · obtain ⟨r, hr, rfl⟩ := orbitList_mem σ a k t ht
      exact ⟨r, Nat.lt_succ_of_lt hr, rfl⟩

private theorem orbitList_nrm {σ : I → I} (hσ : StrictMono σ) {a : I} (ha : a < σ a) :
    ∀ k, nrm (orbitList σ a k) = orbitList σ a k
  | 0 => rfl
  | k + 1 => by
    have hmono := strictMono_iterate hσ ha
    rw [nrm_iff]
    refine ⟨fun t ht => ?_, ?_⟩
    · obtain ⟨r, -, rfl⟩ := orbitList_mem σ a (k + 1) t ht; rfl
    · clear ha
      induction k with
      | zero => simp [orbitList, Down]
      | succ k ih =>
        refine List.pairwise_cons.mpr ⟨fun t ht => ?_, ih⟩
        obtain ⟨r, hr, rfl⟩ := orbitList_mem σ a (k + 1) t ht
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
      · simp only [List.length_cons, orbitList]
        rw [← hb', ← hL']
      · simp only [List.length_cons, Function.iterate_succ_apply', ← hb', hs']

private theorem orbitList_append (σ : I → I) (a : I) (m : ℕ) :
    ∀ n, orbitList σ (σ^[m] a) n ++ orbitList σ a m = orbitList σ a (m + n)
  | 0 => rfl
  | n + 1 => by
    simp only [orbitList, List.cons_append, ← Function.iterate_add_apply, Nat.add_comm n m]
    rw [orbitList_append σ a m n]
    rfl

end NormalForm

section OrbitAndMulSound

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

private theorem pt_lt_seed_all {L : Tm I} {b : I} (hL : nrm L = L)
    (hlt : pt r h L < pt r h [(some b, [])]) :
    ∀ t ∈ L, nlt t (some b, ([] : List ℕ)) = true := by
  cases L with
  | nil => intro _ ht; exact absurd ht List.not_mem_nil
  | cons a L' =>
    have hcmp : MainMeasSum.cmp (a :: L') [(some b, [])] = true := (cmp_iff r h _ _).mpr hlt
    simp only [MainMeasSum.cmp, hL, nrm_singleton_seed, ltG_cons, ltG_nil, Bool.false_eq_true,
      and_false, or_false] at hcmp
    have hpair := ((nrm_iff (a :: L')).mp hL).2
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hcmp
    · have hat : nlt a t = false := (List.pairwise_cons.mp hpair).1 t ht
      by_contra hnt
      have htf : nlt t (some b, ([] : List ℕ)) = false := Bool.eq_false_iff.mpr hnt
      have haf : nlt a (some b, ([] : List ℕ)) = false := nlt_trans_seed hat htf
      rw [hcmp] at haf
      exact Bool.noConfusion haf

private theorem pt_lt_seed_head {L : Tm I} {b : I} (hL : nrm L = L)
    (hlt : pt r h L < pt r h [(some b, [])]) :
    nrm ((some b, []) :: L) = (some b, []) :: L := by
  cases L with
  | nil => rfl
  | cons t L' =>
    have hcmp : nlt t (some b, ([] : List ℕ)) = true := pt_lt_seed_all r h hL hlt t List.mem_cons_self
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

private theorem ext_length_eq {σ : I → I} (hσ : StrictMono σ) {L L' : Tm I}
    (he : (plus r h).ext hσ (pt r h L) = pt r h L') :
    (nrm L).length = (nrm L').length := by
  rw [ext_name r h hσ, pt_eq_iff r h, nrm_ren hσ] at he
  have := congrArg List.length he
  simpa using this

private theorem list_length_eq_sum_filter {α : Type*} (L : List α) (m : ℕ)
    (P : ℕ → α → Bool)
    (hcover : ∀ x ∈ L, ∃ k < m, P k x = true)
    (hdisj : ∀ x ∈ L, ∀ k₁ k₂, k₁ < m → k₂ < m → P k₁ x = true → P k₂ x = true → k₁ = k₂) :
    L.length = ∑ k ∈ Finset.range m, (L.filter (P k)).length := by
  induction L with
  | nil => simp
  | cons a L' ih =>
    have hcov' : ∀ x ∈ L', ∃ k < m, P k x = true := fun x hx => hcover x (List.mem_cons_of_mem _ hx)
    have hdisj' : ∀ x ∈ L', ∀ k₁ k₂, k₁ < m → k₂ < m → P k₁ x = true → P k₂ x = true → k₁ = k₂ :=
      fun x hx => hdisj x (List.mem_cons_of_mem _ hx)
    obtain ⟨k0, hk0, hPk0⟩ := hcover a List.mem_cons_self
    have huniq : ∀ k ∈ Finset.range m, P k a = true ↔ k = k0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨fun hPk => hdisj a List.mem_cons_self k k0 hk hk0 hPk hPk0, fun he => he ▸ hPk0⟩
    have hstep : ∑ k ∈ Finset.range m, ((a :: L').filter (P k)).length =
        1 + ∑ k ∈ Finset.range m, (L'.filter (P k)).length := by
      have hterm : ∀ k ∈ Finset.range m,
          ((a :: L').filter (P k)).length = (if k = k0 then 1 else 0) + (L'.filter (P k)).length := by
        intro k hk
        simp only [List.filter_cons]
        by_cases hkeq : k = k0
        · rw [if_pos hkeq, (huniq k hk).mpr hkeq]; simp; omega
        · have hf : P k a = false := Bool.eq_false_iff.mpr fun ht => hkeq ((huniq k hk).mp ht)
          rw [if_neg hkeq, hf]; simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
        if_pos (Finset.mem_range.mpr hk0)]
    rw [List.length_cons, ih hcov' hdisj', hstep, Nat.add_comm]

/-- **Core multiplication soundness lemma**:
If `a < τ a`, `b = τ a`, `c = τ^[m] a` (`m ≥ 1`), `A` has all its normal-form letters in `[a, b)`
and is nonempty, `B = X + c` (so all normal-form letters of `B` are `≥ c`), `P < c`, and
`B + P = τ(P) + A`, then `(nrm P).length = m * (nrm A).length`. -/
private theorem mul_gadget_sound [DecidableRel ((· < ·) : I → I → Prop)]
    {τ : I → I} (hτ : StrictMono τ) {sa sb sc : I} {m : ℕ}
    (_hm : 0 < m) (hsa_lt : sa < τ sa) (hsb : sb = τ sa) (hsc : sc = τ^[m] sa)
    {LA LB LX LP : Tm I}
    (hLA : nrm LA = LA) (hLB : nrm LB = LB) (hLP : nrm LP = LP)
    (hAne : LA ≠ [])
    (hA_lo : ∀ t ∈ LA, nlt t (some sa, ([] : List ℕ)) = false)
    (hA_hi : pt r h LA < pt r h [(some sb, [])])
    (hB_def : iadd r h (pt r h LX) (pt r h [(some sc, [])]) = pt r h LB)
    (hP_hi : pt r h LP < pt r h [(some sc, [])])
    (heq : iadd r h (pt r h LB) (pt r h LP) =
           iadd r h ((plus r h).ext hτ (pt r h LP)) (pt r h LA)) :
    LP.length = m * LA.length := by
  have hmono := strictMono_iterate hτ hsa_lt
  -- 1. All letters of LB are ≥ (some sc, [])
  have hB_lo : ∀ t ∈ LB, nlt t (some sc, ([] : List ℕ)) = false := by
    rw [iadd_pt, pt_eq_iff r h, hLB] at hB_def
    rw [← hB_def]
    refine nrm_append_all_ge_seed LX (by simp) fun t ht => ?_
    simp only [nrm_singleton_seed, List.mem_singleton] at ht
    subst ht
    exact nlt_seed_ge le_rfl
  -- 2. All letters of LP are < (some sc, [])
  have hP_lt : ∀ t ∈ LP, nlt t (some sc, ([] : List ℕ)) = true :=
    pt_lt_seed_all r h hLP hP_hi
  -- 3. All letters of LA are < (some sb, [])
  have hA_lt : ∀ t ∈ LA, nlt t (some sb, ([] : List ℕ)) = true :=
    pt_lt_seed_all r h hLA hA_hi
  -- 4. No erasure in LB ++ LP
  have hBP_nrm : nrm (LB ++ LP) = LB ++ LP := by
    refine nrm_append_eq_of_ge hLB hLP fun u hu v hv => ?_
    obtain ⟨su, hsu, hcu⟩ := (not_nlt_to_seed_iff u sc).mp (hB_lo u hu)
    have hvc := (nlt_to_seed_iff v sc).mp (hP_lt v hv)
    obtain ⟨_ | sv, lv⟩ := v <;> obtain ⟨o, lu⟩ := u
    · simp only at hsu; subst hsu; simp [nlt]
    · simp only at hsu hvc; subst hsu
      have hlt : sv < su := lt_of_lt_of_le hvc hcu
      simp [nlt, not_lt.mpr hlt.le, ne_of_gt hlt]
  -- 5. All letters of nrm (τ(LP) ++ LA) are ≥ (some sa, [])
  have hRHS_lo : ∀ t ∈ nrm (LP.map (ren τ) ++ LA), nlt t (some sa, ([] : List ℕ)) = false :=
    nrm_append_all_ge_seed (LP.map (ren τ)) hAne (by rwa [hLA])
  -- 6. From heq, LB ++ LP = nrm (τ(LP) ++ LA), so all letters of LP are ≥ (some sa, [])
  rw [iadd_pt, ext_name r h hτ, iadd_pt, pt_eq_iff r h, hBP_nrm] at heq
  have hP_lo : ∀ t ∈ LP, nlt t (some sa, ([] : List ℕ)) = false := fun t ht =>
    hRHS_lo t (heq ▸ List.mem_append_right LB ht)
  -- 7. Hence all letters of τ(LP) are ≥ (some sb, []), so no erasure in τ(LP) ++ LA
  have hτP_nrm : nrm (LP.map (ren τ)) = LP.map (ren τ) := by
    rw [nrm_ren hτ, hLP]
  have hτP_lo : ∀ t ∈ LP.map (ren τ), nlt t (some sb, ([] : List ℕ)) = false := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨su, hsu, hle⟩ := (not_nlt_to_seed_iff u sa).mp (hP_lo u hu)
    obtain ⟨o, lu⟩ := u
    simp only at hsu; subst hsu
    rw [not_nlt_to_seed_iff]
    exact ⟨τ su, rfl, hsb ▸ hτ.monotone hle⟩
  have hτPA_nrm : nrm (LP.map (ren τ) ++ LA) = LP.map (ren τ) ++ LA := by
    refine nrm_append_eq_of_ge hτP_nrm hLA fun u hu v hv => ?_
    obtain ⟨su, hsu, hbu⟩ := (not_nlt_to_seed_iff u sb).mp (hτP_lo u hu)
    have hvb := (nlt_to_seed_iff v sb).mp (hA_lt v hv)
    obtain ⟨_ | sv, lv⟩ := v <;> obtain ⟨o, lu⟩ := u
    · simp only at hsu; subst hsu; simp [nlt]
    · simp only at hsu hvb; subst hsu
      have hlt : sv < su := lt_of_lt_of_le hvb hbu
      simp [nlt, not_lt.mpr hlt.le, ne_of_gt hlt]
  rw [hτPA_nrm] at heq
  -- 8. Filter heq by bands [τ^[k] sa, τ^[k+1] sa) for k < m
  let band : ℕ → Nm I → Bool := fun k t =>
    match t.1 with
    | none => false
    | some s => decide (τ^[k] sa ≤ s ∧ s < τ^[k + 1] sa)
  have hband_B : ∀ k < m, LB.filter (band k) = [] := by
    intro k hk
    rw [List.filter_eq_nil_iff]
    intro t ht
    obtain ⟨su, hsu, hcu⟩ := (not_nlt_to_seed_iff t sc).mp (hB_lo t ht)
    simp only [band, hsu, decide_eq_true_eq, not_and, not_lt]
    intro _
    have hk1 : k + 1 ≤ m := hk
    exact le_trans (hmono.monotone hk1) (hsc ▸ hcu)
  have hband_A0 : LA.filter (band 0) = LA := by
    rw [List.filter_eq_self]
    intro t ht
    obtain ⟨su, hsu, hal⟩ := (not_nlt_to_seed_iff t sa).mp (hA_lo t ht)
    have hab := (nlt_to_seed_iff t sb).mp (hA_lt t ht)
    simp only [band, hsu, Function.iterate_zero, id_eq, decide_eq_true_eq]
    refine ⟨hal, ?_⟩
    rw [Function.iterate_one, ← hsb]
    simpa [hsu] using hab
  have hband_A_succ : ∀ k, LA.filter (band (k + 1)) = [] := by
    intro k
    rw [List.filter_eq_nil_iff]
    intro t ht
    obtain ⟨su, hsu, _⟩ := (not_nlt_to_seed_iff t sa).mp (hA_lo t ht)
    have hab := (nlt_to_seed_iff t sb).mp (hA_lt t ht)
    have hlt : su < τ sa := hsb ▸ (by simpa [hsu] using hab)
    simp only [band, hsu, decide_eq_true_eq, not_and, not_lt]
    intro hge
    have h1 : τ sa ≤ τ^[k + 1] sa := by
      have : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      simpa using hmono.monotone this
    exact absurd (lt_of_lt_of_le hlt (le_trans h1 hge)) (lt_irrefl _)
  have hband_τP0 : (LP.map (ren τ)).filter (band 0) = [] := by
    rw [List.filter_eq_nil_iff]
    intro t ht
    obtain ⟨su, hsu, hbu⟩ := (not_nlt_to_seed_iff t sb).mp (hτP_lo t ht)
    simp only [band, hsu, Function.iterate_zero, id_eq,
      decide_eq_true_eq, not_and, not_lt]
    intro _
    rw [Function.iterate_one, ← hsb]
    exact hbu
  have hband_τP_succ : ∀ k,
      (LP.map (ren τ)).filter (band (k + 1)) = (LP.filter (band k)).map (ren τ) := by
    intro k
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro t _
    obtain ⟨_ | s, l⟩ := t
    · simp [band, ren]
    · simp only [Function.comp_apply, band, ren, Option.map_some,
        Function.iterate_succ_apply' τ k, Function.iterate_succ_apply' τ (k + 1)]
      exact decide_eq_decide.mpr (and_congr hτ.le_iff_le hτ.lt_iff_lt)
  have hband_len : ∀ k < m, (LP.filter (band k)).length = LA.length := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hf := congrArg (List.filter (band 0)) heq
      simp only [List.filter_append, hband_B 0 hk, List.nil_append, hband_τP0, hband_A0] at hf
      rw [hf]
    | succ k ih =>
      intro hk
      have hf := congrArg (List.filter (band (k + 1))) heq
      simp only [List.filter_append, hband_B (k + 1) hk, List.nil_append, hband_τP_succ,
        hband_A_succ, List.append_nil] at hf
      rw [hf, List.length_map, ih (Nat.lt_of_succ_lt hk)]
  -- 9. Partition LP into bands 0 .. m-1
  have hcover : ∀ t ∈ LP, ∃ k < m, band k t = true := by
    intro t ht
    obtain ⟨su, hsu, hal⟩ := (not_nlt_to_seed_iff t sa).mp (hP_lo t ht)
    have hcu : su < τ^[m] sa := hsc ▸ (by simpa [hsu] using (nlt_to_seed_iff t sc).mp (hP_lt t ht))
    -- Induction on m to find k < m with τ^[k] sa ≤ su < τ^[k+1] sa
    have hex : ∀ n, su < τ^[n] sa → ∃ k < n, τ^[k] sa ≤ su ∧ su < τ^[k + 1] sa := by
      intro n
      induction n with
      | zero => intro hlt; exact absurd (lt_of_le_of_lt hal hlt) (lt_irrefl _)
      | succ n ihn =>
        intro hlt
        by_cases hle : τ^[n] sa ≤ su
        · exact ⟨n, Nat.lt_succ_self n, hle, hlt⟩
        · obtain ⟨k, hk, h1, h2⟩ := ihn (not_le.mp hle)
          exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    obtain ⟨k, hk, h1, h2⟩ := hex m hcu
    exact ⟨k, hk, by simp only [band, hsu, decide_eq_true_eq]; exact ⟨h1, h2⟩⟩
  have hdisj : ∀ t ∈ LP, ∀ k₁ k₂, k₁ < m → k₂ < m →
      band k₁ t = true → band k₂ t = true → k₁ = k₂ := by
    intro t _ k₁ k₂ _ _ h1 h2
    obtain ⟨_ | s, l⟩ := t
    · simp [band] at h1
    · simp only [band, decide_eq_true_eq] at h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : τ^[k₁ + 1] sa ≤ τ^[k₂] sa := hmono.monotone hlt
        exact absurd (lt_of_lt_of_le h1.2 (le_trans this h2.1)) (lt_irrefl _)
      · have : τ^[k₂ + 1] sa ≤ τ^[k₁] sa := hmono.monotone hgt
        exact absurd (lt_of_lt_of_le h2.2 (le_trans this h1.1)) (lt_irrefl _)
  rw [list_length_eq_sum_filter LP m band hcover hdisj]
  have hsum : ∑ k ∈ Finset.range m, (LP.filter (band k)).length =
      ∑ _k ∈ Finset.range m, LA.length :=
    Finset.sum_congr rfl fun k hk => hband_len k (Finset.mem_range.mp hk)
  rw [hsum, Finset.sum_const, Finset.card_range, _root_.smul_eq_mul]

end OrbitAndMulSound

/-! ### Section 2: Piecewise-monotone map interpolation on `ℕ` -/

section Interpolation

/-- Consecutive pair condition guaranteeing strict monotonicity and non-decreasing displacement. -/
def stepOK (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∧ p.2 + (q.1 - p.1) ≤ q.2

/-- A list of `(dom, img)` pairs is valid up to domain bound `domBound` and displacement bound
`dMax` if it is strictly increasing in domain with non-decreasing positive displacement `≤ dMax`. -/
structure PairsOK (domBound dMax : ℕ) (ps : List (ℕ × ℕ)) : Prop where
  chain : List.IsChain stepOK ((0, 0) :: ps)
  mem : ∀ p ∈ ps, 0 < p.1 ∧ p.1 < domBound ∧ p.1 < p.2 ∧ p.2 - p.1 ≤ dMax

private theorem pairsOK_nil (domBound dMax : ℕ) : PairsOK domBound dMax [] :=
  ⟨List.isChain_singleton _, fun _ h => absurd h List.not_mem_nil⟩

private theorem pairsOK_mono {db₁ db₂ dm₁ dm₂ : ℕ} {ps : List (ℕ × ℕ)}
    (h : PairsOK db₁ dm₁ ps) (hdb : db₁ ≤ db₂) (hdm : dm₁ ≤ dm₂) :
    PairsOK db₂ dm₂ ps :=
  ⟨h.chain, fun p hp => by
    obtain ⟨h1, h2, h3, h4⟩ := h.mem p hp
    exact ⟨h1, lt_of_lt_of_le h2 hdb, h3, le_trans h4 hdm⟩⟩

private theorem isChain_append_of_seam {α : Type*} {R : α → α → Prop}
    {l₁ l₂ : List α} (h₁ : List.IsChain R l₁) (h₂ : List.IsChain R l₂)
    (hseam : ∀ a, l₁.getLast? = some a → ∀ b, l₂.head? = some b → R a b) :
    List.IsChain R (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simpa using h₂
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => exact List.isChain_singleton x
      | cons y ys =>
        exact List.isChain_cons_cons.mpr ⟨hseam x rfl y rfl, h₂⟩
    | cons x' xs' =>
      rw [List.cons_append]
      have hxx' := (List.isChain_cons_cons.mp h₁).1
      have htail := (List.isChain_cons_cons.mp h₁).2
      have hseam' : ∀ a, (x' :: xs').getLast? = some a → ∀ b, l₂.head? = some b → R a b := by
        intro a ha b hb
        exact hseam a (by simpa using ha) b hb
      exact List.isChain_cons_cons.mpr ⟨hxx', ih htail hseam'⟩

private theorem pairsOK_append {db₁ dm₁ db₂ dm₂ : ℕ} {ps qs : List (ℕ × ℕ)}
    (hp : PairsOK db₁ dm₁ ps) (hdb : db₁ ≤ db₂) (hdm : dm₁ ≤ dm₂)
    (hq_chain : List.IsChain stepOK qs)
    (hq_mem : ∀ q ∈ qs, 0 < q.1 ∧ db₁ ≤ q.1 ∧ q.1 < db₂ ∧ q.1 < q.2 ∧ dm₁ ≤ q.2 - q.1 ∧ q.2 - q.1 ≤ dm₂) :
    PairsOK db₂ dm₂ (ps ++ qs) := by
  refine ⟨?_, ?_⟩
  · change List.IsChain stepOK (((0, 0) :: ps) ++ qs)
    refine isChain_append_of_seam hp.chain hq_chain fun a ha b hb => ?_
    have hb_mem : b ∈ qs := List.mem_of_head? hb
    obtain ⟨hb0, hb1, _, hb3, hb4, _⟩ := hq_mem b hb_mem
    cases ps with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at ha
      subst ha
      refine ⟨?_, ?_⟩ <;> omega
    | cons p0 ps' =>
      have ha_mem : a ∈ p0 :: ps' := by
        have hgl : ((0, 0) :: p0 :: ps').getLast? = (p0 :: ps').getLast? := by simp
        rw [hgl] at ha
        exact List.mem_of_getLast? ha
      obtain ⟨_, ha2, ha3, ha4⟩ := hp.mem a ha_mem
      refine ⟨?_, ?_⟩ <;> omega
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨h1, h2, h3, h4⟩ := hp.mem r hr
      exact ⟨h1, lt_of_lt_of_le h2 hdb, h3, le_trans h4 hdm⟩
    · obtain ⟨h0, _, h2, h3, _, h5⟩ := hq_mem r hr
      exact ⟨h0, h2, h3, h5⟩

/-- Piecewise linear interpolation starting from anchor `(a, b)`. -/
def interpFrom (a b : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => b + (x - a)
  | (a', b') :: rest, x =>
    if x < a' then b + (x - a)
    else interpFrom a' b' rest x

/-- Interpolate a `PairsOK` list to a total `StrictMono` function `ℕ → ℕ`. -/
def interp (ps : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  interpFrom 0 0 ps x

private theorem interpFrom_ge (a b : ℕ) :
    ∀ (ps : List (ℕ × ℕ)), List.IsChain stepOK ((a, b) :: ps) →
      ∀ x, a ≤ x → b ≤ interpFrom a b ps x
  | [], _, x, _ => Nat.le_add_right b (x - a)
  | (a', b') :: rest, hch, x, hax => by
    obtain ⟨hstep, htail⟩ := List.isChain_cons_cons.mp hch
    simp only [interpFrom]
    split_ifs with hlt
    · exact Nat.le_add_right b (x - a)
    · have h1 : b' ≤ interpFrom a' b' rest x := interpFrom_ge a' b' rest htail x (not_lt.mp hlt)
      have h2 : b ≤ b' := by unfold stepOK at hstep; omega
      exact le_trans h2 h1

private theorem interpFrom_strictMono (a b : ℕ) :
    ∀ (ps : List (ℕ × ℕ)), List.IsChain stepOK ((a, b) :: ps) →
      ∀ {x y}, a ≤ x → x < y → interpFrom a b ps x < interpFrom a b ps y
  | [], _, x, y, hax, hxy => by
    simp only [interpFrom]; omega
  | (a', b') :: rest, hch, x, y, hax, hxy => by
    obtain ⟨hstep, htail⟩ := List.isChain_cons_cons.mp hch
    simp only [interpFrom]
    by_cases hy : y < a'
    · have hx : x < a' := lt_trans hxy hy
      rw [if_pos hx, if_pos hy]; omega
    · by_cases hx : x < a'
      · rw [if_pos hx, if_neg hy]
        have hge : b' ≤ interpFrom a' b' rest y := interpFrom_ge a' b' rest htail y (not_lt.mp hy)
        unfold stepOK at hstep
        omega
      · rw [if_neg hx, if_neg hy]
        exact interpFrom_strictMono a' b' rest htail (not_lt.mp hx) hxy

private theorem interpFrom_mem (a b : ℕ) :
    ∀ (ps : List (ℕ × ℕ)), List.IsChain stepOK ((a, b) :: ps) →
      ∀ p ∈ (a, b) :: ps, interpFrom a b ps p.1 = p.2
  | [], _, p, hp => by
    simp only [List.mem_singleton] at hp
    subst hp; simp [interpFrom]
  | (a', b') :: rest, hch, p, hp => by
    obtain ⟨hstep, htail⟩ := List.isChain_cons_cons.mp hch
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp only [interpFrom, if_pos hstep.1]; omega
    · have hle : a' ≤ p.1 := by
        have hpa : ∀ q ∈ (a', b') :: rest, a' ≤ q.1 := by
          clear hch hp hp' hstep a b
          induction rest generalizing a' b' with
          | nil => intro q hq; simp at hq; subst hq; exact le_rfl
          | cons q0 qs ih =>
            intro q hq
            obtain ⟨hs, ht⟩ := List.isChain_cons_cons.mp htail
            rcases List.mem_cons.mp hq with rfl | hq
            · exact le_rfl
            · exact le_trans hs.1.le (ih q0.1 q0.2 ht q hq)
        exact hpa p hp'
      simp only [interpFrom, if_neg (not_lt.mpr hle)]
      exact interpFrom_mem a' b' rest htail p hp'

theorem interp_strictMono {db dm : ℕ} {ps : List (ℕ × ℕ)} (h : PairsOK db dm ps) :
    StrictMono (interp ps) := fun _ _ hxy =>
  interpFrom_strictMono 0 0 ps h.chain (Nat.zero_le _) hxy

theorem interp_mem {db dm : ℕ} {ps : List (ℕ × ℕ)} (h : PairsOK db dm ps)
    {p : ℕ × ℕ} (hp : p ∈ ps) : interp ps p.1 = p.2 :=
  interpFrom_mem 0 0 ps h.chain p (List.mem_cons_of_mem _ hp)

/-- Pure-seed normal form from an ascending list of natural numbers (reversed to descending). -/
def seedsTm (xs : List ℕ) : Tm ℕ :=
  xs.reverse.map (fun s => (some s, ([] : List ℕ)))

/-- Ascending list of seeds in an arithmetic progression `a, a + d, ..., a + (k - 1) * d`. -/
def apList (a d k : ℕ) : List ℕ :=
  (List.range k).map (fun t => a + t * d)

private theorem apList_length (a d k : ℕ) : (apList a d k).length = k := by
  simp [apList]

private theorem apList_iter (a d : ℕ) {σ : ℕ → ℕ} :
    ∀ k, (∀ t < k, σ (a + t * d) = a + (t + 1) * d) →
      ∀ t ≤ k, σ^[t] a = a + t * d
  | _, _, 0, _ => by simp
  | k, hσ, t + 1, ht => by
    rw [Function.iterate_succ_apply', apList_iter a d k hσ t (Nat.le_of_succ_le ht),
      hσ t (Nat.lt_of_succ_le ht)]

private theorem apList_orbitList (a d k : ℕ) {σ : ℕ → ℕ}
    (hσ : ∀ t < k, σ (a + t * d) = a + (t + 1) * d) :
    seedsTm (apList a d k) = orbitList σ a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hiter := apList_iter a d (k + 1) hσ k (Nat.le_succ k)
    simp only [seedsTm, apList, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    rw [← hiter]
    congr 1
    exact ih (fun t ht => hσ t (Nat.lt_succ_of_lt ht))

private theorem seedsTm_nrm {xs : List ℕ} (hxs : List.IsChain (· < ·) xs) :
    nrm (seedsTm xs) = seedsTm xs := by
  rw [nrm_iff]
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨s, -, rfl⟩ := List.mem_map.mp ht; rfl
  · unfold seedsTm Down
    rw [List.pairwise_map]
    have hpair : xs.Pairwise (· < ·) := List.isChain_iff_pairwise.mp hxs
    have hrev : xs.reverse.Pairwise (fun a b => b < a) := by
      simpa using List.pairwise_reverse.mpr hpair
    exact hrev.imp fun h => nlt_seed_ge h.le

private theorem seedsTm_map_ren {xs ys : List ℕ} {f : ℕ → ℕ}
    (hmap : xs.map f = ys) :
    (seedsTm xs).map (ren f) = seedsTm ys := by
  simp [seedsTm, ← hmap, List.map_reverse, List.map_map, ren, Function.comp_def]

/-- Constant-shift pairs `(x, x + d)` for `x ∈ xs`. -/
def shiftPairs (xs : List ℕ) (d : ℕ) : List (ℕ × ℕ) :=
  xs.map (fun x => (x, x + d))

private theorem shiftPairs_isChain {xs : List ℕ} (hxs : List.IsChain (· < ·) xs) (d : ℕ) :
    List.IsChain stepOK (shiftPairs xs d) := by
  unfold shiftPairs
  induction xs with
  | nil => exact List.isChain_nil
  | cons a xs' ih =>
    cases xs' with
    | nil => exact List.isChain_singleton _
    | cons b xs'' =>
      obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hxs
      exact List.isChain_cons_cons.mpr ⟨⟨hab, by dsimp; omega⟩, ih htail⟩

/-- Stretch pairs mapping `xs` (with consecutive gaps `≤ stride`) to `apList dst0 stride xs.length`. -/
def stretchPairs (xs : List ℕ) (dst0 stride : ℕ) : List (ℕ × ℕ) :=
  xs.zip (apList dst0 stride xs.length)

private theorem stretchPairs_isChain {xs : List ℕ} {dst0 stride : ℕ}
    (hxs : List.IsChain (fun a b => a < b ∧ b - a ≤ stride) xs) :
    List.IsChain stepOK (stretchPairs xs dst0 stride) := by
  suffices ∀ (k : ℕ) (ys : List ℕ),
      List.IsChain (fun a b => a < b ∧ b - a ≤ stride) ys →
      List.IsChain stepOK (ys.zip ((List.range ys.length).map (fun t => dst0 + (k + t) * stride))) by
    simpa [stretchPairs, apList] using this 0 xs hxs
  intro k ys hys
  induction ys generalizing k with
  | nil => exact List.isChain_nil
  | cons a ys' ih =>
    cases ys' with
    | nil => exact List.isChain_singleton _
    | cons b ys'' =>
      obtain ⟨⟨hab, hgap⟩, htail⟩ := List.isChain_cons_cons.mp hys
      have hrange : (List.range (ys''.length + 2)).map (fun t => dst0 + (k + t) * stride) =
          (dst0 + k * stride) :: (List.range (ys''.length + 1)).map (fun t => dst0 + (k + 1 + t) * stride) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons (by simp) (List.map_congr_left fun t _ => ?_)
        simp only [Function.comp_apply]
        congr 2; omega
      change List.IsChain stepOK
        ((a :: b :: ys'').zip ((List.range (ys''.length + 2)).map (fun t => dst0 + (k + t) * stride)))
      rw [hrange, List.zip_cons_cons]
      have hnext := ih (k + 1) htail
      simp only [List.length_cons] at hnext
      cases hys'' : (List.range (ys''.length + 1)).map (fun t => dst0 + (k + 1 + t) * stride) with
      | nil => simp at hys''
      | cons d1 ds =>
        have hd1 : d1 = dst0 + (k + 1) * stride := by
          have h0 : ((List.range (ys''.length + 1)).map (fun t => dst0 + (k + 1 + t) * stride))[0]? =
              some (dst0 + (k + 1) * stride) := by
            rw [List.getElem?_map, List.getElem?_range (Nat.zero_lt_succ _)]
            simp
          rw [hys''] at h0
          simpa using h0
        rw [hys''] at hnext
        rw [List.zip_cons_cons] at hnext ⊢
        refine List.isChain_cons_cons.mpr ⟨⟨hab, ?_⟩, hnext⟩
        rw [hd1]
        have hmul : (k + 1) * stride = k * stride + stride := by ring
        omega

end Interpolation

/-! ### Section 3: Compositional 2-mover pattern builder (`compile2`) -/

section Builder

/-- Raw atomic fact with `ℕ` point indices (no `Fx.mul`). -/
inductive RawFx where
  | lt (a b : ℕ)
  | sum (a b c : ℕ)
  | closed (a : ℕ)
  | one (a : ℕ)
  | ind (a : ℕ)

/-- Well-formedness of a raw fact relative to point count `n`. -/
def RawFx.WF (n : ℕ) : RawFx → Prop
  | .lt a b => a < n ∧ b < n
  | .sum a b c => a < n ∧ b < n ∧ c < n
  | .closed a => a < n
  | .one a => a < n
  | .ind a => a < n

/-- Clamp a natural number to `Fin n` (exact when `a < n`). -/
def toFin (n : ℕ) (hn : 0 < n) (a : ℕ) : Fin n :=
  if h : a < n then ⟨a, h⟩ else ⟨0, hn⟩

private theorem toFin_val {n : ℕ} (hn : 0 < n) {a : ℕ} (ha : a < n) :
    (toFin n hn a).val = a := by
  simp [toFin, ha]

/-- Convert a raw fact to `Fx n`. -/
def RawFx.toFx (n : ℕ) (hn : 0 < n) : RawFx → Fx n
  | .lt a b => .base (.lt (toFin n hn a) (toFin n hn b))
  | .sum a b c => .base (.sum (toFin n hn a) (toFin n hn b) (toFin n hn c))
  | .closed a => .base (.closed (toFin n hn a))
  | .one a => .base (.one (toFin n hn a))
  | .ind a => .ind (toFin n hn a)

private theorem rawFx_toFx_ne_mul (n : ℕ) (hn : 0 < n) (f : RawFx) (j : ℕ) (a b : Fin n) :
    f.toFx n hn ≠ .mul j a b := by
  cases f <;> simp [RawFx.toFx]

/-- Raw seed facts for point `p`. -/
def rawSeedFacts (p : ℕ) : List (RawFx × Bool) :=
  [(.closed p, true), (.ind p, true), (.one p, false)]

/-- Raw orbit facts for `a < b`, `x < b`, `b + x = w`, `y + a = w`. -/
def rawOrbitFacts (a b x y w : ℕ) : List (RawFx × Bool) :=
  [(.lt a b, true), (.lt x b, true), (.sum b x w, true), (.sum y a w, true)]

/-- Handle for a `σ`-orbit: `(startSeedIdx, orbitSumIdx)`. -/
abbrev Orb := ℕ × ℕ

/-- Builder state accumulating points, raw facts, and positive pairs for movers `σ` and `τ`. -/
structure PatBuilder where
  size : ℕ
  facts : List (RawFx × Bool)
  sig : List (ℕ × ℕ)
  tau : List (ℕ × ℕ)

/-- Well-formedness of a `PatBuilder` state: all referenced indices are `< size`. -/
structure PatBuilder.WF (st : PatBuilder) : Prop where
  facts_wf : ∀ fb ∈ st.facts, fb.1.WF st.size
  sig_wf : ∀ p ∈ st.sig, p.1 < st.size ∧ p.2 < st.size
  tau_wf : ∀ p ∈ st.tau, p.1 < st.size ∧ p.2 < st.size

/-- Convert a `PatBuilder` with `0 < st.size` into a 2-mover `JPat st.size`. -/
def PatBuilder.toJPat (st : PatBuilder) (hpos : 0 < st.size) : JPat st.size where
  facts := st.facts.map (fun fb => (fb.1.toFx st.size hpos, fb.2))
  movs :=
    [ st.sig.map (fun p => (toFin st.size hpos p.1, toFin st.size hpos p.2, true)),
      st.tau.map (fun p => (toFin st.size hpos p.1, toFin st.size hpos p.2, true)) ]

/-- Allocate one fresh point index. -/
def PatBuilder.alloc (st : PatBuilder) : PatBuilder × ℕ :=
  ({ st with size := st.size + 1 }, st.size)

/-- Allocate `k` fresh point indices. -/
def PatBuilder.allocMany (st : PatBuilder) : ℕ → PatBuilder × List ℕ
  | 0 => (st, [])
  | k + 1 =>
    let (st1, id) := st.alloc
    let (st2, rest) := st1.allocMany k
    (st2, id :: rest)

/-- Allocate a fresh `σ`-orbit `(a, b, x, y, w)` and record its seed, orbit, and `σ` facts. -/
def PatBuilder.addSigOrbit (st : PatBuilder) : PatBuilder × Orb :=
  let a := st.size
  let b := st.size + 1
  let x := st.size + 2
  let y := st.size + 3
  let w := st.size + 4
  let st' : PatBuilder := {
    size := st.size + 5
    facts := st.facts ++ rawSeedFacts a ++ rawSeedFacts b ++ rawOrbitFacts a b x y w
    sig := st.sig ++ [(x, y)]
    tau := st.tau
  }
  (st', (a, x))

/-- Allocate `k` fresh `σ`-orbits. -/
def PatBuilder.addSigOrbits (st : PatBuilder) : ℕ → PatBuilder × List Orb
  | 0 => (st, [])
  | k + 1 =>
    let (st1, o) := st.addSigOrbit
    let (st2, rest) := st1.addSigOrbits k
    (st2, o :: rest)

/-- Bank duplicator: given a bank `B` of `σ`-orbits, produce two fresh banks `(U, V)` of the same
length such that `|U[k]| = |V[k]| = |B[k]|` using only `σ` and `τ`. -/
def PatBuilder.addDup (st : PatBuilder) (B : List Orb) : PatBuilder × List Orb × List Orb :=
  let n := B.length
  let (st1, z1s) := st.allocMany n
  let (st2, z2s) := st1.allocMany n
  let (st3, us) := st2.addSigOrbits n
  let (st4, vs) := st3.addSigOrbits n
  let bx := B.map Prod.snd
  let ux := us.map Prod.snd
  let vx := vs.map Prod.snd
  let st5 : PatBuilder := {
    st4 with
    sig := st4.sig ++ z1s.zip z2s
    tau := st4.tau ++ bx.zip z1s ++ z1s.zip ux ++ z2s.zip vx
  }
  (st5, us, vs)

/-- Emit an atomic equation `v i = 1` on bank `B`. -/
def PatBuilder.addEqOne (st : PatBuilder) (B : List Orb) (i : ℕ) : PatBuilder × List Orb :=
  match B[i]? with
  | none => (st, B)
  | some oi => ({ st with facts := st.facts ++ [(.ind oi.2, true)] }, B)

/-- Emit an atomic equation `v i + v j = v r` on bank `B` (length `V`), producing a fresh bank `B4`. -/
def PatBuilder.addEqAdd (st : PatBuilder) (B : List Orb) (i j r : ℕ) : PatBuilder × List Orb :=
  let V := B.length
  let (st1, u1, v1) := st.addDup B
  let wi := u1.getD i (0, 0)
  let B1 := wi :: v1
  let (st2, u2, v2) := st1.addDup B1
  let w1 := u2.getD 0 (0, 0)
  let w2 := u2.getD (j + 1) (0, 0)
  let B2 := v2.tail
  -- Allocate contiguous sum gadget: seeds a, m, c; orbits y1, y2; sum w3 = y2 + y1
  let a := st2.size
  let m := st2.size + 1
  let c := st2.size + 2
  let y1 := st2.size + 3
  let y1s := st2.size + 4
  let ow1 := st2.size + 5
  let y2 := st2.size + 6
  let y2s := st2.size + 7
  let ow2 := st2.size + 8
  let w3 := st2.size + 9
  let st3 : PatBuilder := {
    size := st2.size + 10
    facts := st2.facts ++ rawSeedFacts a ++ rawSeedFacts m ++ rawSeedFacts c ++
      rawOrbitFacts a m y1 y1s ow1 ++ rawOrbitFacts m c y2 y2s ow2 ++
      [(.sum y2 y1 w3, true)]
    sig := st2.sig ++ [(y1, y1s), (y2, y2s)]
    tau := st2.tau
  }
  let (st4, b3Bare) := st3.allocMany V
  let (st4', zEq) := st4.alloc
  let st5 : PatBuilder := {
    st4' with
    sig := st4'.sig ++ [(b3Bare.getD r 0, zEq)]
    tau := st4'.tau ++ [(w1.2, y1), (w2.2, y2)] ++ (B2.map Prod.snd).zip b3Bare ++ [(w3, zEq)]
  }
  let (st6, B4) := st5.addSigOrbits V
  let st7 : PatBuilder := {
    st6 with
    tau := st6.tau ++ b3Bare.zip (B4.map Prod.snd)
  }
  (st7, B4)

/-- Emit an atomic equation `v i * v j = v r` on bank `B` (length `V`), producing a fresh bank `B4`. -/
def PatBuilder.addEqMul (st : PatBuilder) (B : List Orb) (i j r : ℕ) : PatBuilder × List Orb :=
  let V := B.length
  let (st1, u1, v1) := st.addDup B
  let wj := u1.getD j (0, 0)
  let B1 := wj :: v1
  let (st2, u2, v2) := st1.addDup B1
  let w2 := u2.getD 0 (0, 0)
  let B0 := u2.tail
  let w1 := v2.getD (i + 1) (0, 0)
  -- Allocate bare points z, B1_bare, B2_bare, and multiplication gadget points
  let (st3, z) := st2.alloc
  let (st4, b1Bare) := st3.allocMany V
  let (st5, b2Bare) := st4.allocMany V
  let a := st5.size
  let b := st5.size + 1
  let c := st5.size + 2
  let pA := st5.size + 3
  let pB := st5.size + 4
  let pX := st5.size + 5
  let pP := st5.size + 6
  let pPt := st5.size + 7
  let pW := st5.size + 8
  let pQ := st5.size + 9
  let pQt := st5.size + 10
  let pQw := st5.size + 11
  let pZP := st5.size + 12
  let st6 : PatBuilder := {
    size := st5.size + 13
    facts := st5.facts ++ rawSeedFacts a ++ rawSeedFacts b ++ rawSeedFacts c ++
      rawOrbitFacts a c pQ pQt pQw ++
      [(.lt pA b, true), (.lt pP c, true), (.sum pX c pB, true),
       (.sum pB pP pW, true), (.sum pPt pA pW, true)]
    sig := st5.sig
    tau := st5.tau
  }
  let (st7, b3Bare) := st6.allocMany V
  let (st8, zEq) := st7.alloc
  let st9 : PatBuilder := {
    st8 with
    sig := st8.sig ++ [(z, pQ)] ++ b1Bare.zip b2Bare ++ [(pP, pZP), (b3Bare.getD r 0, zEq)]
    tau := st8.tau ++ [(w2.2, z)] ++ (B0.map Prod.snd).zip b1Bare ++
      [(w1.1, a), (w1.2, pA), (a, b), (pQ, pQt), (pP, pPt)] ++
      b2Bare.zip b3Bare ++ [(pZP, zEq)]
  }
  let (st10, B4) := st9.addSigOrbits V
  let st11 : PatBuilder := {
    st10 with
    tau := st10.tau ++ b3Bare.zip (B4.map Prod.snd)
  }
  (st11, B4)

/-- Fold a list of Diophantine equations into the builder starting from bank `B`. -/
def PatBuilder.addEqs {V : ℕ} (st : PatBuilder) (B : List Orb) :
    List (DiophEq V) → PatBuilder × List Orb
  | [] => (st, B)
  | e :: rest =>
    let (st1, B1) := match e with
      | .one i => st.addEqOne B i.val
      | .add i j k => st.addEqAdd B i.val j.val k.val
      | .mul i j k => st.addEqMul B i.val j.val k.val
    st1.addEqs B1 rest

/-- Build the 2-mover `PatBuilder` for a Diophantine system `S`. -/
def buildSys (S : DiophSys) : PatBuilder :=
  let init0 : PatBuilder := ⟨1, [], [], []⟩ -- reserve index 0 so size > 0 even if S.vars = 0
  let (st0, B0) := init0.addSigOrbits S.vars
  (st0.addEqs B0 S.eqs).1

/-- Number of points in `compile2Pat S`. -/
def comp2Size (S : DiophSys) : ℕ := (buildSys S).size

private theorem alloc_size (st : PatBuilder) : (st.alloc).1.size = st.size + 1 := rfl

private theorem allocMany_size (st : PatBuilder) :
    ∀ k, (st.allocMany k).1.size = st.size + k
  | 0 => by simp [PatBuilder.allocMany]
  | k + 1 => by
    simp only [PatBuilder.allocMany]
    rw [allocMany_size, alloc_size]
    omega

private theorem addSigOrbit_size (st : PatBuilder) :
    (st.addSigOrbit).1.size = st.size + 5 := rfl

private theorem addSigOrbits_size (st : PatBuilder) :
    ∀ k, (st.addSigOrbits k).1.size = st.size + 5 * k
  | 0 => by simp [PatBuilder.addSigOrbits]
  | k + 1 => by
    simp only [PatBuilder.addSigOrbits]
    rw [addSigOrbits_size, addSigOrbit_size]
    omega

private theorem addDup_size_ge (st : PatBuilder) (B : List Orb) :
    st.size ≤ (st.addDup B).1.size := by
  simp only [PatBuilder.addDup, allocMany_size, addSigOrbits_size]
  omega

private theorem addEqOne_size_ge (st : PatBuilder) (B : List Orb) (i : ℕ) :
    st.size ≤ (st.addEqOne B i).1.size := by
  unfold PatBuilder.addEqOne
  cases B[i]? <;> simp

private theorem addEqAdd_size_ge (st : PatBuilder) (B : List Orb) (i j r : ℕ) :
    st.size ≤ (st.addEqAdd B i j r).1.size := by
  dsimp only [PatBuilder.addEqAdd]
  have h1 := addDup_size_ge st B
  rcases hd1 : st.addDup B with ⟨st1, u1, v1⟩
  rw [hd1] at h1; dsimp only at h1
  have h2 := addDup_size_ge st1 (u1.getD i (0, 0) :: v1)
  rcases hd2 : st1.addDup (u1.getD i (0, 0) :: v1) with ⟨st2, u2, v2⟩
  rw [hd2] at h2; dsimp only at h2
  simp only [allocMany_size, alloc_size, addSigOrbits_size]
  omega

private theorem addEqMul_size_ge (st : PatBuilder) (B : List Orb) (i j r : ℕ) :
    st.size ≤ (st.addEqMul B i j r).1.size := by
  dsimp only [PatBuilder.addEqMul]
  have h1 := addDup_size_ge st B
  rcases hd1 : st.addDup B with ⟨st1, u1, v1⟩
  rw [hd1] at h1; dsimp only at h1
  have h2 := addDup_size_ge st1 (u1.getD j (0, 0) :: v1)
  rcases hd2 : st1.addDup (u1.getD j (0, 0) :: v1) with ⟨st2, u2, v2⟩
  rw [hd2] at h2; dsimp only at h2
  simp only [alloc_size, allocMany_size, addSigOrbits_size]
  omega

private theorem addEqs_size_ge {V : ℕ} (st : PatBuilder) (B : List Orb) (es : List (DiophEq V)) :
    st.size ≤ (st.addEqs B es).1.size := by
  induction es generalizing st B with
  | nil => exact le_rfl
  | cons e rest ih =>
    simp only [PatBuilder.addEqs]
    have hstep : st.size ≤ (match e with
      | .one i => st.addEqOne B i.val
      | .add i j k => st.addEqAdd B i.val j.val k.val
      | .mul i j k => st.addEqMul B i.val j.val k.val).1.size := by
      cases e with
      | one i => exact addEqOne_size_ge st B i.val
      | add i j k => exact addEqAdd_size_ge st B i.val j.val k.val
      | mul i j k => exact addEqMul_size_ge st B i.val j.val k.val
    exact le_trans hstep (ih _ _)

theorem comp2Size_pos (S : DiophSys) : 0 < comp2Size S := by
  unfold comp2Size buildSys
  have h1 : 1 ≤ ((⟨1, [], [], []⟩ : PatBuilder).addSigOrbits S.vars).1.size := by
    simp only [addSigOrbits_size]; omega
  exact lt_of_lt_of_le (by omega) (le_trans h1 (addEqs_size_ge _ _ _))

/-- The compiled 2-mover `JPat` pattern for a positive-integer Diophantine system `S`. -/
def compile2Pat (S : DiophSys) : JPat (comp2Size S) :=
  (buildSys S).toJPat (comp2Size_pos S)

/-- Packaged 2-mover reduction `DiophSys → Σ n, JPat n`. -/
def compile2 (S : DiophSys) : Σ n, JPat n := ⟨comp2Size S, compile2Pat S⟩

/-- `compile2Pat S` uses **exactly 2 movers**. -/
theorem compile2Pat_two_movers (S : DiophSys) : (compile2Pat S).movs.length = 2 := rfl

/-- `compile2Pat S` uses no `Fx.mul` facts and no negative mover facts. -/
theorem compile2Pat_no_mul_no_neg_mov (S : DiophSys) :
    (∀ f ∈ (compile2Pat S).facts, ∀ j a b, f.1 ≠ .mul j a b) ∧
    (∀ l ∈ (compile2Pat S).movs, ∀ q ∈ l, q.2.2 = true) := by
  constructor
  · intro f hf j a b
    obtain ⟨fb, -, rfl⟩ := List.mem_map.mp hf
    exact rawFx_toFx_ne_mul _ _ fb.1 j a b
  · intro l hl q hq
    change l ∈ [_, _] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;>
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hq
      rfl

end Builder

/-! ### Section 4: Soundness of `compile2` over every well-founded linear order -/

section Soundness

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

/-- Semantic satisfaction of a raw atomic fact on `x : ℕ → (plus r h).Iter I`. -/
def RawFx.Holds (x : ℕ → (plus r h).Iter I) : RawFx → Prop
  | .lt a b => x a < x b
  | .sum a b c => iadd r h (x a) (x b) = x c
  | .closed a => Closed r h (x a)
  | .one a => x a = pt r h [(none, [])]
  | .ind a => Ind r h (x a)

/-- Semantic satisfaction of a `PatBuilder` state by two strictly monotone movers `σ, τ`. -/
structure RawSat (σ τ : I → I) (x : ℕ → (plus r h).Iter I) (st : PatBuilder) : Prop where
  hσ : StrictMono σ
  hτ : StrictMono τ
  facts_ok : ∀ fb ∈ st.facts, fb.1.Holds r h x ↔ fb.2 = true
  sig_ok : ∀ p ∈ st.sig, (plus r h).ext hσ (x p.1) = x p.2
  tau_ok : ∀ p ∈ st.tau, (plus r h).ext hτ (x p.1) = x p.2

/-- Monotonicity of builder states: `st'` retains all facts and mover pairs of `st`. -/
structure PatBuilder.Extends (st st' : PatBuilder) : Prop where
  facts_sub : ∀ f ∈ st.facts, f ∈ st'.facts
  sig_sub : ∀ p ∈ st.sig, p ∈ st'.sig
  tau_sub : ∀ p ∈ st.tau, p ∈ st'.tau

private theorem PatBuilder.Extends.refl (st : PatBuilder) : st.Extends st :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

private theorem PatBuilder.Extends.trans {a b c : PatBuilder}
    (h1 : a.Extends b) (h2 : b.Extends c) : a.Extends c :=
  ⟨fun f hf => h2.facts_sub f (h1.facts_sub f hf),
   fun p hp => h2.sig_sub p (h1.sig_sub p hp),
   fun p hp => h2.tau_sub p (h1.tau_sub p hp)⟩

private theorem rawSat_of_extends {σ τ : I → I} {x : ℕ → (plus r h).Iter I}
    {st st' : PatBuilder} (hext : st.Extends st') (hsat : RawSat r h σ τ x st') :
    RawSat r h σ τ x st :=
  ⟨hsat.hσ, hsat.hτ,
   fun fb hfb => hsat.facts_ok fb (hext.facts_sub fb hfb),
   fun p hp => hsat.sig_ok p (hext.sig_sub p hp),
   fun p hp => hsat.tau_ok p (hext.tau_sub p hp)⟩

private theorem jcop_to_rawSat {st : PatBuilder} (hpos : 0 < st.size)
    {x : Fin st.size → (plus r h).Iter I} (hx : JCop r h (st.toJPat hpos) x) :
    ∃ σ τ : I → I, RawSat r h σ τ (fun a => x (toFin st.size hpos a)) st := by
  obtain ⟨hcop, hmovs⟩ := hx
  obtain ⟨σ, hσ, hσ_ok⟩ := hmovs
    (st.sig.map (fun p => (toFin st.size hpos p.1, toFin st.size hpos p.2, true)))
    (by simp [PatBuilder.toJPat])
  obtain ⟨τ, hτ, hτ_ok⟩ := hmovs
    (st.tau.map (fun p => (toFin st.size hpos p.1, toFin st.size hpos p.2, true)))
    (by simp [PatBuilder.toJPat])
  refine ⟨σ, τ, hσ, hτ, ?_, ?_, ?_⟩
  · intro fb hfb
    have hc := hcop (fb.1.toFx st.size hpos, fb.2) (by
      simp only [PatBuilder.toJPat, List.mem_map]
      exact ⟨fb, hfb, rfl⟩)
    cases hf : fb.1 <;> simpa [hf, RawFx.Holds, RawFx.toFx, fholds, holds] using hc
  · intro p hp
    exact (hσ_ok (toFin st.size hpos p.1, toFin st.size hpos p.2, true)
      (List.mem_map.mpr ⟨p, hp, rfl⟩)).mpr rfl
  · intro p hp
    exact (hτ_ok (toFin st.size hpos p.1, toFin st.size hpos p.2, true)
      (List.mem_map.mpr ⟨p, hp, rfl⟩)).mpr rfl

private theorem rawSat_seed {σ τ : I → I} {x : ℕ → (plus r h).Iter I} {st : PatBuilder}
    (hsat : RawSat r h σ τ x st) {p : ℕ} (hsub : ∀ f ∈ rawSeedFacts p, f ∈ st.facts) :
    ∃ s : I, x p = pt r h [(some s, [])] := by
  have hc : Closed r h (x p) :=
    (hsat.facts_ok (.closed p, true) (hsub _ (by simp [rawSeedFacts]))).mpr rfl
  have hi : Ind r h (x p) :=
    (hsat.facts_ok (.ind p, true) (hsub _ (by simp [rawSeedFacts]))).mpr rfl
  have ho : x p ≠ pt r h [(none, [])] := by
    intro heq
    have := (hsat.facts_ok (.one p, false) (hsub _ (by simp [rawSeedFacts]))).mp heq
    simp at this
  exact seed_of_facts r h hc hi ho

private theorem rawSat_orbit [WellFoundedLT I] {σ τ : I → I} {x : ℕ → (plus r h).Iter I}
    {st : PatBuilder} (hsat : RawSat r h σ τ x st)
    {a b px py pw : ℕ} (hsub : ∀ f ∈ rawOrbitFacts a b px py pw, f ∈ st.facts)
    {sa sb : I} (ha : x a = pt r h [(some sa, [])]) (hb : x b = pt r h [(some sb, [])])
    {μ : I → I} (hμ : StrictMono μ) (hm : (plus r h).ext hμ (x px) = x py) :
    ∃ k : ℕ, 0 < k ∧ x px = pt r h (orbitList μ sa k) ∧ sb = μ^[k] sa ∧ sa < μ sa := by
  have hab : x a < x b :=
    (hsat.facts_ok (.lt a b, true) (hsub _ (by simp [rawOrbitFacts]))).mpr rfl
  have hxb : x px < x b :=
    (hsat.facts_ok (.lt px b, true) (hsub _ (by simp [rawOrbitFacts]))).mpr rfl
  have h1 : iadd r h (x b) (x px) = x pw :=
    (hsat.facts_ok (.sum b px pw, true) (hsub _ (by simp [rawOrbitFacts]))).mpr rfl
  have h2 : iadd r h (x py) (x a) = x pw :=
    (hsat.facts_ok (.sum py a pw, true) (hsub _ (by simp [rawOrbitFacts]))).mpr rfl
  rw [ha, hb] at hab
  rw [hb] at hxb
  have heq : iadd r h (pt r h [(some sb, [])]) (x px) =
      iadd r h ((plus r h).ext hμ (x px)) (pt r h [(some sa, [])]) := by
    rw [← hb, h1, ← h2, hm, ha]
  exact orbit_sound r h hμ hab hxb heq

/-- An orbit handle `o = (startSeed, orbitSum)` represents positive value `v` under `σ`. -/
def OrbVal (σ : I → I) (x : ℕ → (plus r h).Iter I) (o : Orb) (v : ℕ) : Prop :=
  ∃ sa : I, 0 < v ∧ x o.1 = pt r h [(some sa, [])] ∧
    x o.2 = pt r h (orbitList σ sa v) ∧ sa < σ sa

/-- A bank `B` of orbit handles represents the list of positive values `vs` under `σ`. -/
structure BankVal (σ : I → I) (x : ℕ → (plus r h).Iter I) (B : List Orb) (vs : List ℕ) : Prop where
  len : B.length = vs.length
  at_idx : ∀ (k : ℕ) (hk : k < B.length),
    OrbVal r h σ x B[k] (vs[k]'(len ▸ hk))

private theorem ext_length_eq_pt {μ : I → I} (hμ : StrictMono μ) {p q : (plus r h).Iter I}
    {Lp Lq : Tm I} (hp : p = pt r h Lp) (hq : q = pt r h Lq)
    (he : (plus r h).ext hμ p = q) :
    (nrm Lp).length = (nrm Lq).length := by
  rw [hp, hq] at he
  exact ext_length_eq r h hμ he

private theorem orbVal_nrm_len {σ : I → I} (hσ : StrictMono σ)
    {x : ℕ → (plus r h).Iter I} {o : Orb} {v : ℕ} (ho : OrbVal r h σ x o v) :
    ∃ L : Tm I, nrm L = L ∧ x o.2 = pt r h L ∧ L.length = v := by
  obtain ⟨sa, _, _, hx2, hsa⟩ := ho
  exact ⟨orbitList σ sa v, orbitList_nrm hσ hsa v, hx2, orbitList_length σ sa v⟩

private theorem orbVal_val_eq_of_ext {σ μ : I → I} (hσ : StrictMono σ) (hμ : StrictMono μ)
    {x : ℕ → (plus r h).Iter I} {o1 o2 : Orb} {v1 v2 : ℕ}
    (h1 : OrbVal r h σ x o1 v1) (h2 : OrbVal r h σ x o2 v2)
    (he : (plus r h).ext hμ (x o1.2) = x o2.2) : v1 = v2 := by
  obtain ⟨L1, hn1, hx1, hl1⟩ := orbVal_nrm_len r h hσ h1
  obtain ⟨L2, hn2, hx2, hl2⟩ := orbVal_nrm_len r h hσ h2
  have := ext_length_eq_pt r h hμ hx1 hx2 he
  rw [hn1, hn2, hl1, hl2] at this
  exact this

private theorem orbVal_val_eq_of_two_ext {σ μ1 μ2 : I → I}
    (hσ : StrictMono σ) (hμ1 : StrictMono μ1) (hμ2 : StrictMono μ2)
    {x : ℕ → (plus r h).Iter I} {o1 o2 : Orb} {z : ℕ} {v1 v2 : ℕ}
    (h1 : OrbVal r h σ x o1 v1) (h2 : OrbVal r h σ x o2 v2)
    (he1 : (plus r h).ext hμ1 (x o1.2) = x z)
    (he2 : (plus r h).ext hμ2 (x z) = x o2.2) : v1 = v2 := by
  obtain ⟨L1, hn1, hx1, hl1⟩ := orbVal_nrm_len r h hσ h1
  obtain ⟨L2, hn2, hx2, hl2⟩ := orbVal_nrm_len r h hσ h2
  obtain ⟨Lz, hxz⟩ := all_named r h (x z)
  have e1 := ext_length_eq_pt r h hμ1 hx1 hxz.symm he1
  have e2 := ext_length_eq_pt r h hμ2 hxz.symm hx2 he2
  rw [hn1, hl1] at e1
  rw [hn2, hl2] at e2
  exact e1.trans e2

private theorem orbVal_val_eq_of_three_ext {σ μ1 μ2 μ3 : I → I}
    (hσ : StrictMono σ) (hμ1 : StrictMono μ1) (hμ2 : StrictMono μ2) (hμ3 : StrictMono μ3)
    {x : ℕ → (plus r h).Iter I} {o1 o2 : Orb} {z1 z2 : ℕ} {v1 v2 : ℕ}
    (h1 : OrbVal r h σ x o1 v1) (h2 : OrbVal r h σ x o2 v2)
    (he1 : (plus r h).ext hμ1 (x o1.2) = x z1)
    (he2 : (plus r h).ext hμ2 (x z1) = x z2)
    (he3 : (plus r h).ext hμ3 (x z2) = x o2.2) : v1 = v2 := by
  obtain ⟨L1, hn1, hx1, hl1⟩ := orbVal_nrm_len r h hσ h1
  obtain ⟨L2, hn2, hx2, hl2⟩ := orbVal_nrm_len r h hσ h2
  obtain ⟨Lz1, hxz1⟩ := all_named r h (x z1)
  obtain ⟨Lz2, hxz2⟩ := all_named r h (x z2)
  have e1 := ext_length_eq_pt r h hμ1 hx1 hxz1.symm he1
  have e2 := ext_length_eq_pt r h hμ2 hxz1.symm hxz2.symm he2
  have e3 := ext_length_eq_pt r h hμ3 hxz2.symm hx2 he3
  rw [hn1, hl1] at e1
  rw [hn2, hl2] at e3
  exact e1.trans (e2.trans e3)

private theorem mem_zip_getElem {α β : Type*} {xs : List α} {ys : List β}
    {k : ℕ} (hk1 : k < xs.length) (hk2 : k < ys.length) :
    (xs[k], ys[k]) ∈ xs.zip ys := by
  have hk : k < (xs.zip ys).length := by simp [hk1, hk2]
  have hget : (xs.zip ys)[k] = (xs[k], ys[k]) := List.getElem_zip
  rw [← hget]
  exact List.getElem_mem hk

private theorem mem_zip_map_snd_left {xs : List Orb} {ys : List ℕ}
    {k : ℕ} (hk1 : k < xs.length) (hk2 : k < ys.length) :
    (xs[k].2, ys[k]) ∈ (xs.map Prod.snd).zip ys := by
  have h := mem_zip_getElem (xs := xs.map Prod.snd) (ys := ys) (k := k) (by simp [hk1]) hk2
  simpa [List.getElem_map] using h

private theorem mem_zip_map_snd_right {xs : List ℕ} {ys : List Orb}
    {k : ℕ} (hk1 : k < xs.length) (hk2 : k < ys.length) :
    (xs[k], ys[k].2) ∈ xs.zip (ys.map Prod.snd) := by
  have h := mem_zip_getElem (xs := xs) (ys := ys.map Prod.snd) (k := k) hk1 (by simp [hk2])
  simpa [List.getElem_map] using h

private theorem mem_zip_map_snd_both {xs ys : List Orb}
    {k : ℕ} (hk1 : k < xs.length) (hk2 : k < ys.length) :
    (xs[k].2, ys[k].2) ∈ (xs.map Prod.snd).zip (ys.map Prod.snd) := by
  have h := mem_zip_getElem (xs := xs.map Prod.snd) (ys := ys.map Prod.snd) (k := k)
    (by simp [hk1]) (by simp [hk2])
  simpa [List.getElem_map] using h

private theorem alloc_extends (st : PatBuilder) : st.Extends (st.alloc).1 :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

private theorem allocMany_extends (st : PatBuilder) :
    ∀ k, st.Extends (st.allocMany k).1
  | 0 => PatBuilder.Extends.refl st
  | k + 1 => (alloc_extends st).trans (allocMany_extends _ k)

private theorem allocMany_length (st : PatBuilder) :
    ∀ k, (st.allocMany k).2.length = k
  | 0 => rfl
  | k + 1 => by simp [PatBuilder.allocMany, allocMany_length]

private theorem addSigOrbit_extends (st : PatBuilder) : st.Extends (st.addSigOrbit).1 :=
  ⟨fun f hf => by simp [PatBuilder.addSigOrbit, hf],
   fun p hp => by simp [PatBuilder.addSigOrbit, hp],
   fun p hp => hp⟩

private theorem addSigOrbits_extends (st : PatBuilder) :
    ∀ k, st.Extends (st.addSigOrbits k).1
  | 0 => PatBuilder.Extends.refl st
  | k + 1 => (addSigOrbit_extends st).trans (addSigOrbits_extends _ k)

private theorem addSigOrbits_length (st : PatBuilder) :
    ∀ k, (st.addSigOrbits k).2.length = k
  | 0 => rfl
  | k + 1 => by simp [PatBuilder.addSigOrbits, addSigOrbits_length]

private theorem addSigOrbit_sound [WellFoundedLT I] {σ τ : I → I}
    {x : ℕ → (plus r h).Iter I} {st : PatBuilder}
    (hsat : RawSat r h σ τ x (st.addSigOrbit).1) :
    ∃ v : ℕ, OrbVal r h σ x (st.addSigOrbit).2 v := by
  dsimp only [PatBuilder.addSigOrbit] at hsat ⊢
  obtain ⟨sa, hsa⟩ := rawSat_seed r h hsat (p := st.size) (fun f hf => by simp [hf])
  obtain ⟨sb, hsb⟩ := rawSat_seed r h hsat (p := st.size + 1) (fun f hf => by simp [hf])
  have hsig : (plus r h).ext hsat.hσ (x (st.size + 2)) = x (st.size + 3) :=
    hsat.sig_ok (st.size + 2, st.size + 3) (by simp)
  obtain ⟨k, hk, hxk, _, hlt⟩ := rawSat_orbit r h hsat
    (a := st.size) (b := st.size + 1) (px := st.size + 2) (py := st.size + 3) (pw := st.size + 4)
    (fun f hf => by simp [hf]) hsa hsb hsat.hσ hsig
  exact ⟨k, sa, hk, hsa, hxk, hlt⟩

private theorem addSigOrbits_sound [WellFoundedLT I] {σ τ : I → I}
    {x : ℕ → (plus r h).Iter I} :
    ∀ (st : PatBuilder) (k : ℕ),
      RawSat r h σ τ x (st.addSigOrbits k).1 →
      ∃ vs : List ℕ, vs.length = k ∧ BankVal r h σ x (st.addSigOrbits k).2 vs
  | st, 0, _ => ⟨[], rfl, rfl, fun k hk => by simp [PatBuilder.addSigOrbits] at hk⟩
  | st, k + 1, hsat => by
    dsimp only [PatBuilder.addSigOrbits] at hsat ⊢
    have hsat1 : RawSat r h σ τ x (st.addSigOrbit).1 :=
      rawSat_of_extends r h (addSigOrbits_extends (st.addSigOrbit).1 k) hsat
    obtain ⟨v0, hv0⟩ := addSigOrbit_sound r h hsat1
    obtain ⟨vs, hvslen, hblen, hb⟩ := addSigOrbits_sound (st.addSigOrbit).1 k hsat
    refine ⟨v0 :: vs, by simp [hvslen], by simp [hblen], fun idx hidx => ?_⟩
    cases idx with
    | zero => simpa using hv0
    | succ idx' =>
      simpa using hb idx' (by simpa using hidx)

private theorem addDup_extends (st : PatBuilder) (B : List Orb) :
    st.Extends (st.addDup B).1 := by
  dsimp only [PatBuilder.addDup]
  have e1 := allocMany_extends st B.length
  have e2 := allocMany_extends (st.allocMany B.length).1 B.length
  have e3 := addSigOrbits_extends ((st.allocMany B.length).1.allocMany B.length).1 B.length
  have e4 := addSigOrbits_extends
    (((st.allocMany B.length).1.allocMany B.length).1.addSigOrbits B.length).1 B.length
  have e5 : PatBuilder.Extends
      ((((st.allocMany B.length).1.allocMany B.length).1.addSigOrbits B.length).1.addSigOrbits B.length).1
      (st.addDup B).1 :=
    ⟨fun f hf => hf, fun p hp => by simp [PatBuilder.addDup, hp],
     fun p hp => by simp [PatBuilder.addDup, hp]⟩
  exact (((e1.trans e2).trans e3).trans e4).trans e5

private theorem addDup_sound [WellFoundedLT I] {σ τ : I → I}
    {x : ℕ → (plus r h).Iter I} {st : PatBuilder} {B : List Orb} {vs : List ℕ}
    (hB : BankVal r h σ x B vs)
    (hsat : RawSat r h σ τ x (st.addDup B).1) :
    BankVal r h σ x (st.addDup B).2.1 vs ∧ BankVal r h σ x (st.addDup B).2.2 vs := by
  dsimp only [PatBuilder.addDup] at hsat ⊢
  set st1 := (st.allocMany B.length).1
  set z1s := (st.allocMany B.length).2
  set st2 := (st1.allocMany B.length).1
  set z2s := (st1.allocMany B.length).2
  set st3 := (st2.addSigOrbits B.length).1
  set us := (st2.addSigOrbits B.length).2
  set st4 := (st3.addSigOrbits B.length).1
  set vOrbs := (st3.addSigOrbits B.length).2
  have hz1len : z1s.length = B.length := allocMany_length st B.length
  have hz2len : z2s.length = B.length := allocMany_length st1 B.length
  have huslen : us.length = B.length := addSigOrbits_length st2 B.length
  have hvlen : vOrbs.length = B.length := addSigOrbits_length st3 B.length
  have hext4 : st4.Extends
      { st4 with
        sig := st4.sig ++ z1s.zip z2s
        tau := st4.tau ++ (B.map Prod.snd).zip z1s ++ z1s.zip (us.map Prod.snd) ++
          z2s.zip (vOrbs.map Prod.snd) } :=
    ⟨fun _ h => h, fun _ h => by simp [h], fun _ h => by simp [h]⟩
  have hsat4 : RawSat r h σ τ x st4 := rawSat_of_extends r h hext4 hsat
  have hsat3 : RawSat r h σ τ x st3 :=
    rawSat_of_extends r h (addSigOrbits_extends st3 B.length) hsat4
  obtain ⟨vsU, _, hU⟩ := addSigOrbits_sound r h st2 B.length hsat3
  obtain ⟨vsV, _, hV⟩ := addSigOrbits_sound r h st3 B.length hsat4
  refine ⟨⟨by rw [huslen, hB.len], fun k hk => ?_⟩, ⟨by rw [hvlen, hB.len], fun k hk => ?_⟩⟩
  · have hkB : k < B.length := by omega
    have hkz1 : k < z1s.length := by omega
    have h1 : (plus r h).ext hsat.hτ (x B[k].2) = x z1s[k] :=
      hsat.tau_ok (B[k].2, z1s[k]) (by simp [mem_zip_map_snd_left hkB hkz1])
    have h2 : (plus r h).ext hsat.hτ (x z1s[k]) = x us[k].2 :=
      hsat.tau_ok (z1s[k], us[k].2) (by simp [mem_zip_map_snd_right hkz1 hk])
    have heq := orbVal_val_eq_of_two_ext r h hsat.hσ hsat.hτ hsat.hτ
      (hB.at_idx k hkB) (hU.at_idx k hk) h1 h2
    simpa [heq] using hU.at_idx k hk
  · have hkB : k < B.length := by omega
    have hkz1 : k < z1s.length := by omega
    have hkz2 : k < z2s.length := by omega
    have h1 : (plus r h).ext hsat.hτ (x B[k].2) = x z1s[k] :=
      hsat.tau_ok (B[k].2, z1s[k]) (by simp [mem_zip_map_snd_left hkB hkz1])
    have h2 : (plus r h).ext hsat.hσ (x z1s[k]) = x z2s[k] :=
      hsat.sig_ok (z1s[k], z2s[k]) (by simp [mem_zip_getElem hkz1 hkz2])
    have h3 : (plus r h).ext hsat.hτ (x z2s[k]) = x vOrbs[k].2 :=
      hsat.tau_ok (z2s[k], vOrbs[k].2) (by simp [mem_zip_map_snd_right hkz2 hk])
    have heq := orbVal_val_eq_of_three_ext r h hsat.hσ hsat.hτ hsat.hσ hsat.hτ
      (hB.at_idx k hkB) (hV.at_idx k hk) h1 h2 h3
    simpa [heq] using hV.at_idx k hk

private theorem addEqOne_extends (st : PatBuilder) (B : List Orb) (i : ℕ) :
    st.Extends (st.addEqOne B i).1 := by
  unfold PatBuilder.addEqOne
  cases B[i]? with
  | none => exact PatBuilder.Extends.refl st
  | some _ => exact ⟨fun f hf => by simp [hf], fun p hp => hp, fun p hp => hp⟩

private theorem addEqOne_sound {σ τ : I → I} {x : ℕ → (plus r h).Iter I}
    {st : PatBuilder} {B : List Orb} {vs : List ℕ} {i : ℕ}
    (hB : BankVal r h σ x B vs) (hi : i < B.length)
    (hsat : RawSat r h σ τ x (st.addEqOne B i).1) :
    vs[i]'(hB.len ▸ hi) = 1 ∧ BankVal r h σ x (st.addEqOne B i).2 vs := by
  unfold PatBuilder.addEqOne at hsat ⊢
  rw [List.getElem?_eq_getElem hi] at hsat ⊢
  dsimp only at hsat ⊢
  refine ⟨?_, hB⟩
  have hind : Ind r h (x B[i].2) := (hsat.facts_ok (.ind B[i].2, true) (by simp)).mpr rfl
  obtain ⟨sa, _, _, hx2, hlt⟩ := hB.at_idx i hi
  rw [hx2, ind_name r h, orbitList_nrm hsat.hσ hlt, orbitList_length] at hind
  exact hind

private theorem addEqAdd_extends (st : PatBuilder) (B : List Orb) (i j r' : ℕ) :
    st.Extends (st.addEqAdd B i j r').1 := by
  dsimp only [PatBuilder.addEqAdd]
  have e1 := addDup_extends st B
  rcases hd1 : st.addDup B with ⟨st1, u1, v1⟩
  rw [hd1] at e1; dsimp only at e1
  have e2 := addDup_extends st1 (u1.getD i (0, 0) :: v1)
  rcases hd2 : st1.addDup (u1.getD i (0, 0) :: v1) with ⟨st2, u2, v2⟩
  rw [hd2] at e2; dsimp only at e2
  set st3 : PatBuilder := {
    size := st2.size + 10
    facts := st2.facts ++ rawSeedFacts st2.size ++ rawSeedFacts (st2.size + 1) ++
      rawSeedFacts (st2.size + 2) ++
      rawOrbitFacts st2.size (st2.size + 1) (st2.size + 3) (st2.size + 4) (st2.size + 5) ++
      rawOrbitFacts (st2.size + 1) (st2.size + 2) (st2.size + 6) (st2.size + 7) (st2.size + 8) ++
      [(.sum (st2.size + 6) (st2.size + 3) (st2.size + 9), true)]
    sig := st2.sig ++ [(st2.size + 3, st2.size + 4), (st2.size + 6, st2.size + 7)]
    tau := st2.tau
  }
  have e3 : st2.Extends st3 := ⟨fun f hf => by simp [st3, hf], fun p hp => by simp [st3, hp], fun p hp => hp⟩
  have e4 := allocMany_extends st3 B.length
  rcases h4 : st3.allocMany B.length with ⟨st4, b3Bare⟩
  rw [h4] at e4; dsimp only at e4
  have e4' := alloc_extends st4
  rcases h4' : st4.alloc with ⟨st4', zEq⟩
  rw [h4'] at e4'; dsimp only at e4'
  set st5 : PatBuilder := {
    st4' with
    sig := st4'.sig ++ [(b3Bare.getD r' 0, zEq)]
    tau := st4'.tau ++ [((u2.getD 0 (0, 0)).2, st2.size + 3), ((u2.getD (j + 1) (0, 0)).2, st2.size + 6)] ++
      (v2.tail.map Prod.snd).zip b3Bare ++ [(st2.size + 9, zEq)]
  }
  have e5 : st4'.Extends st5 :=
    ⟨fun f hf => hf, fun p hp => by simp [st5, hp], fun p hp => by simp [st5, hp]⟩
  have e6 := addSigOrbits_extends st5 B.length
  rcases h6 : st5.addSigOrbits B.length with ⟨st6, B4⟩
  rw [h6] at e6; dsimp only at e6
  have e7 : st6.Extends {
    st6 with
    tau := st6.tau ++ b3Bare.zip (B4.map Prod.snd)
  } := ⟨fun f hf => hf, fun p hp => hp, fun p hp => by simp [hp]⟩
  exact ((((((e1.trans e2).trans e3).trans e4).trans e4').trans e5).trans e6).trans e7

private theorem addEqAdd_sound [WellFoundedLT I] {σ τ : I → I}
    {x : ℕ → (plus r h).Iter I} {st : PatBuilder} {B : List Orb} {vs : List ℕ} {i j r' : ℕ}
    (hB : BankVal r h σ x B vs) (hi : i < B.length) (hj : j < B.length) (hr' : r' < B.length)
    (hsat : RawSat r h σ τ x (st.addEqAdd B i j r').1) :
    vs[i]'(hB.len ▸ hi) + vs[j]'(hB.len ▸ hj) = vs[r']'(hB.len ▸ hr') ∧
    BankVal r h σ x (st.addEqAdd B i j r').2 vs := by
  dsimp only [PatBuilder.addEqAdd] at hsat ⊢
  obtain ⟨st1, u1, v1, hd1⟩ : ∃ a b c, st.addDup B = (a, b, c) := ⟨_, _, _, rfl⟩
  rw [hd1] at hsat ⊢; dsimp only at hsat ⊢
  have hdup1_ext := addDup_extends st1 (u1.getD i (0, 0) :: v1)
  obtain ⟨st2, u2, v2, hd2⟩ : ∃ a b c, st1.addDup (u1.getD i (0, 0) :: v1) = (a, b, c) := ⟨_, _, _, rfl⟩
  rw [hd2] at hsat hdup1_ext ⊢; dsimp only at hsat hdup1_ext ⊢
  set st3 : PatBuilder := {
    size := st2.size + 10
    facts := st2.facts ++ rawSeedFacts st2.size ++ rawSeedFacts (st2.size + 1) ++
      rawSeedFacts (st2.size + 2) ++
      rawOrbitFacts st2.size (st2.size + 1) (st2.size + 3) (st2.size + 4) (st2.size + 5) ++
      rawOrbitFacts (st2.size + 1) (st2.size + 2) (st2.size + 6) (st2.size + 7) (st2.size + 8) ++
      [(.sum (st2.size + 6) (st2.size + 3) (st2.size + 9), true)]
    sig := st2.sig ++ [(st2.size + 3, st2.size + 4), (st2.size + 6, st2.size + 7)]
    tau := st2.tau
  }
  have e3 : st2.Extends st3 := ⟨fun f hf => by simp [st3, hf], fun p hp => by simp [st3, hp], fun p hp => hp⟩
  have e4 := allocMany_extends st3 B.length
  have hb3len := allocMany_length st3 B.length
  obtain ⟨st4, b3Bare, h4⟩ : ∃ a b, st3.allocMany B.length = (a, b) := ⟨_, _, rfl⟩
  rw [h4] at hsat e4 hb3len ⊢; dsimp only at hsat e4 hb3len ⊢
  have e4' := alloc_extends st4
  obtain ⟨st4', zEq, h4'⟩ : ∃ a b, st4.alloc = (a, b) := ⟨_, _, rfl⟩
  rw [h4'] at hsat e4' ⊢; dsimp only at hsat e4' ⊢
  set st5 : PatBuilder := {
    st4' with
    sig := st4'.sig ++ [(b3Bare.getD r' 0, zEq)]
    tau := st4'.tau ++ [((u2.getD 0 (0, 0)).2, st2.size + 3), ((u2.getD (j + 1) (0, 0)).2, st2.size + 6)] ++
      (v2.tail.map Prod.snd).zip b3Bare ++ [(st2.size + 9, zEq)]
  }
  have e5 : st4'.Extends st5 :=
    ⟨fun f hf => hf, fun p hp => by simp [st5, hp], fun p hp => by simp [st5, hp]⟩
  have e6 := addSigOrbits_extends st5 B.length
  have hB4len := addSigOrbits_length st5 B.length
  obtain ⟨st6, B4, h6⟩ : ∃ a b, st5.addSigOrbits B.length = (a, b) := ⟨_, _, rfl⟩
  rw [h6] at hsat e6 hB4len ⊢; dsimp only at hsat e6 hB4len ⊢
  have e7 : st6.Extends {
    st6 with
    tau := st6.tau ++ b3Bare.zip (B4.map Prod.snd)
  } := ⟨fun f hf => hf, fun p hp => hp, fun p hp => by simp [hp]⟩
  have hsat6 : RawSat r h σ τ x st6 := rawSat_of_extends r h e7 hsat
  have hsat5 : RawSat r h σ τ x st5 := rawSat_of_extends r h e6 hsat6
  have hsat4' : RawSat r h σ τ x st4' := rawSat_of_extends r h e5 hsat5
  have hsat4 : RawSat r h σ τ x st4 := rawSat_of_extends r h e4' hsat4'
  have hsat3 : RawSat r h σ τ x st3 := rawSat_of_extends r h e4 hsat4
  have hsat2 : RawSat r h σ τ x st2 := rawSat_of_extends r h e3 hsat3
  have hsat1 : RawSat r h σ τ x st1 := rawSat_of_extends r h hdup1_ext hsat2
  -- 1. Banks from the two addDup calls
  have hdup1 := addDup_sound r h hB (by rw [hd1]; exact hsat1)
  rw [hd1] at hdup1; dsimp only at hdup1
  obtain ⟨hu1, hv1⟩ := hdup1
  have hB1 : BankVal r h σ x (u1.getD i (0, 0) :: v1) (vs[i]'(hB.len ▸ hi) :: vs) := by
    refine ⟨by simp [hv1.len], fun k hk => ?_⟩
    cases k with
    | zero =>
      have hui : i < u1.length := by rw [hu1.len, ← hB.len]; exact hi
      simp only [List.getElem_cons_zero, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hui, Option.getD_some]
      exact hu1.at_idx i hui
    | succ k' =>
      simpa using hv1.at_idx k' (by simpa using hk)
  have hdup2 := addDup_sound r h hB1 (by rw [hd2]; exact hsat2)
  rw [hd2] at hdup2; dsimp only at hdup2
  obtain ⟨hu2, hv2⟩ := hdup2
  have hw1 : OrbVal r h σ x (u2.getD 0 (0, 0)) (vs[i]'(hB.len ▸ hi)) := by
    have h0 : 0 < u2.length := by rw [hu2.len]; simp
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
    simpa using hu2.at_idx 0 h0
  have hw2 : OrbVal r h σ x (u2.getD (j + 1) (0, 0)) (vs[j]'(hB.len ▸ hj)) := by
    have hj1 : j + 1 < u2.length := by rw [hu2.len]; simp; have := hB.len; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]
    simpa using hu2.at_idx (j + 1) hj1
  have hB2 : BankVal r h σ x v2.tail vs := by
    refine ⟨by rw [List.length_tail, hv2.len]; simp, fun k hk => ?_⟩
    have hk' : k + 1 < v2.length := by
      rw [hv2.len]; simp; rw [List.length_tail, hv2.len] at hk; simp at hk; omega
    have htail : v2.tail[k] = v2[k + 1] := List.getElem_tail hk
    rw [htail]
    simpa using hv2.at_idx (k + 1) hk'
  -- 2. Orbits y1 (sa → sm) and y2 (sm → sc) and sum w3 = y2 + y1
  obtain ⟨sa, hsa⟩ := rawSat_seed r h hsat3 (p := st2.size) (fun f hf => by simp [st3, hf])
  obtain ⟨sm, hsm⟩ := rawSat_seed r h hsat3 (p := st2.size + 1) (fun f hf => by simp [st3, hf])
  obtain ⟨sc, hsc⟩ := rawSat_seed r h hsat3 (p := st2.size + 2) (fun f hf => by simp [st3, hf])
  have hsig1 : (plus r h).ext hsat.hσ (x (st2.size + 3)) = x (st2.size + 4) :=
    hsat3.sig_ok (st2.size + 3, st2.size + 4) (by simp [st3])
  have hsig2 : (plus r h).ext hsat.hσ (x (st2.size + 6)) = x (st2.size + 7) :=
    hsat3.sig_ok (st2.size + 6, st2.size + 7) (by simp [st3])
  obtain ⟨k1, hk1, hy1, hsm_eq, hsa_lt⟩ := rawSat_orbit r h hsat3
    (a := st2.size) (b := st2.size + 1) (px := st2.size + 3) (py := st2.size + 4) (pw := st2.size + 5)
    (fun f hf => by simp [st3, hf]) hsa hsm hsat.hσ hsig1
  obtain ⟨k2, hk2, hy2, _, hsm_lt⟩ := rawSat_orbit r h hsat3
    (a := st2.size + 1) (b := st2.size + 2) (px := st2.size + 6) (py := st2.size + 7) (pw := st2.size + 8)
    (fun f hf => by simp [st3, hf]) hsm hsc hsat.hσ hsig2
  have hτ_w1 : (plus r h).ext hsat.hτ (x (u2.getD 0 (0, 0)).2) = x (st2.size + 3) :=
    hsat5.tau_ok ((u2.getD 0 (0, 0)).2, st2.size + 3) (by simp [st5])
  have hτ_w2 : (plus r h).ext hsat.hτ (x (u2.getD (j + 1) (0, 0)).2) = x (st2.size + 6) :=
    hsat5.tau_ok ((u2.getD (j + 1) (0, 0)).2, st2.size + 6) (by simp [st5])
  have hk1_eq : vs[i]'(hB.len ▸ hi) = k1 := by
    obtain ⟨L1, hn1, hx1, hl1⟩ := orbVal_nrm_len r h hsat.hσ hw1
    have e := ext_length_eq_pt r h hsat.hτ hx1 hy1 hτ_w1
    rw [hn1, hl1, orbitList_nrm hsat.hσ hsa_lt, orbitList_length] at e
    exact e
  have hk2_eq : vs[j]'(hB.len ▸ hj) = k2 := by
    obtain ⟨L2, hn2, hx2, hl2⟩ := orbVal_nrm_len r h hsat.hσ hw2
    have e := ext_length_eq_pt r h hsat.hτ hx2 hy2 hτ_w2
    rw [hn2, hl2, orbitList_nrm hsat.hσ hsm_lt, orbitList_length] at e
    exact e
  have hw3 : x (st2.size + 9) = pt r h (orbitList σ sa (k1 + k2)) := by
    have hsum : iadd r h (x (st2.size + 6)) (x (st2.size + 3)) = x (st2.size + 9) :=
      (hsat3.facts_ok (.sum (st2.size + 6) (st2.size + 3) (st2.size + 9), true) (by simp [st3])).mpr rfl
    rw [← hsum, hy2, hy1, hsm_eq, iadd_pt, orbitList_append]
  -- 3. Bank B4 preserves vs via B2 → b3Bare → B4
  obtain ⟨vs4, _, hB4raw⟩ := addSigOrbits_sound r h st5 B.length (by rw [h6]; exact hsat6)
  rw [h6] at hB4raw; dsimp only at hB4raw
  have hB4 : BankVal r h σ x B4 vs := by
    refine ⟨by rw [hB4len, hB.len], fun k hk => ?_⟩
    have hkB2 : k < v2.tail.length := by rw [hB2.len, ← hB.len, ← hB4len]; exact hk
    have hkb3 : k < b3Bare.length := by omega
    have hτ1 : (plus r h).ext hsat.hτ (x v2.tail[k].2) = x b3Bare[k] :=
      hsat5.tau_ok (v2.tail[k].2, b3Bare[k]) (by
        have hm := mem_zip_map_snd_left hkB2 hkb3
        simp only [st5, List.mem_append]
        exact Or.inl (Or.inr hm))
    have hτ2 : (plus r h).ext hsat.hτ (x b3Bare[k]) = x B4[k].2 :=
      hsat.tau_ok (b3Bare[k], B4[k].2) (by
        have hm := mem_zip_map_snd_right hkb3 hk
        simp only [List.mem_append]
        exact Or.inr hm)
    have heq := orbVal_val_eq_of_two_ext r h hsat.hσ hsat.hτ hsat.hτ
      (hB2.at_idx k hkB2) (hB4raw.at_idx k hk) hτ1 hτ2
    simpa [heq] using hB4raw.at_idx k hk
  -- 4. Equality w3 → zEq (via τ) and B2[r'] → b3Bare[r'] (via τ) → zEq (via σ)
  refine ⟨?_, hB4⟩
  have hkr'B2 : r' < v2.tail.length := by rw [hB2.len, ← hB.len]; exact hr'
  have hkr'3 : r' < b3Bare.length := by omega
  have hτ_w3 : (plus r h).ext hsat.hτ (x (st2.size + 9)) = x zEq :=
    hsat5.tau_ok (st2.size + 9, zEq) (by simp [st5])
  have hτ_r : (plus r h).ext hsat.hτ (x v2.tail[r'].2) = x b3Bare[r'] :=
    hsat5.tau_ok (v2.tail[r'].2, b3Bare[r']) (by
      have hm := mem_zip_map_snd_left hkr'B2 hkr'3
      simp only [st5, List.mem_append]
      exact Or.inl (Or.inr hm))
  have hσ_r : (plus r h).ext hsat.hσ (x b3Bare[r']) = x zEq := by
    have hget : b3Bare.getD r' 0 = b3Bare[r'] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkr'3]
    rw [← hget]
    exact hsat5.sig_ok (b3Bare.getD r' 0, zEq) (by simp [st5])
  obtain ⟨Lr, hnr, hxr, hlr⟩ := orbVal_nrm_len r h hsat.hσ (hB2.at_idx r' hkr'B2)
  obtain ⟨Lb3, hxb3⟩ := all_named r h (x b3Bare[r'])
  obtain ⟨Lz, hxz⟩ := all_named r h (x zEq)
  have e1 := ext_length_eq_pt r h hsat.hτ hw3 hxz.symm hτ_w3
  have e2 := ext_length_eq_pt r h hsat.hτ hxr hxb3.symm hτ_r
  have e3 := ext_length_eq_pt r h hsat.hσ hxb3.symm hxz.symm hσ_r
  rw [orbitList_nrm hsat.hσ hsa_lt, orbitList_length] at e1
  rw [hnr, hlr] at e2
  omega

private theorem addEqMul_extends (st : PatBuilder) (B : List Orb) (i j r' : ℕ) :
    st.Extends (st.addEqMul B i j r').1 := by
  dsimp only [PatBuilder.addEqMul]
  have e1 := addDup_extends st B
  rcases hd1 : st.addDup B with ⟨st1, u1, v1⟩
  rw [hd1] at e1; dsimp only at e1
  have e2 := addDup_extends st1 (u1.getD j (0, 0) :: v1)
  rcases hd2 : st1.addDup (u1.getD j (0, 0) :: v1) with ⟨st2, u2, v2⟩
  rw [hd2] at e2; dsimp only at e2
  have e3 := alloc_extends st2
  rcases h3 : st2.alloc with ⟨st3, z⟩
  rw [h3] at e3; dsimp only at e3
  have e4 := allocMany_extends st3 B.length
  rcases h4 : st3.allocMany B.length with ⟨st4, b1Bare⟩
  rw [h4] at e4; dsimp only at e4
  have e5 := allocMany_extends st4 B.length
  rcases h5 : st4.allocMany B.length with ⟨st5, b2Bare⟩
  rw [h5] at e5; dsimp only at e5
  set st6 : PatBuilder := {
    size := st5.size + 13
    facts := st5.facts ++ rawSeedFacts st5.size ++ rawSeedFacts (st5.size + 1) ++
      rawSeedFacts (st5.size + 2) ++
      rawOrbitFacts st5.size (st5.size + 2) (st5.size + 9) (st5.size + 10) (st5.size + 11) ++
      [(.lt (st5.size + 3) (st5.size + 1), true), (.lt (st5.size + 6) (st5.size + 2), true),
       (.sum (st5.size + 5) (st5.size + 2) (st5.size + 4), true),
       (.sum (st5.size + 4) (st5.size + 6) (st5.size + 8), true),
       (.sum (st5.size + 7) (st5.size + 3) (st5.size + 8), true)]
    sig := st5.sig
    tau := st5.tau
  }
  have e6 : st5.Extends st6 := ⟨fun f hf => by simp [st6, hf], fun p hp => hp, fun p hp => hp⟩
  have e7 := allocMany_extends st6 B.length
  rcases h7 : st6.allocMany B.length with ⟨st7, b3Bare⟩
  rw [h7] at e7; dsimp only at e7
  have e8 := alloc_extends st7
  rcases h8 : st7.alloc with ⟨st8, zEq⟩
  rw [h8] at e8; dsimp only at e8
  set st9 : PatBuilder := {
    st8 with
    sig := st8.sig ++ [(z, st5.size + 9)] ++ b1Bare.zip b2Bare ++ [(st5.size + 6, st5.size + 12), (b3Bare.getD r' 0, zEq)]
    tau := st8.tau ++ [((u2.getD 0 (0, 0)).2, z)] ++ (u2.tail.map Prod.snd).zip b1Bare ++
      [((v2.getD (i + 1) (0, 0)).1, st5.size), ((v2.getD (i + 1) (0, 0)).2, st5.size + 3),
       (st5.size, st5.size + 1), (st5.size + 9, st5.size + 10), (st5.size + 6, st5.size + 7)] ++
      b2Bare.zip b3Bare ++ [(st5.size + 12, zEq)]
  }
  have e9 : st8.Extends st9 :=
    ⟨fun f hf => hf, fun p hp => by simp [st9, hp], fun p hp => by simp [st9, hp]⟩
  have e10 := addSigOrbits_extends st9 B.length
  rcases h10 : st9.addSigOrbits B.length with ⟨st10, B4⟩
  rw [h10] at e10; dsimp only at e10
  have e11 : st10.Extends {
    st10 with
    tau := st10.tau ++ b3Bare.zip (B4.map Prod.snd)
  } := ⟨fun f hf => hf, fun p hp => hp, fun p hp => by simp [hp]⟩
  exact (((((((((e1.trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9).trans e10).trans e11

private theorem addEqMul_sound [WellFoundedLT I] {σ τ : I → I}
    {x : ℕ → (plus r h).Iter I} {st : PatBuilder} {B : List Orb} {vs : List ℕ} {i j r' : ℕ}
    (hB : BankVal r h σ x B vs) (hi : i < B.length) (hj : j < B.length) (hr' : r' < B.length)
    (hsat : RawSat r h σ τ x (st.addEqMul B i j r').1) :
    vs[i]'(hB.len ▸ hi) * vs[j]'(hB.len ▸ hj) = vs[r']'(hB.len ▸ hr') ∧
    BankVal r h σ x (st.addEqMul B i j r').2 vs := by
  dsimp only [PatBuilder.addEqMul] at hsat ⊢
  obtain ⟨st1, u1, v1, hd1⟩ : ∃ a b c, st.addDup B = (a, b, c) := ⟨_, _, _, rfl⟩
  rw [hd1] at hsat ⊢; dsimp only at hsat ⊢
  have hdup2_ext := addDup_extends st1 (u1.getD j (0, 0) :: v1)
  obtain ⟨st2, u2, v2, hd2⟩ : ∃ a b c, st1.addDup (u1.getD j (0, 0) :: v1) = (a, b, c) := ⟨_, _, _, rfl⟩
  rw [hd2] at hsat hdup2_ext ⊢; dsimp only at hsat hdup2_ext ⊢
  have e3 := alloc_extends st2
  obtain ⟨st3, z, h3⟩ : ∃ a b, st2.alloc = (a, b) := ⟨_, _, rfl⟩
  rw [h3] at hsat e3 ⊢; dsimp only at hsat e3 ⊢
  have e4 := allocMany_extends st3 B.length
  have hb1len := allocMany_length st3 B.length
  obtain ⟨st4, b1Bare, h4⟩ : ∃ a b, st3.allocMany B.length = (a, b) := ⟨_, _, rfl⟩
  rw [h4] at hsat e4 hb1len ⊢; dsimp only at hsat e4 hb1len ⊢
  have e5 := allocMany_extends st4 B.length
  have hb2len := allocMany_length st4 B.length
  obtain ⟨st5, b2Bare, h5⟩ : ∃ a b, st4.allocMany B.length = (a, b) := ⟨_, _, rfl⟩
  rw [h5] at hsat e5 hb2len ⊢; dsimp only at hsat e5 hb2len ⊢
  set a := st5.size
  set b := st5.size + 1
  set c := st5.size + 2
  set pA := st5.size + 3
  set pB := st5.size + 4
  set pX := st5.size + 5
  set pP := st5.size + 6
  set pPt := st5.size + 7
  set pW := st5.size + 8
  set pQ := st5.size + 9
  set pQt := st5.size + 10
  set pQw := st5.size + 11
  set pZP := st5.size + 12
  set st6 : PatBuilder := {
    size := st5.size + 13
    facts := st5.facts ++ rawSeedFacts a ++ rawSeedFacts b ++ rawSeedFacts c ++
      rawOrbitFacts a c pQ pQt pQw ++
      [(.lt pA b, true), (.lt pP c, true), (.sum pX c pB, true),
       (.sum pB pP pW, true), (.sum pPt pA pW, true)]
    sig := st5.sig
    tau := st5.tau
  }
  have e6 : st5.Extends st6 := ⟨fun f hf => by simp [st6, hf], fun p hp => hp, fun p hp => hp⟩
  have e7 := allocMany_extends st6 B.length
  have hb3len := allocMany_length st6 B.length
  obtain ⟨st7, b3Bare, h7⟩ : ∃ a b, st6.allocMany B.length = (a, b) := ⟨_, _, rfl⟩
  rw [h7] at hsat e7 hb3len ⊢; dsimp only at hsat e7 hb3len ⊢
  have e8 := alloc_extends st7
  obtain ⟨st8, zEq, h8⟩ : ∃ a b, st7.alloc = (a, b) := ⟨_, _, rfl⟩
  rw [h8] at hsat e8 ⊢; dsimp only at hsat e8 ⊢
  set st9 : PatBuilder := {
    st8 with
    sig := st8.sig ++ [(z, pQ)] ++ b1Bare.zip b2Bare ++ [(pP, pZP), (b3Bare.getD r' 0, zEq)]
    tau := st8.tau ++ [((u2.getD 0 (0, 0)).2, z)] ++ (u2.tail.map Prod.snd).zip b1Bare ++
      [((v2.getD (i + 1) (0, 0)).1, a), ((v2.getD (i + 1) (0, 0)).2, pA),
       (a, b), (pQ, pQt), (pP, pPt)] ++
      b2Bare.zip b3Bare ++ [(pZP, zEq)]
  }
  have e9 : st8.Extends st9 :=
    ⟨fun f hf => hf, fun p hp => by simp [st9, hp], fun p hp => by simp [st9, hp]⟩
  have e10 := addSigOrbits_extends st9 B.length
  have hB4len := addSigOrbits_length st9 B.length
  obtain ⟨st10, B4, h10⟩ : ∃ a b, st9.addSigOrbits B.length = (a, b) := ⟨_, _, rfl⟩
  rw [h10] at hsat e10 hB4len ⊢; dsimp only at hsat e10 hB4len ⊢
  have e11 : st10.Extends {
    st10 with
    tau := st10.tau ++ b3Bare.zip (B4.map Prod.snd)
  } := ⟨fun f hf => hf, fun p hp => hp, fun p hp => by simp [hp]⟩
  have hsat10 : RawSat r h σ τ x st10 := rawSat_of_extends r h e11 hsat
  have hsat9 : RawSat r h σ τ x st9 := rawSat_of_extends r h e10 hsat10
  have hsat8 : RawSat r h σ τ x st8 := rawSat_of_extends r h e9 hsat9
  have hsat7 : RawSat r h σ τ x st7 := rawSat_of_extends r h e8 hsat8
  have hsat6 : RawSat r h σ τ x st6 := rawSat_of_extends r h e7 hsat7
  have hsat5 : RawSat r h σ τ x st5 := rawSat_of_extends r h e6 hsat6
  have hsat2 : RawSat r h σ τ x st2 := rawSat_of_extends r h ((e3.trans e4).trans e5) hsat5
  have hsat1 : RawSat r h σ τ x st1 := rawSat_of_extends r h hdup2_ext hsat2
  -- 1. Banks from the two addDup calls
  have hdup1 := addDup_sound r h hB (by rw [hd1]; exact hsat1)
  rw [hd1] at hdup1; dsimp only at hdup1
  obtain ⟨hu1, hv1⟩ := hdup1
  have hB1 : BankVal r h σ x (u1.getD j (0, 0) :: v1) (vs[j]'(hB.len ▸ hj) :: vs) := by
    refine ⟨by simp [hv1.len], fun k hk => ?_⟩
    cases k with
    | zero =>
      have huj : j < u1.length := by rw [hu1.len, ← hB.len]; exact hj
      simp only [List.getElem_cons_zero, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem huj, Option.getD_some]
      exact hu1.at_idx j huj
    | succ k' =>
      simpa using hv1.at_idx k' (by simpa using hk)
  have hdup2 := addDup_sound r h hB1 (by rw [hd2]; exact hsat2)
  rw [hd2] at hdup2; dsimp only at hdup2
  obtain ⟨hu2, hv2⟩ := hdup2
  have hw2 : OrbVal r h σ x (u2.getD 0 (0, 0)) (vs[j]'(hB.len ▸ hj)) := by
    have h0 : 0 < u2.length := by rw [hu2.len]; simp
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
    simpa using hu2.at_idx 0 h0
  have hB0 : BankVal r h σ x u2.tail vs := by
    refine ⟨by rw [List.length_tail, hu2.len]; simp, fun k hk => ?_⟩
    have hk' : k + 1 < u2.length := by
      rw [hu2.len]; simp; rw [List.length_tail, hu2.len] at hk; simp at hk; omega
    have htail : u2.tail[k] = u2[k + 1] := List.getElem_tail hk
    rw [htail]
    simpa using hu2.at_idx (k + 1) hk'
  have hw1 : OrbVal r h σ x (v2.getD (i + 1) (0, 0)) (vs[i]'(hB.len ▸ hi)) := by
    have hi1 : i + 1 < v2.length := by rw [hv2.len]; simp; have := hB.len; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
    simpa using hv2.at_idx (i + 1) hi1
  -- 2. Seeds a, b, c and τ-orbit Q (sa → sc) of length m = vs[j]
  obtain ⟨sa, hsa⟩ := rawSat_seed r h hsat6 (p := a) (fun f hf => by simp [st6, hf])
  obtain ⟨sb, hsb⟩ := rawSat_seed r h hsat6 (p := b) (fun f hf => by simp [st6, hf])
  obtain ⟨sc, hsc⟩ := rawSat_seed r h hsat6 (p := c) (fun f hf => by simp [st6, hf])
  have hτ_Q : (plus r h).ext hsat.hτ (x pQ) = x pQt := hsat9.tau_ok (pQ, pQt) (by simp [st9])
  obtain ⟨m, hmpos, hpQ, hsc_eq, hsa_lt⟩ := rawSat_orbit r h hsat6
    (a := a) (b := c) (px := pQ) (py := pQt) (pw := pQw)
    (fun f hf => by simp [st6, hf]) hsa hsc hsat.hτ hτ_Q
  have hτ_w2z : (plus r h).ext hsat.hτ (x (u2.getD 0 (0, 0)).2) = x z :=
    hsat9.tau_ok ((u2.getD 0 (0, 0)).2, z) (by simp [st9])
  have hσ_zQ : (plus r h).ext hsat.hσ (x z) = x pQ :=
    hsat9.sig_ok (z, pQ) (by simp [st9])
  have hm_eq : vs[j]'(hB.len ▸ hj) = m := by
    obtain ⟨Lw2, hnw2, hxw2, hlw2⟩ := orbVal_nrm_len r h hsat.hσ hw2
    obtain ⟨Lz, hxz⟩ := all_named r h (x z)
    have e1 := ext_length_eq_pt r h hsat.hτ hxw2 hxz.symm hτ_w2z
    have e2 := ext_length_eq_pt r h hsat.hσ hxz.symm hpQ hσ_zQ
    rw [hnw2, hlw2] at e1
    rw [orbitList_nrm hsat.hτ hsa_lt, orbitList_length] at e2
    exact e1.trans e2
  -- 3. sb = τ sa
  have hsb_eq : sb = τ sa := by
    have hτ_ab : (plus r h).ext hsat.hτ (x a) = x b := hsat9.tau_ok (a, b) (by simp [st9])
    rw [hsa, hsb, ext_name r h hsat.hτ, pt_eq_iff r h] at hτ_ab
    have : [(some (τ sa), ([] : List ℕ))] = [(some sb, [])] := by
      simpa [nrm, put, nf, ren] using hτ_ab
    exact (Option.some.inj (Prod.mk.inj (List.cons.inj this).1).1).symm
  -- 4. pA = τ(w1.2) has normal form LA of length vs[i] with all letters ≥ sa
  obtain ⟨sw1, hvi_pos, hxw1_1, hxw1_2, hsw1_lt⟩ := hw1
  have hsa_w1 : τ sw1 = sa := by
    have hτ_1 : (plus r h).ext hsat.hτ (x (v2.getD (i + 1) (0, 0)).1) = x a :=
      hsat9.tau_ok ((v2.getD (i + 1) (0, 0)).1, a) (by simp [st9])
    rw [hxw1_1, hsa, ext_name r h hsat.hτ, pt_eq_iff r h] at hτ_1
    have : [(some (τ sw1), ([] : List ℕ))] = [(some sa, [])] := by
      simpa [nrm, put, nf, ren] using hτ_1
    exact Option.some.inj (Prod.mk.inj (List.cons.inj this).1).1
  set LA : Tm I := (orbitList σ sw1 (vs[i]'(hB.len ▸ hi))).map (ren τ)
  have hLA_nrm : nrm LA = LA := by
    rw [nrm_ren hsat.hτ, orbitList_nrm hsat.hσ hsw1_lt]
  have hLA_pt : x pA = pt r h LA := by
    have hτ_A : (plus r h).ext hsat.hτ (x (v2.getD (i + 1) (0, 0)).2) = x pA :=
      hsat9.tau_ok ((v2.getD (i + 1) (0, 0)).2, pA) (by simp [st9])
    rw [← hτ_A, hxw1_2, ext_name r h hsat.hτ]
  have hLA_len : LA.length = vs[i]'(hB.len ▸ hi) := by
    simp [LA, orbitList_length]
  have hLA_ne : LA ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    rw [hLA_len] at this
    simp only [List.length_nil] at this
    omega
  have hLA_lo : ∀ t ∈ LA, nlt t (some sa, ([] : List ℕ)) = false := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨t', _, rfl⟩ := orbitList_mem σ sw1 (vs[i]'(hB.len ▸ hi)) u hu
    rw [not_nlt_to_seed_iff]
    refine ⟨τ (σ^[t'] sw1), rfl, ?_⟩
    rw [← hsa_w1]
    exact hsat.hτ.monotone ((strictMono_iterate hsat.hσ hsw1_lt).monotone (Nat.zero_le t'))
  -- 5. Apply mul_gadget_sound to get (nrm LP).length = m * LA.length
  obtain ⟨LP0, hLP0⟩ := all_named r h (x pP)
  obtain ⟨LB0, hLB0⟩ := all_named r h (x pB)
  obtain ⟨LX0, hLX0⟩ := all_named r h (x pX)
  set LP := nrm LP0
  set LB := nrm LB0
  have hLP_pt : x pP = pt r h LP := by
    rw [← hLP0, pt_eq_iff r h]; exact (nrm_idem_tm LP0).symm
  have hLB_pt : x pB = pt r h LB := by
    rw [← hLB0, pt_eq_iff r h]; exact (nrm_idem_tm LB0).symm
  have hA_hi : pt r h LA < pt r h [(some sb, [])] := by
    rw [← hLA_pt, ← hsb]
    exact (hsat6.facts_ok (.lt pA b, true) (by simp [st6])).mpr rfl
  have hP_hi : pt r h LP < pt r h [(some sc, [])] := by
    rw [← hLP_pt, ← hsc]
    exact (hsat6.facts_ok (.lt pP c, true) (by simp [st6])).mpr rfl
  have hB_def : iadd r h (pt r h LX0) (pt r h [(some sc, [])]) = pt r h LB := by
    rw [hLX0, ← hsc, ← hLB_pt]
    exact (hsat6.facts_ok (.sum pX c pB, true) (by simp [st6])).mpr rfl
  have hBP_eq : iadd r h (pt r h LB) (pt r h LP) =
      iadd r h ((plus r h).ext hsat.hτ (pt r h LP)) (pt r h LA) := by
    have h1 : iadd r h (x pB) (x pP) = x pW :=
      (hsat6.facts_ok (.sum pB pP pW, true) (by simp [st6])).mpr rfl
    have h2 : iadd r h (x pPt) (x pA) = x pW :=
      (hsat6.facts_ok (.sum pPt pA pW, true) (by simp [st6])).mpr rfl
    have hτP : (plus r h).ext hsat.hτ (x pP) = x pPt :=
      hsat9.tau_ok (pP, pPt) (by simp [st9])
    rw [← hLB_pt, ← hLP_pt, ← hLA_pt, h1, ← h2, hτP]
  have hLP_len : LP.length = m * LA.length :=
    mul_gadget_sound r h hsat.hτ hmpos hsa_lt hsb_eq hsc_eq
      hLA_nrm (nrm_idem_tm LB0) (nrm_idem_tm LP0) hLA_ne hLA_lo hA_hi hB_def hP_hi hBP_eq
  -- 6. B4 preserves vs via B0 → b1Bare → b2Bare → b3Bare → B4
  obtain ⟨vs4, _, hB4raw⟩ := addSigOrbits_sound r h st9 B.length (by rw [h10]; exact hsat10)
  rw [h10] at hB4raw; dsimp only at hB4raw
  have hB4 : BankVal r h σ x B4 vs := by
    refine ⟨by rw [hB4len, hB.len], fun k hk => ?_⟩
    have hkB0 : k < u2.tail.length := by rw [hB0.len, ← hB.len, ← hB4len]; exact hk
    have hkb1 : k < b1Bare.length := by omega
    have hkb2 : k < b2Bare.length := by omega
    have hkb3 : k < b3Bare.length := by omega
    have e1 : (plus r h).ext hsat.hτ (x u2.tail[k].2) = x b1Bare[k] :=
      hsat9.tau_ok (u2.tail[k].2, b1Bare[k]) (by
        have hm := mem_zip_map_snd_left hkB0 hkb1
        simp only [st9, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm))))
    have e2 : (plus r h).ext hsat.hσ (x b1Bare[k]) = x b2Bare[k] :=
      hsat9.sig_ok (b1Bare[k], b2Bare[k]) (by
        have hm := mem_zip_getElem hkb1 hkb2
        simp only [st9, List.mem_append]
        exact Or.inl (Or.inr hm))
    have e3 : (plus r h).ext hsat.hτ (x b2Bare[k]) = x b3Bare[k] :=
      hsat9.tau_ok (b2Bare[k], b3Bare[k]) (by
        have hm := mem_zip_getElem hkb2 hkb3
        simp only [st9, List.mem_append]
        exact Or.inl (Or.inr hm))
    have e4 : (plus r h).ext hsat.hτ (x b3Bare[k]) = x B4[k].2 :=
      hsat.tau_ok (b3Bare[k], B4[k].2) (by
        have hm := mem_zip_map_snd_right hkb3 hk
        simp only [List.mem_append]
        exact Or.inr hm)
    obtain ⟨L0, hn0, hx0, hl0⟩ := orbVal_nrm_len r h hsat.hσ (hB0.at_idx k hkB0)
    obtain ⟨L4, hn4, hx4, hl4⟩ := orbVal_nrm_len r h hsat.hσ (hB4raw.at_idx k hk)
    obtain ⟨Lb1, hxb1⟩ := all_named r h (x b1Bare[k])
    obtain ⟨Lb2, hxb2⟩ := all_named r h (x b2Bare[k])
    obtain ⟨Lb3, hxb3⟩ := all_named r h (x b3Bare[k])
    have q1 := ext_length_eq_pt r h hsat.hτ hx0 hxb1.symm e1
    have q2 := ext_length_eq_pt r h hsat.hσ hxb1.symm hxb2.symm e2
    have q3 := ext_length_eq_pt r h hsat.hτ hxb2.symm hxb3.symm e3
    have q4 := ext_length_eq_pt r h hsat.hτ hxb3.symm hx4 e4
    rw [hn0, hl0] at q1; rw [hn4, hl4] at q4
    have heq : vs4[k]'(hB4raw.len ▸ hk) = vs[k]'(hB.len ▸ (by omega)) :=
      (q1.trans (q2.trans (q3.trans q4))).symm
    simpa [heq] using hB4raw.at_idx k hk
  -- 7. Rendezvous at zEq: pP →σ pZP →τ zEq and B0[r'] →τ b1Bare[r'] →σ b2Bare[r'] →τ b3Bare[r'] →σ zEq
  refine ⟨?_, hB4⟩
  have hkr'B0 : r' < u2.tail.length := by rw [hB0.len, ← hB.len]; exact hr'
  have hkr'1 : r' < b1Bare.length := by omega
  have hkr'2 : r' < b2Bare.length := by omega
  have hkr'3 : r' < b3Bare.length := by omega
  obtain ⟨L0r, hn0r, hx0r, hl0r⟩ := orbVal_nrm_len r h hsat.hσ (hB0.at_idx r' hkr'B0)
  obtain ⟨Lb1, hxb1⟩ := all_named r h (x b1Bare[r'])
  obtain ⟨Lb2, hxb2⟩ := all_named r h (x b2Bare[r'])
  obtain ⟨Lb3, hxb3⟩ := all_named r h (x b3Bare[r'])
  obtain ⟨LZP, hxZP⟩ := all_named r h (x pZP)
  obtain ⟨Lz, hxz⟩ := all_named r h (x zEq)
  have r1 : (plus r h).ext hsat.hτ (x u2.tail[r'].2) = x b1Bare[r'] :=
    hsat9.tau_ok (u2.tail[r'].2, b1Bare[r']) (by
      have hm := mem_zip_map_snd_left hkr'B0 hkr'1
      simp only [st9, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inr hm))))
  have r2 : (plus r h).ext hsat.hσ (x b1Bare[r']) = x b2Bare[r'] :=
    hsat9.sig_ok (b1Bare[r'], b2Bare[r']) (by
      have hm := mem_zip_getElem hkr'1 hkr'2
      simp only [st9, List.mem_append]
      exact Or.inl (Or.inr hm))
  have r3 : (plus r h).ext hsat.hτ (x b2Bare[r']) = x b3Bare[r'] :=
    hsat9.tau_ok (b2Bare[r'], b3Bare[r']) (by
      have hm := mem_zip_getElem hkr'2 hkr'3
      simp only [st9, List.mem_append]
      exact Or.inl (Or.inr hm))
  have r4 : (plus r h).ext hsat.hσ (x b3Bare[r']) = x zEq := by
    have hget : b3Bare.getD r' 0 = b3Bare[r'] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkr'3]
    rw [← hget]
    exact hsat9.sig_ok (b3Bare.getD r' 0, zEq) (by simp [st9])
  have p1 := ext_length_eq_pt r h hsat.hσ hLP_pt hxZP.symm (hsat9.sig_ok (pP, pZP) (by simp [st9]))
  have p2 := ext_length_eq_pt r h hsat.hτ hxZP.symm hxz.symm (hsat9.tau_ok (pZP, zEq) (by simp [st9]))
  have q1 := ext_length_eq_pt r h hsat.hτ hx0r hxb1.symm r1
  have q2 := ext_length_eq_pt r h hsat.hσ hxb1.symm hxb2.symm r2
  have q3 := ext_length_eq_pt r h hsat.hτ hxb2.symm hxb3.symm r3
  have q4 := ext_length_eq_pt r h hsat.hσ hxb3.symm hxz.symm r4
  rw [nrm_idem_tm LP0] at p1
  rw [hn0r, hl0r] at q1
  have heq : LP.length = vs[r']'(hB.len ▸ hr') := (p1.trans p2).trans (q1.trans (q2.trans (q3.trans q4))).symm
  rw [← heq, hLP_len, hLA_len, ← hm_eq, Nat.mul_comm]

private theorem addEqs_extends {V : ℕ} (st : PatBuilder) (B : List Orb) :
    ∀ es : List (DiophEq V), st.Extends (st.addEqs B es).1
  | [] => PatBuilder.Extends.refl st
  | e :: rest => by
    simp only [PatBuilder.addEqs]
    have hstep : st.Extends (match e with
      | .one i => st.addEqOne B i.val
      | .add i j k => st.addEqAdd B i.val j.val k.val
      | .mul i j k => st.addEqMul B i.val j.val k.val).1 := by
      cases e with
      | one i => exact addEqOne_extends st B i.val
      | add i j k => exact addEqAdd_extends st B i.val j.val k.val
      | mul i j k => exact addEqMul_extends st B i.val j.val k.val
    exact hstep.trans (addEqs_extends _ _ rest)

private theorem addEqs_sound [WellFoundedLT I] {V : ℕ} {σ τ : I → I}
    {x : ℕ → (plus r h).Iter I} :
    ∀ (es : List (DiophEq V)) (st : PatBuilder) (B : List Orb) (vs : List ℕ)
      (hBV : B.length = V) (hvsV : vs.length = V),
      BankVal r h σ x B vs →
      RawSat r h σ τ x (st.addEqs B es).1 →
      ∀ e ∈ es, e.Holds (fun i : Fin V => vs[i.val]'(hvsV ▸ i.isLt))
  | [], _, _, _, _, _, _, _, _, he => absurd he List.not_mem_nil
  | e :: rest, st, B, vs, hBV, hvsV, hB, hsat, e', he' => by
    simp only [PatBuilder.addEqs] at hsat
    rcases List.mem_cons.mp he' with heq | hrest
    · subst heq
      cases e' with
      | one i =>
        have hsat1 := rawSat_of_extends r h (addEqs_extends _ _ rest) hsat
        exact (addEqOne_sound r h hB (by omega) hsat1).1
      | add i j k =>
        have hsat1 := rawSat_of_extends r h (addEqs_extends _ _ rest) hsat
        exact (addEqAdd_sound r h hB (by omega) (by omega) (by omega) hsat1).1
      | mul i j k =>
        have hsat1 := rawSat_of_extends r h (addEqs_extends _ _ rest) hsat
        exact (addEqMul_sound r h hB (by omega) (by omega) (by omega) hsat1).1
    · cases e with
      | one i =>
        have hsat1 := rawSat_of_extends r h (addEqs_extends _ _ rest) hsat
        have hB1 := (addEqOne_sound r h hB (by omega) hsat1).2
        exact addEqs_sound rest _ _ vs (by rw [hB1.len, hvsV]) hvsV hB1 hsat e' hrest
      | add i j k =>
        have hsat1 := rawSat_of_extends r h (addEqs_extends _ _ rest) hsat
        have hB1 := (addEqAdd_sound r h hB (by omega) (by omega) (by omega) hsat1).2
        exact addEqs_sound rest _ _ vs (by rw [hB1.len, hvsV]) hvsV hB1 hsat e' hrest
      | mul i j k =>
        have hsat1 := rawSat_of_extends r h (addEqs_extends _ _ rest) hsat
        have hB1 := (addEqMul_sound r h hB (by omega) (by omega) (by omega) hsat1).2
        exact addEqs_sound rest _ _ vs (by rw [hB1.len, hvsV]) hvsV hB1 hsat e' hrest

/-- **Soundness**: any copy of `compile2Pat S` in `(plus r h).Iter I` (for any well-founded linear
order `I`) yields a positive-integer solution to `S`. -/
theorem compile2_sound [WellFoundedLT I] (S : DiophSys)
    {x : Fin (comp2Size S) → (plus r h).Iter I} (hx : JCop r h (compile2Pat S) x) :
    S.HasPosSol := by
  obtain ⟨σ, τ, hsat⟩ := jcop_to_rawSat r h (comp2Size_pos S) hx
  unfold buildSys at hsat
  set init0 : PatBuilder := ⟨1, [], [], []⟩
  set st0 := (init0.addSigOrbits S.vars).1
  set B0 := (init0.addSigOrbits S.vars).2
  have hB0len : B0.length = S.vars := addSigOrbits_length init0 S.vars
  have hsat0 : RawSat r h σ τ (fun a => x (toFin (comp2Size S) (comp2Size_pos S) a)) st0 :=
    rawSat_of_extends r h (addEqs_extends st0 B0 S.eqs) hsat
  obtain ⟨vs, hvslen, hB0⟩ := addSigOrbits_sound r h init0 S.vars hsat0
  refine ⟨fun i : Fin S.vars => vs[i.val]'(by omega), fun i => ?_, ?_⟩
  · have hiB : i.val < (init0.addSigOrbits S.vars).2.length := by
      have hlen : (init0.addSigOrbits S.vars).2.length = S.vars := hB0len
      have := i.isLt; omega
    obtain ⟨_, hpos, _, _, _⟩ := hB0.at_idx i.val hiB
    exact hpos
  · exact addEqs_sound r h S.eqs st0 B0 vs hB0len hvslen hB0 hsat

end Soundness

/-! ## Section 5: Completeness (`compile2_complete_nat`)

Given a positive-integer solution `v : Fin S.vars → ℕ` to `S`, we construct a `JCop` of
`compile2Pat S` in `(plus r h).Iter ℕ` using only two strictly monotone movers `σ, τ : ℕ → ℕ`.
The movers are built incrementally as `PairsOK` partial graphs (`sigPts`, `tauPts`) and
interpolated to total `StrictMono` functions at the end via `interp`. -/

section Completeness

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-! ### 5A. Well-formedness (`PatBuilder.WF`) and bridge `RawSat → JCop` -/

private theorem RawFx.WF.mono {f : RawFx} {n m : ℕ} (hf : f.WF n) (hnm : n ≤ m) : f.WF m := by
  cases f with
  | closed a => exact lt_of_lt_of_le hf hnm
  | one a => exact lt_of_lt_of_le hf hnm
  | lt a b => exact ⟨lt_of_lt_of_le hf.1 hnm, lt_of_lt_of_le hf.2 hnm⟩
  | ind a => exact lt_of_lt_of_le hf hnm
  | sum a b c => exact ⟨lt_of_lt_of_le hf.1 hnm, lt_of_lt_of_le hf.2.1 hnm, lt_of_lt_of_le hf.2.2 hnm⟩

private theorem rawSeedFacts_wf {a n : ℕ} (ha : a < n) :
    ∀ fb ∈ rawSeedFacts a, fb.1.WF n := by
  intro fb hfb
  simp only [rawSeedFacts, List.mem_cons, List.not_mem_nil, or_false] at hfb
  rcases hfb with rfl | rfl | rfl <;> exact ha

private theorem rawOrbitFacts_wf {a b px py pw n : ℕ}
    (ha : a < n) (hb : b < n) (hx : px < n) (hy : py < n) (hw : pw < n) :
    ∀ fb ∈ rawOrbitFacts a b px py pw, fb.1.WF n := by
  intro fb hfb
  simp only [rawOrbitFacts, List.mem_cons, List.not_mem_nil, or_false] at hfb
  rcases hfb with rfl | rfl | rfl | rfl
  · exact ⟨ha, hb⟩
  · exact ⟨hx, hb⟩
  · exact ⟨hb, hx, hw⟩
  · exact ⟨hy, ha, hw⟩

private theorem PatBuilder.WF.mono_facts {st : PatBuilder} (hwf : st.WF) {n : ℕ} (hn : st.size ≤ n) :
    ∀ fb ∈ st.facts, fb.1.WF n := fun fb hfb => (hwf.facts_wf fb hfb).mono hn

private theorem PatBuilder.WF.mono_sig {st : PatBuilder} (hwf : st.WF) {n : ℕ} (hn : st.size ≤ n) :
    ∀ p ∈ st.sig, p.1 < n ∧ p.2 < n := fun p hp =>
  ⟨lt_of_lt_of_le (hwf.sig_wf p hp).1 hn, lt_of_lt_of_le (hwf.sig_wf p hp).2 hn⟩

private theorem PatBuilder.WF.mono_tau {st : PatBuilder} (hwf : st.WF) {n : ℕ} (hn : st.size ≤ n) :
    ∀ p ∈ st.tau, p.1 < n ∧ p.2 < n := fun p hp =>
  ⟨lt_of_lt_of_le (hwf.tau_wf p hp).1 hn, lt_of_lt_of_le (hwf.tau_wf p hp).2 hn⟩

private theorem alloc_wf {st : PatBuilder} (hwf : st.WF) :
    (st.alloc).1.WF ∧ (st.alloc).2 < (st.alloc).1.size := by
  refine ⟨⟨hwf.mono_facts (by simp [PatBuilder.alloc]),
    hwf.mono_sig (by simp [PatBuilder.alloc]),
    hwf.mono_tau (by simp [PatBuilder.alloc])⟩, by simp [PatBuilder.alloc]⟩

private theorem allocMany_wf {st : PatBuilder} (hwf : st.WF) :
    ∀ k, (st.allocMany k).1.WF ∧ ∀ a ∈ (st.allocMany k).2, a < (st.allocMany k).1.size
  | 0 => ⟨hwf, by simp [PatBuilder.allocMany]⟩
  | k + 1 => by
    simp only [PatBuilder.allocMany]
    have h1 := alloc_wf hwf
    have h2 := allocMany_wf h1.1 k
    refine ⟨h2.1, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · have hsz : (st.alloc).1.size ≤ ((st.alloc).1.allocMany k).1.size := by
        rw [allocMany_size]; omega
      exact lt_of_lt_of_le h1.2 hsz
    · exact h2.2 a ha

private theorem addSigOrbit_wf {st : PatBuilder} (hwf : st.WF) :
    (st.addSigOrbit).1.WF ∧
      (st.addSigOrbit).2.1 < (st.addSigOrbit).1.size ∧
      (st.addSigOrbit).2.2 < (st.addSigOrbit).1.size := by
  unfold PatBuilder.addSigOrbit
  refine ⟨⟨?_, ?_, ?_⟩, by dsimp only; omega, by dsimp only; omega⟩
  · intro fb hfb
    dsimp only at hfb ⊢
    simp only [List.mem_append] at hfb
    rcases hfb with ((hfb | hfb) | hfb) | hfb
    · exact hwf.mono_facts (by omega) fb hfb
    · exact rawSeedFacts_wf (by omega) fb hfb
    · exact rawSeedFacts_wf (by omega) fb hfb
    · exact rawOrbitFacts_wf (by omega) (by omega) (by omega) (by omega) (by omega) fb hfb
  · intro p hp
    dsimp only at hp ⊢
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hwf.mono_sig (by omega) p hp
    · omega
  · dsimp only
    exact hwf.mono_tau (by omega)

private theorem addSigOrbits_wf {st : PatBuilder} (hwf : st.WF) :
    ∀ k, (st.addSigOrbits k).1.WF ∧
      ∀ o ∈ (st.addSigOrbits k).2, o.1 < (st.addSigOrbits k).1.size ∧ o.2 < (st.addSigOrbits k).1.size
  | 0 => ⟨hwf, by simp [PatBuilder.addSigOrbits]⟩
  | k + 1 => by
    simp only [PatBuilder.addSigOrbits]
    have h1 := addSigOrbit_wf hwf
    have h2 := addSigOrbits_wf h1.1 k
    refine ⟨h2.1, fun o ho => ?_⟩
    rcases List.mem_cons.mp ho with rfl | ho
    · have hsz : (st.addSigOrbit).1.size ≤ ((st.addSigOrbit).1.addSigOrbits k).1.size := by
        rw [addSigOrbits_size]; omega
      exact ⟨lt_of_lt_of_le h1.2.1 hsz, lt_of_lt_of_le h1.2.2 hsz⟩
    · exact h2.2 o ho

private theorem zip_wf {xs ys : List ℕ} {n : ℕ}
    (hx : ∀ a ∈ xs, a < n) (hy : ∀ b ∈ ys, b < n) :
    ∀ p ∈ xs.zip ys, p.1 < n ∧ p.2 < n := by
  intro p hp
  exact ⟨hx p.1 (List.of_mem_zip hp).1, hy p.2 (List.of_mem_zip hp).2⟩

private theorem addDup_wf {st : PatBuilder} {B : List Orb}
    (hwf : st.WF) (hB : ∀ o ∈ B, o.1 < st.size ∧ o.2 < st.size) :
    (st.addDup B).1.WF ∧
      (∀ o ∈ (st.addDup B).2.1, o.1 < (st.addDup B).1.size ∧ o.2 < (st.addDup B).1.size) ∧
      (∀ o ∈ (st.addDup B).2.2, o.1 < (st.addDup B).1.size ∧ o.2 < (st.addDup B).1.size) := by
  dsimp only [PatBuilder.addDup]
  have h1 := allocMany_wf hwf B.length
  obtain ⟨st1, z1s, e1⟩ : ∃ a b, st.allocMany B.length = (a, b) := ⟨_, _, rfl⟩
  rw [e1] at h1 ⊢; dsimp only at h1 ⊢
  have h2 := allocMany_wf h1.1 B.length
  obtain ⟨st2, z2s, e2⟩ : ∃ a b, st1.allocMany B.length = (a, b) := ⟨_, _, rfl⟩
  rw [e2] at h2 ⊢; dsimp only at h2 ⊢
  have h3 := addSigOrbits_wf h2.1 B.length
  obtain ⟨st3, us, e3⟩ : ∃ a b, st2.addSigOrbits B.length = (a, b) := ⟨_, _, rfl⟩
  rw [e3] at h3 ⊢; dsimp only at h3 ⊢
  have h4 := addSigOrbits_wf h3.1 B.length
  obtain ⟨st4, vs, e4⟩ : ∃ a b, st3.addSigOrbits B.length = (a, b) := ⟨_, _, rfl⟩
  rw [e4] at h4 ⊢; dsimp only at h4 ⊢
  have hsz01 : st.size ≤ st1.size := by
    have := allocMany_size st B.length; rw [e1] at this; dsimp only at this; omega
  have hsz12 : st1.size ≤ st2.size := by
    have := allocMany_size st1 B.length; rw [e2] at this; dsimp only at this; omega
  have hsz23 : st2.size ≤ st3.size := by
    have := addSigOrbits_size st2 B.length; rw [e3] at this; dsimp only at this; omega
  have hsz34 : st3.size ≤ st4.size := by
    have := addSigOrbits_size st3 B.length; rw [e4] at this; dsimp only at this; omega
  have hz1 : ∀ a ∈ z1s, a < st4.size := fun a ha => lt_of_lt_of_le (h1.2 a ha) (by omega)
  have hz2 : ∀ a ∈ z2s, a < st4.size := fun a ha => lt_of_lt_of_le (h2.2 a ha) (by omega)
  have hu : ∀ o ∈ us, o.1 < st4.size ∧ o.2 < st4.size := fun o ho =>
    ⟨lt_of_lt_of_le (h3.2 o ho).1 hsz34, lt_of_lt_of_le (h3.2 o ho).2 hsz34⟩
  have hbx : ∀ a ∈ B.map Prod.snd, a < st4.size := by
    intro a ha; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ha
    exact lt_of_lt_of_le (hB o ho).2 (by omega)
  have hux : ∀ a ∈ us.map Prod.snd, a < st4.size := by
    intro a ha; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ha; exact (hu o ho).2
  have hvx : ∀ a ∈ vs.map Prod.snd, a < st4.size := by
    intro a ha; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ha; exact (h4.2 o ho).2
  refine ⟨⟨h4.1.facts_wf, ?_, ?_⟩, hu, h4.2⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h4.1.sig_wf p hp
    · exact zip_wf hz1 hz2 p hp
  · intro p hp
    simp only [List.mem_append] at hp
    rcases hp with ((hp | hp) | hp) | hp
    · exact h4.1.tau_wf p hp
    · exact zip_wf hbx hz1 p hp
    · exact zip_wf hz1 hux p hp
    · exact zip_wf hz2 hvx p hp

private theorem getD_orb_wf {B : List Orb} {n i : ℕ} (hn : 0 < n)
    (hB : ∀ o ∈ B, o.1 < n ∧ o.2 < n) :
    (B.getD i (0, 0)).1 < n ∧ (B.getD i (0, 0)).2 < n := by
  rw [List.getD_eq_getElem?_getD]
  cases h : B[i]? with
  | none => exact ⟨hn, hn⟩
  | some o => exact hB o (List.mem_of_getElem? h)

private theorem getD_nat_wf {xs : List ℕ} {n i : ℕ} (hn : 0 < n)
    (hxs : ∀ a ∈ xs, a < n) :
    xs.getD i 0 < n := by
  rw [List.getD_eq_getElem?_getD]
  cases h : xs[i]? with
  | none => exact hn
  | some a => exact hxs a (List.mem_of_getElem? h)

private theorem addEqOne_wf {st : PatBuilder} {B : List Orb} {i : ℕ}
    (hwf : st.WF) (hB : ∀ o ∈ B, o.1 < st.size ∧ o.2 < st.size) :
    (st.addEqOne B i).1.WF ∧
      ∀ o ∈ (st.addEqOne B i).2, o.1 < (st.addEqOne B i).1.size ∧ o.2 < (st.addEqOne B i).1.size := by
  unfold PatBuilder.addEqOne
  cases h : B[i]? with
  | none => exact ⟨hwf, hB⟩
  | some oi =>
    refine ⟨⟨?_, hwf.sig_wf, hwf.tau_wf⟩, hB⟩
    intro fb hfb
    rcases List.mem_append.mp hfb with hfb | hfb
    · exact hwf.facts_wf fb hfb
    · simp only [List.mem_singleton] at hfb
      subst hfb
      exact (hB oi (List.mem_of_getElem? h)).2

private theorem addEqAdd_wf {st : PatBuilder} {B : List Orb} {i j r' : ℕ}
    (hpos : 0 < st.size) (hwf : st.WF) (hB : ∀ o ∈ B, o.1 < st.size ∧ o.2 < st.size) :
    (st.addEqAdd B i j r').1.WF ∧
      ∀ o ∈ (st.addEqAdd B i j r').2, o.1 < (st.addEqAdd B i j r').1.size ∧ o.2 < (st.addEqAdd B i j r').1.size := by
  dsimp only [PatBuilder.addEqAdd]
  have h1 := addDup_wf hwf hB
  have hs1 := addDup_size_ge st B
  obtain ⟨st1, u1, v1, e1⟩ : ∃ a b c, st.addDup B = (a, b, c) := ⟨_, _, _, rfl⟩
  rw [e1] at h1 hs1 ⊢; dsimp only at h1 hs1 ⊢
  have hB1 : ∀ o ∈ u1.getD i (0, 0) :: v1, o.1 < st1.size ∧ o.2 < st1.size := by
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact getD_orb_wf (by omega) h1.2.1
    · exact h1.2.2 o ho
  have h2 := addDup_wf h1.1 hB1
  have hs2 := addDup_size_ge st1 (u1.getD i (0, 0) :: v1)
  obtain ⟨st2, u2, v2, e2⟩ : ∃ a b c, st1.addDup (u1.getD i (0, 0) :: v1) = (a, b, c) := ⟨_, _, _, rfl⟩
  rw [e2] at h2 hs2 ⊢; dsimp only at h2 hs2 ⊢
  set st3 : PatBuilder := {
    size := st2.size + 10
    facts := st2.facts ++ rawSeedFacts st2.size ++ rawSeedFacts (st2.size + 1) ++
      rawSeedFacts (st2.size + 2) ++
      rawOrbitFacts st2.size (st2.size + 1) (st2.size + 3) (st2.size + 4) (st2.size + 5) ++
      rawOrbitFacts (st2.size + 1) (st2.size + 2) (st2.size + 6) (st2.size + 7) (st2.size + 8) ++
      [(.sum (st2.size + 6) (st2.size + 3) (st2.size + 9), true)]
    sig := st2.sig ++ [(st2.size + 3, st2.size + 4), (st2.size + 6, st2.size + 7)]
    tau := st2.tau
  }
  have h3 : st3.WF := by
    refine ⟨?_, ?_, ?_⟩
    · intro fb hfb
      dsimp only [st3] at hfb ⊢
      simp only [List.mem_append, List.mem_singleton] at hfb
      rcases hfb with (((((hfb | hfb) | hfb) | hfb) | hfb) | hfb) | rfl
      · exact h2.1.mono_facts (by omega) fb hfb
      · exact rawSeedFacts_wf (by omega) fb hfb
      · exact rawSeedFacts_wf (by omega) fb hfb
      · exact rawSeedFacts_wf (by omega) fb hfb
      · exact rawOrbitFacts_wf (by omega) (by omega) (by omega) (by omega) (by omega) fb hfb
      · exact rawOrbitFacts_wf (by omega) (by omega) (by omega) (by omega) (by omega) fb hfb
      · exact ⟨by omega, by omega, by omega⟩
    · intro p hp
      dsimp only [st3] at hp ⊢
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | rfl | rfl
      · exact h2.1.mono_sig (by omega) p hp
      · omega
      · omega
    · dsimp only [st3]
      exact h2.1.mono_tau (by omega)
  have h4 := allocMany_wf h3 B.length
  have hs4 := allocMany_size st3 B.length
  obtain ⟨st4, b3Bare, e4⟩ : ∃ a b, st3.allocMany B.length = (a, b) := ⟨_, _, rfl⟩
  rw [e4] at h4 hs4 ⊢; dsimp only at h4 hs4 ⊢
  have h4' := alloc_wf h4.1
  have hs4' := alloc_size st4
  obtain ⟨st4', zEq, e4'⟩ : ∃ a b, st4.alloc = (a, b) := ⟨_, _, rfl⟩
  rw [e4'] at h4' hs4' ⊢; dsimp only at h4' hs4' ⊢
  have hst3sz : st3.size = st2.size + 10 := rfl
  have hb3_lt : ∀ a ∈ b3Bare, a < st4'.size := fun a ha => lt_of_lt_of_le (h4.2 a ha) (by omega)
  have hsz24' : st2.size + 10 ≤ st4'.size := by omega
  set st5 : PatBuilder := {
    st4' with
    sig := st4'.sig ++ [(b3Bare.getD r' 0, zEq)]
    tau := st4'.tau ++ [((u2.getD 0 (0, 0)).2, st2.size + 3), ((u2.getD (j + 1) (0, 0)).2, st2.size + 6)] ++
      (v2.tail.map Prod.snd).zip b3Bare ++ [(st2.size + 9, zEq)]
  }
  have h5 : st5.WF := by
    refine ⟨h4'.1.facts_wf, ?_, ?_⟩
    · intro p hp
      dsimp only [st5] at hp ⊢
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact h4'.1.sig_wf p hp
      · exact ⟨getD_nat_wf (by omega) hb3_lt, h4'.2⟩
    · intro p hp
      dsimp only [st5] at hp ⊢
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ((hp | rfl | rfl) | hp) | rfl
      · exact h4'.1.tau_wf p hp
      · exact ⟨lt_of_lt_of_le (getD_orb_wf (by omega) h2.2.1).2 (by omega), by omega⟩
      · exact ⟨lt_of_lt_of_le (getD_orb_wf (by omega) h2.2.1).2 (by omega), by omega⟩
      · refine zip_wf (fun a ha => ?_) hb3_lt p hp
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ha
        exact lt_of_lt_of_le (h2.2.2 o (List.mem_of_mem_tail ho)).2 (by omega)
      · exact ⟨by omega, h4'.2⟩
  have h6 := addSigOrbits_wf h5 B.length
  have hs6 := addSigOrbits_size st5 B.length
  obtain ⟨st6, B4, e6⟩ : ∃ a b, st5.addSigOrbits B.length = (a, b) := ⟨_, _, rfl⟩
  rw [e6] at h6 hs6 ⊢; dsimp only at h6 hs6 ⊢
  have hst5sz : st5.size = st4'.size := rfl
  refine ⟨⟨h6.1.facts_wf, h6.1.sig_wf, ?_⟩, h6.2⟩
  intro p hp
  dsimp only at hp ⊢
  rcases List.mem_append.mp hp with hp | hp
  · exact h6.1.tau_wf p hp
  · refine zip_wf (fun a ha => lt_of_lt_of_le (hb3_lt a ha) (by omega)) (fun a ha => ?_) p hp
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ha
    exact (h6.2 o ho).2

private theorem addEqMul_wf {st : PatBuilder} {B : List Orb} {i j r' : ℕ}
    (hpos : 0 < st.size) (hwf : st.WF) (hB : ∀ o ∈ B, o.1 < st.size ∧ o.2 < st.size) :
    (st.addEqMul B i j r').1.WF ∧
      ∀ o ∈ (st.addEqMul B i j r').2, o.1 < (st.addEqMul B i j r').1.size ∧ o.2 < (st.addEqMul B i j r').1.size := by
  dsimp only [PatBuilder.addEqMul]
  have h1 := addDup_wf hwf hB
  have hs1 := addDup_size_ge st B
  obtain ⟨st1, u1, v1, e1⟩ : ∃ a b c, st.addDup B = (a, b, c) := ⟨_, _, _, rfl⟩
  rw [e1] at h1 hs1 ⊢; dsimp only at h1 hs1 ⊢
  have hB1 : ∀ o ∈ u1.getD j (0, 0) :: v1, o.1 < st1.size ∧ o.2 < st1.size := by
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact getD_orb_wf (by omega) h1.2.1
    · exact h1.2.2 o ho
  have h2 := addDup_wf h1.1 hB1
  have hs2 := addDup_size_ge st1 (u1.getD j (0, 0) :: v1)
  obtain ⟨st2, u2, v2, e2⟩ : ∃ a b c, st1.addDup (u1.getD j (0, 0) :: v1) = (a, b, c) := ⟨_, _, _, rfl⟩
  rw [e2] at h2 hs2 ⊢; dsimp only at h2 hs2 ⊢
  have h3 := alloc_wf h2.1
  have hs3 := alloc_size st2
  obtain ⟨st3, z, e3⟩ : ∃ a b, st2.alloc = (a, b) := ⟨_, _, rfl⟩
  rw [e3] at h3 hs3 ⊢; dsimp only at h3 hs3 ⊢
  have h4 := allocMany_wf h3.1 B.length
  have hs4 := allocMany_size st3 B.length
  obtain ⟨st4, b1Bare, e4⟩ : ∃ a b, st3.allocMany B.length = (a, b) := ⟨_, _, rfl⟩
  rw [e4] at h4 hs4 ⊢; dsimp only at h4 hs4 ⊢
  have h5 := allocMany_wf h4.1 B.length
  have hs5 := allocMany_size st4 B.length
  obtain ⟨st5, b2Bare, e5⟩ : ∃ a b, st4.allocMany B.length = (a, b) := ⟨_, _, rfl⟩
  rw [e5] at h5 hs5 ⊢; dsimp only at h5 hs5 ⊢
  set st6 : PatBuilder := {
    size := st5.size + 13
    facts := st5.facts ++ rawSeedFacts st5.size ++ rawSeedFacts (st5.size + 1) ++
      rawSeedFacts (st5.size + 2) ++
      rawOrbitFacts st5.size (st5.size + 2) (st5.size + 9) (st5.size + 10) (st5.size + 11) ++
      [(.lt (st5.size + 3) (st5.size + 1), true), (.lt (st5.size + 6) (st5.size + 2), true),
       (.sum (st5.size + 5) (st5.size + 2) (st5.size + 4), true),
       (.sum (st5.size + 4) (st5.size + 6) (st5.size + 8), true),
       (.sum (st5.size + 7) (st5.size + 3) (st5.size + 8), true)]
    sig := st5.sig
    tau := st5.tau
  }
  have h6 : st6.WF := by
    refine ⟨?_, by dsimp only [st6]; exact h5.1.mono_sig (by omega),
      by dsimp only [st6]; exact h5.1.mono_tau (by omega)⟩
    intro fb hfb
    dsimp only [st6] at hfb ⊢
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfb
    rcases hfb with (((((hfb | hfb) | hfb) | hfb) | hfb) | rfl | rfl | rfl | rfl | rfl)
    · exact h5.1.mono_facts (by omega) fb hfb
    · exact rawSeedFacts_wf (by omega) fb hfb
    · exact rawSeedFacts_wf (by omega) fb hfb
    · exact rawSeedFacts_wf (by omega) fb hfb
    · exact rawOrbitFacts_wf (by omega) (by omega) (by omega) (by omega) (by omega) fb hfb
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega⟩
  have h7 := allocMany_wf h6 B.length
  have hs7 := allocMany_size st6 B.length
  obtain ⟨st7, b3Bare, e7⟩ : ∃ a b, st6.allocMany B.length = (a, b) := ⟨_, _, rfl⟩
  rw [e7] at h7 hs7 ⊢; dsimp only at h7 hs7 ⊢
  have h8 := alloc_wf h7.1
  have hs8 := alloc_size st7
  obtain ⟨st8, zEq, e8⟩ : ∃ a b, st7.alloc = (a, b) := ⟨_, _, rfl⟩
  rw [e8] at h8 hs8 ⊢; dsimp only at h8 hs8 ⊢
  have hst6sz : st6.size = st5.size + 13 := rfl
  have hb1_lt : ∀ a ∈ b1Bare, a < st8.size := fun a ha => lt_of_lt_of_le (h4.2 a ha) (by omega)
  have hb2_lt : ∀ a ∈ b2Bare, a < st8.size := fun a ha => lt_of_lt_of_le (h5.2 a ha) (by omega)
  have hb3_lt : ∀ a ∈ b3Bare, a < st8.size := fun a ha => lt_of_lt_of_le (h7.2 a ha) (by omega)
  have hz_lt : z < st8.size := lt_of_lt_of_le h3.2 (by omega)
  set st9 : PatBuilder := {
    st8 with
    sig := st8.sig ++ [(z, st5.size + 9)] ++ b1Bare.zip b2Bare ++ [(st5.size + 6, st5.size + 12), (b3Bare.getD r' 0, zEq)]
    tau := st8.tau ++ [((u2.getD 0 (0, 0)).2, z)] ++ (u2.tail.map Prod.snd).zip b1Bare ++
      [((v2.getD (i + 1) (0, 0)).1, st5.size), ((v2.getD (i + 1) (0, 0)).2, st5.size + 3),
       (st5.size, st5.size + 1), (st5.size + 9, st5.size + 10), (st5.size + 6, st5.size + 7)] ++
      b2Bare.zip b3Bare ++ [(st5.size + 12, zEq)]
  }
  have h9 : st9.WF := by
    refine ⟨h8.1.facts_wf, ?_, ?_⟩
    · intro p hp
      dsimp only [st9] at hp ⊢
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ((hp | rfl) | hp) | rfl | rfl
      · exact h8.1.sig_wf p hp
      · exact ⟨hz_lt, by omega⟩
      · exact zip_wf hb1_lt hb2_lt p hp
      · omega
      · exact ⟨getD_nat_wf (by omega) hb3_lt, h8.2⟩
    · intro p hp
      dsimp only [st9] at hp ⊢
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ((((hp | rfl) | hp) | rfl | rfl | rfl | rfl | rfl) | hp) | rfl
      · exact h8.1.tau_wf p hp
      · exact ⟨lt_of_lt_of_le (getD_orb_wf (by omega) h2.2.1).2 (by omega), hz_lt⟩
      · refine zip_wf (fun a ha => ?_) hb1_lt p hp
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ha
        exact lt_of_lt_of_le (h2.2.1 o (List.mem_of_mem_tail ho)).2 (by omega)
      · exact ⟨lt_of_lt_of_le (getD_orb_wf (by omega) h2.2.2).1 (by omega), by omega⟩
      · exact ⟨lt_of_lt_of_le (getD_orb_wf (by omega) h2.2.2).2 (by omega), by omega⟩
      · omega
      · omega
      · omega
      · exact zip_wf hb2_lt hb3_lt p hp
      · exact ⟨by omega, h8.2⟩
  have h10 := addSigOrbits_wf h9 B.length
  have hs10 := addSigOrbits_size st9 B.length
  obtain ⟨st10, B4, e10⟩ : ∃ a b, st9.addSigOrbits B.length = (a, b) := ⟨_, _, rfl⟩
  rw [e10] at h10 hs10 ⊢; dsimp only at h10 hs10 ⊢
  have hst9sz : st9.size = st8.size := rfl
  refine ⟨⟨h10.1.facts_wf, h10.1.sig_wf, ?_⟩, h10.2⟩
  intro p hp
  dsimp only at hp ⊢
  rcases List.mem_append.mp hp with hp | hp
  · exact h10.1.tau_wf p hp
  · refine zip_wf (fun a ha => lt_of_lt_of_le (hb3_lt a ha) (by omega)) (fun a ha => ?_) p hp
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ha
    exact (h10.2 o ho).2

private theorem addEqs_wf {V : ℕ} (es : List (DiophEq V)) {st : PatBuilder} {B : List Orb}
    (hpos : 0 < st.size) (hwf : st.WF) (hB : ∀ o ∈ B, o.1 < st.size ∧ o.2 < st.size) :
    (st.addEqs B es).1.WF := by
  induction es generalizing st B with
  | nil => exact hwf
  | cons e rest ih =>
    simp only [PatBuilder.addEqs]
    cases e with
    | one i =>
      have h1 := addEqOne_wf (i := i.val) hwf hB
      have hs1 := addEqOne_size_ge st B i.val
      exact ih (lt_of_lt_of_le hpos hs1) h1.1 h1.2
    | add i j k =>
      have h1 := addEqAdd_wf (i := i.val) (j := j.val) (r' := k.val) hpos hwf hB
      have hs1 := addEqAdd_size_ge st B i.val j.val k.val
      exact ih (lt_of_lt_of_le hpos hs1) h1.1 h1.2
    | mul i j k =>
      have h1 := addEqMul_wf (i := i.val) (j := j.val) (r' := k.val) hpos hwf hB
      have hs1 := addEqMul_size_ge st B i.val j.val k.val
      exact ih (lt_of_lt_of_le hpos hs1) h1.1 h1.2

private theorem buildSys_wf (S : DiophSys) : (buildSys S).WF := by
  unfold buildSys
  have h0 : (⟨1, [], [], []⟩ : PatBuilder).WF := ⟨by simp, by simp, by simp⟩
  have h1 := addSigOrbits_wf h0 S.vars
  have hs1 : 0 < ((⟨1, [], [], []⟩ : PatBuilder).addSigOrbits S.vars).1.size := by
    rw [addSigOrbits_size]; dsimp only; omega
  exact addEqs_wf S.eqs hs1 h1.1 h1.2

private theorem toFin_val_of_lt {n a : ℕ} (hpos : 0 < n) (ha : a < n) :
    (toFin n hpos a).val = a := by
  simp [toFin, ha]

private theorem rawSat_to_jcop {I : Type v} [LinearOrder I]
    {σ τ : I → I} {x : ℕ → (plus r h).Iter I} {st : PatBuilder}
    (hpos : 0 < st.size) (hwf : st.WF) (hsat : RawSat r h σ τ x st) :
    JCop r h (st.toJPat hpos) (fun i : Fin st.size => x i.val) := by
  refine ⟨?_, ?_⟩
  · intro fc hfc
    simp only [PatBuilder.toJPat, List.mem_map] at hfc
    obtain ⟨fb, hfb, rfl⟩ := hfc
    have hfx_wf := hwf.facts_wf fb hfb
    have hraw := hsat.facts_ok fb hfb
    cases hbf : fb.1 with
    | closed a =>
      rw [hbf] at hfx_wf hraw
      simpa [RawFx.toFx, RawFx.Holds, fholds, holds, toFin_val_of_lt hpos hfx_wf] using hraw
    | one a =>
      rw [hbf] at hfx_wf hraw
      simpa [RawFx.toFx, RawFx.Holds, fholds, holds, toFin_val_of_lt hpos hfx_wf] using hraw
    | lt a b =>
      rw [hbf] at hfx_wf hraw
      simpa [RawFx.toFx, RawFx.Holds, fholds, holds,
        toFin_val_of_lt hpos hfx_wf.1, toFin_val_of_lt hpos hfx_wf.2] using hraw
    | ind a =>
      rw [hbf] at hfx_wf hraw
      simpa [RawFx.toFx, RawFx.Holds, fholds, holds, toFin_val_of_lt hpos hfx_wf] using hraw
    | sum a b c =>
      rw [hbf] at hfx_wf hraw
      simpa [RawFx.toFx, RawFx.Holds, fholds, holds,
        toFin_val_of_lt hpos hfx_wf.1, toFin_val_of_lt hpos hfx_wf.2.1,
        toFin_val_of_lt hpos hfx_wf.2.2] using hraw
  · intro l hl
    simp only [PatBuilder.toJPat, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · refine ⟨σ, hsat.hσ, fun q hq => ?_⟩
      simp only [List.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      have hpw := hwf.sig_wf p hp
      simp only [toFin_val_of_lt hpos hpw.1, toFin_val_of_lt hpos hpw.2, iff_true]
      exact hsat.sig_ok p hp
    · refine ⟨τ, hsat.hτ, fun q hq => ?_⟩
      simp only [List.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      have hpw := hwf.tau_wf p hp
      simp only [toFin_val_of_lt hpos hpw.1, toFin_val_of_lt hpos hpw.2, iff_true]
      exact hsat.tau_ok p hp

/-! ### 5B. Pure-seed term helpers, `CState`, and `BankSpec` -/

private theorem seedsTm_lt_singleton {xs : List ℕ} {b : ℕ}
    (hxs : List.IsChain (· < ·) xs) (hlt : ∀ s ∈ xs, s < b) :
    pt r h (seedsTm xs) < pt r h (seedsTm [b]) := by
  rw [← cmp_iff r h]
  simp only [MainMeasSum.cmp, seedsTm_nrm hxs]
  have hbnrm : nrm (seedsTm [b]) = [(some b, ([] : List ℕ))] := by
    simp [seedsTm, nrm_singleton_seed]
  rw [hbnrm]
  cases hrev : xs.reverse with
  | nil =>
    simp only [seedsTm, hrev, List.map_nil]
    rfl
  | cons m rest =>
    have hm_mem : m ∈ xs := List.mem_reverse.mp (by rw [hrev]; simp)
    have hmb : m < b := hlt m hm_mem
    simp only [seedsTm, hrev, List.map_cons, ltG_cons, ltG_nil, Bool.false_eq_true, and_false,
      or_false]
    simp [nlt, MainMeasCalc.ltL, hmb]

private theorem seedsTm_sum {xs ys : List ℕ}
    (hxs : List.IsChain (· < ·) xs) (hys : List.IsChain (· < ·) ys)
    (hlt : ∀ a ∈ xs, ∀ b ∈ ys, a < b) :
    iadd r h (pt r h (seedsTm ys)) (pt r h (seedsTm xs)) = pt r h (seedsTm (xs ++ ys)) := by
  have hxy : List.IsChain (· < ·) (xs ++ ys) :=
    isChain_append_of_seam hxs hys fun a ha b hb =>
      hlt a (List.mem_of_getLast? ha) b (List.mem_of_head? hb)
  rw [iadd_pt, pt_eq_iff r h, seedsTm_nrm hxy]
  have hcat : seedsTm ys ++ seedsTm xs = seedsTm (xs ++ ys) := by
    simp [seedsTm, List.reverse_append, List.map_append]
  rw [hcat, seedsTm_nrm hxy]

private theorem seedsTm_rawSeedFacts {x : ℕ → (plus r h).Iter ℕ} {a s : ℕ}
    (ha : x a = pt r h (seedsTm [s])) :
    ∀ fb ∈ rawSeedFacts a, RawFx.Holds r h x fb.1 ↔ fb.2 = true := by
  intro fb hfb
  simp only [rawSeedFacts, List.mem_cons, List.not_mem_nil, or_false] at hfb
  rcases hfb with rfl | rfl | rfl
  · simp only [RawFx.Holds, ha, iff_true]
    exact (closed_iff r h _).mpr (Or.inr (Or.inr ⟨s, pt_seed r h s⟩))
  · simp only [RawFx.Holds, ha, iff_true]
    exact (ind_name r h [(some s, [])]).mpr (by simp [nrm_singleton_seed])
  · simp only [RawFx.Holds, ha, Bool.false_eq_true, iff_false]
    intro h1
    have h2 : pt r h [(some s, [])] = pt r h [(none, [])] := by simpa [seedsTm] using h1
    rw [pt_eq_iff r h] at h2
    simp [nrm, put, nf] at h2

private theorem apList_isChain {a d : ℕ} (hd : 0 < d) (k : ℕ) :
    List.IsChain (· < ·) (apList a d k) := by
  rw [List.isChain_iff_pairwise]
  unfold apList
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp fun {x y} hxy => by
    have : x * d < y * d := Nat.mul_lt_mul_of_pos_right hxy hd
    omega

private theorem apList_isChain_gap {a d : ℕ} (hd : 0 < d) (k : ℕ) :
    List.IsChain (fun x y => x < y ∧ y - x ≤ d) (apList a d k) := by
  suffices ∀ (start k : ℕ), List.IsChain (fun x y => x < y ∧ y - x ≤ d)
      ((List.range k).map (fun t => start + t * d)) by
    exact this a k
  intro start k
  induction k generalizing start with
  | zero => exact List.isChain_nil
  | succ k ih =>
    cases k with
    | zero => exact List.isChain_singleton _
    | succ k' =>
      have hr : (List.range (k' + 2)).map (fun t => start + t * d) =
          start :: (List.range (k' + 1)).map (fun t => (start + d) + t * d) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons (by simp) (List.map_congr_left fun t _ => ?_)
        simp only [Function.comp_apply, Nat.succ_mul]; omega
      rw [hr]
      have htail := ih (start + d)
      cases hne : (List.range (k' + 1)).map (fun t => (start + d) + t * d) with
      | nil => simp at hne
      | cons y ys =>
        have hy : y = start + d := by
          have := congrArg List.head? hne
          simp [List.range_succ_eq_map] at this
          exact this.symm
        rw [hne] at htail
        exact List.isChain_cons_cons.mpr ⟨⟨by omega, by omega⟩, htail⟩

private theorem apList_succ_right (a d k : ℕ) :
    apList a d (k + 1) = apList a d k ++ [a + k * d] := by
  simp [apList, List.range_succ]

private theorem apList_succ_left (a d k : ℕ) :
    apList a d (k + 1) = a :: apList (a + d) d k := by
  unfold apList
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg₂ List.cons (by simp) (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp_apply, Nat.succ_mul]; omega

private theorem mem_apList_iff {a d k s : ℕ} :
    s ∈ apList a d k ↔ ∃ t < k, s = a + t * d := by
  simp [apList, eq_comm]

private theorem seedsTm_rawOrbitFacts {x : ℕ → (plus r h).Iter ℕ}
    {pa pb px py pw a d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (ha : x pa = pt r h (seedsTm [a]))
    (hb : x pb = pt r h (seedsTm [a + k * d]))
    (hx : x px = pt r h (seedsTm (apList a d k)))
    (hy : x py = pt r h (seedsTm (apList (a + d) d k)))
    (hw : x pw = pt r h (seedsTm (apList a d (k + 1)))) :
    ∀ fb ∈ rawOrbitFacts pa pb px py pw, RawFx.Holds r h x fb.1 ↔ fb.2 = true := by
  intro fb hfb
  simp only [rawOrbitFacts, List.mem_cons, List.not_mem_nil, or_false] at hfb
  rcases hfb with rfl | rfl | rfl | rfl
  · simp only [RawFx.Holds, ha, hb, iff_true]
    refine seedsTm_lt_singleton r h (List.isChain_singleton a) fun s hs => ?_
    simp only [List.mem_singleton] at hs; subst hs
    have : 0 < k * d := Nat.mul_pos hk hd; omega
  · simp only [RawFx.Holds, hx, hb, iff_true]
    refine seedsTm_lt_singleton r h (apList_isChain hd k) fun s hs => ?_
    obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp hs
    have : t * d < k * d := Nat.mul_lt_mul_of_pos_right ht hd; omega
  · simp only [RawFx.Holds, hb, hx, hw, iff_true]
    have hsum := seedsTm_sum r h (xs := apList a d k) (ys := [a + k * d])
      (apList_isChain hd k) (List.isChain_singleton (a + k * d))
      fun s hs t ht => by
        obtain ⟨u, hu, rfl⟩ := mem_apList_iff.mp hs
        simp only [List.mem_singleton] at ht; subst ht
        have : u * d < k * d := Nat.mul_lt_mul_of_pos_right hu hd; omega
    rwa [← apList_succ_right] at hsum
  · simp only [RawFx.Holds, hy, ha, hw, iff_true]
    have hsum := seedsTm_sum r h (xs := [a]) (ys := apList (a + d) d k)
      (List.isChain_singleton a) (apList_isChain hd k)
      fun s hs t ht => by
        simp only [List.mem_singleton] at hs; subst hs
        obtain ⟨u, _, rfl⟩ := mem_apList_iff.mp ht; omega
    have hcons : [a] ++ apList (a + d) d k = apList a d (k + 1) := by
      simp [apList_succ_left]
    rwa [hcons] at hsum

/-- Incremental witness state for `PatBuilder` over `ℕ`. -/
structure CState (st : PatBuilder) where
  val : ℕ → List ℕ
  sigDom : ℕ
  dSig : ℕ
  sigPts : List (ℕ × ℕ)
  tauDom : ℕ
  dTau : ℕ
  tauPts : List (ℕ × ℕ)
  maxPos : ℕ
  hsigDom_pos : 0 < sigDom
  hdSig_pos : 0 < dSig
  hsigOK : PairsOK sigDom dSig sigPts
  htauDom_pos : 0 < tauDom
  hdTau_pos : 0 < dTau
  htauOK : PairsOK tauDom dTau tauPts
  hsigDom_le : sigDom ≤ maxPos
  htauDom_le : tauDom ≤ maxPos
  facts_ok : ∀ fb ∈ st.facts,
    RawFx.Holds r h (fun a => pt r h (seedsTm (val a))) fb.1 ↔ fb.2 = true
  sig_ok : ∀ p ∈ st.sig,
    ∀ f : ℕ → ℕ, (∀ q ∈ sigPts, f q.1 = q.2) → (val p.1).map f = val p.2
  tau_ok : ∀ p ∈ st.tau,
    ∀ f : ℕ → ℕ, (∀ q ∈ tauPts, f q.1 = q.2) → (val p.1).map f = val p.2

/-- Convert a completed `CState st` into a `RawSat` using `σ = interp sigPts` and `τ = interp tauPts`. -/
private theorem cstate_to_rawSat {st : PatBuilder} (cs : CState r h st) :
    RawSat r h (interp cs.sigPts) (interp cs.tauPts)
      (fun a => pt r h (seedsTm (cs.val a))) st where
  hσ := interp_strictMono cs.hsigOK
  hτ := interp_strictMono cs.htauOK
  facts_ok := cs.facts_ok
  sig_ok := fun p hp => by
    have hmap := cs.sig_ok p hp (interp cs.sigPts) (fun q hq => interp_mem cs.hsigOK hq)
    rw [ext_name r h (interp_strictMono cs.hsigOK), seedsTm_map_ren hmap]
  tau_ok := fun p hp => by
    have hmap := cs.tau_ok p hp (interp cs.tauPts) (fun q hq => interp_mem cs.htauOK hq)
    rw [ext_name r h (interp_strictMono cs.htauOK), seedsTm_map_ren hmap]

/-- Specification of an active bank `B` of `σ`-orbits encoding `vs` inside `cs : CState st`. -/
structure BankSpec {st : PatBuilder} (cs : CState r h st) (B : List Orb) (vs : List ℕ) where
  len : B.length = vs.length
  hpos : ∀ k (hk : k < vs.length), 0 < vs[k]
  stride : ℕ
  hstride_pos : 0 < stride
  starts : List ℕ
  hstarts_len : starts.length = B.length
  hstarts_ge : ∀ k (hk : k < B.length), cs.tauDom ≤ starts[k]'(hstarts_len ▸ hk)
  hstarts_ordered : ∀ k (hk : k + 1 < B.length),
    starts[k]'(by omega) + vs[k]'(by omega) * stride < starts[k + 1]'(by omega)
  hstarts_hi : ∀ k (hk : k < B.length),
    starts[k]'(hstarts_len ▸ hk) + vs[k]'(len ▸ hk) * stride < cs.maxPos
  val_a : ∀ k (hk : k < B.length),
    cs.val B[k].1 = [starts[k]'(hstarts_len ▸ hk)]
  val_x : ∀ k (hk : k < B.length),
    cs.val B[k].2 = apList (starts[k]'(hstarts_len ▸ hk)) stride (vs[k]'(len ▸ hk))

/-- Helper: updating `val` only at indices `≥ st.size` preserves `facts_ok`, `sig_ok`, `tau_ok`
for a well-formed `st`. -/
private theorem RawFx.Holds_congr {x y : ℕ → (plus r h).Iter ℕ} {f : RawFx} {n : ℕ}
    (hwf : f.WF n) (hxy : ∀ a < n, x a = y a) :
    RawFx.Holds r h x f ↔ RawFx.Holds r h y f := by
  cases f with
  | closed a => simp [RawFx.Holds, hxy a hwf]
  | one a => simp [RawFx.Holds, hxy a hwf]
  | lt a b => simp [RawFx.Holds, hxy a hwf.1, hxy b hwf.2]
  | ind a => simp [RawFx.Holds, hxy a hwf]
  | sum a b c => simp [RawFx.Holds, hxy a hwf.1, hxy b hwf.2.1, hxy c hwf.2.2]

/-! ### 5C. Generic `PairsOK` append lemmas, `addSigOrbits_complete`, `addDup_complete`, `addEqOne_complete` -/

/-- If `xs` is strictly increasing with all elements `< M`, `ys` has consecutive gaps `≥ M`,
and `xs.length = ys.length`, then `xs.zip ys` is a valid `stepOK` chain. -/
private theorem zip_isChain_stepOK_of_bound {xs ys : List ℕ} {M : ℕ}
    (hxs : List.IsChain (· < ·) xs) (hxb : ∀ x ∈ xs, x < M)
    (hys : List.IsChain (fun a b => a + M ≤ b) ys) (hlen : xs.length = ys.length) :
    List.IsChain stepOK (xs.zip ys) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x1 xs' ih =>
    cases ys with
    | nil => simp at hlen
    | cons y1 ys' =>
      cases xs' with
      | nil =>
        cases ys' with
        | nil => simp
        | cons _ _ => simp at hlen
      | cons x2 xs'' =>
        cases ys' with
        | nil => simp at hlen
        | cons y2 ys'' =>
          obtain ⟨hx12, hxtail⟩ := List.isChain_cons_cons.mp hxs
          obtain ⟨hy12, hytail⟩ := List.isChain_cons_cons.mp hys
          have hx2b : x2 < M := hxb x2 (by simp)
          have hxb' : ∀ x ∈ x2 :: xs'', x < M := fun x hx => hxb x (List.mem_cons_of_mem _ hx)
          simp only [List.zip_cons_cons]
          exact List.isChain_cons_cons.mpr ⟨⟨hx12, by dsimp; omega⟩,
            ih hxtail hxb' hytail (by simpa using hlen)⟩

/-- Append `shiftPairs xs d` to a `PairsOK` partial graph. -/
private theorem pairsOK_append_shift {db dm db' d : ℕ} {ps : List (ℕ × ℕ)} {xs : List ℕ}
    (hp : PairsOK db dm ps) (hdb0 : 0 < db) (hdb : db ≤ db') (hd0 : 0 < d) (hdm : dm ≤ d)
    (hxs : List.IsChain (· < ·) xs) (hmem : ∀ x ∈ xs, db ≤ x ∧ x < db') :
    PairsOK db' d (ps ++ shiftPairs xs d) := by
  refine pairsOK_append hp hdb hdm (shiftPairs_isChain hxs d) fun q hq => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hlo, hhi⟩ := hmem x hx
  refine ⟨by omega, hlo, hhi, by omega, by omega, by omega⟩

/-- Append `xs.zip ys` to a `PairsOK` partial graph using the gap-bound criterion. -/
private theorem pairsOK_append_bound {db dm db' dm' M : ℕ} {ps : List (ℕ × ℕ)} {xs ys : List ℕ}
    (hp : PairsOK db dm ps) (hdb0 : 0 < db) (hdb : db ≤ db') (hdm : dm ≤ dm')
    (hxs : List.IsChain (· < ·) xs) (hxb : ∀ x ∈ xs, db ≤ x ∧ x < db' ∧ x < M)
    (hys : List.IsChain (fun a b => a + M ≤ b) ys) (hlen : xs.length = ys.length)
    (hdisp : ∀ p ∈ xs.zip ys, p.1 < p.2 ∧ dm ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ dm') :
    PairsOK db' dm' (ps ++ xs.zip ys) := by
  refine pairsOK_append hp hdb hdm
    (zip_isChain_stepOK_of_bound hxs (fun x hx => (hxb x hx).2.2) hys hlen) fun q hq => ?_
  have hqx : q.1 ∈ xs := (List.of_mem_zip hq).1
  obtain ⟨hlo, hhi, _⟩ := hxb q.1 hqx
  obtain ⟨hlt, hdlo, hdhi⟩ := hdisp q hq
  exact ⟨by omega, hlo, hhi, hlt, hdlo, hdhi⟩

/-- If `f` agrees with `shiftPairs xs d`, then `xs.map f = xs.map (· + d)`. -/
private theorem map_eq_of_shiftPairs {xs : List ℕ} {d : ℕ} {f : ℕ → ℕ}
    (hf : ∀ q ∈ shiftPairs xs d, f q.1 = q.2) :
    xs.map f = xs.map (· + d) := by
  refine List.map_congr_left fun x hx => ?_
  exact hf (x, x + d) (List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- If `f` agrees with `xs.zip ys` (with `xs.length = ys.length`), then `xs.map f = ys`. -/
private theorem map_eq_of_zip {xs ys : List ℕ} {f : ℕ → ℕ} (hlen : xs.length = ys.length)
    (hf : ∀ q ∈ xs.zip ys, f q.1 = q.2) :
    xs.map f = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs' ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys' =>
      simp only [List.map_cons]
      have hxy : f x = y := hf (x, y) (by simp)
      have hrest : xs'.map f = ys' := ih (by simpa using hlen) fun q hq => hf q (by simp [hq])
      rw [hxy, hrest]

private theorem apList_map_add (a d k shift : ℕ) :
    (apList a d k).map (· + shift) = apList (a + shift) d k := by
  simp only [apList, List.map_map, Function.comp_def]
  refine List.map_congr_left fun t _ => by omega

private theorem apList_isChain_step {a d M : ℕ} (hd : M ≤ d) (k : ℕ) :
    List.IsChain (fun x y => x + M ≤ y) (apList a d k) := by
  refine List.Pairwise.isChain ?_
  unfold apList
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp fun {x y} hxy => by
    have h1 : (x + 1) * d ≤ y * d := Nat.mul_le_mul_right d hxy
    simp only [Nat.add_mul, Nat.one_mul] at h1
    omega

/-- Flatten a list of `apList`s from a `BankSpec` (or any ordered list of `(start, len)` pairs). -/
def bankSeeds (starts vs : List ℕ) (stride : ℕ) : List ℕ :=
  (starts.zip vs).flatMap (fun p => apList p.1 stride p.2)

private theorem bankSeeds_length {starts vs : List ℕ} {stride : ℕ} (hlen : starts.length = vs.length) :
    (bankSeeds starts vs stride).length = vs.sum := by
  unfold bankSeeds
  induction starts generalizing vs with
  | nil => cases vs <;> simp_all
  | cons s ss ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vv =>
      simp only [List.zip_cons_cons, List.flatMap_cons, List.length_append, apList_length,
        List.sum_cons]
      rw [ih (by simpa using hlen)]

private theorem isChain_flatMap_of_ordered {α : Type*} {R : ℕ → ℕ → Prop}
    {xs : List α} {f : α → List ℕ}
    (hf : ∀ a ∈ xs, List.IsChain R (f a))
    (hsep : ∀ i (hi : i < xs.length) j (hj : j < xs.length), i < j →
      ∀ u ∈ f xs[i], ∀ v ∈ f xs[j], R u v) :
    List.IsChain R (xs.flatMap f) := by
  induction xs with
  | nil => exact List.isChain_nil
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    have h1 : List.IsChain R (f a) := hf a List.mem_cons_self
    have h2 : List.IsChain R (rest.flatMap f) :=
      ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)) fun i hi j hj hij u hu v hv =>
        hsep (i + 1) (by simpa using hi) (j + 1) (by simpa using hj) (by omega) u hu v hv
    refine isChain_append_of_seam h1 h2 fun u hu v hv => ?_
    have hu' : u ∈ f a := List.mem_of_getLast? hu
    have hv' : v ∈ rest.flatMap f := List.mem_of_head? hv
    obtain ⟨b, hb, hvb⟩ := List.mem_flatMap.mp hv'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    exact hsep 0 (by simp) (j + 1) (by simpa using hj) (by omega) u hu' v hvb

private theorem ordered_lt_trans {starts vs : List ℕ} {stride : ℕ}
    (hlen : starts.length = vs.length)
    (hord : ∀ k (hk : k + 1 < starts.length),
      starts[k]'(by omega) + vs[k]'(by omega) * stride < starts[k + 1]'(by omega)) :
    ∀ i (hi : i < starts.length) j (hj : j < starts.length), i < j →
      starts[i] + vs[i]'(hlen ▸ hi) * stride < starts[j] := by
  intro i hi j hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases heq : i = j
    · subst heq; exact hord i hj
    · have h1 := ih (by omega) (by omega)
      have h2 := hord j hj
      omega

private theorem bankSeeds_isChain_lt {starts vs : List ℕ} {stride : ℕ}
    (hlen : starts.length = vs.length) (hstr : 0 < stride)
    (hord : ∀ k (hk : k + 1 < starts.length),
      starts[k]'(by omega) + vs[k]'(by omega) * stride < starts[k + 1]'(by omega)) :
    List.IsChain (· < ·) (bankSeeds starts vs stride) := by
  unfold bankSeeds
  refine isChain_flatMap_of_ordered (fun p _ => apList_isChain hstr p.2) fun i hi j hj hij u hu v hv => ?_
  have hi' : i < starts.length := by rw [List.length_zip, hlen, min_self] at hi; omega
  have hj' : j < starts.length := by rw [List.length_zip, hlen, min_self] at hj; omega
  have hpi : (starts.zip vs)[i] = (starts[i], vs[i]'(hlen ▸ hi')) := List.getElem_zip
  have hpj : (starts.zip vs)[j] = (starts[j], vs[j]'(hlen ▸ hj')) := List.getElem_zip
  rw [hpi] at hu; rw [hpj] at hv
  obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp hu
  obtain ⟨s, _, rfl⟩ := mem_apList_iff.mp hv
  have h1 : t * stride < vs[i]'(hlen ▸ hi') * stride := Nat.mul_lt_mul_of_pos_right ht hstr
  have h2 := ordered_lt_trans hlen hord i hi' j hj' hij
  omega

private theorem bankSeeds_isChain_step {starts vs : List ℕ} {stride M : ℕ}
    (hlen : starts.length = vs.length) (hstr : M ≤ stride)
    (hord : ∀ k (hk : k + 1 < starts.length),
      starts[k]'(by omega) + vs[k]'(by omega) * stride < starts[k + 1]'(by omega)) :
    List.IsChain (fun x y => x + M ≤ y) (bankSeeds starts vs stride) := by
  unfold bankSeeds
  refine isChain_flatMap_of_ordered (fun p _ => apList_isChain_step hstr p.2)
    fun i hi j hj hij u hu v hv => ?_
  have hi' : i < starts.length := by rw [List.length_zip, hlen, min_self] at hi; omega
  have hj' : j < starts.length := by rw [List.length_zip, hlen, min_self] at hj; omega
  have hpi : (starts.zip vs)[i] = (starts[i], vs[i]'(hlen ▸ hi')) := List.getElem_zip
  have hpj : (starts.zip vs)[j] = (starts[j], vs[j]'(hlen ▸ hj')) := List.getElem_zip
  rw [hpi] at hu; rw [hpj] at hv
  obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp hu
  obtain ⟨s, _, rfl⟩ := mem_apList_iff.mp hv
  have h1 : (t + 1) * stride ≤ vs[i]'(hlen ▸ hi') * stride := Nat.mul_le_mul_right stride ht
  simp only [Nat.add_mul, Nat.one_mul] at h1
  have h2 := ordered_lt_trans hlen hord i hi' j hj' hij
  omega

private theorem mem_bankSeeds_iff {starts vs : List ℕ} {stride x : ℕ}
    (hlen : starts.length = vs.length) :
    x ∈ bankSeeds starts vs stride ↔
      ∃ (k : ℕ) (hk : k < starts.length), x ∈ apList starts[k] stride (vs[k]'(hlen ▸ hk)) := by
  unfold bankSeeds
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hx⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have hk' : k < starts.length := by rw [List.length_zip, hlen, min_self] at hk; omega
    have hpk : (starts.zip vs)[k] = (starts[k], vs[k]'(hlen ▸ hk')) := List.getElem_zip
    rw [hpk] at hx
    exact ⟨k, hk', hx⟩
  · rintro ⟨k, hk, hx⟩
    have hk' : k < (starts.zip vs).length := by rw [List.length_zip, hlen, min_self]; omega
    refine ⟨(starts.zip vs)[k], List.getElem_mem hk', ?_⟩
    have hpk : (starts.zip vs)[k] = (starts[k], vs[k]'(hlen ▸ hk)) := List.getElem_zip
    rwa [hpk]

/-- If `xs.zip ys` is built from two `bankSeeds` lists of matching `vs`, then each block's zip
is a sublist of `(bankSeeds s1 vs d1).zip (bankSeeds s2 vs d2)`. -/
private theorem mem_zip_bankSeeds_of_block {s1 s2 vs : List ℕ} {d1 d2 : ℕ}
    (h1 : s1.length = vs.length) (h2 : s2.length = vs.length)
    {k : ℕ} (hk : k < vs.length) {q : ℕ × ℕ}
    (hq : q ∈ (apList (s1[k]'(h1 ▸ hk)) d1 vs[k]).zip (apList (s2[k]'(h2 ▸ hk)) d2 vs[k])) :
    q ∈ (bankSeeds s1 vs d1).zip (bankSeeds s2 vs d2) := by
  induction vs generalizing s1 s2 k with
  | nil => simp at hk
  | cons v rest ih =>
    cases s1 with
    | nil => simp at h1
    | cons a1 ss1 =>
      cases s2 with
      | nil => simp at h2
      | cons a2 ss2 =>
        have h1' : ss1.length = rest.length := by simpa using h1
        have h2' : ss2.length = rest.length := by simpa using h2
        have hcat : (bankSeeds (a1 :: ss1) (v :: rest) d1).zip (bankSeeds (a2 :: ss2) (v :: rest) d2) =
            (apList a1 d1 v).zip (apList a2 d2 v) ++
              (bankSeeds ss1 rest d1).zip (bankSeeds ss2 rest d2) := by
          simp only [bankSeeds, List.zip_cons_cons, List.flatMap_cons]
          exact List.zip_append (by simp [apList_length])
        rw [hcat, List.mem_append]
        cases k with
        | zero => exact Or.inl (by simpa using hq)
        | succ k' => exact Or.inr (ih h1' h2' (by simpa using hk) (by simpa using hq))

/-- Canonical starting positions for a fresh bank of orbits of lengths `vs` and stride `stride`
starting at `start0`. -/
def makeStarts (start0 stride : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: rest => start0 :: makeStarts (start0 + (v + 1) * stride + 1) stride rest

private theorem makeStarts_length (start0 stride : ℕ) (vs : List ℕ) :
    (makeStarts start0 stride vs).length = vs.length := by
  induction vs generalizing start0 with
  | nil => rfl
  | cons v rest ih => simp [makeStarts, ih]

private theorem makeStarts_ge (start0 stride : ℕ) (vs : List ℕ) :
    ∀ k (hk : k < (makeStarts start0 stride vs).length),
      start0 ≤ (makeStarts start0 stride vs)[k] := by
  induction vs generalizing start0 with
  | nil => intro k hk; simp [makeStarts] at hk
  | cons v rest ih =>
    intro k hk
    cases k with
    | zero => simp [makeStarts]
    | succ k' =>
      have hk' : k' < (makeStarts (start0 + (v + 1) * stride + 1) stride rest).length := by
        simpa [makeStarts] using hk
      have hrec := ih (start0 + (v + 1) * stride + 1) k' hk'
      simp only [makeStarts, List.getElem_cons_succ]
      omega

private theorem makeStarts_ordered (start0 stride : ℕ) (vs : List ℕ) :
    ∀ k (hk : k + 1 < (makeStarts start0 stride vs).length),
      (makeStarts start0 stride vs)[k]'(by omega) +
        vs[k]'(by rw [← makeStarts_length start0 stride vs]; omega) * stride <
      (makeStarts start0 stride vs)[k + 1]'(by omega) := by
  induction vs generalizing start0 with
  | nil => intro k hk; simp [makeStarts] at hk
  | cons v rest ih =>
    intro k hk
    cases k with
    | zero =>
      cases rest with
      | nil => simp [makeStarts] at hk
      | cons v2 rest2 =>
        simp only [makeStarts, List.getElem_cons_zero, List.getElem_cons_succ]
        have : v * stride ≤ (v + 1) * stride := Nat.mul_le_mul_right stride (Nat.le_succ v)
        omega
    | succ k' =>
      have hk' : k' + 1 < (makeStarts (start0 + (v + 1) * stride + 1) stride rest).length := by
        simpa [makeStarts] using hk
      simpa [makeStarts] using ih (start0 + (v + 1) * stride + 1) k' hk'

/-- End bound of `makeStarts start0 stride vs`. -/
def makeStartsEnd (start0 stride : ℕ) : List ℕ → ℕ
  | [] => start0 + 1
  | v :: rest => makeStartsEnd (start0 + (v + 1) * stride + 1) stride rest

private theorem makeStarts_le_end (start0 stride : ℕ) (vs : List ℕ) :
    start0 < makeStartsEnd start0 stride vs := by
  induction vs generalizing start0 with
  | nil => simp [makeStartsEnd]
  | cons v rest ih =>
    have := ih (start0 + (v + 1) * stride + 1)
    simp only [makeStartsEnd]; omega

private theorem makeStarts_hi (start0 stride : ℕ) (vs : List ℕ) :
    ∀ k (hk : k < (makeStarts start0 stride vs).length),
      (makeStarts start0 stride vs)[k] +
        vs[k]'(by rw [← makeStarts_length start0 stride vs]; exact hk) * stride <
      makeStartsEnd start0 stride vs := by
  induction vs generalizing start0 with
  | nil => intro k hk; simp [makeStarts] at hk
  | cons v rest ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [makeStarts, makeStartsEnd, List.getElem_cons_zero]
      have h1 := makeStarts_le_end (start0 + (v + 1) * stride + 1) stride rest
      have h2 : v * stride ≤ (v + 1) * stride := Nat.mul_le_mul_right stride (Nat.le_succ v)
      omega
    | succ k' =>
      have hk' : k' < (makeStarts (start0 + (v + 1) * stride + 1) stride rest).length := by
        simpa [makeStarts] using hk
      simpa [makeStarts, makeStartsEnd] using ih (start0 + (v + 1) * stride + 1) k' hk'

/-- **Completeness of `addSigOrbit`**: place a single fresh `σ`-orbit of length `v > 0`
at `start0 ≥ cs.maxPos` with stride `stride ≥ cs.dSig`, leaving `τ` untouched. -/
private theorem addSigOrbit_complete {st : PatBuilder} (hwf : st.WF) (cs : CState r h st)
    {v start0 stride : ℕ} (hv : 0 < v) (hstart : cs.maxPos ≤ start0) (hstr : cs.dSig ≤ stride) :
    ∃ cs' : CState r h (st.addSigOrbit).1,
      (∀ a < st.size, cs'.val a = cs.val a) ∧
      cs'.val (st.addSigOrbit).2.1 = [start0] ∧
      cs'.val (st.addSigOrbit).2.2 = apList start0 stride v ∧
      cs'.sigDom = start0 + v * stride + 1 ∧
      cs'.dSig = stride ∧
      (∀ q ∈ cs.sigPts, q ∈ cs'.sigPts) ∧
      cs'.tauDom = cs.tauDom ∧
      cs'.dTau = cs.dTau ∧
      cs'.tauPts = cs.tauPts ∧
      cs'.maxPos = start0 + v * stride + 1 := by
  have hstr0 : 0 < stride := lt_of_lt_of_le cs.hdSig_pos hstr
  let val' : ℕ → List ℕ := fun idx =>
    if idx = st.size then [start0]
    else if idx = st.size + 1 then [start0 + v * stride]
    else if idx = st.size + 2 then apList start0 stride v
    else if idx = st.size + 3 then apList (start0 + stride) stride v
    else if idx = st.size + 4 then apList start0 stride (v + 1)
    else cs.val idx
  have hval_old : ∀ a < st.size, val' a = cs.val a := by
    intro a ha; simp [val', show a ≠ st.size by omega, show a ≠ st.size + 1 by omega,
      show a ≠ st.size + 2 by omega, show a ≠ st.size + 3 by omega, show a ≠ st.size + 4 by omega]
  have hsigOK' : PairsOK (start0 + v * stride + 1) stride
      (cs.sigPts ++ shiftPairs (apList start0 stride v) stride) := by
    refine pairsOK_append_shift cs.hsigOK cs.hsigDom_pos
      (le_trans cs.hsigDom_le (by omega)) hstr0 hstr (apList_isChain hstr0 v) fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp hx
    have htv : t * stride < v * stride := Nat.mul_lt_mul_of_pos_right ht hstr0
    exact ⟨le_trans cs.hsigDom_le (by omega), by omega⟩
  refine ⟨{
    val := val'
    sigDom := start0 + v * stride + 1
    dSig := stride
    sigPts := cs.sigPts ++ shiftPairs (apList start0 stride v) stride
    tauDom := cs.tauDom
    dTau := cs.dTau
    tauPts := cs.tauPts
    maxPos := start0 + v * stride + 1
    hsigDom_pos := by omega
    hdSig_pos := hstr0
    hsigOK := hsigOK'
    htauDom_pos := cs.htauDom_pos
    hdTau_pos := cs.hdTau_pos
    htauOK := cs.htauOK
    hsigDom_le := le_rfl
    htauDom_le := le_trans cs.htauDom_le (by omega)
    facts_ok := fun fb hfb => by
      dsimp only [PatBuilder.addSigOrbit] at hfb
      simp only [List.mem_append] at hfb
      rcases hfb with ((hfb | hfb) | hfb) | hfb
      · rw [RawFx.Holds_congr r h (hwf.facts_wf fb hfb) (fun a ha => by rw [hval_old a ha])]
        exact cs.facts_ok fb hfb
      · exact seedsTm_rawSeedFacts r h (a := st.size) (s := start0) (by simp [val']) fb hfb
      · exact seedsTm_rawSeedFacts r h (a := st.size + 1) (s := start0 + v * stride)
          (by simp [val']) fb hfb
      · exact seedsTm_rawOrbitFacts r h (a := start0) hstr0 hv
          (by simp [val']) (by simp [val']) (by simp [val']) (by simp [val']) (by simp [val']) fb hfb
    sig_ok := fun p hp f hf => by
      dsimp only [PatBuilder.addSigOrbit] at hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · have hpw := hwf.sig_wf p hp
        rw [hval_old p.1 hpw.1, hval_old p.2 hpw.2]
        exact cs.sig_ok p hp f (fun q hq => hf q (List.mem_append_left _ hq))
      · dsimp only
        have h2 : val' (st.size + 2) = apList start0 stride v := by simp [val']
        have h3 : val' (st.size + 3) = apList (start0 + stride) stride v := by simp [val']
        rw [h2, h3, map_eq_of_shiftPairs (fun q hq => hf q (List.mem_append_right _ hq)),
          apList_map_add]
    tau_ok := fun p hp f hf => by
      dsimp only [PatBuilder.addSigOrbit] at hp
      have hpw := hwf.tau_wf p hp
      rw [hval_old p.1 hpw.1, hval_old p.2 hpw.2]
      exact cs.tau_ok p hp f hf
  }, hval_old, by simp [PatBuilder.addSigOrbit, val'], by simp [PatBuilder.addSigOrbit, val'],
    rfl, rfl, fun q hq => List.mem_append_left _ hq, rfl, rfl, rfl, rfl⟩

/-- **Completeness of `addSigOrbits`**: place `vs.length` fresh `σ`-orbits with stride `stride ≥ cs.dSig`
starting at `start0 ≥ cs.maxPos`, leaving `τ` untouched. -/
private theorem addSigOrbits_complete {st : PatBuilder} (hwf : st.WF) (cs : CState r h st)
    (vs : List ℕ) (hpos : ∀ k (hk : k < vs.length), 0 < vs[k])
    {start0 stride : ℕ} (hstart : cs.maxPos ≤ start0) (hstr : cs.dSig ≤ stride) :
    ∃ cs' : CState r h (st.addSigOrbits vs.length).1,
      (∀ a < st.size, cs'.val a = cs.val a) ∧
      cs'.dSig = stride ∧
      (∀ q ∈ cs.sigPts, q ∈ cs'.sigPts) ∧
      cs'.tauDom = cs.tauDom ∧
      cs'.dTau = cs.dTau ∧
      cs'.tauPts = cs.tauPts ∧
      cs'.maxPos = makeStartsEnd start0 stride vs ∧
      ∃ hB : BankSpec r h cs' (st.addSigOrbits vs.length).2 vs,
        hB.stride = stride ∧ hB.starts = makeStarts start0 stride vs := by
  induction vs generalizing st start0 with
  | nil =>
    have hstr0 : 0 < stride := lt_of_lt_of_le cs.hdSig_pos hstr
    refine ⟨{
      val := cs.val
      sigDom := cs.sigDom
      dSig := stride
      sigPts := cs.sigPts
      tauDom := cs.tauDom
      dTau := cs.dTau
      tauPts := cs.tauPts
      maxPos := start0 + 1
      hsigDom_pos := cs.hsigDom_pos
      hdSig_pos := hstr0
      hsigOK := pairsOK_mono cs.hsigOK le_rfl hstr
      htauDom_pos := cs.htauDom_pos
      hdTau_pos := cs.hdTau_pos
      htauOK := cs.htauOK
      hsigDom_le := le_trans cs.hsigDom_le (by omega)
      htauDom_le := le_trans cs.htauDom_le (by omega)
      facts_ok := cs.facts_ok
      sig_ok := cs.sig_ok
      tau_ok := cs.tau_ok
    }, fun _ _ => rfl, rfl, fun _ hq => hq, rfl, rfl, rfl, rfl,
      ⟨rfl, by simp, stride, hstr0, [], rfl, by simp [PatBuilder.addSigOrbits],
        by simp [PatBuilder.addSigOrbits], by simp [PatBuilder.addSigOrbits],
        by simp [PatBuilder.addSigOrbits], by simp [PatBuilder.addSigOrbits]⟩, rfl, rfl⟩
  | cons v rest ih =>
    simp only [List.length_cons, PatBuilder.addSigOrbits]
    have hv : 0 < v := hpos 0 (by simp)
    have hstr0 : 0 < stride := lt_of_lt_of_le cs.hdSig_pos hstr
    obtain ⟨cs1, hval1, ha1, hx1, hsd1, hds1, hsp1, htd1, hdt1, htp1, hmp1⟩ :=
      addSigOrbit_complete r h hwf cs hv hstart hstr
    have hwf1 := (addSigOrbit_wf hwf).1
    have hpos' : ∀ k (hk : k < rest.length), 0 < rest[k] := fun k hk => hpos (k + 1) (by simpa using hk)
    have hstart1 : cs1.maxPos ≤ start0 + (v + 1) * stride + 1 := by
      rw [hmp1]
      have : v * stride ≤ (v + 1) * stride := Nat.mul_le_mul_right stride (Nat.le_succ v)
      omega
    obtain ⟨cs2, hval2, hds2, hsp2, htd2, hdt2, htp2, hmp2, hB2, hB2str, hB2starts⟩ :=
      ih hwf1 cs1 hpos' hstart1 (by rw [hds1])
    have hsz1 : st.size < (st.addSigOrbit).1.size := by simp [PatBuilder.addSigOrbit]
    have hval12 : ∀ a < st.size, cs2.val a = cs.val a := fun a ha => by
      rw [hval2 a (lt_trans ha hsz1), hval1 a ha]
    have hlen_o : ((st.addSigOrbit).1.addSigOrbits rest.length).2.length = rest.length :=
      addSigOrbits_length _ _
    refine ⟨cs2, hval12, hds2, fun q hq => hsp2 q (hsp1 q hq), by rw [htd2, htd1], by rw [hdt2, hdt1], by rw [htp2, htp1],
      hmp2, ⟨by simp [hlen_o], hpos, stride, hstr0, makeStarts start0 stride (v :: rest),
        by simp [makeStarts_length, hlen_o], ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
    · intro k hk
      have hge := makeStarts_ge start0 stride (v :: rest) k (by simpa [makeStarts_length, hlen_o] using hk)
      have htau_le : cs2.tauDom ≤ start0 := by
        rw [htd2, htd1]; exact le_trans cs.htauDom_le hstart
      exact le_trans htau_le hge
    · intro k hk
      simpa [hlen_o] using makeStarts_ordered start0 stride (v :: rest) k
        (by simpa [makeStarts_length, hlen_o] using hk)
    · intro k hk
      rw [hmp2]
      simpa [makeStartsEnd] using makeStarts_hi start0 stride (v :: rest) k
        (by simpa [makeStarts_length, hlen_o] using hk)
    · intro k hk
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, makeStarts]
        rw [hval2 _ (addSigOrbit_wf hwf).2.1, ha1]
      | succ k' =>
        have hk' : k' < ((st.addSigOrbit).1.addSigOrbits rest.length).2.length := by simpa using hk
        have := hB2.val_a k' hk'
        simpa [hB2starts, makeStarts] using this
    · intro k hk
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, makeStarts]
        rw [hval2 _ (addSigOrbit_wf hwf).2.2, hx1]
      | succ k' =>
        have hk' : k' < ((st.addSigOrbit).1.addSigOrbits rest.length).2.length := by simpa using hk
        have := hB2.val_x k' hk'
        simpa [hB2str, hB2starts, makeStarts] using this

/-- **Completeness of `addEqOne`**: if `vs[i] = 1`, `B[i].2` is a single seed, hence `Ind`. -/
private theorem addEqOne_complete {st : PatBuilder} (cs : CState r h st)
    {B : List Orb} {vs : List ℕ} (hB : BankSpec r h cs B vs) {i : ℕ}
    (hi : i < B.length) (h1 : vs[i]'(hB.len ▸ hi) = 1) :
    ∃ cs' : CState r h (st.addEqOne B i).1,
      Nonempty (BankSpec r h cs' (st.addEqOne B i).2 vs) := by
  unfold PatBuilder.addEqOne
  rw [List.getElem?_eq_getElem hi]
  dsimp only
  refine ⟨{
    val := cs.val
    sigDom := cs.sigDom
    dSig := cs.dSig
    sigPts := cs.sigPts
    tauDom := cs.tauDom
    dTau := cs.dTau
    tauPts := cs.tauPts
    maxPos := cs.maxPos
    hsigDom_pos := cs.hsigDom_pos
    hdSig_pos := cs.hdSig_pos
    hsigOK := cs.hsigOK
    htauDom_pos := cs.htauDom_pos
    hdTau_pos := cs.hdTau_pos
    htauOK := cs.htauOK
    hsigDom_le := cs.hsigDom_le
    htauDom_le := cs.htauDom_le
    facts_ok := fun fb hfb => by
      rcases List.mem_append.mp hfb with hfb | hfb
      · exact cs.facts_ok fb hfb
      · simp only [List.mem_singleton] at hfb
        subst hfb
        simp only [RawFx.Holds, iff_true]
        have hx := hB.val_x i hi
        rw [h1] at hx
        simp only [apList, List.range_one, List.map_singleton, Nat.zero_mul, Nat.add_zero] at hx
        rw [hx]
        exact (ind_name r h [(some (hB.starts[i]'(hB.hstarts_len ▸ hi)), [])]).mpr
          (by simp [nrm_singleton_seed])
    sig_ok := cs.sig_ok
    tau_ok := cs.tau_ok
  }, ⟨⟨hB.len, hB.hpos, hB.stride, hB.hstride_pos, hB.starts, hB.hstarts_len,
    hB.hstarts_ge, hB.hstarts_ordered, hB.hstarts_hi, hB.val_a, hB.val_x⟩⟩⟩

/-- Helper: `(st.allocMany k).2[t] = st.size + t`. -/
private theorem allocMany_getElem (st : PatBuilder) :
    ∀ k t (ht : t < (st.allocMany k).2.length), (st.allocMany k).2[t] = st.size + t
  | 0, t, ht => by simp [PatBuilder.allocMany] at ht
  | k + 1, 0, _ => by simp [PatBuilder.allocMany, PatBuilder.alloc]
  | k + 1, t + 1, ht => by
    simp only [PatBuilder.allocMany, List.getElem_cons_succ]
    have ht' : t < ((st.alloc).1.allocMany k).2.length := by simpa [PatBuilder.allocMany] using ht
    rw [allocMany_getElem (st.alloc).1 k t ht']
    simp only [PatBuilder.alloc]; omega

private theorem allocMany_facts (st : PatBuilder) : ∀ k, (st.allocMany k).1.facts = st.facts
  | 0 => rfl
  | k + 1 => by simpa [PatBuilder.allocMany, PatBuilder.alloc] using allocMany_facts (st.alloc).1 k

private theorem allocMany_sig (st : PatBuilder) : ∀ k, (st.allocMany k).1.sig = st.sig
  | 0 => rfl
  | k + 1 => by simpa [PatBuilder.allocMany, PatBuilder.alloc] using allocMany_sig (st.alloc).1 k

private theorem allocMany_tau (st : PatBuilder) : ∀ k, (st.allocMany k).1.tau = st.tau
  | 0 => rfl
  | k + 1 => by simpa [PatBuilder.allocMany, PatBuilder.alloc] using allocMany_tau (st.alloc).1 k

/-- Assign `vals[t]` to the `t`-th point allocated by `st.allocMany k` (where `vals.length = k`),
leaving all existing points `< st.size`, `sigPts`, `tauPts`, and `maxPos` unchanged. -/
private theorem allocMany_complete {st : PatBuilder} (hwf : st.WF) (cs : CState r h st)
    {k : ℕ} (vals : List (List ℕ)) (_hlen : vals.length = k) :
    ∃ cs' : CState r h (st.allocMany k).1,
      (∀ a < st.size, cs'.val a = cs.val a) ∧
      (∀ t (ht : t < (st.allocMany k).2.length) (ht' : t < vals.length),
        cs'.val (st.allocMany k).2[t] = vals[t]) ∧
      cs'.sigDom = cs.sigDom ∧ cs'.dSig = cs.dSig ∧ cs'.sigPts = cs.sigPts ∧
      cs'.tauDom = cs.tauDom ∧ cs'.dTau = cs.dTau ∧ cs'.tauPts = cs.tauPts ∧
      cs'.maxPos = cs.maxPos := by
  let val' : ℕ → List ℕ := fun idx =>
    if hlt : idx < st.size then cs.val idx
    else if hlt2 : idx - st.size < vals.length then vals[idx - st.size]
    else cs.val idx
  have hval_old : ∀ a < st.size, val' a = cs.val a := fun a ha => by simp [val', ha]
  refine ⟨{
    val := val'
    sigDom := cs.sigDom
    dSig := cs.dSig
    sigPts := cs.sigPts
    tauDom := cs.tauDom
    dTau := cs.dTau
    tauPts := cs.tauPts
    maxPos := cs.maxPos
    hsigDom_pos := cs.hsigDom_pos
    hdSig_pos := cs.hdSig_pos
    hsigOK := cs.hsigOK
    htauDom_pos := cs.htauDom_pos
    hdTau_pos := cs.hdTau_pos
    htauOK := cs.htauOK
    hsigDom_le := cs.hsigDom_le
    htauDom_le := cs.htauDom_le
    facts_ok := fun fb hfb => by
      rw [allocMany_facts] at hfb
      rw [RawFx.Holds_congr r h (hwf.facts_wf fb hfb) (fun a ha => by rw [hval_old a ha])]
      exact cs.facts_ok fb hfb
    sig_ok := fun p hp f hf => by
      rw [allocMany_sig] at hp
      have hpw := hwf.sig_wf p hp
      rw [hval_old p.1 hpw.1, hval_old p.2 hpw.2]
      exact cs.sig_ok p hp f hf
    tau_ok := fun p hp f hf => by
      rw [allocMany_tau] at hp
      have hpw := hwf.tau_wf p hp
      rw [hval_old p.1 hpw.1, hval_old p.2 hpw.2]
      exact cs.tau_ok p hp f hf
  }, hval_old, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro t ht ht'
  rw [allocMany_getElem]
  simp only [val', show ¬(st.size + t < st.size) by omega, dite_false, Nat.add_sub_cancel_left,
    ht', dite_true]

/-- Helper: extract a sub-bank `B'` from `B` by an index map `idx : List ℕ` that is strictly
increasing and `< B.length`. -/
private def bankSpec_extract {st : PatBuilder} {cs : CState r h st}
    {B : List Orb} {vs : List ℕ} (hB : BankSpec r h cs B vs)
    (idxs : List ℕ) (hinc : List.IsChain (· < ·) idxs)
    (hlt : ∀ k (hk : k < idxs.length), idxs[k] < B.length) :
    BankSpec r h cs
      (idxs.map (fun i => B.getD i (0, 0)))
      (idxs.map (fun i => vs.getD i 0)) := by
  have hgetB : ∀ k (hk : k < idxs.length), B.getD idxs[k] (0, 0) = B[idxs[k]]'(hlt k hk) := by
    intro k hk; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlt k hk)]
  have hgetV : ∀ k (hk : k < idxs.length), vs.getD idxs[k] 0 = vs[idxs[k]]'(hB.len ▸ hlt k hk) := by
    intro k hk; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hB.len ▸ hlt k hk)]
  have hgetS : ∀ k (hk : k < idxs.length),
      hB.starts.getD idxs[k] 0 = hB.starts[idxs[k]]'(hB.hstarts_len ▸ hlt k hk) := by
    intro k hk; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hB.hstarts_len ▸ hlt k hk)]
  refine ⟨by simp, ?_, hB.stride, hB.hstride_pos, idxs.map (fun i => hB.starts.getD i 0),
    by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hk' : k < idxs.length := by simpa using hk
    simp only [List.getElem_map, hgetV k hk']
    exact hB.hpos idxs[k] (hB.len ▸ hlt k hk')
  · intro k hk
    have hk' : k < idxs.length := by simpa using hk
    simp only [List.getElem_map, hgetS k hk']
    exact hB.hstarts_ge idxs[k] (hlt k hk')
  · intro k hk
    have hk1 : k + 1 < idxs.length := by simpa using hk
    have hk0 : k < idxs.length := by omega
    simp only [List.getElem_map, hgetS k hk0, hgetS (k + 1) hk1, hgetV k hk0]
    have hlt_idx : idxs[k] < idxs[k + 1] := List.isChain_iff_getElem.mp hinc k hk1
    exact ordered_lt_trans (hB.hstarts_len.trans hB.len)
      (fun m hm => hB.hstarts_ordered m (by rw [← hB.hstarts_len]; exact hm))
      idxs[k] (hB.hstarts_len ▸ hlt k hk0) idxs[k + 1] (hB.hstarts_len ▸ hlt (k + 1) hk1) hlt_idx
  · intro k hk
    have hk' : k < idxs.length := by simpa using hk
    simp only [List.getElem_map, hgetS k hk', hgetV k hk']
    exact hB.hstarts_hi idxs[k] (hlt k hk')
  · intro k hk
    have hk' : k < idxs.length := by simpa using hk
    simp only [List.getElem_map, hgetB k hk', hgetS k hk']
    exact hB.val_a idxs[k] (hlt k hk')
  · intro k hk
    have hk' : k < idxs.length := by simpa using hk
    simp only [List.getElem_map, hgetB k hk', hgetS k hk', hgetV k hk']
    exact hB.val_x idxs[k] (hlt k hk')

/-- Helper: combine two `BankSpec`s with the same stride on a target `CState` whose `val` agrees
with `cs4.val`, when all starts of `hU` are `≥ cs5.tauDom`, all starts of `hV` lie after `hU`,
and all ends of `hU` and `hV` are `< cs5.maxPos`. -/
private def bankSpec_append {st3 st4 st5 : PatBuilder}
    {cs3 : CState r h st3} {cs4 : CState r h st4} {cs5 : CState r h st5}
    {us vsOrbs : List Orb} {vs : List ℕ} {stride : ℕ}
    (hU : BankSpec r h cs3 us vs) (hV : BankSpec r h cs4 vsOrbs vs)
    (hUstr : hU.stride = stride) (hVstr : hV.stride = stride)
    (hstr : 0 < stride)
    (hval_u_a : ∀ k (hk : k < us.length), cs5.val us[k].1 = [hU.starts[k]'(hU.hstarts_len ▸ hk)])
    (hval_u_x : ∀ k (hk : k < us.length),
      cs5.val us[k].2 = apList (hU.starts[k]'(hU.hstarts_len ▸ hk)) stride (vs[k]'(hU.len ▸ hk)))
    (hval_v_a : ∀ k (hk : k < vsOrbs.length), cs5.val vsOrbs[k].1 = [hV.starts[k]'(hV.hstarts_len ▸ hk)])
    (hval_v_x : ∀ k (hk : k < vsOrbs.length),
      cs5.val vsOrbs[k].2 = apList (hV.starts[k]'(hV.hstarts_len ▸ hk)) stride (vs[k]'(hV.len ▸ hk)))
    (hU_ge : ∀ k (hk : k < us.length), cs5.tauDom ≤ hU.starts[k]'(hU.hstarts_len ▸ hk))
    (hV_ge : ∀ k (hk : k < vsOrbs.length), cs5.tauDom ≤ hV.starts[k]'(hV.hstarts_len ▸ hk))
    (hUV_sep : ∀ k (hk : k < us.length) j (hj : j < vsOrbs.length),
      hU.starts[k]'(hU.hstarts_len ▸ hk) + vs[k]'(hU.len ▸ hk) * stride < hV.starts[j]'(hV.hstarts_len ▸ hj))
    (hU_hi : ∀ k (hk : k < us.length),
      hU.starts[k]'(hU.hstarts_len ▸ hk) + vs[k]'(hU.len ▸ hk) * stride < cs5.maxPos)
    (hV_hi : ∀ k (hk : k < vsOrbs.length),
      hV.starts[k]'(hV.hstarts_len ▸ hk) + vs[k]'(hV.len ▸ hk) * stride < cs5.maxPos) :
    BankSpec r h cs5 (us ++ vsOrbs) (vs ++ vs) := by
  have hlen_u : us.length = vs.length := hU.len
  have hlen_v : vsOrbs.length = vs.length := hV.len
  have hlen_su : hU.starts.length = vs.length := hU.hstarts_len.trans hU.len
  have hlen_sv : hV.starts.length = vs.length := hV.hstarts_len.trans hV.len
  refine ⟨by simp [hlen_u, hlen_v], ?_, stride, hstr, hU.starts ++ hV.starts,
    by simp [hlen_su, hlen_sv, hlen_u, hlen_v], ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hlt : k < vs.length
    · rw [List.getElem_append_left hlt]; exact hU.hpos k hlt
    · rw [List.getElem_append_right (by omega)]; exact hV.hpos (k - vs.length) (by simp at hk; omega)
  · intro k hk
    by_cases hlt : k < hU.starts.length
    · rw [List.getElem_append_left hlt]; exact hU_ge k (by omega)
    · rw [List.getElem_append_right (by omega)]; exact hV_ge (k - hU.starts.length) (by simp at hk; omega)
  · intro k hk
    by_cases h1 : k + 1 < hU.starts.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_append_left h1, ← hUstr]
      exact hU.hstarts_ordered k (by omega)
    · by_cases h2 : k < hU.starts.length
      · rw [List.getElem_append_left h2, List.getElem_append_left (by omega),
          List.getElem_append_right (by omega)]
        exact hUV_sep k (by omega) (k + 1 - hU.starts.length) (by simp at hk; omega)
      · have hge : hU.starts.length ≤ k := by omega
        rw [List.getElem_append_right hge, List.getElem_append_right (by omega),
          List.getElem_append_right (by omega)]
        have hi1 : k + 1 - hU.starts.length = k - hU.starts.length + 1 := by omega
        have hi2 : k - vs.length = k - hU.starts.length := by omega
        simp only [hi1, hi2, ← hVstr]
        exact hV.hstarts_ordered (k - hU.starts.length) (by simp at hk; omega)
  · intro k hk
    by_cases hlt : k < hU.starts.length
    · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
      exact hU_hi k (by omega)
    · have hge : hU.starts.length ≤ k := by omega
      rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
      have hi2 : k - vs.length = k - hU.starts.length := by omega
      simp only [hi2]
      exact hV_hi (k - hU.starts.length) (by simp at hk; omega)
  · intro k hk
    by_cases hlt : k < us.length
    · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
      exact hval_u_a k hlt
    · have hge : us.length ≤ k := by omega
      rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
      have hi : k - hU.starts.length = k - us.length := by omega
      simp only [hi]
      exact hval_v_a (k - us.length) (by simp at hk; omega)
  · intro k hk
    by_cases hlt : k < us.length
    · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega),
        List.getElem_append_left (by omega)]
      exact hval_u_x k hlt
    · have hge : us.length ≤ k := by omega
      rw [List.getElem_append_right hge, List.getElem_append_right (by omega),
        List.getElem_append_right (by omega)]
      have hi1 : k - hU.starts.length = k - us.length := by omega
      have hi2 : k - vs.length = k - us.length := by omega
      simp only [hi1, hi2]
      exact hval_v_x (k - us.length) (by simp at hk; omega)

set_option maxHeartbeats 800000 in
/-- **Completeness of `addDup`**: given `BankSpec cs B vs`, produce a `CState` for `st.addDup B`
together with a combined `BankSpec` on `U ++ V` encoding `vs ++ vs` (so `U` is strictly before `V`). -/
private theorem addDup_complete {st : PatBuilder} (hwf : st.WF) (cs : CState r h st)
    {B : List Orb} {vs : List ℕ} (hB : BankSpec r h cs B vs)
    (hBwf : ∀ o ∈ B, o.1 < st.size ∧ o.2 < st.size) :
    ∃ cs' : CState r h (st.addDup B).1,
      Nonempty (BankSpec r h cs' ((st.addDup B).2.1 ++ (st.addDup B).2.2) (vs ++ vs)) := by
  dsimp only [PatBuilder.addDup]
  have hn : B.length = vs.length := hB.len
  -- 1. Choose shifts D1 (for B → z1s via τ) and D2 (for z1s → z2s via σ)
  let D1 := max cs.dTau cs.maxPos + 1
  have hD1_pos : 0 < D1 := by omega
  have hD1_tau : cs.dTau ≤ D1 := by omega
  let z1Starts := hB.starts.map (· + D1)
  have hz1len : z1Starts.length = vs.length := by simp [z1Starts, hB.hstarts_len, hn]
  have hz1ord : ∀ k (hk : k + 1 < z1Starts.length),
      z1Starts[k]'(by omega) + vs[k]'(by omega) * hB.stride < z1Starts[k + 1]'(by omega) := by
    intro k hk
    have hkB : k + 1 < B.length := by rw [← hB.hstarts_len]; simpa [z1Starts] using hk
    have ho := hB.hstarts_ordered k hkB
    simp only [z1Starts, List.getElem_map]; omega
  let maxZ1 := cs.maxPos + D1
  have hz1hi : ∀ k (hk : k < z1Starts.length),
      z1Starts[k] + vs[k]'(hz1len ▸ hk) * hB.stride < maxZ1 := by
    intro k hk
    have hkB : k < B.length := by rw [← hB.hstarts_len]; simpa [z1Starts] using hk
    have hh := hB.hstarts_hi k hkB
    simp only [z1Starts, List.getElem_map, maxZ1]; omega
  let D2 := max cs.dSig maxZ1 + 1
  have hD2_pos : 0 < D2 := by omega
  have hD2_sig : cs.dSig ≤ D2 := by omega
  let z2Starts := z1Starts.map (· + D2)
  have hz2len : z2Starts.length = vs.length := by simp [z2Starts, hz1len]
  have hz2ord : ∀ k (hk : k + 1 < z2Starts.length),
      z2Starts[k]'(by omega) + vs[k]'(by omega) * hB.stride < z2Starts[k + 1]'(by omega) := by
    intro k hk
    have hk1 : k + 1 < z1Starts.length := by simpa [z2Starts] using hk
    have ho := hz1ord k hk1
    simp only [z2Starts, List.getElem_map]; omega
  let maxZ2 := maxZ1 + D2
  have hz2hi : ∀ k (hk : k < z2Starts.length),
      z2Starts[k] + vs[k]'(hz2len ▸ hk) * hB.stride < maxZ2 := by
    intro k hk
    have hk1 : k < z1Starts.length := by simpa [z2Starts] using hk
    have hh := hz1hi k hk1
    simp only [z2Starts, List.getElem_map, maxZ2]; omega
  -- 2. Allocate z1s and z2s with their shifted AP values
  let z1Vals : List (List ℕ) := (z1Starts.zip vs).map (fun p => apList p.1 hB.stride p.2)
  let z2Vals : List (List ℕ) := (z2Starts.zip vs).map (fun p => apList p.1 hB.stride p.2)
  have hz1Vlen : z1Vals.length = B.length := by simp [z1Vals, hz1len, hn]
  have hz2Vlen : z2Vals.length = B.length := by simp [z2Vals, hz2len, hn]
  have h1wf := allocMany_wf hwf B.length
  obtain ⟨st1, z1s, e1⟩ : ∃ a b, st.allocMany B.length = (a, b) := ⟨_, _, rfl⟩
  rw [e1] at h1wf ⊢; dsimp only at h1wf ⊢
  have h1c := allocMany_complete r h hwf cs z1Vals hz1Vlen
  rw [e1] at h1c; dsimp only at h1c
  obtain ⟨cs1, hval1_old, hval1_new, hsd1, hds1, hsp1, htd1, hdt1, htp1, hmp1⟩ := h1c
  have h2wf := allocMany_wf h1wf.1 B.length
  obtain ⟨st2, z2s, e2⟩ : ∃ a b, st1.allocMany B.length = (a, b) := ⟨_, _, rfl⟩
  rw [e2] at h2wf ⊢; dsimp only at h2wf ⊢
  have h2c := allocMany_complete r h h1wf.1 cs1 z2Vals hz2Vlen
  rw [e2] at h2c; dsimp only at h2c
  obtain ⟨cs2, hval2_old, hval2_new, hsd2, hds2, hsp2, htd2, hdt2, htp2, hmp2⟩ := h2c
  -- 3. Append z1s → z2s to σ-graph (constant shift D2), then place us and vs with stride D_σ'
  let Dsig' := max D2 maxZ2 + 1
  have hDsig'_pos : 0 < Dsig' := by omega
  have hsig_z1z2 : PairsOK maxZ1 D2
      (cs2.sigPts ++ shiftPairs (bankSeeds z1Starts vs hB.stride) D2) := by
    refine pairsOK_append_shift cs2.hsigOK cs2.hsigDom_pos
      (le_trans cs2.hsigDom_le (by rw [hmp2, hmp1]; omega)) hD2_pos (by rw [hds2, hds1]; exact hD2_sig)
      (bankSeeds_isChain_lt hz1len hB.hstride_pos hz1ord) fun x hx => ?_
    obtain ⟨k, hk, hxk⟩ := (mem_bankSeeds_iff hz1len).mp hx
    obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp hxk
    have hkB : k < B.length := by rw [← hB.hstarts_len]; simpa [z1Starts] using hk
    have hlo : cs2.sigDom ≤ z1Starts[k] := by
      have := hB.hstarts_ge k hkB
      simp only [z1Starts, List.getElem_map]
      have := cs2.hsigDom_le; rw [hmp2, hmp1] at this; omega
    have hhi := hz1hi k hk
    have htv : t * hB.stride < vs[k]'(hz1len ▸ hk) * hB.stride :=
      Nat.mul_lt_mul_of_pos_right ht hB.hstride_pos
    exact ⟨by omega, by omega⟩
  let uStart0 := maxZ2 + D1 + 1
  let cs2' : CState r h st2 := {
    val := cs2.val
    sigDom := maxZ1
    dSig := D2
    sigPts := cs2.sigPts ++ shiftPairs (bankSeeds z1Starts vs hB.stride) D2
    tauDom := cs2.tauDom
    dTau := cs2.dTau
    tauPts := cs2.tauPts
    maxPos := uStart0
    hsigDom_pos := by have := cs.hsigDom_pos; have := cs.hsigDom_le; omega
    hdSig_pos := hD2_pos
    hsigOK := hsig_z1z2
    htauDom_pos := cs2.htauDom_pos
    hdTau_pos := cs2.hdTau_pos
    htauOK := cs2.htauOK
    hsigDom_le := by omega
    htauDom_le := le_trans cs2.htauDom_le (by rw [hmp2, hmp1]; omega)
    facts_ok := cs2.facts_ok
    sig_ok := fun p hp f hf => cs2.sig_ok p hp f (fun q hq => hf q (List.mem_append_left _ hq))
    tau_ok := cs2.tau_ok
  }
  -- 4. Allocate us at uStart0 with stride Dsig', and vs right after us with the same stride Dsig'
  have h3wf := addSigOrbits_wf h2wf.1 B.length
  obtain ⟨st3, us, e3⟩ : ∃ a b, st2.addSigOrbits B.length = (a, b) := ⟨_, _, rfl⟩
  rw [e3] at h3wf ⊢; dsimp only at h3wf ⊢
  have h3c := addSigOrbits_complete r h h2wf.1 cs2' vs hB.hpos (start0 := uStart0) (stride := Dsig')
    le_rfl (by dsimp [cs2']; omega)
  rw [← hn, e3] at h3c; dsimp only at h3c
  obtain ⟨cs3, hval3_old, hds3, hsp3, htd3, hdt3, htp3, hmp3, hU, hUstr, hUstarts⟩ := h3c
  let vStart0 := cs3.maxPos + maxZ2 + 1
  have h4wf := addSigOrbits_wf h3wf.1 B.length
  obtain ⟨st4, vsOrbs, e4⟩ : ∃ a b, st3.addSigOrbits B.length = (a, b) := ⟨_, _, rfl⟩
  rw [e4] at h4wf ⊢; dsimp only at h4wf ⊢
  have h4c := addSigOrbits_complete r h h3wf.1 cs3 vs hB.hpos (start0 := vStart0) (stride := Dsig')
    (by omega) (by rw [hds3])
  rw [← hn, e4] at h4c; dsimp only at h4c
  obtain ⟨cs4, hval4_old, hds4, hsp4, htd4, hdt4, htp4, hmp4, hV, hVstr, hVstarts⟩ := h4c
  -- 5. Build the three τ-append steps: B → z1s (shift D1), z1s → us (bound maxZ1), z2s → vs (bound maxZ2)
  have htau1 : PairsOK cs.maxPos D1
      (cs4.tauPts ++ shiftPairs (bankSeeds hB.starts vs hB.stride) D1) := by
    refine pairsOK_append_shift cs4.htauOK cs4.htauDom_pos
      (by rw [htd4, htd3]; exact le_trans cs2.htauDom_le (by rw [hmp2, hmp1]))
      hD1_pos (by rw [hdt4, hdt3]; dsimp [cs2']; rw [hdt2, hdt1]; exact hD1_tau)
      (bankSeeds_isChain_lt (hB.hstarts_len.trans hn) hB.hstride_pos
        (fun k hk => hB.hstarts_ordered k (by rw [← hB.hstarts_len]; exact hk))) fun x hx => ?_
    obtain ⟨k, hk, hxk⟩ := (mem_bankSeeds_iff (hB.hstarts_len.trans hn)).mp hx
    obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp hxk
    have hkB : k < B.length := by rw [← hB.hstarts_len]; exact hk
    have hge : cs4.tauDom ≤ hB.starts[k] := by
      rw [htd4, htd3]; dsimp [cs2']; rw [htd2, htd1]; exact hB.hstarts_ge k hkB
    have hhi := hB.hstarts_hi k hkB
    have htv : t * hB.stride < vs[k]'(hB.len ▸ hkB) * hB.stride :=
      Nat.mul_lt_mul_of_pos_right ht hB.hstride_pos
    exact ⟨by omega, by omega⟩
  let uSeeds := bankSeeds hU.starts vs Dsig'
  let vSeeds := bankSeeds hV.starts vs Dsig'
  let z1Seeds := bankSeeds z1Starts vs hB.stride
  let z2Seeds := bankSeeds z2Starts vs hB.stride
  have hUlen : hU.starts.length = vs.length := hU.hstarts_len.trans hU.len
  have hVlen : hV.starts.length = vs.length := hV.hstarts_len.trans hV.len
  have htau2 : PairsOK maxZ1 cs3.maxPos
      ((cs4.tauPts ++ shiftPairs (bankSeeds hB.starts vs hB.stride) D1) ++ z1Seeds.zip uSeeds) := by
    refine pairsOK_append_bound htau1 (lt_of_lt_of_le cs.hsigDom_pos cs.hsigDom_le)
      (by omega) (by rw [hmp3]; have := makeStarts_le_end uStart0 Dsig' vs; omega)
      (bankSeeds_isChain_lt hz1len hB.hstride_pos hz1ord) (fun x hx => ?_)
      (bankSeeds_isChain_step hUlen (M := maxZ1) (by omega)
        (fun k hk => by rw [← hUstr]; exact hU.hstarts_ordered k (by rw [← hU.hstarts_len]; exact hk)))
      (by simp [z1Seeds, uSeeds, bankSeeds_length hz1len, bankSeeds_length hUlen]) (fun p hp => ?_)
    · obtain ⟨k, hk, hxk⟩ := (mem_bankSeeds_iff hz1len).mp hx
      obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp hxk
      have hkB : k < B.length := by rw [← hB.hstarts_len]; simpa [z1Starts] using hk
      have hhi := hz1hi k hk
      have htv : t * hB.stride < vs[k]'(hz1len ▸ hk) * hB.stride :=
        Nat.mul_lt_mul_of_pos_right ht hB.hstride_pos
      simp only [z1Starts, List.getElem_map] at hhi ⊢
      exact ⟨by omega, by omega, by omega⟩
    · have hp1 : p.1 ∈ z1Seeds := (List.of_mem_zip hp).1
      have hp2 : p.2 ∈ uSeeds := (List.of_mem_zip hp).2
      obtain ⟨k1, hk1, hxk1⟩ := (mem_bankSeeds_iff hz1len).mp hp1
      obtain ⟨t1, ht1, heq1⟩ := mem_apList_iff.mp hxk1
      have hhi1 := hz1hi k1 hk1
      have htv1 : t1 * hB.stride < vs[k1]'(hz1len ▸ hk1) * hB.stride :=
        Nat.mul_lt_mul_of_pos_right ht1 hB.hstride_pos
      obtain ⟨k2, hk2, hxk2⟩ := (mem_bankSeeds_iff hUlen).mp hp2
      obtain ⟨t2, ht2, heq2⟩ := mem_apList_iff.mp hxk2
      have hge2 : uStart0 ≤ hU.starts[k2] := by
        simpa [hUstarts] using makeStarts_ge uStart0 Dsig' vs k2 (by rw [← hUstarts]; exact hk2)
      have hhi2 : hU.starts[k2] + vs[k2]'(hUlen ▸ hk2) * Dsig' < cs3.maxPos := by
        rw [← hUstr]; exact hU.hstarts_hi k2 (by rw [← hU.hstarts_len]; exact hk2)
      have htv2 : t2 * Dsig' < vs[k2]'(hUlen ▸ hk2) * Dsig' :=
        Nat.mul_lt_mul_of_pos_right ht2 hDsig'_pos
      rw [heq1, heq2]; omega
  have htau3 : PairsOK maxZ2 cs4.maxPos
      (((cs4.tauPts ++ shiftPairs (bankSeeds hB.starts vs hB.stride) D1) ++ z1Seeds.zip uSeeds) ++
        z2Seeds.zip vSeeds) := by
    refine pairsOK_append_bound htau2 (by have := cs.hsigDom_pos; have := cs.hsigDom_le; omega)
      (by omega) (by rw [hmp4]; have := makeStarts_le_end vStart0 Dsig' vs; omega)
      (bankSeeds_isChain_lt hz2len hB.hstride_pos hz2ord) (fun x hx => ?_)
      (bankSeeds_isChain_step hVlen (M := maxZ2) (by omega)
        (fun k hk => by rw [← hVstr]; exact hV.hstarts_ordered k (by rw [← hV.hstarts_len]; exact hk)))
      (by simp [z2Seeds, vSeeds, bankSeeds_length hz2len, bankSeeds_length hVlen]) (fun p hp => ?_)
    · obtain ⟨k, hk, hxk⟩ := (mem_bankSeeds_iff hz2len).mp hx
      obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp hxk
      have hhi := hz2hi k hk
      have htv : t * hB.stride < vs[k]'(hz2len ▸ hk) * hB.stride :=
        Nat.mul_lt_mul_of_pos_right ht hB.hstride_pos
      simp only [z2Starts, List.getElem_map] at hhi ⊢
      exact ⟨by omega, by omega, by omega⟩
    · have hp1 : p.1 ∈ z2Seeds := (List.of_mem_zip hp).1
      have hp2 : p.2 ∈ vSeeds := (List.of_mem_zip hp).2
      obtain ⟨k1, hk1, hxk1⟩ := (mem_bankSeeds_iff hz2len).mp hp1
      obtain ⟨t1, ht1, heq1⟩ := mem_apList_iff.mp hxk1
      have hhi1 := hz2hi k1 hk1
      have htv1 : t1 * hB.stride < vs[k1]'(hz2len ▸ hk1) * hB.stride :=
        Nat.mul_lt_mul_of_pos_right ht1 hB.hstride_pos
      obtain ⟨k2, hk2, hxk2⟩ := (mem_bankSeeds_iff hVlen).mp hp2
      obtain ⟨t2, ht2, heq2⟩ := mem_apList_iff.mp hxk2
      have hge2 : vStart0 ≤ hV.starts[k2] := by
        simpa [hVstarts] using makeStarts_ge vStart0 Dsig' vs k2 (by rw [← hVstarts]; exact hk2)
      have hhi2 : hV.starts[k2] + vs[k2]'(hVlen ▸ hk2) * Dsig' < cs4.maxPos := by
        rw [← hVstr]; exact hV.hstarts_hi k2 (by rw [← hV.hstarts_len]; exact hk2)
      have htv2 : t2 * Dsig' < vs[k2]'(hVlen ▸ hk2) * Dsig' :=
        Nat.mul_lt_mul_of_pos_right ht2 hDsig'_pos
      have hu_le : uStart0 ≤ cs3.maxPos := by rw [hmp3]; exact Nat.le_of_lt (makeStarts_le_end uStart0 Dsig' vs)
      rw [heq1, heq2]; omega
  -- 6. Verify values of B, z1s, z2s, us, vs in cs4.val
  have hsz01 : st.size ≤ st1.size := by
    have := allocMany_size st B.length; rw [e1] at this; dsimp only at this; omega
  have hsz12 : st1.size ≤ st2.size := by
    have := allocMany_size st1 B.length; rw [e2] at this; dsimp only at this; omega
  have hsz23 : st2.size ≤ st3.size := by
    have := addSigOrbits_size st2 B.length; rw [e3] at this; dsimp only at this; omega
  have hval4_0 : ∀ a < st.size, cs4.val a = cs.val a := fun a ha => by
    rw [hval4_old a (by omega), hval3_old a (by omega), hval2_old a (by omega), hval1_old a ha]
  have hz1_len_eq : z1s.length = B.length := by
    have := allocMany_length st B.length; rw [e1] at this; exact this
  have hz2_len_eq : z2s.length = B.length := by
    have := allocMany_length st1 B.length; rw [e2] at this; exact this
  have hus_len_eq : us.length = B.length := by
    have := addSigOrbits_length st2 B.length; rw [e3] at this; exact this
  have hvs_len_eq : vsOrbs.length = B.length := by
    have := addSigOrbits_length st3 B.length; rw [e4] at this; exact this
  have hval4_z1 : ∀ k (hk : k < z1s.length),
      cs4.val z1s[k] = apList (z1Starts[k]'(by omega))
        hB.stride (vs[k]'(by omega)) := by
    intro k hk
    have hlt1 : z1s[k] < st1.size := h1wf.2 z1s[k] (List.getElem_mem hk)
    rw [hval4_old _ (by omega), hval3_old _ (by omega), hval2_old _ hlt1, hval1_new k hk (by omega)]
    simp [z1Vals]
  have hval4_z2 : ∀ k (hk : k < z2s.length),
      cs4.val z2s[k] = apList (z2Starts[k]'(by omega))
        hB.stride (vs[k]'(by omega)) := by
    intro k hk
    have hlt2 : z2s[k] < st2.size := h2wf.2 z2s[k] (List.getElem_mem hk)
    rw [hval4_old _ (by omega), hval3_old _ hlt2, hval2_new k hk (by omega)]
    simp [z2Vals]
  have hval4_u_a : ∀ k (hk : k < us.length), cs4.val us[k].1 = [hU.starts[k]'(hU.hstarts_len ▸ hk)] := by
    intro k hk
    rw [hval4_old _ (h3wf.2 us[k] (List.getElem_mem hk)).1]
    exact hU.val_a k hk
  have hval4_u_x : ∀ k (hk : k < us.length),
      cs4.val us[k].2 = apList (hU.starts[k]'(hU.hstarts_len ▸ hk)) Dsig' (vs[k]'(hU.len ▸ hk)) := by
    intro k hk
    rw [hval4_old _ (h3wf.2 us[k] (List.getElem_mem hk)).2, ← hUstr]
    exact hU.val_x k hk
  -- 7. Assemble cs5 and combined BankSpec on us ++ vsOrbs
  have hsig_sub : ∀ q ∈ shiftPairs z1Seeds D2, q ∈ cs4.sigPts := fun q hq =>
    hsp4 q (hsp3 q (List.mem_append_right _ hq))
  let tauPts5 := (((cs4.tauPts ++ shiftPairs (bankSeeds hB.starts vs hB.stride) D1) ++
    z1Seeds.zip uSeeds) ++ z2Seeds.zip vSeeds)
  obtain ⟨cs5, hval5, htd5, hmp5⟩ : ∃ cs5 : CState r h ({
      st4 with
      sig := st4.sig ++ z1s.zip z2s
      tau := st4.tau ++ (B.map Prod.snd).zip z1s ++ z1s.zip (us.map Prod.snd) ++ z2s.zip (vsOrbs.map Prod.snd)
    }), cs5.val = cs4.val ∧ cs5.tauDom = maxZ2 ∧ cs5.maxPos = cs4.maxPos := ⟨{
    val := cs4.val
    sigDom := cs4.sigDom
    dSig := cs4.dSig
    sigPts := cs4.sigPts
    tauDom := maxZ2
    dTau := cs4.maxPos
    tauPts := tauPts5
    maxPos := cs4.maxPos
    hsigDom_pos := cs4.hsigDom_pos
    hdSig_pos := cs4.hdSig_pos
    hsigOK := cs4.hsigOK
    htauDom_pos := by have := cs.hsigDom_pos; have := cs.hsigDom_le; omega
    hdTau_pos := by
      have := cs4.hsigDom_pos; have := cs4.hsigDom_le; omega
    htauOK := htau3
    hsigDom_le := cs4.hsigDom_le
    htauDom_le := by
      have h1 : uStart0 ≤ cs3.maxPos := by rw [hmp3]; exact Nat.le_of_lt (makeStarts_le_end uStart0 Dsig' vs)
      have h2 : vStart0 ≤ cs4.maxPos := by rw [hmp4]; exact Nat.le_of_lt (makeStarts_le_end vStart0 Dsig' vs)
      omega
    facts_ok := cs4.facts_ok
    sig_ok := fun p hp f hf => by
      simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · exact cs4.sig_ok p hp f hf
      · obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
        have hkB : k < B.length := by simp [hz1_len_eq, hz2_len_eq] at hk; exact hk
        have hpk' : p = (z1s[k]'(by omega), z2s[k]'(by omega)) := by
          rw [← hpk, List.getElem_zip]
        rw [hpk']; dsimp only
        rw [hval4_z1 k (by omega), hval4_z2 k (by omega)]
        have hmem_sp : ∀ q ∈ shiftPairs (apList (z1Starts[k]'(by rw [hz1len, ← hn]; exact hkB))
            hB.stride (vs[k]'(hn ▸ hkB))) D2, f q.1 = q.2 := by
          intro q hq
          have hq1 : q ∈ shiftPairs z1Seeds D2 := by
            simp only [shiftPairs, List.mem_map] at hq ⊢
            obtain ⟨x, hx, rfl⟩ := hq
            exact ⟨x, (mem_bankSeeds_iff hz1len).mpr ⟨k, by rw [hz1len, ← hn]; exact hkB, hx⟩, rfl⟩
          exact hf q (hsig_sub q hq1)
        rw [map_eq_of_shiftPairs hmem_sp, apList_map_add]
        simp [z2Starts]
    tau_ok := fun p hp f hf => by
      simp only [List.mem_append] at hp
      rcases hp with ((hp | hp) | hp) | hp
      · exact cs4.tau_ok p hp f (fun q hq => hf q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hq))))
      · obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
        have hkB : k < B.length := by simp [hz1_len_eq] at hk; exact hk
        have hpk' : p = (B[k].2, z1s[k]'(by omega)) := by
          rw [← hpk, List.getElem_zip, List.getElem_map]
        rw [hpk']; dsimp only
        rw [hval4_0 B[k].2 (hBwf B[k] (List.getElem_mem hkB)).2, hB.val_x k hkB, hval4_z1 k (by omega)]
        have hmem_sp : ∀ q ∈ shiftPairs (apList (hB.starts[k]'(hB.hstarts_len ▸ hkB))
            hB.stride (vs[k]'(hn ▸ hkB))) D1, f q.1 = q.2 := by
          intro q hq
          have hq1 : q ∈ shiftPairs (bankSeeds hB.starts vs hB.stride) D1 := by
            simp only [shiftPairs, List.mem_map] at hq ⊢
            obtain ⟨x, hx, rfl⟩ := hq
            exact ⟨x, (mem_bankSeeds_iff (hB.hstarts_len.trans hn)).mpr ⟨k, hB.hstarts_len ▸ hkB, hx⟩, rfl⟩
          exact hf q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq1)))
        rw [map_eq_of_shiftPairs hmem_sp, apList_map_add]
        simp [z1Starts]
      · obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
        have hkB : k < B.length := by simp [hz1_len_eq, hus_len_eq] at hk; exact hk
        have hpk' : p = (z1s[k]'(by omega), us[k].2) := by
          rw [← hpk, List.getElem_zip, List.getElem_map]
        rw [hpk']; dsimp only
        rw [hval4_z1 k (by omega), hval4_u_x k (by omega)]
        refine map_eq_of_zip (by simp [apList]) (fun q hq => ?_)
        have hq' := mem_zip_bankSeeds_of_block hz1len hUlen (k := k) (by rw [← hn]; exact hkB) hq
        exact hf q (List.mem_append_left _ (List.mem_append_right _ hq'))
      · obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
        have hkB : k < B.length := by simp [hz2_len_eq, hvs_len_eq] at hk; exact hk
        have hpk' : p = (z2s[k]'(by omega), vsOrbs[k].2) := by
          rw [← hpk, List.getElem_zip, List.getElem_map]
        rw [hpk']; dsimp only
        rw [hval4_z2 k (by omega), hV.val_x k (by omega), hVstr]
        refine map_eq_of_zip (by simp [apList]) (fun q hq => ?_)
        have hq' := mem_zip_bankSeeds_of_block hz2len hVlen (k := k) (by rw [← hn]; exact hkB) hq
        exact hf q (List.mem_append_right _ hq')
  }, rfl, rfl, rfl⟩
  refine ⟨cs5, ⟨bankSpec_append r h hU hV hUstr hVstr hDsig'_pos
    (fun k hk => by rw [hval5]; exact hval4_u_a k hk)
    (fun k hk => by rw [hval5]; exact hval4_u_x k hk)
    (fun k hk => by rw [hval5]; exact hV.val_a k hk)
    (fun k hk => by rw [hval5, ← hVstr]; exact hV.val_x k hk)
    (fun k hk => by
      rw [htd5]
      have hge := makeStarts_ge uStart0 Dsig' vs k (by rw [← hUstarts, hU.hstarts_len]; exact hk)
      simp only [← hUstarts] at hge; omega)
    (fun k hk => by
      rw [htd5]
      have hge := makeStarts_ge vStart0 Dsig' vs k (by rw [← hVstarts, hV.hstarts_len]; exact hk)
      simp only [← hVstarts] at hge
      have h1 : uStart0 ≤ cs3.maxPos := by rw [hmp3]; exact Nat.le_of_lt (makeStarts_le_end uStart0 Dsig' vs)
      omega)
    (fun k hk j hj => by
      have hhi := hU.hstarts_hi k hk; rw [hUstr] at hhi
      have hge := makeStarts_ge vStart0 Dsig' vs j (by rw [← hVstarts, hV.hstarts_len]; exact hj)
      simp only [← hVstarts] at hge; omega)
    (fun k hk => by
      rw [hmp5]
      have hhi := hU.hstarts_hi k hk; rw [hUstr] at hhi
      have h2 : vStart0 ≤ cs4.maxPos := by rw [hmp4]; exact Nat.le_of_lt (makeStarts_le_end vStart0 Dsig' vs)
      omega)
    (fun k hk => by
      rw [hmp5]; have hhi := hV.hstarts_hi k hk; rwa [hVstr] at hhi)⟩⟩

private theorem apList_add (a d m n : ℕ) :
    apList a d (m + n) = apList a d m ++ apList (a + m * d) d n := by
  induction n with
  | zero => simp [apList]
  | succ n ih =>
    rw [← Nat.add_assoc, apList_succ_right, apList_succ_right, ih, List.append_assoc]
    congr 2
    simp only [Nat.add_mul, Nat.add_assoc]

private theorem addDup_fst_length (st : PatBuilder) (B : List Orb) :
    (st.addDup B).2.1.length = B.length := by
  simp [PatBuilder.addDup, addSigOrbits_length]

private theorem addDup_snd_length (st : PatBuilder) (B : List Orb) :
    (st.addDup B).2.2.length = B.length := by
  simp [PatBuilder.addDup, addSigOrbits_length]

/-- Assign a single fresh point allocated by `st.alloc` to value `v`, leaving existing points
and partial maps unchanged. -/
private theorem alloc_complete {st : PatBuilder} (hwf : st.WF) (cs : CState r h st) (v : List ℕ) :
    ∃ cs' : CState r h (st.alloc).1,
      (∀ a < st.size, cs'.val a = cs.val a) ∧
      cs'.val (st.alloc).2 = v ∧
      cs'.sigDom = cs.sigDom ∧ cs'.dSig = cs.dSig ∧ cs'.sigPts = cs.sigPts ∧
      cs'.tauDom = cs.tauDom ∧ cs'.dTau = cs.dTau ∧ cs'.tauPts = cs.tauPts ∧
      cs'.maxPos = cs.maxPos := by
  let val' : ℕ → List ℕ := fun idx => if idx = st.size then v else cs.val idx
  have hval_old : ∀ a < st.size, val' a = cs.val a := fun a ha => by simp [val', Nat.ne_of_lt ha]
  refine ⟨{
    val := val'
    sigDom := cs.sigDom
    dSig := cs.dSig
    sigPts := cs.sigPts
    tauDom := cs.tauDom
    dTau := cs.dTau
    tauPts := cs.tauPts
    maxPos := cs.maxPos
    hsigDom_pos := cs.hsigDom_pos
    hdSig_pos := cs.hdSig_pos
    hsigOK := cs.hsigOK
    htauDom_pos := cs.htauDom_pos
    hdTau_pos := cs.hdTau_pos
    htauOK := cs.htauOK
    hsigDom_le := cs.hsigDom_le
    htauDom_le := cs.htauDom_le
    facts_ok := fun fb hfb => by
      rw [RawFx.Holds_congr r h (hwf.facts_wf fb hfb) (fun a ha => by rw [hval_old a ha])]
      exact cs.facts_ok fb hfb
    sig_ok := fun p hp f hf => by
      have hpw := hwf.sig_wf p hp
      change (val' p.1).map f = val' p.2
      rw [hval_old p.1 hpw.1, hval_old p.2 hpw.2]
      exact cs.sig_ok p hp f hf
    tau_ok := fun p hp f hf => by
      have hpw := hwf.tau_wf p hp
      change (val' p.1).map f = val' p.2
      rw [hval_old p.1 hpw.1, hval_old p.2 hpw.2]
      exact cs.tau_ok p hp f hf
  }, hval_old, by simp [val', PatBuilder.alloc], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Helper: build the `IsChain (· < ·)` proof for `a :: b :: (List.range n).map (· + c)` when `a < b < c`. -/
private theorem isChain_two_cons_range {a b c n : ℕ} (hab : a < b) (hbc : b < c) :
    List.IsChain (· < ·) (a :: b :: (List.range n).map (· + c)) := by
  have hr : List.IsChain (· < ·) ((List.range n).map (· + c)) := by
    rw [List.isChain_iff_pairwise, List.pairwise_map]
    exact List.pairwise_lt_range.imp fun {x y} hxy => by omega
  refine List.isChain_cons_cons.mpr ⟨hab, ?_⟩
  cases n with
  | zero => exact List.isChain_singleton b
  | succ n' =>
    have hcons : (List.range (n' + 1)).map (· + c) = c :: (List.range n').map (· + (c + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ List.cons (by simp) (List.map_congr_left fun t _ => by simp; omega)
    rw [hcons] at hr ⊢
    exact List.isChain_cons_cons.mpr ⟨hbc, hr⟩

/-- Helper: build the `IsChain (· < ·)` proof for `a :: (List.range n).map (· + c)` when `a < c`. -/
private theorem isChain_one_cons_range {a c n : ℕ} (hac : a < c) :
    List.IsChain (· < ·) (a :: (List.range n).map (· + c)) := by
  have hr : List.IsChain (· < ·) ((List.range n).map (· + c)) := by
    rw [List.isChain_iff_pairwise, List.pairwise_map]
    exact List.pairwise_lt_range.imp fun {x y} hxy => by omega
  cases n with
  | zero => exact List.isChain_singleton a
  | succ n' =>
    have hcons : (List.range (n' + 1)).map (· + c) = c :: (List.range n').map (· + (c + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ List.cons (by simp) (List.map_congr_left fun t _ => by simp; omega)
    rw [hcons] at hr ⊢
    exact List.isChain_cons_cons.mpr ⟨hac, hr⟩

/-- Helper: any list of length ≥ 2 splits as `xs[0] :: xs[1] :: xs.tail.tail`. -/
private theorem list_eq_cons_cons_tail {α : Type*} (xs : List α) (h : 2 ≤ xs.length) :
    xs = xs[0]'(by omega) :: xs[1]'(by omega) :: xs.tail.tail := by
  rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at h
  · simp at h
  · rfl

/-- Helper: given a `CState` on `st5` with bare points `b3Bare` assigned to
`apList (makeStarts b3Start0 D vs)[k] D vs[k]` lying in `[cs5.tauDom, b3End)`, allocate
fresh σ-orbits `B4 = st5.addSigOrbits vs.length` and link `b3Bare → B4` via `τ`. -/
private theorem finishBankTau_complete {st5 : PatBuilder} (h5wf : st5.WF) (cs5 : CState r h st5)
    {b3Bare : List ℕ} {vs : List ℕ} {b3Start0 D : ℕ}
    (hD_pos : 0 < D) (hpos : ∀ k (hk : k < vs.length), 0 < vs[k])
    (hb3_len : b3Bare.length = vs.length)
    (hb3_wf : ∀ a ∈ b3Bare, a < st5.size)
    (hb3_ge : cs5.tauDom ≤ b3Start0)
    (hb3_end_le_max : makeStartsEnd b3Start0 D vs ≤ cs5.maxPos)
    (hmax_ge_shift : makeStartsEnd b3Start0 D vs + cs5.dTau + 1 ≤ cs5.maxPos)
    (hval_b3 : ∀ k (hk : k < b3Bare.length),
      cs5.val b3Bare[k] = apList ((makeStarts b3Start0 D vs)[k]'(by rw [makeStarts_length]; omega)) D
        (vs[k]'(by omega))) :
    let p6 := st5.addSigOrbits vs.length
    ∃ cs7 : CState r h { p6.1 with tau := p6.1.tau ++ b3Bare.zip (p6.2.map Prod.snd) },
      Nonempty (BankSpec r h cs7 p6.2 vs) := by
  dsimp only
  let b3Starts := makeStarts b3Start0 D vs
  let b3End := makeStartsEnd b3Start0 D vs
  have hb3len : b3Starts.length = vs.length := makeStarts_length b3Start0 D vs
  let Dsig4 := max (max cs5.dSig cs5.dTau) b3End + 1
  have hDsig4_pos : 0 < Dsig4 := by omega
  have h6wf := addSigOrbits_wf h5wf vs.length
  have h6c := addSigOrbits_complete r h h5wf cs5 vs hpos (start0 := cs5.maxPos) (stride := Dsig4)
    le_rfl (by omega)
  have hB4len : (st5.addSigOrbits vs.length).2.length = vs.length := addSigOrbits_length st5 vs.length
  obtain ⟨st6, B4, e6⟩ : ∃ a b, st5.addSigOrbits vs.length = (a, b) := ⟨_, _, rfl⟩
  rw [e6] at h6wf h6c hB4len ⊢; dsimp only at h6wf h6c hB4len ⊢
  obtain ⟨cs6, hval6_old, hds6, hsp6, htd6, hdt6, htp6, hmp6, hB4, hB4str, hB4starts⟩ := h6c
  have hB4_slen : hB4.starts.length = vs.length := hB4.hstarts_len.trans hB4.len
  have htau7 : PairsOK b3End cs6.maxPos
      (cs6.tauPts ++ (bankSeeds b3Starts vs D).zip (bankSeeds hB4.starts vs Dsig4)) := by
    refine pairsOK_append_bound (M := b3End) cs6.htauOK cs6.htauDom_pos
      (by rw [htd6]; have := makeStarts_le_end b3Start0 D vs; omega)
      (by rw [hdt6, hmp6]; have := makeStarts_le_end cs5.maxPos Dsig4 vs; omega)
      (bankSeeds_isChain_lt hb3len hD_pos (fun k hk => makeStarts_ordered b3Start0 D vs k hk))
      (fun x hx => by
        obtain ⟨k, hk, hxk⟩ := (mem_bankSeeds_iff hb3len).mp hx
        obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp hxk
        have hge : b3Start0 ≤ b3Starts[k] := makeStarts_ge b3Start0 D vs k hk
        have hhi : b3Starts[k] + vs[k]'(hb3len ▸ hk) * D < b3End := makeStarts_hi b3Start0 D vs k hk
        have h1 : t * D < vs[k]'(hb3len ▸ hk) * D := Nat.mul_lt_mul_of_pos_right ht hD_pos
        rw [htd6]; exact ⟨by omega, by omega, by omega⟩)
      (bankSeeds_isChain_step hB4_slen (by omega)
        (fun k hk => by rw [← hB4str]; exact hB4.hstarts_ordered k (by rw [← hB4.hstarts_len]; exact hk)))
      (by rw [bankSeeds_length hb3len, bankSeeds_length hB4_slen])
      (fun q hq => by
        have hqx := (List.of_mem_zip hq).1
        have hqy := (List.of_mem_zip hq).2
        obtain ⟨k1, hk1, hx1⟩ := (mem_bankSeeds_iff hb3len).mp hqx
        obtain ⟨t1, ht1, hq1⟩ := mem_apList_iff.mp hx1
        have hhi1 : b3Starts[k1] + vs[k1]'(hb3len ▸ hk1) * D < b3End := makeStarts_hi b3Start0 D vs k1 hk1
        have h1 : t1 * D < vs[k1]'(hb3len ▸ hk1) * D := Nat.mul_lt_mul_of_pos_right ht1 hD_pos
        obtain ⟨k2, hk2, hy2⟩ := (mem_bankSeeds_iff hB4_slen).mp hqy
        obtain ⟨t2, ht2, hq2⟩ := mem_apList_iff.mp hy2
        have hge2 := makeStarts_ge cs5.maxPos Dsig4 vs k2 (by rw [← hB4starts]; exact hk2)
        simp only [← hB4starts] at hge2
        have hhi2 := hB4.hstarts_hi k2 (by rw [← hB4.hstarts_len]; exact hk2)
        rw [hB4str] at hhi2
        have h2 : t2 * Dsig4 < vs[k2]'(hB4_slen ▸ hk2) * Dsig4 :=
          Nat.mul_lt_mul_of_pos_right ht2 hDsig4_pos
        rw [hdt6]; exact ⟨by omega, by omega, by omega⟩)
  obtain ⟨cs7, hval7, htd7, hmp7⟩ : ∃ cs7 : CState r h {
      st6 with tau := st6.tau ++ b3Bare.zip (B4.map Prod.snd)
    }, cs7.val = cs6.val ∧ cs7.tauDom = b3End ∧ cs7.maxPos = cs6.maxPos := ⟨{
    val := cs6.val
    sigDom := cs6.sigDom
    dSig := cs6.dSig
    sigPts := cs6.sigPts
    tauDom := b3End
    dTau := cs6.maxPos
    tauPts := cs6.tauPts ++ (bankSeeds b3Starts vs D).zip (bankSeeds hB4.starts vs Dsig4)
    maxPos := cs6.maxPos
    hsigDom_pos := cs6.hsigDom_pos
    hdSig_pos := cs6.hdSig_pos
    hsigOK := cs6.hsigOK
    htauDom_pos := by have := makeStarts_le_end b3Start0 D vs; omega
    hdTau_pos := by have := cs6.hsigDom_pos; have := cs6.hsigDom_le; omega
    htauOK := htau7
    hsigDom_le := cs6.hsigDom_le
    htauDom_le := by rw [hmp6]; have := makeStarts_le_end cs5.maxPos Dsig4 vs; omega
    facts_ok := cs6.facts_ok
    sig_ok := cs6.sig_ok
    tau_ok := fun p hp f hf => by
      rcases List.mem_append.mp hp with hp | hp
      · exact cs6.tau_ok p hp f (fun q hq => hf q (List.mem_append_left _ hq))
      · obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
        have hkV : k < vs.length := by simp [hb3_len, hB4len] at hk; exact hk
        have hpk' : p = (b3Bare[k]'(by omega), B4[k]'(by omega) |>.2) := by
          rw [← hpk, List.getElem_zip, List.getElem_map]
        rw [hpk']; dsimp only
        have hb3k_lt : b3Bare[k]'(by omega) < st5.size := hb3_wf _ (List.getElem_mem (by omega))
        rw [hval6_old _ hb3k_lt, hval_b3 k (by omega), hB4.val_x k (by omega), hB4str]
        refine map_eq_of_zip (by simp [apList_length]) fun q hq => ?_
        have hq' := mem_zip_bankSeeds_of_block hb3len hB4_slen (k := k) hkV hq
        exact hf q (List.mem_append_right _ hq')
  }, rfl, rfl, rfl⟩
  refine ⟨cs7, ⟨⟨hB4.len, hB4.hpos, Dsig4, hDsig4_pos, hB4.starts, hB4.hstarts_len,
    fun k hk => by
      rw [htd7]
      have hge := makeStarts_ge cs5.maxPos Dsig4 vs k (by rw [← hB4starts, hB4.hstarts_len]; exact hk)
      simp only [← hB4starts] at hge; omega,
    fun k hk => by rw [← hB4str]; exact hB4.hstarts_ordered k hk,
    fun k hk => by rw [hmp7, ← hB4str]; exact hB4.hstarts_hi k hk,
    fun k hk => by rw [hval7]; exact hB4.val_a k hk,
    fun k hk => by rw [hval7, ← hB4str]; exact hB4.val_x k hk⟩⟩⟩

set_option maxHeartbeats 800000 in
/-- **Completeness of `addEqAdd`**: if `vs[i] + vs[j] = vs[r']`, produce a `CState` and fresh
`BankSpec` for `st.addEqAdd B i j r'`. -/
private theorem addEqAdd_complete {st : PatBuilder} (hpos : 0 < st.size) (hwf : st.WF)
    (cs : CState r h st) {B : List Orb} {vs : List ℕ} (hB : BankSpec r h cs B vs)
    (hBwf : ∀ o ∈ B, o.1 < st.size ∧ o.2 < st.size)
    {i j r' : ℕ} (hi : i < B.length) (hj : j < B.length) (hr' : r' < B.length)
    (heq : vs[i]'(hB.len ▸ hi) + vs[j]'(hB.len ▸ hj) = vs[r']'(hB.len ▸ hr')) :
    ∃ cs' : CState r h (st.addEqAdd B i j r').1,
      Nonempty (BankSpec r h cs' (st.addEqAdd B i j r').2 vs) := by
  dsimp only [PatBuilder.addEqAdd]
  have hn : B.length = vs.length := hB.len
  set V := B.length
  set vi := vs[i]'(hn ▸ hi)
  set vj := vs[j]'(hn ▸ hj)
  set vr := vs[r']'(hn ▸ hr')
  have hvi_pos : 0 < vi := hB.hpos i (hn ▸ hi)
  have hvj_pos : 0 < vj := hB.hpos j (hn ▸ hj)
  -- 1. First duplication: st.addDup B → (st1, u1, v1)
  have h1wf := addDup_wf hwf hBwf
  have h1sz := addDup_size_ge st B
  have h1c := addDup_complete r h hwf cs hB hBwf
  have hu1len : (st.addDup B).2.1.length = V := addDup_fst_length st B
  have hv1len : (st.addDup B).2.2.length = V := addDup_snd_length st B
  obtain ⟨st1, u1, v1, e1⟩ : ∃ a b c, st.addDup B = (a, b, c) := ⟨_, _, _, rfl⟩
  rw [e1] at h1wf h1sz h1c hu1len hv1len ⊢; dsimp only at h1wf h1sz h1c hu1len hv1len ⊢
  obtain ⟨cs1, ⟨hUV1⟩⟩ := h1c
  set wi := u1.getD i (0, 0)
  set B1 := wi :: v1
  set vs1 := vi :: vs
  have hB1wf : ∀ o ∈ B1, o.1 < st1.size ∧ o.2 < st1.size := by
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact getD_orb_wf (by omega) h1wf.2.1
    · exact h1wf.2.2 o ho
  -- Extract BankSpec on B1 = wi :: v1 encoding vs1 = vi :: vs
  have hB1_ext := bankSpec_extract r h hUV1 (i :: (List.range V).map (· + V))
    (isChain_one_cons_range hi) (by
      intro k hk
      cases k with
      | zero => simp [hu1len, hv1len]; omega
      | succ k' =>
        simp only [List.length_cons, List.length_map, List.length_range] at hk
        simp [hu1len, hv1len]; omega)
  have hB1_eq_orb : (i :: (List.range V).map (· + V)).map (fun t => (u1 ++ v1).getD t (0, 0)) = B1 := by
    refine List.ext_getElem (by simp [B1, hv1len]) fun k hk1 hk2 => ?_
    cases k with
    | zero =>
      simp only [List.map_cons, List.getElem_cons_zero, B1, wi, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    | succ k' =>
      have hk' : k' < V := by simp [B1, hv1len] at hk2; exact hk2
      simp only [List.map_cons, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
        B1, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega)]
      have hidx : k' + V - u1.length = k' := by omega
      rw [hidx, List.getElem?_eq_getElem (by omega)]; rfl
  have hB1_eq_vs : (i :: (List.range V).map (· + V)).map (fun t => (vs ++ vs).getD t 0) = vs1 := by
    refine List.ext_getElem (by simp [vs1, hn]) fun k hk1 hk2 => ?_
    cases k with
    | zero =>
      simp only [List.map_cons, List.getElem_cons_zero, vs1, vi, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]; rfl
    | succ k' =>
      have hk' : k' < V := by simp [vs1] at hk2; omega
      simp only [List.map_cons, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
        vs1, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega)]
      have hidx : k' + V - vs.length = k' := by omega
      rw [hidx, List.getElem?_eq_getElem (by omega)]; rfl
  rw [hB1_eq_orb, hB1_eq_vs] at hB1_ext
  -- 2. Second duplication: st1.addDup B1 → (st2, u2, v2)
  have h2wf := addDup_wf h1wf.1 hB1wf
  have h2sz := addDup_size_ge st1 B1
  have h2c := addDup_complete r h h1wf.1 cs1 hB1_ext hB1wf
  have hu2len : (st1.addDup B1).2.1.length = V + 1 := by simpa [B1, hv1len] using addDup_fst_length st1 B1
  have hv2len : (st1.addDup B1).2.2.length = V + 1 := by simpa [B1, hv1len] using addDup_snd_length st1 B1
  obtain ⟨st2, u2, v2, e2⟩ : ∃ a b c, st1.addDup B1 = (a, b, c) := ⟨_, _, _, rfl⟩
  rw [e2] at h2wf h2sz h2c hu2len hv2len ⊢; dsimp only at h2wf h2sz h2c hu2len hv2len ⊢
  obtain ⟨cs2, ⟨hUV2⟩⟩ := h2c
  set w1 := u2.getD 0 (0, 0)
  set w2 := u2.getD (j + 1) (0, 0)
  set B2 := v2.tail
  have hB2len : B2.length = V := by simp [B2, hv2len]
  have hw1_wf : w1.1 < st2.size ∧ w1.2 < st2.size := getD_orb_wf (by omega) h2wf.2.1
  have hw2_wf : w2.1 < st2.size ∧ w2.2 < st2.size := getD_orb_wf (by omega) h2wf.2.1
  have hB2_wf : ∀ o ∈ B2, o.1 < st2.size ∧ o.2 < st2.size := fun o ho =>
    h2wf.2.2 o (List.mem_of_mem_tail ho)
  -- Extract BankSpec on w1 :: w2 :: B2 encoding vi :: vj :: vs
  have hExt := bankSpec_extract r h hUV2 (0 :: (j + 1) :: (List.range V).map (· + (V + 2)))
    (isChain_two_cons_range (by omega) (by omega)) (by
      intro k hk
      cases k with
      | zero => simp [hu2len, hv2len]
      | succ k' =>
        cases k' with
        | zero => simp [hu2len, hv2len]; omega
        | succ k'' =>
          simp only [List.length_cons, List.length_map, List.length_range] at hk
          simp [hu2len, hv2len]; omega)
  have hExt_eq_orb : (0 :: (j + 1) :: (List.range V).map (· + (V + 2))).map
      (fun t => (u2 ++ v2).getD t (0, 0)) = w1 :: w2 :: B2 := by
    refine List.ext_getElem (by simp [hB2len]) fun k hk1 hk2 => ?_
    cases k with
    | zero =>
      simp only [List.map_cons, List.getElem_cons_zero, w1, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    | succ k' =>
      cases k' with
      | zero =>
        simp only [List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero, w2,
          List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega)]
      | succ k'' =>
        simp only [List.length_cons, hB2len] at hk2
        simp only [List.map_cons, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
          List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega)]
        have hidx : k'' + (V + 2) - u2.length = k'' + 1 := by omega
        rw [hidx, List.getElem?_eq_getElem (by omega)]
        simp [B2]
  have hExt_eq_vs : (0 :: (j + 1) :: (List.range V).map (· + (V + 2))).map
      (fun t => (vs1 ++ vs1).getD t 0) = vi :: vj :: vs := by
    refine List.ext_getElem (by simp [hn]) fun k hk1 hk2 => ?_
    cases k with
    | zero =>
      simp only [List.map_cons, List.getElem_cons_zero, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [vs1])]
      simp [vs1]
    | succ k' =>
      cases k' with
      | zero =>
        simp only [List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero,
          List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp [vs1]; omega)]
        simp only [vs1, List.getElem?_cons_succ, List.getElem?_eq_getElem (by omega : j < vs.length),
          Option.getD_some]; rfl
      | succ k'' =>
        have hk'' : k'' < vs.length := by simp at hk2; exact hk2
        simp only [List.map_cons, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
          List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp [vs1]; omega)]
        have hidx : k'' + (V + 2) - vs1.length = k'' + 1 := by simp [vs1]; omega
        rw [hidx]
        simp only [vs1, List.getElem?_cons_succ, List.getElem?_eq_getElem hk'', Option.getD_some]
  rw [hExt_eq_orb, hExt_eq_vs] at hExt
  -- 3. Build st3 (10 gadget points) with stride D > max(dSig, dTau, maxPos)
  let D := max (max cs2.dSig cs2.dTau) cs2.maxPos + 1
  have hD_pos : 0 < D := by omega
  let a0 := cs2.maxPos + D + 1
  let m0 := a0 + vi * D
  let c0 := m0 + vj * D
  have hc0_eq : c0 = a0 + (vi + vj) * D := by simp only [c0, m0, Nat.add_mul]; omega
  set st3 : PatBuilder := {
    size := st2.size + 10
    facts := st2.facts ++ rawSeedFacts st2.size ++ rawSeedFacts (st2.size + 1) ++
      rawSeedFacts (st2.size + 2) ++
      rawOrbitFacts st2.size (st2.size + 1) (st2.size + 3) (st2.size + 4) (st2.size + 5) ++
      rawOrbitFacts (st2.size + 1) (st2.size + 2) (st2.size + 6) (st2.size + 7) (st2.size + 8) ++
      [(.sum (st2.size + 6) (st2.size + 3) (st2.size + 9), true)]
    sig := st2.sig ++ [(st2.size + 3, st2.size + 4), (st2.size + 6, st2.size + 7)]
    tau := st2.tau
  }
  have hst3sz : st3.size = st2.size + 10 := rfl
  have h3wf : st3.WF := by
    refine ⟨?_, ?_, h2wf.1.mono_tau (by omega)⟩
    · intro fb hfb
      dsimp only [st3] at hfb ⊢
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfb
      rcases hfb with ((((((hfb | hfb) | hfb) | hfb) | hfb) | hfb) | rfl)
      · exact h2wf.1.mono_facts (by omega) fb hfb
      · exact rawSeedFacts_wf (by omega) fb hfb
      · exact rawSeedFacts_wf (by omega) fb hfb
      · exact rawSeedFacts_wf (by omega) fb hfb
      · exact rawOrbitFacts_wf (by omega) (by omega) (by omega) (by omega) (by omega) fb hfb
      · exact rawOrbitFacts_wf (by omega) (by omega) (by omega) (by omega) (by omega) fb hfb
      · exact ⟨by omega, by omega, by omega⟩
    · intro p hp
      dsimp only [st3] at hp ⊢
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | rfl | rfl
      · exact h2wf.1.mono_sig (by omega) p hp
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
  let val3 : ℕ → List ℕ := fun idx =>
    if idx < st2.size then cs2.val idx
    else match idx - st2.size with
      | 0 => [a0]
      | 1 => [m0]
      | 2 => [c0]
      | 3 => apList a0 D vi
      | 4 => apList (a0 + D) D vi
      | 5 => apList a0 D (vi + 1)
      | 6 => apList m0 D vj
      | 7 => apList (m0 + D) D vj
      | 8 => apList m0 D (vj + 1)
      | 9 => apList a0 D (vi + vj)
      | _ => cs2.val idx
  have hval3_old : ∀ x < st2.size, val3 x = cs2.val x := fun x hx => by simp [val3, hx]
  have hsig3 : PairsOK c0 D (cs2.sigPts ++ shiftPairs (apList a0 D (vi + vj)) D) := by
    refine pairsOK_append_shift cs2.hsigOK cs2.hsigDom_pos
      (le_trans cs2.hsigDom_le (by omega)) hD_pos (by omega)
      (apList_isChain hD_pos (vi + vj)) fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp hx
    have h1 : t * D < (vi + vj) * D := Nat.mul_lt_mul_of_pos_right ht hD_pos
    have h2 : cs2.sigDom ≤ cs2.maxPos := cs2.hsigDom_le
    exact ⟨by omega, by omega⟩
  obtain ⟨cs3, hval3_eq, hsd3, hds3, hsp3, htd3, hdt3, htp3, hmp3⟩ :
      ∃ cs3 : CState r h st3,
        cs3.val = val3 ∧ cs3.sigDom = c0 ∧ cs3.dSig = D ∧
        cs3.sigPts = cs2.sigPts ++ shiftPairs (apList a0 D (vi + vj)) D ∧
        cs3.tauDom = cs2.tauDom ∧ cs3.dTau = cs2.dTau ∧ cs3.tauPts = cs2.tauPts ∧
        cs3.maxPos = c0 + 1 := ⟨{
    val := val3
    sigDom := c0
    dSig := D
    sigPts := cs2.sigPts ++ shiftPairs (apList a0 D (vi + vj)) D
    tauDom := cs2.tauDom
    dTau := cs2.dTau
    tauPts := cs2.tauPts
    maxPos := c0 + 1
    hsigDom_pos := by omega
    hdSig_pos := hD_pos
    hsigOK := hsig3
    htauDom_pos := cs2.htauDom_pos
    hdTau_pos := cs2.hdTau_pos
    htauOK := cs2.htauOK
    hsigDom_le := by omega
    htauDom_le := le_trans cs2.htauDom_le (by omega)
    facts_ok := fun fb hfb => by
      dsimp only [st3] at hfb
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfb
      rcases hfb with ((((((hfb | hfb) | hfb) | hfb) | hfb) | hfb) | rfl)
      · rw [RawFx.Holds_congr r h (h2wf.1.facts_wf fb hfb) (fun x hx => by rw [hval3_old x hx])]
        exact cs2.facts_ok fb hfb
      · exact seedsTm_rawSeedFacts r h (a := st2.size) (s := a0) (by simp [val3]) fb hfb
      · exact seedsTm_rawSeedFacts r h (a := st2.size + 1) (s := m0) (by simp [val3]) fb hfb
      · exact seedsTm_rawSeedFacts r h (a := st2.size + 2) (s := c0) (by simp [val3]) fb hfb
      · exact seedsTm_rawOrbitFacts r h (a := a0) hD_pos hvi_pos
          (by simp [val3]) (by simp [val3, m0]) (by simp [val3]) (by simp [val3]) (by simp [val3]) fb hfb
      · exact seedsTm_rawOrbitFacts r h (a := m0) hD_pos hvj_pos
          (by simp [val3]) (by simp [val3, c0]) (by simp [val3]) (by simp [val3]) (by simp [val3]) fb hfb
      · simp only [RawFx.Holds, iff_true, val3,
          show ¬(st2.size + 6 < st2.size) by omega, show ¬(st2.size + 3 < st2.size) by omega,
          show ¬(st2.size + 9 < st2.size) by omega, ite_false, Nat.add_sub_cancel_left]
        have hsum := seedsTm_sum r h (xs := apList a0 D vi) (ys := apList m0 D vj)
          (apList_isChain hD_pos vi) (apList_isChain hD_pos vj) fun u hu v hv => by
            obtain ⟨t1, ht1, rfl⟩ := mem_apList_iff.mp hu
            obtain ⟨t2, _, rfl⟩ := mem_apList_iff.mp hv
            have : t1 * D < vi * D := Nat.mul_lt_mul_of_pos_right ht1 hD_pos
            omega
        rwa [← apList_add] at hsum
    sig_ok := fun p hp f hf => by
      dsimp only [st3] at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | rfl | rfl
      · have hpw := h2wf.1.sig_wf p hp
        rw [hval3_old p.1 hpw.1, hval3_old p.2 hpw.2]
        exact cs2.sig_ok p hp f (fun q hq => hf q (List.mem_append_left _ hq))
      · simp only [val3, show ¬(st2.size + 3 < st2.size) by omega,
          show ¬(st2.size + 4 < st2.size) by omega, ite_false, Nat.add_sub_cancel_left]
        have hsp : ∀ q ∈ shiftPairs (apList a0 D vi) D, f q.1 = q.2 := by
          intro q hq
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
          refine hf (x, x + D) (List.mem_append_right _ (List.mem_map.mpr ⟨x, ?_, rfl⟩))
          rw [apList_add]; exact List.mem_append_left _ hx
        rw [map_eq_of_shiftPairs hsp, apList_map_add]
      · simp only [val3, show ¬(st2.size + 6 < st2.size) by omega,
          show ¬(st2.size + 7 < st2.size) by omega, ite_false, Nat.add_sub_cancel_left]
        have hsp : ∀ q ∈ shiftPairs (apList m0 D vj) D, f q.1 = q.2 := by
          intro q hq
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
          refine hf (x, x + D) (List.mem_append_right _ (List.mem_map.mpr ⟨x, ?_, rfl⟩))
          rw [apList_add]; exact List.mem_append_right _ hx
        rw [map_eq_of_shiftPairs hsp, apList_map_add]
    tau_ok := fun p hp f hf => by
      have hpw := h2wf.1.tau_wf p hp
      rw [hval3_old p.1 hpw.1, hval3_old p.2 hpw.2]
      exact cs2.tau_ok p hp f hf
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- 4. Allocate b3Bare (st4) and zEq (st4')
  let b3Start0 := c0 + D + 1
  let b3Starts := makeStarts b3Start0 D vs
  let b3End := makeStartsEnd b3Start0 D vs
  have hb3len : b3Starts.length = vs.length := makeStarts_length b3Start0 D vs
  let b3Vals : List (List ℕ) := (b3Starts.zip vs).map (fun p => apList p.1 D p.2)
  have hb3Vlen : b3Vals.length = V := by simp [b3Vals, hb3len, hn]
  have h4wf := allocMany_wf h3wf V
  have h4sz := allocMany_size st3 V
  have h4c := allocMany_complete r h h3wf cs3 b3Vals hb3Vlen
  have hb3_len : (st3.allocMany V).2.length = V := allocMany_length st3 V
  obtain ⟨st4, b3Bare, e4⟩ : ∃ a b, st3.allocMany V = (a, b) := ⟨_, _, rfl⟩
  rw [e4] at h4wf h4sz h4c hb3_len ⊢; dsimp only at h4wf h4sz h4c hb3_len ⊢
  obtain ⟨cs4, hval4_old, hval4_new, hsd4, hds4, hsp4, htd4, hdt4, htp4, hmp4⟩ := h4c
  let D_eq := b3End + a0 + 1
  have hDeq_pos : 0 < D_eq := by omega
  let zEqStart := b3Starts[r']'(by rw [hb3len, ← hn]; exact hr') + D_eq
  let shift_w3 := zEqStart - a0
  have hb3r_ge : b3Start0 ≤ b3Starts[r']'(by rw [hb3len, ← hn]; exact hr') :=
    makeStarts_ge b3Start0 D vs r' (by rw [makeStarts_length, ← hn]; exact hr')
  have hb3_end_gt : b3Start0 < b3End := makeStarts_le_end b3Start0 D vs
  have h4'wf := alloc_wf h4wf.1
  have h4'sz := alloc_size st4
  have h4'c := alloc_complete r h h4wf.1 cs4 (apList zEqStart D vr)
  obtain ⟨st4', zEq, e4'⟩ : ∃ a b, st4.alloc = (a, b) := ⟨_, _, rfl⟩
  rw [e4'] at h4'wf h4'sz h4'c ⊢; dsimp only at h4'wf h4'sz h4'c ⊢
  obtain ⟨cs4', hval4'_old, hval4'_zEq, hsd4', hds4', hsp4', htd4', hdt4', htp4', hmp4'⟩ := h4'c
  -- Convenience value equalities on cs4'
  have hval4'_old2 : ∀ x < st2.size, cs4'.val x = cs2.val x := fun x hx => by
    rw [hval4'_old x (lt_of_lt_of_le hx (by omega)),
      hval4_old x (by omega), hval3_eq, hval3_old x hx]
  have hval4'_b3 : ∀ k (hk : k < b3Bare.length),
      cs4'.val b3Bare[k] = apList (b3Starts[k]'(by omega)) D (vs[k]'(by omega)) := by
    intro k hk
    rw [hval4'_old _ (h4wf.2 b3Bare[k] (List.getElem_mem hk)),
      hval4_new k hk (by omega)]
    simp [b3Vals, List.getElem_zip]
  have hval4'_g : ∀ t < 10, cs4'.val (st2.size + t) = val3 (st2.size + t) := fun t ht => by
    rw [hval4'_old _ (by omega), hval4_old _ (by omega), hval3_eq]
  -- 5. Build st5: add sig (b3Bare[r'], zEq) and tau (w1.2→y1, w2.2→y2, B2→b3Bare, w3→zEq)
  have hsig5 : PairsOK b3End D_eq
      (cs4'.sigPts ++ shiftPairs (apList (b3Starts[r']'(by rw [hb3len, ← hn]; exact hr')) D vr) D_eq) := by
    refine pairsOK_append_shift cs4'.hsigOK cs4'.hsigDom_pos
      (by rw [hsd4', hsd4, hsd3]; omega) hDeq_pos (by rw [hds4', hds4, hds3]; omega)
      (apList_isChain hD_pos vr) fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp hx
    have hhi : b3Starts[r']'(by rw [hb3len, ← hn]; exact hr') + vr * D < b3End :=
      makeStarts_hi b3Start0 D vs r' (by rw [makeStarts_length, ← hn]; exact hr')
    have h1 : t * D < vr * D := Nat.mul_lt_mul_of_pos_right ht hD_pos
    rw [hsd4', hsd4, hsd3]
    exact ⟨by omega, by omega⟩
  -- tau step 1: (w1, w2, B2) → (y1, y2, b3Bare) via gap-bound M = cs2.maxPos
  let extSeeds := bankSeeds hExt.starts (vi :: vj :: vs) hExt.stride
  let tgtSeeds := apList a0 D (vi + vj) ++ bankSeeds b3Starts vs D
  have htgt_eq : tgtSeeds = apList a0 D vi ++ apList m0 D vj ++ bankSeeds b3Starts vs D := by
    simp only [tgtSeeds, apList_add, m0]
  have hext_len : extSeeds.length = tgtSeeds.length := by
    have h1 := bankSeeds_length (stride := hExt.stride) (hExt.hstarts_len.trans hExt.len)
    have h2 := bankSeeds_length (stride := D) hb3len
    simp only [extSeeds, tgtSeeds, h1, List.sum_cons, List.length_append, apList_length, h2]
    omega
  have htau5_1 : PairsOK cs2.maxPos b3End (cs4'.tauPts ++ extSeeds.zip tgtSeeds) := by
    refine pairsOK_append_bound (M := cs2.maxPos) cs4'.htauOK cs4'.htauDom_pos
      (by rw [htd4', htd4, htd3]; exact cs2.htauDom_le)
      (by rw [hdt4', hdt4, hdt3]; omega)
      (bankSeeds_isChain_lt (hExt.hstarts_len.trans hExt.len) hExt.hstride_pos
        (fun k hk => hExt.hstarts_ordered k (by rw [← hExt.hstarts_len]; exact hk)))
      (fun x hx => by
        obtain ⟨k, hk, hxk⟩ := (mem_bankSeeds_iff (hExt.hstarts_len.trans hExt.len)).mp hx
        obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp hxk
        have hkE : k < (w1 :: w2 :: B2).length := by rw [← hExt.hstarts_len]; exact hk
        have hge := hExt.hstarts_ge k hkE
        have hhi := hExt.hstarts_hi k hkE
        have h1 : t * hExt.stride < (vi :: vj :: vs)[k]'(hExt.len ▸ hkE) * hExt.stride :=
          Nat.mul_lt_mul_of_pos_right ht hExt.hstride_pos
        rw [htd4', htd4, htd3]
        exact ⟨by omega, by omega, by omega⟩)
      (by
        refine isChain_append_of_seam (apList_isChain_step (by omega) (vi + vj))
          (bankSeeds_isChain_step hb3len (by omega)
            (fun k hk => makeStarts_ordered b3Start0 D vs k hk))
          fun u hu v hv => ?_
        have hu' := List.mem_of_getLast? hu
        have hv' := List.mem_of_head? hv
        obtain ⟨t1, ht1, rfl⟩ := mem_apList_iff.mp hu'
        obtain ⟨k, hk, hvk⟩ := (mem_bankSeeds_iff hb3len).mp hv'
        obtain ⟨t2, _, rfl⟩ := mem_apList_iff.mp hvk
        have h1 : t1 * D < (vi + vj) * D := Nat.mul_lt_mul_of_pos_right ht1 hD_pos
        have h2 : b3Start0 ≤ b3Starts[k] := makeStarts_ge b3Start0 D vs k hk
        omega)
      hext_len (fun q hq => by
        have hqx := (List.of_mem_zip hq).1
        have hqy := (List.of_mem_zip hq).2
        obtain ⟨k, hk, hxk⟩ := (mem_bankSeeds_iff (hExt.hstarts_len.trans hExt.len)).mp hqx
        obtain ⟨t, ht, hq1⟩ := mem_apList_iff.mp hxk
        have hkE : k < (w1 :: w2 :: B2).length := by rw [← hExt.hstarts_len]; exact hk
        have hhi := hExt.hstarts_hi k hkE
        have h1 : t * hExt.stride < (vi :: vj :: vs)[k]'(hExt.len ▸ hkE) * hExt.stride :=
          Nat.mul_lt_mul_of_pos_right ht hExt.hstride_pos
        have hq_y_bounds : a0 ≤ q.2 ∧ q.2 < b3End := by
          rcases List.mem_append.mp hqy with hqy | hqy
          · obtain ⟨s, hs, hq2⟩ := mem_apList_iff.mp hqy
            have : s * D < (vi + vj) * D := Nat.mul_lt_mul_of_pos_right hs hD_pos
            exact ⟨by omega, by omega⟩
          · obtain ⟨m, hm, hvm⟩ := (mem_bankSeeds_iff hb3len).mp hqy
            obtain ⟨s, hs, hq2⟩ := mem_apList_iff.mp hvm
            have hge : b3Start0 ≤ b3Starts[m] := makeStarts_ge b3Start0 D vs m hm
            have hhi' : b3Starts[m] + vs[m]'(hb3len ▸ hm) * D < b3End := makeStarts_hi b3Start0 D vs m hm
            have : s * D < vs[m]'(hb3len ▸ hm) * D := Nat.mul_lt_mul_of_pos_right hs hD_pos
            exact ⟨by omega, by omega⟩
        rw [hdt4', hdt4, hdt3]
        exact ⟨by omega, by omega, by omega⟩)
  -- tau step 2: w3 → zEq via constant shift shift_w3
  have htau5_2 : PairsOK c0 shift_w3
      ((cs4'.tauPts ++ extSeeds.zip tgtSeeds) ++ shiftPairs (apList a0 D (vi + vj)) shift_w3) := by
    refine pairsOK_append_shift htau5_1 (by have := cs2.hsigDom_pos; have := cs2.hsigDom_le; omega)
      (by omega) (by omega) (by omega) (apList_isChain hD_pos (vi + vj)) fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp hx
    have h1 : t * D < (vi + vj) * D := Nat.mul_lt_mul_of_pos_right ht hD_pos
    exact ⟨by omega, by omega⟩
  -- Build st5 and cs5 (opaque!)
  set st5 : PatBuilder := {
    st4' with
    sig := st4'.sig ++ [(b3Bare.getD r' 0, zEq)]
    tau := st4'.tau ++ [(w1.2, st2.size + 3), (w2.2, st2.size + 6)] ++
      (B2.map Prod.snd).zip b3Bare ++ [(st2.size + 9, zEq)]
  }
  have hst5sz : st5.size = st4'.size := rfl
  have h5wf : st5.WF := by
    refine ⟨h4'wf.1.facts_wf, ?_, ?_⟩
    · intro p hp
      dsimp only [st5] at hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact h4'wf.1.sig_wf p hp
      · refine ⟨?_, by rw [hst5sz]; exact h4'wf.2⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r' < b3Bare.length),
          Option.getD_some]
        exact lt_of_lt_of_le (h4wf.2 _ (List.getElem_mem _)) (by omega)
    · intro p hp
      dsimp only [st5] at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ((hp | rfl | rfl) | hp) | rfl
      · exact h4'wf.1.tau_wf p hp
      · exact ⟨lt_of_lt_of_le hw1_wf.2 (by omega), by omega⟩
      · exact ⟨lt_of_lt_of_le hw2_wf.2 (by omega), by omega⟩
      · obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
        have hkV : k < V := by simp [hB2len, hb3_len] at hk; exact hk
        have hpk' : p = (B2[k]'(by omega) |>.2, b3Bare[k]'(by omega)) := by
          rw [← hpk, List.getElem_zip, List.getElem_map]
        rw [hpk']
        exact ⟨lt_of_lt_of_le (hB2_wf _ (List.getElem_mem _)).2 (by omega),
          lt_of_lt_of_le (h4wf.2 _ (List.getElem_mem _)) (by omega)⟩
      · exact ⟨by omega, by rw [hst5sz]; exact h4'wf.2⟩
  -- Helper decomposition of extSeeds.zip tgtSeeds into (w1→y1), (w2→y2), (B2→b3Bare)
  have hstarts_cons : hExt.starts =
      hExt.starts[0]'(by rw [hExt.hstarts_len]; simp) ::
      hExt.starts[1]'(by rw [hExt.hstarts_len]; simp) ::
      hExt.starts.tail.tail :=
    list_eq_cons_cons_tail hExt.starts (by rw [hExt.hstarts_len]; simp)
  have hzip_split : extSeeds.zip tgtSeeds =
      (apList (hExt.starts[0]'(by rw [hExt.hstarts_len]; simp)) hExt.stride vi).zip (apList a0 D vi) ++
      (apList (hExt.starts[1]'(by rw [hExt.hstarts_len]; simp)) hExt.stride vj).zip (apList m0 D vj) ++
      (bankSeeds hExt.starts.tail.tail vs hExt.stride).zip (bankSeeds b3Starts vs D) := by
    have hext_eq : extSeeds =
        apList (hExt.starts[0]'(by rw [hExt.hstarts_len]; simp)) hExt.stride vi ++
        apList (hExt.starts[1]'(by rw [hExt.hstarts_len]; simp)) hExt.stride vj ++
        bankSeeds hExt.starts.tail.tail vs hExt.stride := by
      unfold extSeeds bankSeeds
      conv_lhs => rw [hstarts_cons]
      simp [List.append_assoc]
    rw [hext_eq, htgt_eq]
    rw [List.zip_append (by simp [apList_length]), List.zip_append (by simp [apList_length])]
  have hrest2_len : hExt.starts.tail.tail.length = vs.length := by
    have := hExt.hstarts_len; simp [hB2len, hn] at this; simp [this]
  let b4Start0 := max (b3End + D_eq + 1) (b3End + shift_w3 + 1)
  let Dsig4 := max (max D_eq shift_w3) b3End + 1
  have hDsig4_pos : 0 < Dsig4 := by omega
  obtain ⟨cs5, hval5, hsd5, hds5, hsp5, htd5, hdt5, htp5, hmp5⟩ :
      ∃ cs5 : CState r h st5,
        cs5.val = cs4'.val ∧ cs5.sigDom = b3End ∧ cs5.dSig = D_eq ∧
        cs5.sigPts = cs4'.sigPts ++ shiftPairs (apList (b3Starts[r']'(by rw [hb3len, ← hn]; exact hr')) D vr) D_eq ∧
        cs5.tauDom = c0 ∧ cs5.dTau = shift_w3 ∧
        cs5.tauPts = (cs4'.tauPts ++ extSeeds.zip tgtSeeds) ++ shiftPairs (apList a0 D (vi + vj)) shift_w3 ∧
        cs5.maxPos = b4Start0 := ⟨{
    val := cs4'.val
    sigDom := b3End
    dSig := D_eq
    sigPts := cs4'.sigPts ++ shiftPairs (apList (b3Starts[r']'(by rw [hb3len, ← hn]; exact hr')) D vr) D_eq
    tauDom := c0
    dTau := shift_w3
    tauPts := (cs4'.tauPts ++ extSeeds.zip tgtSeeds) ++ shiftPairs (apList a0 D (vi + vj)) shift_w3
    maxPos := b4Start0
    hsigDom_pos := by omega
    hdSig_pos := hDeq_pos
    hsigOK := hsig5
    htauDom_pos := by omega
    hdTau_pos := by omega
    htauOK := htau5_2
    hsigDom_le := by omega
    htauDom_le := by omega
    facts_ok := cs4'.facts_ok
    sig_ok := fun p hp f hf => by
      dsimp only [st5] at hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact cs4'.sig_ok p hp f (fun q hq => hf q (List.mem_append_left _ hq))
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r' < b3Bare.length),
          Option.getD_some]
        rw [hval4'_b3 r' (by omega), hval4'_zEq]
        have hmem_sp : ∀ q ∈ shiftPairs (apList (b3Starts[r']'(by rw [hb3len, ← hn]; exact hr')) D vr) D_eq,
            f q.1 = q.2 := fun q hq => hf q (List.mem_append_right _ hq)
        rw [map_eq_of_shiftPairs hmem_sp, apList_map_add]
    tau_ok := fun p hp f hf => by
      dsimp only [st5] at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ((hp | rfl | rfl) | hp) | rfl
      · exact cs4'.tau_ok p hp f (fun q hq => hf q (List.mem_append_left _ (List.mem_append_left _ hq)))
      · rw [hval4'_old2 w1.2 hw1_wf.2, hval4'_g 3 (by omega)]
        have hw1x := hExt.val_x 0 (by simp)
        simp only [List.getElem_cons_zero] at hw1x
        rw [hw1x]; dsimp only [val3]
        simp only [show ¬(st2.size + 3 < st2.size) by omega, ite_false, Nat.add_sub_cancel_left]
        refine map_eq_of_zip (by simp [apList_length]) fun q hq => ?_
        apply hf q; apply List.mem_append_left; apply List.mem_append_right
        rw [hzip_split]; exact List.mem_append_left _ (List.mem_append_left _ hq)
      · rw [hval4'_old2 w2.2 hw2_wf.2, hval4'_g 6 (by omega)]
        have hw2x := hExt.val_x 1 (by simp)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hw2x
        rw [hw2x]; dsimp only [val3]
        simp only [show ¬(st2.size + 6 < st2.size) by omega, ite_false, Nat.add_sub_cancel_left]
        refine map_eq_of_zip (by simp [apList_length]) fun q hq => ?_
        apply hf q; apply List.mem_append_left; apply List.mem_append_right
        rw [hzip_split]; exact List.mem_append_left _ (List.mem_append_right _ hq)
      · obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
        have hkV : k < V := by simp [hB2len, hb3_len] at hk; exact hk
        have hpk' : p = (B2[k]'(by omega) |>.2, b3Bare[k]'(by omega)) := by
          rw [← hpk, List.getElem_zip, List.getElem_map]
        rw [hpk']; dsimp only
        rw [hval4'_old2 _ (hB2_wf _ (List.getElem_mem _)).2, hval4'_b3 k (by omega)]
        have hB2x := hExt.val_x (k + 2) (by simp [hB2len]; omega)
        simp only [List.getElem_cons_succ] at hB2x
        rw [hB2x]
        refine map_eq_of_zip (by simp [apList_length]) fun q hq => ?_
        have hst_eq : hExt.starts[k + 2]'(by rw [hExt.hstarts_len]; simp [hB2len]; omega) =
            hExt.starts.tail.tail[k]'(by omega) := by
          simp [List.getElem_tail]
        rw [hst_eq] at hq
        have hq' := mem_zip_bankSeeds_of_block hrest2_len hb3len (k := k) (by rw [← hn]; exact hkV) hq
        apply hf q; apply List.mem_append_left; apply List.mem_append_right
        rw [hzip_split]; exact List.mem_append_right _ hq'
      · rw [hval4'_g 9 (by omega), hval4'_zEq]
        dsimp only [val3]
        simp only [show ¬(st2.size + 9 < st2.size) by omega, ite_false, Nat.add_sub_cancel_left]
        have hmem_sp : ∀ q ∈ shiftPairs (apList a0 D (vi + vj)) shift_w3, f q.1 = q.2 :=
          fun q hq => hf q (List.mem_append_right _ hq)
        rw [map_eq_of_shiftPairs hmem_sp, apList_map_add, heq]
        congr 1; omega
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- 6-7. Allocate B4 = st5.addSigOrbits V and link b3Bare → B4 via τ
  rw [hn]
  exact finishBankTau_complete r h h5wf cs5 (b3Start0 := b3Start0) (D := D) hD_pos hB.hpos (by omega)
    (fun a ha => lt_of_lt_of_le (h4wf.2 a ha) (by omega))
    (by rw [htd5]; omega)
    (by rw [hmp5]; dsimp only [b4Start0, b3End]; omega)
    (by rw [hmp5, hdt5]; dsimp only [b4Start0, b3End]; omega)
    (fun k hk => by rw [hval5]; exact hval4'_b3 k hk)

/-! ### 5E. `mulGrid` and `addEqMul_complete` -/

/-- 2D arithmetic grid of `vj` blocks of `vi` seeds: `a0 + k * B + t * D` for `k < vj, t < vi`. -/
def mulGrid (a0 B D vi vj : ℕ) : List ℕ :=
  (List.range vj).flatMap (fun k => apList (a0 + k * B) D vi)

private theorem mulGrid_succ_right (a0 B D vi vj : ℕ) :
    mulGrid a0 B D vi (vj + 1) = mulGrid a0 B D vi vj ++ apList (a0 + vj * B) D vi := by
  unfold mulGrid
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

private theorem mulGrid_succ_left (a0 B D vi vj : ℕ) :
    mulGrid a0 B D vi (vj + 1) = apList a0 D vi ++ mulGrid (a0 + B) B D vi vj := by
  unfold mulGrid
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  refine congrArg₂ List.append (by simp) (List.flatMap_congr fun k _ => ?_)
  dsimp only [Function.comp_apply]
  congr 1; rw [Nat.add_mul, Nat.one_mul]; omega

private theorem mulGrid_length (a0 B D vi vj : ℕ) :
    (mulGrid a0 B D vi vj).length = vj * vi := by
  induction vj with
  | zero => simp [mulGrid]
  | succ vj' ih =>
    rw [mulGrid_succ_right, List.length_append, ih, apList_length, Nat.succ_mul]

private theorem mem_mulGrid_iff {a0 B D vi vj s : ℕ} :
    s ∈ mulGrid a0 B D vi vj ↔ ∃ k < vj, ∃ t < vi, s = a0 + k * B + t * D := by
  simp only [mulGrid, List.mem_flatMap, List.mem_range, mem_apList_iff]

private theorem mulGrid_map_add (a0 B D vi vj shift : ℕ) :
    (mulGrid a0 B D vi vj).map (· + shift) = mulGrid (a0 + shift) B D vi vj := by
  simp only [mulGrid, List.map_flatMap]
  refine List.flatMap_congr fun k _ => ?_
  rw [apList_map_add]
  congr 1; omega

private theorem mulGrid_isChain {a0 B D vi vj : ℕ} (hD : 0 < D) (hB : vi * D ≤ B) :
    List.IsChain (· < ·) (mulGrid a0 B D vi vj) := by
  induction vj with
  | zero => simp [mulGrid]
  | succ vj' ih =>
    rw [mulGrid_succ_right]
    refine isChain_append_of_seam ih (apList_isChain hD vi) fun x hx y hy => ?_
    obtain ⟨k, hk, t, ht, rfl⟩ := mem_mulGrid_iff.mp (List.mem_of_getLast? hx)
    obtain ⟨u, _, rfl⟩ := mem_apList_iff.mp (List.mem_of_head? hy)
    have h1 : t * D < vi * D := Nat.mul_lt_mul_of_pos_right ht hD
    have h2 : (k + 1) * B ≤ vj' * B := Nat.mul_le_mul_right B hk
    simp only [Nat.add_mul, Nat.one_mul] at h2
    omega

private theorem isChain_zero_cons_range_snoc (V last : ℕ) (hlast : V < last) :
    List.IsChain (· < ·) (0 :: ((List.range V).map (· + 1) ++ [last])) := by
  rw [List.isChain_iff_pairwise, List.pairwise_cons]
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
    rcases hx with ⟨t, _, rfl⟩ | rfl <;> omega
  · rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun {a b} hab => by omega
    · simp only [List.mem_map, List.mem_range] at hx
      simp only [List.mem_singleton] at hy
      rcases hx with ⟨t, ht, rfl⟩; subst hy; omega

private theorem list_eq_cons_take_snoc {α : Type*} (xs : List α) (V : ℕ) (h : xs.length = V + 2) :
    xs = xs[0]'(by omega) :: (xs.tail.take V ++ [xs[V + 1]'(by omega)]) := by
  refine List.ext_getElem (by simp [h]) fun k hk1 hk2 => ?_
  cases k with
  | zero => simp
  | succ k' =>
    simp only [List.getElem_cons_succ]
    by_cases hlt : k' < V
    · rw [List.getElem_append_left (by simp [h]; omega), List.getElem_take, List.getElem_tail]
    · have hk' : k' = V := by omega
      subst hk'
      rw [List.getElem_append_right (by simp [h])]
      simp [h]

set_option maxHeartbeats 800000 in
/-- Completeness for `addEqMul`: given `vs[i] * vs[j] = vs[r']`, extends `CState` across
`st.addEqMul B i j r'`, preserving all bank values in the output bank `B4`. -/
private theorem addEqMul_complete {st : PatBuilder} (hpos : 0 < st.size) (hst : st.WF)
    (cs : CState r h st) {B : List Orb} {vs : List ℕ} (hB : BankSpec r h cs B vs)
    (hBwf : ∀ o ∈ B, o.1 < st.size ∧ o.2 < st.size)
    {i j r' : ℕ} (hi : i < vs.length) (hj : j < vs.length) (hr' : r' < vs.length)
    (heq : vs[i] * vs[j] = vs[r']) :
    ∃ cs' : CState r h (st.addEqMul B i j r').1,
      Nonempty (BankSpec r h cs' (st.addEqMul B i j r').2 vs) := by
  dsimp only [PatBuilder.addEqMul]
  set V := B.length
  have hn : V = vs.length := hB.len
  set vi := vs[i]
  set vj := vs[j]
  set vr := vs[r']
  have hvi_pos : 0 < vi := hB.hpos i hi
  have hvj_pos : 0 < vj := hB.hpos j hj
  have hvr_pos : 0 < vr := hB.hpos r' hr'
  -- 1. First duplication: (st1, u1, v1) := st.addDup B
  have h1wf_pair := addDup_wf hst hBwf
  have h1sz := addDup_size_ge st B
  have hdup1 := addDup_complete r h hst cs hB hBwf
  have hu1_len : (st.addDup B).2.1.length = V := addDup_fst_length st B
  have hv1_len : (st.addDup B).2.2.length = V := addDup_snd_length st B
  obtain ⟨st1, u1, v1, hd1⟩ : ∃ a b c, st.addDup B = (a, b, c) := ⟨_, _, _, rfl⟩
  rw [hd1] at hdup1 h1wf_pair h1sz hu1_len hv1_len ⊢
  dsimp only at hdup1 h1wf_pair h1sz hu1_len hv1_len ⊢
  obtain ⟨cs1, ⟨hB1_dup⟩⟩ := hdup1
  have h1wf : st1.WF := h1wf_pair.1
  set wj := u1.getD j (0, 0)
  set B1 := wj :: v1
  have hB1wf : ∀ o ∈ B1, o.1 < st1.size ∧ o.2 < st1.size := by
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact getD_orb_wf (by omega) h1wf_pair.2.1
    · exact h1wf_pair.2.2 o ho
  -- Extract BankSpec for B1 = wj :: v1 encoding vj :: vs from u1 ++ v1
  have hB1 : BankSpec r h cs1 B1 (vj :: vs) := by
    let idxs1 : List ℕ := j :: (List.range V).map (· + V)
    have hidxs1_chain : List.IsChain (· < ·) idxs1 :=
      isChain_one_cons_range (by omega : j < V)
    have hidxs1_lt : ∀ k (hk : k < idxs1.length), idxs1[k] < (u1 ++ v1).length := by
      intro k hk
      cases k with
      | zero => simp [idxs1, hu1_len, hv1_len]; omega
      | succ k' =>
        simp only [idxs1, List.length_cons, List.length_map, List.length_range] at hk
        simp [idxs1, hu1_len, hv1_len]; omega
    have hB1_ext := bankSpec_extract r h hB1_dup idxs1 hidxs1_chain hidxs1_lt
    have hB1_map : idxs1.map (fun idx => (u1 ++ v1).getD idx (0, 0)) = B1 := by
      refine List.ext_getElem (by simp [B1, idxs1, hv1_len]) fun k hk1 hk2 => ?_
      cases k with
      | zero =>
        simp only [B1, wj, idxs1, List.getElem_cons_zero, List.map_cons, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega)]
      | succ k' =>
        have hk' : k' < V := by simp [B1, hv1_len] at hk2; exact hk2
        simp only [B1, idxs1, List.getElem_cons_succ, List.map_cons, List.getElem_map,
          List.getElem_range, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), show k' + V - u1.length = k' by omega,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hvs1_map : idxs1.map (fun idx => (vs ++ vs).getD idx 0) = (vj :: vs) := by
      refine List.ext_getElem (by simp [idxs1, hn]) fun k hk1 hk2 => ?_
      cases k with
      | zero =>
        simp only [vj, idxs1, List.getElem_cons_zero, List.map_cons, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem hj, Option.getD_some]
      | succ k' =>
        have hk' : k' < vs.length := by simp at hk2; exact hk2
        simp only [idxs1, List.getElem_cons_succ, List.map_cons, List.getElem_map,
          List.getElem_range, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), show k' + V - vs.length = k' by omega,
          List.getElem?_eq_getElem hk', Option.getD_some]
    rw [hB1_map, hvs1_map] at hB1_ext
    exact hB1_ext
  -- 2. Second duplication: (st2, u2, v2) := st1.addDup B1
  have h2wf_pair := addDup_wf h1wf hB1wf
  have h2sz := addDup_size_ge st1 B1
  have hdup2 := addDup_complete r h h1wf cs1 hB1 hB1wf
  have hu2_len : (st1.addDup B1).2.1.length = V + 1 := by
    have := addDup_fst_length st1 B1; simp [B1, hv1_len] at this; exact this
  have hv2_len : (st1.addDup B1).2.2.length = V + 1 := by
    have := addDup_snd_length st1 B1; simp [B1, hv1_len] at this; exact this
  obtain ⟨st2, u2, v2, hd2⟩ : ∃ a b c, st1.addDup B1 = (a, b, c) := ⟨_, _, _, rfl⟩
  rw [hd2] at hdup2 h2wf_pair h2sz hu2_len hv2_len ⊢
  dsimp only at hdup2 h2wf_pair h2sz hu2_len hv2_len ⊢
  obtain ⟨cs2, ⟨hB2_dup⟩⟩ := hdup2
  have h2wf : st2.WF := h2wf_pair.1
  set w2 := u2.getD 0 (0, 0)
  set B0 := u2.tail
  set w1 := v2.getD (i + 1) (0, 0)
  have hB0_len : B0.length = V := by simp [B0, hu2_len]
  -- Extract BankSpec for w2 :: (B0 ++ [w1]) encoding vj :: (vs ++ [vi]) from u2 ++ v2
  have hExt : BankSpec r h cs2 (w2 :: (B0 ++ [w1])) (vj :: (vs ++ [vi])) := by
    let idxs2 : List ℕ := 0 :: ((List.range V).map (· + 1) ++ [V + 1 + (i + 1)])
    have hidxs2_chain : List.IsChain (· < ·) idxs2 :=
      isChain_zero_cons_range_snoc V (V + 1 + (i + 1)) (by omega)
    have hidxs2_lt : ∀ k (hk : k < idxs2.length), idxs2[k] < (u2 ++ v2).length := by
      intro k hk
      cases k with
      | zero => simp [idxs2, hu2_len, hv2_len]
      | succ k' =>
        have hk_bound : k' < V + 1 := by
          simp only [idxs2, List.length_cons, List.length_append, List.length_map,
            List.length_range, List.length_nil] at hk; omega
        simp only [idxs2, List.getElem_cons_succ, List.length_append, hu2_len, hv2_len]
        by_cases hk' : k' < V
        · rw [List.getElem_append_left (by simp; omega)]; simp; omega
        · have : k' = V := by omega
          subst this
          rw [List.getElem_append_right (by simp)]
          simp; omega
    have hB2_ext := bankSpec_extract r h hB2_dup idxs2 hidxs2_chain hidxs2_lt
    have hlen_rng : ((List.range V).map (· + 1)).length = V := by simp
    have hB2_map : idxs2.map (fun idx => (u2 ++ v2).getD idx (0, 0)) = (w2 :: (B0 ++ [w1])) := by
      refine List.ext_getElem (by simp [idxs2, hB0_len]) fun k hk1 hk2 => ?_
      cases k with
      | zero =>
        simp only [w2, idxs2, List.getElem_cons_zero, List.map_cons, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega)]
      | succ k' =>
        have hk'_bound : k' < V + 1 := by simp [hB0_len] at hk2; omega
        simp only [idxs2, List.getElem_cons_succ, List.map_cons, List.getElem_map,
          List.getD_eq_getElem?_getD]
        by_cases hk' : k' < V
        · rw [List.getElem_append_left (by omega : k' < B0.length),
            List.getElem_append_left (by rw [hlen_rng]; exact hk'),
            List.getElem_map, List.getElem_range]
          rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
            Option.getD_some, List.getElem_tail]
        · have hk'_eq : k' = V := by omega
          subst hk'_eq
          simp only [List.getElem_append_right (by omega : B0.length ≤ V),
            List.getElem_append_right (by rw [hlen_rng]), List.getElem_singleton]
          rw [List.getElem?_append_right (by omega), show V + 1 + (i + 1) - u2.length = i + 1 by omega]
          simp [w1, List.getD_eq_getElem?_getD]
    have hvs2_map : idxs2.map (fun idx => ((vj :: vs) ++ (vj :: vs)).getD idx 0) = (vj :: (vs ++ [vi])) := by
      refine List.ext_getElem (by simp [idxs2, hn]) fun k hk1 hk2 => ?_
      cases k with
      | zero =>
        simp only [idxs2, List.getElem_cons_zero, List.map_cons, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp), List.getElem?_cons_zero, Option.getD_some]
      | succ k' =>
        have hk'_bound : k' < V + 1 := by simp at hk2; omega
        simp only [idxs2, List.getElem_cons_succ, List.map_cons, List.getElem_map,
          List.getD_eq_getElem?_getD]
        by_cases hk' : k' < V
        · rw [List.getElem_append_left (by omega : k' < vs.length),
            List.getElem_append_left (by rw [hlen_rng]; exact hk'),
            List.getElem_map, List.getElem_range]
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_cons_succ,
            List.getElem?_eq_getElem (by omega), Option.getD_some]
        · have hk'_eq : k' = V := by omega
          subst hk'_eq
          simp only [List.getElem_append_right (by omega : vs.length ≤ V),
            List.getElem_append_right (by rw [hlen_rng]), List.getElem_singleton]
          rw [List.getElem?_append_right (by simp; omega),
            show V + 1 + (i + 1) - (vj :: vs).length = i + 1 by simp [hn],
            List.getElem?_cons_succ, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hB2_map, hvs2_map] at hB2_ext
    exact hB2_ext
  have hw2_wf : w2.1 < st2.size ∧ w2.2 < st2.size := getD_orb_wf (by omega) h2wf_pair.2.1
  have hB0_wf : ∀ o ∈ B0, o.1 < st2.size ∧ o.2 < st2.size :=
    fun o ho => h2wf_pair.2.1 o (List.mem_of_mem_tail ho)
  have hw1_wf : w1.1 < st2.size ∧ w1.2 < st2.size := getD_orb_wf (by omega) h2wf_pair.2.2
  -- 3. Parameters for all fresh blocks
  let D1 := max (max cs2.dSig cs2.dTau) cs2.maxPos + 1
  have hD1_pos : 0 < D1 := by omega
  let zStart := cs2.maxPos + D1 + 1
  let zEnd := zStart + (vj + 1) * D1 + 1
  let b1Start0 := zEnd + D1 + 1
  let b1Starts := makeStarts b1Start0 D1 vs
  let b1End := makeStartsEnd b1Start0 D1 vs
  have hb1Starts_len : b1Starts.length = vs.length := makeStarts_length b1Start0 D1 vs
  have hb1End_ge : b1Start0 < b1End := makeStarts_le_end b1Start0 D1 vs
  let a0 := b1End + D1 + 1
  let dm_tau1 := a0 + (vi + 1) * D1 + 1
  let B_step := max (max D1 b1End) dm_tau1 + 1
  have hBstep_pos : 0 < B_step := by omega
  have hviD1_lt_Bstep : vi * D1 < B_step := by
    have : vi * D1 ≤ (vi + 1) * D1 := Nat.mul_le_mul_right D1 (by omega)
    omega
  let b0 := a0 + B_step
  let c0 := a0 + vj * B_step
  have hc0_gt_a0 : a0 < c0 := by
    have : 0 < vj * B_step := Nat.mul_pos hvj_pos hBstep_pos; omega
  have hc0_ge_b0 : b0 ≤ c0 := by
    have : 1 * B_step ≤ vj * B_step := Nat.mul_le_mul_right B_step hvj_pos
    simp only [Nat.one_mul] at this; omega
  let pWEnd := c0 + (vi + 1) * D1 + 1
  let D_b2 := max (max D1 B_step) pWEnd + 1
  have hDb2_pos : 0 < D_b2 := by omega
  let b2Start0 := pWEnd + D_b2 + 1
  let b2Starts := makeStarts b2Start0 D_b2 vs
  let b2End := makeStartsEnd b2Start0 D_b2 vs
  have hb2Starts_len : b2Starts.length = vs.length := makeStarts_length b2Start0 D_b2 vs
  have hb2End_ge : b2Start0 < b2End := makeStarts_le_end b2Start0 D_b2 vs
  let D_zp := max D_b2 b2End + 1
  have hDzp_pos : 0 < D_zp := by omega
  let zpStart := b2End + D_zp + 1
  let zpEnd := zpStart + (vr + 1) * D_zp + 1
  let D_b3 := max D_zp zpEnd + 1
  have hDb3_pos : 0 < D_b3 := by omega
  let b3Start0 := zpEnd + D_b3 + 1
  let b3Starts := makeStarts b3Start0 D_b3 vs
  let b3End := makeStartsEnd b3Start0 D_b3 vs
  have hb3Starts_len : b3Starts.length = vs.length := makeStarts_length b3Start0 D_b3 vs
  have hb3End_ge : b3Start0 < b3End := makeStarts_le_end b3Start0 D_b3 vs
  let D_eq := b3End + zpEnd + 1
  have hDeq_pos : 0 < D_eq := by omega
  let zEqStart := b3Starts[r']'(by rw [hb3Starts_len]; exact hr') + D_eq
  -- 4. Allocate z, b1Bare, b2Bare
  have h3wf := alloc_wf h2wf
  have hsz23_eq := alloc_size st2
  have hcs3 := alloc_complete r h h2wf cs2 (apList zStart D1 vj)
  obtain ⟨st3, z, ha3⟩ : ∃ a b, st2.alloc = (a, b) := ⟨_, _, rfl⟩
  rw [ha3] at h3wf hsz23_eq hcs3 ⊢; dsimp only at h3wf hsz23_eq hcs3 ⊢
  obtain ⟨cs3, hval3_old, hval3_z, hsd3, hds3, hsp3, htd3, hdt3, htp3, hmp3⟩ := hcs3
  have h4wf := allocMany_wf h3wf.1 V
  have hsz34_eq := allocMany_size st3 V
  have hb1_len := allocMany_length st3 V
  have hlen4_aux : ((List.range V).map fun k => apList (b1Starts[k]?.getD 0) D1 (vs[k]?.getD 0)).length = V := by
    simp
  have hcs4 := allocMany_complete r h h3wf.1 cs3
    ((List.range V).map fun k => apList (b1Starts[k]?.getD 0) D1 (vs[k]?.getD 0)) hlen4_aux
  obtain ⟨st4, b1Bare, ha4⟩ : ∃ a b, st3.allocMany V = (a, b) := ⟨_, _, rfl⟩
  rw [ha4] at h4wf hsz34_eq hb1_len hcs4 ⊢; dsimp only at h4wf hsz34_eq hb1_len hcs4 ⊢
  obtain ⟨cs4, hval4_old, hval4_new, hsd4, hds4, hsp4, htd4, hdt4, htp4, hmp4⟩ := hcs4
  have h5wf := allocMany_wf h4wf.1 V
  have hsz45_eq := allocMany_size st4 V
  have hb2_len := allocMany_length st4 V
  have hlen5_aux : ((List.range V).map fun k => apList (b2Starts[k]?.getD 0) D_b2 (vs[k]?.getD 0)).length = V := by
    simp
  have hcs5 := allocMany_complete r h h4wf.1 cs4
    ((List.range V).map fun k => apList (b2Starts[k]?.getD 0) D_b2 (vs[k]?.getD 0)) hlen5_aux
  obtain ⟨st5, b2Bare, ha5⟩ : ∃ a b, st4.allocMany V = (a, b) := ⟨_, _, rfl⟩
  rw [ha5] at h5wf hsz45_eq hb2_len hcs5 ⊢; dsimp only at h5wf hsz45_eq hb2_len hcs5 ⊢
  obtain ⟨cs5, hval5_old, hval5_new, hsd5, hds5, hsp5, htd5, hdt5, htp5, hmp5⟩ := hcs5
  have hsz23 : st2.size ≤ st3.size := by rw [hsz23_eq]; exact Nat.le_add_right _ _
  have hsz34 : st3.size ≤ st4.size := by rw [hsz34_eq]; exact Nat.le_add_right _ _
  have hsz45 : st4.size ≤ st5.size := by rw [hsz45_eq]; exact Nat.le_add_right _ _
  -- 5. Build st6 (13 fresh multiplication gadget points + facts)
  let a := st5.size; let b := st5.size + 1; let c := st5.size + 2
  let pA := st5.size + 3; let pB := st5.size + 4; let pX := st5.size + 5
  let pP := st5.size + 6; let pPt := st5.size + 7; let pW := st5.size + 8
  let pQ := st5.size + 9; let pQt := st5.size + 10; let pQw := st5.size + 11
  let pZP := st5.size + 12
  set st6 : PatBuilder := {
    size := st5.size + 13
    facts := st5.facts ++ rawSeedFacts a ++ rawSeedFacts b ++ rawSeedFacts c ++
      rawOrbitFacts a c pQ pQt pQw ++
      [(.lt pA b, true), (.lt pP c, true), (.sum pX c pB, true),
       (.sum pB pP pW, true), (.sum pPt pA pW, true)]
    sig := st5.sig
    tau := st5.tau
  }
  have hst6sz : st6.size = st5.size + 13 := rfl
  have h6wf : st6.WF := by
    refine ⟨?_, h5wf.1.mono_sig (by omega), h5wf.1.mono_tau (by omega)⟩
    intro fb hfb
    dsimp only [st6] at hfb ⊢
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfb
    rcases hfb with ((((hfb | hfb) | hfb) | hfb) | hfb) | hfb
    · exact h5wf.1.mono_facts (by omega) fb hfb
    · exact rawSeedFacts_wf (by dsimp [a]; omega) fb hfb
    · exact rawSeedFacts_wf (by dsimp [b]; omega) fb hfb
    · exact rawSeedFacts_wf (by dsimp [c]; omega) fb hfb
    · exact rawOrbitFacts_wf (by dsimp [a]; omega) (by dsimp [c]; omega)
        (by dsimp [pQ]; omega) (by dsimp [pQt]; omega) (by dsimp [pQw]; omega) fb hfb
    · rcases hfb with rfl | rfl | rfl | rfl | rfl <;>
        simp [RawFx.WF, a, b, c, pA, pB, pX, pP, pPt, pW] <;> omega
  let val6 : ℕ → List ℕ := fun idx =>
    if idx < st5.size then cs5.val idx
    else match idx - st5.size with
    | 0 => [a0]
    | 1 => [b0]
    | 2 => [c0]
    | 3 => apList a0 D1 vi
    | 4 => apList c0 D1 vi
    | 5 => apList (c0 + D1) D1 (vi - 1)
    | 6 => mulGrid a0 B_step D1 vi vj
    | 7 => mulGrid b0 B_step D1 vi vj
    | 8 => mulGrid a0 B_step D1 vi (vj + 1)
    | 9 => apList a0 B_step vj
    | 10 => apList b0 B_step vj
    | 11 => apList a0 B_step (vj + 1)
    | 12 => apList zpStart D_zp vr
    | _ => []
  have hval6_eq : ∀ idx < st5.size, val6 idx = cs5.val idx := fun idx hlt => by
    simp [val6, hlt]
  have hfacts6 : ∀ fb ∈ st6.facts,
      RawFx.Holds r h (fun idx => pt r h (seedsTm (val6 idx))) fb.1 ↔ fb.2 = true := by
    intro fb hfb
    dsimp only [st6] at hfb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfb
    rcases hfb with ((((hfb | hfb) | hfb) | hfb) | hfb) | hfb
    · rw [RawFx.Holds_congr r h (h5wf.1.facts_wf fb hfb) (fun k hk => by simp [hval6_eq k hk])]
      exact cs5.facts_ok fb hfb
    · exact seedsTm_rawSeedFacts r h (s := a0) (by simp [val6, a]) fb hfb
    · exact seedsTm_rawSeedFacts r h (s := b0) (by simp [val6, b]) fb hfb
    · exact seedsTm_rawSeedFacts r h (s := c0) (by simp [val6, c]) fb hfb
    · exact seedsTm_rawOrbitFacts r h (a := a0) hBstep_pos hvj_pos
        (by simp [val6, a]) (by simp [val6, c, c0]) (by simp [val6, pQ])
        (by simp [val6, pQt, b0]) (by simp [val6, pQw]) fb hfb
    · rcases hfb with rfl | rfl | rfl | rfl | rfl
      · -- .lt pA b
        simp only [RawFx.Holds, iff_true, val6, pA, b,
          show ¬(st5.size + 3 < st5.size) by omega, show ¬(st5.size + 1 < st5.size) by omega,
          ite_false, Nat.add_sub_cancel_left]
        refine seedsTm_lt_singleton r h (apList_isChain hD1_pos vi) fun s hs => ?_
        obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp hs
        have : t * D1 < vi * D1 := Nat.mul_lt_mul_of_pos_right ht hD1_pos
        omega
      · -- .lt pP c
        simp only [RawFx.Holds, iff_true, val6, pP, c,
          show ¬(st5.size + 6 < st5.size) by omega, show ¬(st5.size + 2 < st5.size) by omega,
          ite_false, Nat.add_sub_cancel_left]
        refine seedsTm_lt_singleton r h (mulGrid_isChain hD1_pos (by omega)) fun s hs => ?_
        obtain ⟨k, hk, t, ht, rfl⟩ := mem_mulGrid_iff.mp hs
        have h1 : t * D1 < vi * D1 := Nat.mul_lt_mul_of_pos_right ht hD1_pos
        have h2 : (k + 1) * B_step ≤ vj * B_step := Nat.mul_le_mul_right B_step hk
        simp only [Nat.add_mul, Nat.one_mul] at h2
        omega
      · -- .sum pX c pB: iadd pX c = pB (xs = [c0], ys = pX)
        simp only [RawFx.Holds, iff_true, val6, pX, c, pB,
          show ¬(st5.size + 5 < st5.size) by omega, show ¬(st5.size + 2 < st5.size) by omega,
          show ¬(st5.size + 4 < st5.size) by omega, ite_false, Nat.add_sub_cancel_left]
        have hsum := seedsTm_sum r h (xs := [c0]) (ys := apList (c0 + D1) D1 (vi - 1))
          (List.isChain_singleton c0) (apList_isChain hD1_pos (vi - 1))
          fun s hs t ht => by
            simp only [List.mem_singleton] at hs; subst hs
            obtain ⟨u, _, rfl⟩ := mem_apList_iff.mp ht; omega
        have hcat : [c0] ++ apList (c0 + D1) D1 (vi - 1) = apList c0 D1 vi := by
          have hv : vi = (vi - 1) + 1 := by omega
          conv_rhs => rw [hv]
          simp [apList_succ_left]
        rwa [hcat] at hsum
      · -- .sum pB pP pW: iadd pB pP = pW (xs = pP, ys = pB)
        simp only [RawFx.Holds, iff_true, val6, pB, pP, pW,
          show ¬(st5.size + 4 < st5.size) by omega, show ¬(st5.size + 6 < st5.size) by omega,
          show ¬(st5.size + 8 < st5.size) by omega, ite_false, Nat.add_sub_cancel_left]
        have hsum := seedsTm_sum r h (xs := mulGrid a0 B_step D1 vi vj) (ys := apList c0 D1 vi)
          (mulGrid_isChain hD1_pos (by omega)) (apList_isChain hD1_pos vi)
          fun s hs t ht => by
            obtain ⟨k, hk, u, hu, rfl⟩ := mem_mulGrid_iff.mp hs
            obtain ⟨w, _, rfl⟩ := mem_apList_iff.mp ht
            have h1 : u * D1 < vi * D1 := Nat.mul_lt_mul_of_pos_right hu hD1_pos
            have h2 : (k + 1) * B_step ≤ vj * B_step := Nat.mul_le_mul_right B_step hk
            simp only [Nat.add_mul, Nat.one_mul] at h2
            omega
        rwa [← mulGrid_succ_right] at hsum
      · -- .sum pPt pA pW: iadd pPt pA = pW (xs = pA, ys = pPt)
        simp only [RawFx.Holds, iff_true, val6, pPt, pA, pW,
          show ¬(st5.size + 7 < st5.size) by omega, show ¬(st5.size + 3 < st5.size) by omega,
          show ¬(st5.size + 8 < st5.size) by omega, ite_false, Nat.add_sub_cancel_left]
        have hsum := seedsTm_sum r h (xs := apList a0 D1 vi) (ys := mulGrid b0 B_step D1 vi vj)
          (apList_isChain hD1_pos vi) (mulGrid_isChain hD1_pos (by omega))
          fun s hs t ht => by
            obtain ⟨u, hu, rfl⟩ := mem_apList_iff.mp hs
            obtain ⟨k, _, w, _, rfl⟩ := mem_mulGrid_iff.mp ht
            have h1 : u * D1 < vi * D1 := Nat.mul_lt_mul_of_pos_right hu hD1_pos
            omega
        rwa [← mulGrid_succ_left] at hsum
  obtain ⟨cs6, hval6, hsd6, hds6, hsp6, htd6, hdt6, htp6, hmp6⟩ :
      ∃ cs6 : CState r h st6,
        cs6.val = val6 ∧ cs6.sigDom = cs2.sigDom ∧ cs6.dSig = cs2.dSig ∧
        cs6.sigPts = cs2.sigPts ∧ cs6.tauDom = cs2.tauDom ∧ cs6.dTau = cs2.dTau ∧
        cs6.tauPts = cs2.tauPts ∧ cs6.maxPos = cs2.maxPos := ⟨{
    val := val6
    sigDom := cs5.sigDom, dSig := cs5.dSig, sigPts := cs5.sigPts
    tauDom := cs5.tauDom, dTau := cs5.dTau, tauPts := cs5.tauPts
    maxPos := cs5.maxPos
    hsigDom_pos := cs5.hsigDom_pos, hdSig_pos := cs5.hdSig_pos, hsigOK := cs5.hsigOK
    htauDom_pos := cs5.htauDom_pos, hdTau_pos := cs5.hdTau_pos, htauOK := cs5.htauOK
    hsigDom_le := cs5.hsigDom_le, htauDom_le := cs5.htauDom_le
    facts_ok := hfacts6
    sig_ok := fun p hp f hf => by
      have hp5 := h5wf.1.sig_wf p hp
      rw [hval6_eq p.1 hp5.1, hval6_eq p.2 hp5.2]
      exact cs5.sig_ok p hp f hf
    tau_ok := fun p hp f hf => by
      have hp5 := h5wf.1.tau_wf p hp
      rw [hval6_eq p.1 hp5.1, hval6_eq p.2 hp5.2]
      exact cs5.tau_ok p hp f hf
  }, rfl, by rw [hsd5, hsd4, hsd3], by rw [hds5, hds4, hds3], by rw [hsp5, hsp4, hsp3],
    by rw [htd5, htd4, htd3], by rw [hdt5, hdt4, hdt3], by rw [htp5, htp4, htp3],
    by rw [hmp5, hmp4, hmp3]⟩
  -- 6. Allocate b3Bare (V points) and zEq (1 point)
  have h7wf := allocMany_wf h6wf V
  have hsz67_eq := allocMany_size st6 V
  have hb3_len := allocMany_length st6 V
  have hlen7_aux : ((List.range V).map fun k => apList (b3Starts[k]?.getD 0) D_b3 (vs[k]?.getD 0)).length = V := by
    simp
  have hcs7 := allocMany_complete r h h6wf cs6
    ((List.range V).map fun k => apList (b3Starts[k]?.getD 0) D_b3 (vs[k]?.getD 0)) hlen7_aux
  obtain ⟨st7, b3Bare, ha7⟩ : ∃ a b, st6.allocMany V = (a, b) := ⟨_, _, rfl⟩
  rw [ha7] at h7wf hsz67_eq hb3_len hcs7 ⊢; dsimp only at h7wf hsz67_eq hb3_len hcs7 ⊢
  obtain ⟨cs7, hval7_old, hval7_new, hsd7, hds7, hsp7, htd7, hdt7, htp7, hmp7⟩ := hcs7
  have h8wf := alloc_wf h7wf.1
  have hsz78_eq := alloc_size st7
  have hcs8 := alloc_complete r h h7wf.1 cs7 (apList zEqStart D_b3 vr)
  obtain ⟨st8, zEq, ha8⟩ : ∃ a b, st7.alloc = (a, b) := ⟨_, _, rfl⟩
  rw [ha8] at h8wf hsz78_eq hcs8 ⊢; dsimp only at h8wf hsz78_eq hcs8 ⊢
  obtain ⟨cs8, hval8_old, hval8_zEq, hsd8, hds8, hsp8, htd8, hdt8, htp8, hmp8⟩ := hcs8
  have hsz67 : st6.size ≤ st7.size := by omega
  have hsz78 : st7.size ≤ st8.size := by omega
  -- Helper evaluation lemmas on cs8
  have hval8_old2 : ∀ idx < st2.size, cs8.val idx = cs2.val idx := fun idx hlt => by
    rw [hval8_old idx (by omega), hval7_old idx (by omega), hval6,
      hval6_eq idx (by omega), hval5_old idx (by omega), hval4_old idx (by omega), hval3_old idx hlt]
  have hval8_z : cs8.val z = apList zStart D1 vj := by
    rw [hval8_old z (by omega), hval7_old z (by omega), hval6,
      hval6_eq z (by omega), hval5_old z (by omega), hval4_old z (by omega), hval3_z]
  have hval8_b1 : ∀ k (hk : k < b1Bare.length),
      cs8.val b1Bare[k] = apList (b1Starts[k]'(by omega)) D1 (vs[k]'(by omega)) := fun k hk => by
    have hlt4 : b1Bare[k] < st4.size := h4wf.2 _ (List.getElem_mem hk)
    rw [hval8_old _ (by omega), hval7_old _ (by omega), hval6,
      hval6_eq _ (by omega), hval5_old _ hlt4, hval4_new k hk (by omega)]
    simp [List.getElem?_eq_getElem (by omega : k < b1Starts.length),
      List.getElem?_eq_getElem (by omega : k < vs.length)]
  have hval8_b2 : ∀ k (hk : k < b2Bare.length),
      cs8.val b2Bare[k] = apList (b2Starts[k]'(by omega)) D_b2 (vs[k]'(by omega)) := fun k hk => by
    have hlt5 : b2Bare[k] < st5.size := h5wf.2 _ (List.getElem_mem hk)
    rw [hval8_old _ (by omega), hval7_old _ (by omega), hval6,
      hval6_eq _ hlt5, hval5_new k hk (by omega)]
    simp [List.getElem?_eq_getElem (by omega : k < b2Starts.length),
      List.getElem?_eq_getElem (by omega : k < vs.length)]
  have hval8_g : ∀ offset < 13, cs8.val (st5.size + offset) = val6 (st5.size + offset) :=
    fun offset ho => by
      rw [hval8_old _ (by omega), hval7_old _ (by omega), hval6]
  have hval8_b3 : ∀ k (hk : k < b3Bare.length),
      cs8.val b3Bare[k] = apList (b3Starts[k]'(by omega)) D_b3 (vs[k]'(by omega)) := fun k hk => by
    have hlt7 : b3Bare[k] < st7.size := h7wf.2 _ (List.getElem_mem hk)
    rw [hval8_old _ hlt7, hval7_new k hk (by omega)]
    simp [List.getElem?_eq_getElem (by omega : k < b3Starts.length),
      List.getElem?_eq_getElem (by omega : k < vs.length)]
  -- 7. Build st9 with all σ and τ pairs
  let st9 : PatBuilder := {
    st8 with
    sig := st8.sig ++ [(z, pQ)] ++ b1Bare.zip b2Bare ++ [(pP, pZP), (b3Bare.getD r' 0, zEq)]
    tau := st8.tau ++ [(w2.2, z)] ++ (B0.map Prod.snd).zip b1Bare ++
      [(w1.1, a), (w1.2, pA), (a, b), (pQ, pQt), (pP, pPt)] ++
      b2Bare.zip b3Bare ++ [(pZP, zEq)]
  }
  have h9wf : st9.WF := by
    refine ⟨h8wf.1.facts_wf, ?_, ?_⟩
    · intro p hp
      dsimp only [st9] at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ((hp | rfl) | hp) | rfl | rfl
      · exact h8wf.1.sig_wf p hp
      · exact ⟨by omega, by dsimp [pQ]; omega⟩
      · have hp1 := (List.of_mem_zip hp).1; have hp2 := (List.of_mem_zip hp).2
        exact ⟨lt_of_lt_of_le (h4wf.2 _ hp1) (by omega),
          lt_of_lt_of_le (h5wf.2 _ hp2) (by omega)⟩
      · exact ⟨by dsimp [pP]; omega, by dsimp [pZP]; omega⟩
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r' < b3Bare.length),
          Option.getD_some]
        exact ⟨lt_of_lt_of_le (h7wf.2 _ (List.getElem_mem _)) hsz78, h8wf.2⟩
    · intro p hp
      dsimp only [st9] at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ((((hp | rfl) | hp) | (rfl | rfl | rfl | rfl | rfl)) | hp) | rfl
      · exact h8wf.1.tau_wf p hp
      · exact ⟨by omega, by omega⟩
      · have hp1 := (List.of_mem_zip hp).1; have hp2 := (List.of_mem_zip hp).2
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hp1
        exact ⟨lt_of_lt_of_le (hB0_wf o ho).2 (by omega),
          lt_of_lt_of_le (h4wf.2 _ hp2) (by omega)⟩
      · exact ⟨by omega, by dsimp [a]; omega⟩
      · exact ⟨by omega, by dsimp [pA]; omega⟩
      · exact ⟨by dsimp [a]; omega, by dsimp [b]; omega⟩
      · exact ⟨by dsimp [pQ]; omega, by dsimp [pQt]; omega⟩
      · exact ⟨by dsimp [pP]; omega, by dsimp [pPt]; omega⟩
      · have hp1 := (List.of_mem_zip hp).1; have hp2 := (List.of_mem_zip hp).2
        exact ⟨lt_of_lt_of_le (h5wf.2 _ hp1) (by omega),
          lt_of_lt_of_le (h7wf.2 _ hp2) hsz78⟩
      · exact ⟨by dsimp [pZP]; omega, h8wf.2⟩
  -- 7a. Build σ graph in 4 steps
  let b1Seeds := bankSeeds b1Starts vs D1
  let b2Seeds := bankSeeds b2Starts vs D_b2
  let b3Seeds := bankSeeds b3Starts vs D_b3
  have hb1Seeds_len : b1Seeds.length = vs.sum := bankSeeds_length hb1Starts_len
  have hb2Seeds_len : b2Seeds.length = vs.sum := bankSeeds_length hb2Starts_len
  have hb3Seeds_len : b3Seeds.length = vs.sum := bankSeeds_length hb3Starts_len
  have hb1Seeds_chain : List.IsChain (· < ·) b1Seeds :=
    bankSeeds_isChain_lt hb1Starts_len hD1_pos (makeStarts_ordered b1Start0 D1 vs)
  have hb2Seeds_chain : List.IsChain (· < ·) b2Seeds :=
    bankSeeds_isChain_lt hb2Starts_len hDb2_pos (makeStarts_ordered b2Start0 D_b2 vs)
  have hb2Seeds_step : List.IsChain (fun x y => x + b1End ≤ y) b2Seeds :=
    bankSeeds_isChain_step hb2Starts_len (by omega)
      (fun k hk => by
        have := makeStarts_ordered b2Start0 D_b2 vs k hk; omega)
  have hb3Seeds_step_b2 : List.IsChain (fun x y => x + b2End ≤ y) b3Seeds :=
    bankSeeds_isChain_step hb3Starts_len (by omega)
      (fun k hk => by
        have := makeStarts_ordered b3Start0 D_b3 vs k hk; omega)
  have hsig8_ok : PairsOK cs2.sigDom cs2.dSig cs8.sigPts := by
    rw [hsp8, hsp7, hsp6]; exact cs2.hsigOK
  -- σ step 1: (z, pQ)
  have hsig9_1 : PairsOK zEnd c0 (cs8.sigPts ++ (apList zStart D1 vj).zip (apList a0 B_step vj)) := by
    refine pairsOK_append_bound (M := zEnd) hsig8_ok cs2.hsigDom_pos (by omega) (by omega)
      (apList_isChain hD1_pos vj) ?_ (apList_isChain_step (by omega) vj) (by simp [apList_length]) ?_
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp hs
      have h1 : t * D1 < (vj + 1) * D1 := Nat.mul_lt_mul_of_pos_right (by omega) hD1_pos
      exact ⟨by have := cs2.hsigDom_le; omega, by omega, by omega⟩
    · intro q hq
      obtain ⟨k, hk, hqk⟩ := List.mem_iff_getElem.mp hq
      have hkv : k < vj := by simp [apList_length] at hk; exact hk
      have hq1 : q.1 = zStart + k * D1 := by
        have := congrArg Prod.fst hqk; simp [apList] at this; omega
      have hq2 : q.2 = a0 + k * B_step := by
        have := congrArg Prod.snd hqk; simp [apList] at this; omega
      have hk_le : k * D1 ≤ k * B_step := Nat.mul_le_mul_left k (by omega)
      have hk_lt : k * B_step < vj * B_step := Nat.mul_lt_mul_of_pos_right hkv hBstep_pos
      exact ⟨by omega, by omega, by omega⟩
  -- σ step 2: b1Bare → b2Bare
  have hsig9_2 : PairsOK b1End b2End
      ((cs8.sigPts ++ (apList zStart D1 vj).zip (apList a0 B_step vj)) ++ b1Seeds.zip b2Seeds) := by
    refine pairsOK_append_bound (M := b1End) hsig9_1 (by omega) (by omega) (by omega)
      hb1Seeds_chain ?_ hb2Seeds_step (by rw [hb1Seeds_len, hb2Seeds_len]) ?_
    · intro s hs
      obtain ⟨k, hk, t, ht, rfl⟩ := (mem_bankSeeds_iff hb1Starts_len).mp hs
      have hge : b1Start0 ≤ b1Starts[k] := makeStarts_ge b1Start0 D1 vs k hk
      have hhi : b1Starts[k] + vs[k] * D1 ≤ b1End := makeStarts_hi b1Start0 D1 vs k hk
      have ht_lt : t * D1 < vs[k] * D1 := Nat.mul_lt_mul_of_pos_right ht hD1_pos
      exact ⟨by omega, by omega, by omega⟩
    · intro q hq
      have hq1 := (List.of_mem_zip hq).1; have hq2 := (List.of_mem_zip hq).2
      obtain ⟨k1, hk1, t1, ht1, hq1eq⟩ := (mem_bankSeeds_iff hb1Starts_len).mp hq1
      obtain ⟨k2, hk2, t2, ht2, hq2eq⟩ := (mem_bankSeeds_iff hb2Starts_len).mp hq2
      have h1hi : b1Starts[k1] + vs[k1] * D1 ≤ b1End := makeStarts_hi b1Start0 D1 vs k1 hk1
      have h1lt : t1 * D1 < vs[k1] * D1 := Nat.mul_lt_mul_of_pos_right ht1 hD1_pos
      have h2ge : b2Start0 ≤ b2Starts[k2] := makeStarts_ge b2Start0 D_b2 vs k2 hk2
      have h2hi : b2Starts[k2] + vs[k2] * D_b2 ≤ b2End := makeStarts_hi b2Start0 D_b2 vs k2 hk2
      have h2lt : t2 * D_b2 < vs[k2] * D_b2 := Nat.mul_lt_mul_of_pos_right ht2 hDb2_pos
      exact ⟨by omega, by omega, by omega⟩
  -- σ step 3: (pP, pZP)
  have hsig9_3 : PairsOK c0 zpEnd
      (((cs8.sigPts ++ (apList zStart D1 vj).zip (apList a0 B_step vj)) ++ b1Seeds.zip b2Seeds) ++
        (mulGrid a0 B_step D1 vi vj).zip (apList zpStart D_zp vr)) := by
    refine pairsOK_append_bound (M := c0) hsig9_2 (by omega) (by omega) (by omega)
      (mulGrid_isChain hD1_pos (by omega)) ?_ (apList_isChain_step (by omega) vr)
      (by rw [mulGrid_length, apList_length, Nat.mul_comm, heq]) ?_
    · intro s hs
      obtain ⟨k, hk, t, ht, rfl⟩ := mem_mulGrid_iff.mp hs
      have h1 : t * D1 < vi * D1 := Nat.mul_lt_mul_of_pos_right ht hD1_pos
      have h2 : (k + 1) * B_step ≤ vj * B_step := Nat.mul_le_mul_right B_step hk
      simp only [Nat.add_mul, Nat.one_mul] at h2
      exact ⟨by omega, by omega, by omega⟩
    · intro q hq
      have hq1 := (List.of_mem_zip hq).1; have hq2 := (List.of_mem_zip hq).2
      obtain ⟨k, hk, t, ht, hq1eq⟩ := mem_mulGrid_iff.mp hq1
      obtain ⟨u, hu, hq2eq⟩ := mem_apList_iff.mp hq2
      have h1 : t * D1 < vi * D1 := Nat.mul_lt_mul_of_pos_right ht hD1_pos
      have h2 : (k + 1) * B_step ≤ vj * B_step := Nat.mul_le_mul_right B_step hk
      simp only [Nat.add_mul, Nat.one_mul] at h2
      have hu_lt : u * D_zp < (vr + 1) * D_zp := Nat.mul_lt_mul_of_pos_right (by omega) hDzp_pos
      exact ⟨by omega, by omega, by omega⟩
  -- σ step 4: (b3Bare[r'], zEq)
  have hsig9_4 : PairsOK b3End D_eq
      ((((cs8.sigPts ++ (apList zStart D1 vj).zip (apList a0 B_step vj)) ++ b1Seeds.zip b2Seeds) ++
        (mulGrid a0 B_step D1 vi vj).zip (apList zpStart D_zp vr)) ++
        shiftPairs (apList (b3Starts[r']'(by rw [hb3Starts_len]; exact hr')) D_b3 vr) D_eq) := by
    refine pairsOK_append_shift hsig9_3 (by omega) (by omega) hDeq_pos (by omega)
      (apList_isChain hDb3_pos vr) ?_
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp hs
    have hge : b3Start0 ≤ b3Starts[r'] := makeStarts_ge b3Start0 D_b3 vs r' hr'
    have hhi : b3Starts[r'] + vs[r'] * D_b3 ≤ b3End := makeStarts_hi b3Start0 D_b3 vs r' hr'
    have ht_lt : t * D_b3 < vr * D_b3 := Nat.mul_lt_mul_of_pos_right ht hDb3_pos
    exact ⟨by omega, by omega⟩
  -- 7b. Build τ graph in 4 steps
  let extSeeds := bankSeeds hExt.starts (vj :: (vs ++ [vi])) hExt.stride
  let tgtSeeds := apList zStart D1 vj ++ b1Seeds ++ apList a0 D1 vi
  have hext_len : extSeeds.length = vj + vs.sum + vi := by
    rw [bankSeeds_length (by rw [hExt.hstarts_len]; simp [hB0_len, hn])]
    simp [List.sum_append]; omega
  have htgt_len : tgtSeeds.length = vj + vs.sum + vi := by
    simp [tgtSeeds, apList_length, hb1Seeds_len]
  have hext_chain : List.IsChain (· < ·) extSeeds :=
    bankSeeds_isChain_lt (by rw [hExt.hstarts_len]; simp [hB0_len, hn])
      hExt.hstride_pos hExt.hordered
  have htgt_step : List.IsChain (fun x y => x + cs2.maxPos ≤ y) tgtSeeds := by
    have hstep_z : List.IsChain (fun x y => x + cs2.maxPos ≤ y) (apList zStart D1 vj) :=
      apList_isChain_step (by omega) vj
    have hstep_b1 : List.IsChain (fun x y => x + cs2.maxPos ≤ y) b1Seeds :=
      bankSeeds_isChain_step hb1Starts_len (by omega)
        (fun k hk => by have := makeStarts_ordered b1Start0 D1 vs k hk; omega)
    have hstep_pA : List.IsChain (fun x y => x + cs2.maxPos ≤ y) (apList a0 D1 vi) :=
      apList_isChain_step (by omega) vi
    have hstep_zb1 : List.IsChain (fun x y => x + cs2.maxPos ≤ y) (apList zStart D1 vj ++ b1Seeds) := by
      refine isChain_append_of_seam hstep_z hstep_b1 fun x hx y hy => ?_
      obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp (List.mem_of_getLast? hx)
      obtain ⟨k, hk, u, _, rfl⟩ := (mem_bankSeeds_iff hb1Starts_len).mp (List.mem_of_head? hy)
      have ht_lt : t * D1 < (vj + 1) * D1 := Nat.mul_lt_mul_of_pos_right (by omega) hD1_pos
      have hge : b1Start0 ≤ b1Starts[k] := makeStarts_ge b1Start0 D1 vs k hk
      omega
    refine isChain_append_of_seam hstep_zb1 hstep_pA fun x hx y hy => ?_
    obtain ⟨u, _, rfl⟩ := mem_apList_iff.mp (List.mem_of_head? hy)
    have hxmem := List.mem_of_getLast? hx
    simp only [List.mem_append] at hxmem
    rcases hxmem with hxz | hxb1
    · obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp hxz
      have ht_lt : t * D1 < (vj + 1) * D1 := Nat.mul_lt_mul_of_pos_right (by omega) hD1_pos
      omega
    · obtain ⟨k, hk, t, ht, rfl⟩ := (mem_bankSeeds_iff hb1Starts_len).mp hxb1
      have hhi : b1Starts[k] + vs[k] * D1 ≤ b1End := makeStarts_hi b1Start0 D1 vs k hk
      have ht_lt : t * D1 < vs[k] * D1 := Nat.mul_lt_mul_of_pos_right ht hD1_pos
      omega
  have htau8_ok : PairsOK cs2.tauDom cs2.dTau cs8.tauPts := by
    rw [htp8, htp7, htp6]; exact cs2.htauOK
  -- τ step 1: extSeeds → tgtSeeds
  have htau9_1 : PairsOK cs2.maxPos dm_tau1 (cs8.tauPts ++ extSeeds.zip tgtSeeds) := by
    refine pairsOK_append_bound (M := cs2.maxPos) htau8_ok cs2.htauDom_pos cs2.htauDom_le (by omega)
      hext_chain ?_ htgt_step (by omega) ?_
    · intro s hs
      obtain ⟨k, hk, t, ht, rfl⟩ := (mem_bankSeeds_iff (by rw [hExt.hstarts_len]; simp [hB0_len, hn])).mp hs
      have hge := hExt.hge k (by rw [hExt.hstarts_len]; simp [hB0_len, hn]; simpa using hk)
      have hhi := hExt.hhi k (by simpa using hk)
      have ht_lt : t * hExt.stride < (vj :: (vs ++ [vi]))[k] * hExt.stride :=
        Nat.mul_lt_mul_of_pos_right ht hExt.hstride_pos
      exact ⟨by omega, by omega, by omega⟩
    · intro q hq
      have hq1 := (List.of_mem_zip hq).1; have hq2 := (List.of_mem_zip hq).2
      obtain ⟨k, hk, t, ht, hq1eq⟩ := (mem_bankSeeds_iff (by rw [hExt.hstarts_len]; simp [hB0_len, hn])).mp hq1
      have hhi := hExt.hhi k (by simpa using hk)
      have ht_lt : t * hExt.stride < (vj :: (vs ++ [vi]))[k] * hExt.stride :=
        Nat.mul_lt_mul_of_pos_right ht hExt.hstride_pos
      have hq2_bounds : zStart ≤ q.2 ∧ q.2 < dm_tau1 := by
        simp only [tgtSeeds, List.mem_append] at hq2
        rcases hq2 with (hq2 | hq2) | hq2
        · obtain ⟨u, hu, hq2eq⟩ := mem_apList_iff.mp hq2
          have hu_lt : u * D1 < (vj + 1) * D1 := Nat.mul_lt_mul_of_pos_right (by omega) hD1_pos
          exact ⟨by omega, by omega⟩
        · obtain ⟨m, hm, u, hu, hq2eq⟩ := (mem_bankSeeds_iff hb1Starts_len).mp hq2
          have hmge : b1Start0 ≤ b1Starts[m] := makeStarts_ge b1Start0 D1 vs m hm
          have hmhi : b1Starts[m] + vs[m] * D1 ≤ b1End := makeStarts_hi b1Start0 D1 vs m hm
          have hu_lt : u * D1 < vs[m] * D1 := Nat.mul_lt_mul_of_pos_right hu hD1_pos
          exact ⟨by omega, by omega⟩
        · obtain ⟨u, hu, hq2eq⟩ := mem_apList_iff.mp hq2
          have hu_lt : u * D1 < (vi + 1) * D1 := Nat.mul_lt_mul_of_pos_right (by omega) hD1_pos
          exact ⟨by omega, by omega⟩
      exact ⟨by omega, by omega, by omega⟩
  -- τ step 2: shiftPairs pP B_step
  have htau9_2 : PairsOK c0 B_step
      ((cs8.tauPts ++ extSeeds.zip tgtSeeds) ++ shiftPairs (mulGrid a0 B_step D1 vi vj) B_step) := by
    refine pairsOK_append_shift htau9_1 (by have := cs2.htauDom_pos; have := cs2.htauDom_le; omega)
      (by omega) hBstep_pos (by omega) (mulGrid_isChain hD1_pos (by omega)) ?_
    intro s hs
    obtain ⟨k, hk, t, ht, rfl⟩ := mem_mulGrid_iff.mp hs
    have h1 : t * D1 < vi * D1 := Nat.mul_lt_mul_of_pos_right ht hD1_pos
    have h2 : (k + 1) * B_step ≤ vj * B_step := Nat.mul_le_mul_right B_step hk
    simp only [Nat.add_mul, Nat.one_mul] at h2
    exact ⟨by omega, by omega⟩
  -- τ step 3: b2Bare → b3Bare
  have htau9_3 : PairsOK b2End b3End
      (((cs8.tauPts ++ extSeeds.zip tgtSeeds) ++ shiftPairs (mulGrid a0 B_step D1 vi vj) B_step) ++
        b2Seeds.zip b3Seeds) := by
    refine pairsOK_append_bound (M := b2End) htau9_2 (by omega) (by omega) (by omega)
      hb2Seeds_chain ?_ hb3Seeds_step_b2 (by rw [hb2Seeds_len, hb3Seeds_len]) ?_
    · intro s hs
      obtain ⟨k, hk, t, ht, rfl⟩ := (mem_bankSeeds_iff hb2Starts_len).mp hs
      have hge : b2Start0 ≤ b2Starts[k] := makeStarts_ge b2Start0 D_b2 vs k hk
      have hhi : b2Starts[k] + vs[k] * D_b2 ≤ b2End := makeStarts_hi b2Start0 D_b2 vs k hk
      have ht_lt : t * D_b2 < vs[k] * D_b2 := Nat.mul_lt_mul_of_pos_right ht hDb2_pos
      exact ⟨by omega, by omega, by omega⟩
    · intro q hq
      have hq1 := (List.of_mem_zip hq).1; have hq2 := (List.of_mem_zip hq).2
      obtain ⟨k1, hk1, t1, ht1, hq1eq⟩ := (mem_bankSeeds_iff hb2Starts_len).mp hq1
      obtain ⟨k2, hk2, t2, ht2, hq2eq⟩ := (mem_bankSeeds_iff hb3Starts_len).mp hq2
      have h1hi : b2Starts[k1] + vs[k1] * D_b2 ≤ b2End := makeStarts_hi b2Start0 D_b2 vs k1 hk1
      have h1lt : t1 * D_b2 < vs[k1] * D_b2 := Nat.mul_lt_mul_of_pos_right ht1 hDb2_pos
      have h2ge : b3Start0 ≤ b3Starts[k2] := makeStarts_ge b3Start0 D_b3 vs k2 hk2
      have h2hi : b3Starts[k2] + vs[k2] * D_b3 ≤ b3End := makeStarts_hi b3Start0 D_b3 vs k2 hk2
      have h2lt : t2 * D_b3 < vs[k2] * D_b3 := Nat.mul_lt_mul_of_pos_right ht2 hDb3_pos
      exact ⟨by omega, by omega, by omega⟩
  -- τ step 4: (pZP, zEq)
  let dm_tau4 := b3End + D_eq + 1
  have htau9_4 : PairsOK zpEnd dm_tau4
      ((((cs8.tauPts ++ extSeeds.zip tgtSeeds) ++ shiftPairs (mulGrid a0 B_step D1 vi vj) B_step) ++
        b2Seeds.zip b3Seeds) ++ (apList zpStart D_zp vr).zip (apList zEqStart D_b3 vr)) := by
    refine pairsOK_append_bound (M := zpEnd) htau9_3 (by omega) (by omega) (by omega)
      (apList_isChain hDzp_pos vr) ?_ (apList_isChain_step (by omega) vr)
      (by simp [apList_length]) ?_
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_apList_iff.mp hs
      have ht_lt : t * D_zp < (vr + 1) * D_zp := Nat.mul_lt_mul_of_pos_right (by omega) hDzp_pos
      exact ⟨by omega, by omega, by omega⟩
    · intro q hq
      have hq1 := (List.of_mem_zip hq).1; have hq2 := (List.of_mem_zip hq).2
      obtain ⟨t1, ht1, hq1eq⟩ := mem_apList_iff.mp hq1
      obtain ⟨t2, ht2, hq2eq⟩ := mem_apList_iff.mp hq2
      have h1lt : t1 * D_zp < (vr + 1) * D_zp := Nat.mul_lt_mul_of_pos_right (by omega) hDzp_pos
      have h2ge : b3Start0 ≤ b3Starts[r'] := makeStarts_ge b3Start0 D_b3 vs r' hr'
      have h2hi : b3Starts[r'] + vs[r'] * D_b3 ≤ b3End := makeStarts_hi b3Start0 D_b3 vs r' hr'
      have h2lt : t2 * D_b3 < vr * D_b3 := Nat.mul_lt_mul_of_pos_right ht2 hDb3_pos
      exact ⟨by omega, by omega, by omega⟩
  -- Split extSeeds.zip tgtSeeds into (w2.2 → z) ++ (B0 → b1Bare) ++ (w1.2 → pA)
  have hExt_starts_len : hExt.starts.length = V + 2 := by
    rw [hExt.hstarts_len]; simp [hB0_len]
  let sMid := hExt.starts.tail.take V
  have hsMid_len : sMid.length = vs.length := by simp [sMid, hExt_starts_len, hn]
  have hzip_split :
      extSeeds.zip tgtSeeds =
        ((apList (hExt.starts[0]'(by omega)) hExt.stride vj).zip (apList zStart D1 vj) ++
         (bankSeeds sMid vs hExt.stride).zip b1Seeds) ++
        (apList (hExt.starts[V + 1]'(by omega)) hExt.stride vi).zip (apList a0 D1 vi) := by
    have hstarts_eq : hExt.starts =
        hExt.starts[0]'(by omega) :: (sMid ++ [hExt.starts[V + 1]'(by omega)]) :=
      list_eq_cons_take_snoc hExt.starts V hExt_starts_len
    have hext_eq : extSeeds =
        (apList (hExt.starts[0]'(by omega)) hExt.stride vj ++ bankSeeds sMid vs hExt.stride) ++
        apList (hExt.starts[V + 1]'(by omega)) hExt.stride vi := by
      dsimp only [extSeeds, bankSeeds]
      conv_lhs => rw [hstarts_eq]
      rw [List.zip_cons_cons, List.flatMap_cons,
        List.zip_append (by simp [hsMid_len]), List.flatMap_append,
        List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
    rw [hext_eq]
    dsimp only [tgtSeeds]
    rw [List.zip_append (by simp [apList_length, bankSeeds_length hsMid_len, hb1Seeds_len]),
      List.zip_append (by simp [apList_length])]
  -- Assemble opaque cs9
  let maxPos9 := b3End + dm_tau4 + 1
  obtain ⟨cs9, hval9, htd9, hdt9, hmp9⟩ :
      ∃ cs9 : CState r h st9,
        cs9.val = cs8.val ∧ cs9.tauDom = zpEnd ∧ cs9.dTau = dm_tau4 ∧ cs9.maxPos = maxPos9 := ⟨{
    val := cs8.val
    sigDom := b3End, dSig := D_eq
    sigPts := (((cs8.sigPts ++ (apList zStart D1 vj).zip (apList a0 B_step vj)) ++ b1Seeds.zip b2Seeds) ++
      (mulGrid a0 B_step D1 vi vj).zip (apList zpStart D_zp vr)) ++
      shiftPairs (apList (b3Starts[r']'(by rw [hb3Starts_len]; exact hr')) D_b3 vr) D_eq
    tauDom := zpEnd, dTau := dm_tau4
    tauPts := (((cs8.tauPts ++ extSeeds.zip tgtSeeds) ++ shiftPairs (mulGrid a0 B_step D1 vi vj) B_step) ++
      b2Seeds.zip b3Seeds) ++ (apList zpStart D_zp vr).zip (apList zEqStart D_b3 vr)
    maxPos := maxPos9
    hsigDom_pos := by omega, hdSig_pos := hDeq_pos, hsigOK := hsig9_4
    htauDom_pos := by omega, hdTau_pos := by omega, htauOK := htau9_4
    hsigDom_le := by omega, htauDom_le := by omega
    facts_ok := cs8.facts_ok
    sig_ok := fun p hp f hf => by
      dsimp only [st9] at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ((hp | rfl) | hp) | rfl | rfl
      · exact cs8.sig_ok p hp f (fun q hq => hf q (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ hq)))))
      · -- (z, pQ)
        rw [hval8_z, hval8_g 9 (by omega)]
        dsimp only [val6]
        simp only [show ¬(st5.size + 9 < st5.size) by omega, ite_false, Nat.add_sub_cancel_left]
        exact map_eq_of_zip (by simp [apList_length]) fun q hq =>
          hf q (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ hq))))
      · -- b1Bare → b2Bare
        obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
        have hkV : k < V := by simp [hb1_len, hb2_len] at hk; exact hk
        have hpk' : p = (b1Bare[k]'(by omega), b2Bare[k]'(by omega)) := by
          rw [← hpk, List.getElem_zip]
        rw [hpk']; dsimp only
        rw [hval8_b1 k (by omega), hval8_b2 k (by omega)]
        refine map_eq_of_zip (by simp [apList_length]) fun q hq => ?_
        have hq' := mem_zip_bankSeeds_of_block hb1Starts_len hb2Starts_len (k := k) (by omega) hq
        exact hf q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq')))
      · -- (pP, pZP)
        rw [hval8_g 6 (by omega), hval8_g 12 (by omega)]
        dsimp only [val6]
        simp only [show ¬(st5.size + 6 < st5.size) by omega,
          show ¬(st5.size + 12 < st5.size) by omega, ite_false, Nat.add_sub_cancel_left]
        exact map_eq_of_zip (by rw [mulGrid_length, apList_length, Nat.mul_comm, heq]) fun q hq =>
          hf q (List.mem_append_left _ (List.mem_append_right _ hq))
      · -- (b3Bare[r'], zEq)
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : r' < b3Bare.length), Option.getD_some]
        rw [hval8_b3 r' (by omega), hval8_zEq]
        have hmem_sp : ∀ q ∈ shiftPairs (apList (b3Starts[r']'(by rw [hb3Starts_len]; exact hr')) D_b3 vr) D_eq,
            f q.1 = q.2 := fun q hq => hf q (List.mem_append_right _ hq)
        rw [map_eq_of_shiftPairs hmem_sp, apList_map_add]
    tau_ok := fun p hp f hf => by
      dsimp only [st9] at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ((((hp | rfl) | hp) | (rfl | rfl | rfl | rfl | rfl)) | hp) | rfl
      · exact cs8.tau_ok p hp f (fun q hq => hf q (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ hq)))))
      · -- (w2.2, z)
        rw [hval8_old2 w2.2 hw2_wf.2, hval8_z]
        have hw2x := hExt.val_x 0 (by simp)
        simp only [List.getElem_cons_zero] at hw2x
        rw [hw2x]
        refine map_eq_of_zip (by simp [apList_length]) fun q hq => ?_
        apply hf q; apply List.mem_append_left; apply List.mem_append_left
        apply List.mem_append_left; apply List.mem_append_right
        rw [hzip_split]; exact List.mem_append_left _ (List.mem_append_left _ hq)
      · -- B0 → b1Bare
        obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
        have hkV : k < V := by simp [hB0_len, hb1_len] at hk; exact hk
        have hpk' : p = ((B0[k]'(by omega)).2, b1Bare[k]'(by omega)) := by
          rw [← hpk, List.getElem_zip, List.getElem_map]
        rw [hpk']; dsimp only
        rw [hval8_old2 _ (hB0_wf _ (List.getElem_mem _)).2, hval8_b1 k (by omega)]
        have hB0x := hExt.val_x (k + 1) (by simp [hB0_len]; omega)
        simp only [List.getElem_cons_succ, List.getElem_append_left (by omega : k < B0.length),
          List.getElem_append_left (by omega : k < vs.length)] at hB0x
        rw [hB0x]
        refine map_eq_of_zip (by simp [apList_length]) fun q hq => ?_
        have hst_eq : hExt.starts[k + 1]'(by omega) = sMid[k]'(by omega) := by
          simp [sMid, List.getElem_take, List.getElem_tail]
        rw [hst_eq] at hq
        have hq' := mem_zip_bankSeeds_of_block hsMid_len hb1Starts_len (k := k) (by omega) hq
        apply hf q; apply List.mem_append_left; apply List.mem_append_left
        apply List.mem_append_left; apply List.mem_append_right
        rw [hzip_split]; exact List.mem_append_left _ (List.mem_append_right _ hq')
      · -- (w1.1, a)
        rw [hval8_old2 w1.1 hw1_wf.1, hval8_g 0 (by omega)]
        dsimp only [val6]
        simp only [show ¬(st5.size + 0 < st5.size) by omega, ite_false, Nat.add_sub_cancel_left]
        have hw1a := hExt.val_a (V + 1) (by simp [hB0_len])
        simp only [List.getElem_cons_succ, List.getElem_append_right (by omega : B0.length ≤ V),
          show V - B0.length = 0 by omega, List.getElem_singleton] at hw1a
        rw [hw1a, List.map_singleton]
        have hpair : (hExt.starts[V + 1]'(by omega), a0) ∈
            (apList (hExt.starts[V + 1]'(by omega)) hExt.stride vi).zip (apList a0 D1 vi) := by
          have hv : vi = (vi - 1) + 1 := by omega
          rw [hv, apList_succ_left, apList_succ_left, List.zip_cons_cons]
          exact List.mem_cons_self
        have hfa : f (hExt.starts[V + 1]'(by omega)) = a0 := by
          apply hf (hExt.starts[V + 1]'(by omega), a0)
          apply List.mem_append_left; apply List.mem_append_left
          apply List.mem_append_left; apply List.mem_append_right
          rw [hzip_split]; exact List.mem_append_right _ hpair
        rw [hfa]
      · -- (w1.2, pA)
        rw [hval8_old2 w1.2 hw1_wf.2, hval8_g 3 (by omega)]
        dsimp only [val6]
        simp only [show ¬(st5.size + 3 < st5.size) by omega, ite_false, Nat.add_sub_cancel_left]
        have hw1x := hExt.val_x (V + 1) (by simp [hB0_len])
        simp only [List.getElem_cons_succ, List.getElem_append_right (by omega : B0.length ≤ V),
          List.getElem_append_right (by omega : vs.length ≤ V),
          show V - B0.length = 0 by omega, show V - vs.length = 0 by omega,
          List.getElem_singleton] at hw1x
        rw [hw1x]
        refine map_eq_of_zip (by simp [apList_length]) fun q hq => ?_
        apply hf q; apply List.mem_append_left; apply List.mem_append_left
        apply List.mem_append_left; apply List.mem_append_right
        rw [hzip_split]; exact List.mem_append_right _ hq
      · -- (a, b)
        rw [hval8_g 0 (by omega), hval8_g 1 (by omega)]
        dsimp only [val6]
        simp only [show ¬(st5.size + 0 < st5.size) by omega,
          show ¬(st5.size + 1 < st5.size) by omega, ite_false, Nat.add_sub_cancel_left,
          List.map_singleton]
        have ha0_mem : a0 ∈ mulGrid a0 B_step D1 vi vj :=
          mem_mulGrid_iff.mpr ⟨0, hvj_pos, 0, hvi_pos, by simp⟩
        have hfa : f a0 = b0 :=
          hf (a0, b0) (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_map.mpr ⟨a0, ha0_mem, rfl⟩))))
        rw [hfa]
      · -- (pQ, pQt)
        rw [hval8_g 9 (by omega), hval8_g 10 (by omega)]
        dsimp only [val6]
        simp only [show ¬(st5.size + 9 < st5.size) by omega,
          show ¬(st5.size + 10 < st5.size) by omega, ite_false, Nat.add_sub_cancel_left]
        rw [show apList b0 B_step vj = (apList a0 B_step vj).map (· + B_step) by
          rw [apList_map_add]]
        refine List.map_congr_left fun s hs => ?_
        obtain ⟨k, hk, rfl⟩ := mem_apList_iff.mp hs
        have hsmem : a0 + k * B_step ∈ mulGrid a0 B_step D1 vi vj :=
          mem_mulGrid_iff.mpr ⟨k, hk, 0, hvi_pos, by simp⟩
        exact hf (a0 + k * B_step, a0 + k * B_step + B_step)
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_map.mpr ⟨_, hsmem, rfl⟩))))
      · -- (pP, pPt)
        rw [hval8_g 6 (by omega), hval8_g 7 (by omega)]
        dsimp only [val6]
        simp only [show ¬(st5.size + 6 < st5.size) by omega,
          show ¬(st5.size + 7 < st5.size) by omega, ite_false, Nat.add_sub_cancel_left]
        have hmem_sp : ∀ q ∈ shiftPairs (mulGrid a0 B_step D1 vi vj) B_step, f q.1 = q.2 :=
          fun q hq => hf q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq)))
        rw [map_eq_of_shiftPairs hmem_sp, mulGrid_map_add]
      · -- b2Bare → b3Bare
        obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
        have hkV : k < V := by simp [hb2_len, hb3_len] at hk; exact hk
        have hpk' : p = (b2Bare[k]'(by omega), b3Bare[k]'(by omega)) := by
          rw [← hpk, List.getElem_zip]
        rw [hpk']; dsimp only
        rw [hval8_b2 k (by omega), hval8_b3 k (by omega)]
        refine map_eq_of_zip (by simp [apList_length]) fun q hq => ?_
        have hq' := mem_zip_bankSeeds_of_block hb2Starts_len hb3Starts_len (k := k) (by omega) hq
        exact hf q (List.mem_append_left _ (List.mem_append_right _ hq'))
      · -- (pZP, zEq)
        rw [hval8_g 12 (by omega), hval8_zEq]
        dsimp only [val6]
        simp only [show ¬(st5.size + 12 < st5.size) by omega, ite_false, Nat.add_sub_cancel_left]
        exact map_eq_of_zip (by simp [apList_length]) fun q hq =>
          hf q (List.mem_append_right _ hq)
  }, rfl, rfl, rfl, rfl⟩
  -- 8. Allocate B4 = st9.addSigOrbits V and link b3Bare → B4 via τ
  rw [hn]
  exact finishBankTau_complete r h h9wf cs9 (b3Start0 := b3Start0) (D := D_b3) hDb3_pos hB.hpos
    (by omega) (fun idx hidx => lt_of_lt_of_le (h7wf.2 idx hidx) hsz78)
    (by rw [htd9]; omega)
    (by rw [hmp9]; dsimp only [maxPos9, b3End]; omega)
    (by rw [hmp9, hdt9]; dsimp only [maxPos9, b3End]; omega)
    (fun k hk => by rw [hval9]; exact hval8_b3 k hk)

/-! ### 5F. `addEqs_complete` and `compile2_complete_nat` -/

/-- Completeness for `addEqs`: by induction on the equation list `es`, extends `CState` across
all equations whenever `vs` satisfies every equation in `es`. -/
private theorem addEqs_complete {V : ℕ} :
    ∀ (es : List (DiophEq V)) {st : PatBuilder} (hpos : 0 < st.size) (hst : st.WF)
      (cs : CState r h st) {B : List Orb} {vs : List ℕ} (hB : BankSpec r h cs B vs)
      (hBwf : ∀ o ∈ B, o.1 < st.size ∧ o.2 < st.size) (hvsV : vs.length = V),
      (∀ e ∈ es, e.Holds (fun i : Fin V => vs[i.val]'(by omega))) →
      ∃ cs' : CState r h (st.addEqs B es).1,
        Nonempty (BankSpec r h cs' (st.addEqs B es).2 vs)
  | [], _, _, _, cs, _, _, hB, _, _, _ => ⟨cs, ⟨hB⟩⟩
  | e :: rest, st, hpos, hst, cs, B, vs, hB, hBwf, hvsV, hholds => by
    simp only [PatBuilder.addEqs]
    have hBV : B.length = V := by rw [hB.len, hvsV]
    have he : e.Holds (fun i : Fin V => vs[i.val]'(by omega)) :=
      hholds e List.mem_cons_self
    have hrest : ∀ e' ∈ rest, e'.Holds (fun i : Fin V => vs[i.val]'(by omega)) :=
      fun e' he' => hholds e' (List.mem_cons_of_mem _ he')
    cases e with
    | one i =>
      dsimp only
      have hstep := addEqOne_complete r h cs hB (i := i.val) (by omega) he
      have hwf1 := addEqOne_wf hst hBwf (i := i.val)
      have hsz1 := addEqOne_size_ge st B i.val
      obtain ⟨st1, B1, h1⟩ : ∃ a b, st.addEqOne B i.val = (a, b) := ⟨_, _, rfl⟩
      rw [h1] at hstep hwf1 hsz1 ⊢; dsimp only at hstep hwf1 hsz1 ⊢
      obtain ⟨cs1, ⟨hB1⟩⟩ := hstep
      exact addEqs_complete rest (by omega) hwf1.1 cs1 hB1 hwf1.2 hvsV hrest
    | add i j k =>
      dsimp only
      have hstep := addEqAdd_complete r h hpos hst cs hB hBwf
        (i := i.val) (j := j.val) (r' := k.val) (by omega) (by omega) (by omega) he
      have hwf1 := addEqAdd_wf hpos hst hBwf (i := i.val) (j := j.val) (r' := k.val)
      have hsz1 := addEqAdd_size_ge st B i.val j.val k.val
      obtain ⟨st1, B1, h1⟩ : ∃ a b, st.addEqAdd B i.val j.val k.val = (a, b) := ⟨_, _, rfl⟩
      rw [h1] at hstep hwf1 hsz1 ⊢; dsimp only at hstep hwf1 hsz1 ⊢
      obtain ⟨cs1, ⟨hB1⟩⟩ := hstep
      exact addEqs_complete rest (by omega) hwf1.1 cs1 hB1 hwf1.2 hvsV hrest
    | mul i j k =>
      dsimp only
      have hstep := addEqMul_complete r h hpos hst cs hB hBwf
        (i := i.val) (j := j.val) (r' := k.val) (by omega) (by omega) (by omega) he
      have hwf1 := addEqMul_wf hpos hst hBwf (i := i.val) (j := j.val) (r' := k.val)
      have hsz1 := addEqMul_size_ge st B i.val j.val k.val
      obtain ⟨st1, B1, h1⟩ : ∃ a b, st.addEqMul B i.val j.val k.val = (a, b) := ⟨_, _, rfl⟩
      rw [h1] at hstep hwf1 hsz1 ⊢; dsimp only at hstep hwf1 hsz1 ⊢
      obtain ⟨cs1, ⟨hB1⟩⟩ := hstep
      exact addEqs_complete rest (by omega) hwf1.1 cs1 hB1 hwf1.2 hvsV hrest

/-- **Completeness over `ℕ` (`ω`)**: every positive-integer solution to `S` yields a copy of the
2-mover pattern `compile2Pat S` in `(plus r h).Iter ℕ`. -/
theorem compile2_complete_nat (S : DiophSys) (hsol : S.HasPosSol) :
    ∃ x : Fin (comp2Size S) → (plus r h).Iter ℕ, JCop r h (compile2Pat S) x := by
  obtain ⟨v, hvpos, hveqs⟩ := hsol
  let vs : List ℕ := List.ofFn v
  have hvsV : vs.length = S.vars := by simp [vs]
  have hvs_pos : ∀ k (hk : k < vs.length), 0 < vs[k] := fun k hk => by
    simp only [vs, List.getElem_ofFn]
    exact hvpos ⟨k, hvsV ▸ hk⟩
  let init0 : PatBuilder := ⟨1, [], [], []⟩
  have hinit0_wf : init0.WF := ⟨fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  let cs0_init : CState r h init0 := {
    val := fun _ => []
    sigDom := 1, dSig := 1, sigPts := []
    tauDom := 1, dTau := 1, tauPts := []
    maxPos := 1
    hsigDom_pos := by omega, hdSig_pos := by omega, hsigOK := ⟨by simp, fun _ h => absurd h List.not_mem_nil⟩
    htauDom_pos := by omega, hdTau_pos := by omega, htauOK := ⟨by simp, fun _ h => absurd h List.not_mem_nil⟩
    hsigDom_le := le_rfl, htauDom_le := le_rfl
    facts_ok := fun _ h => absurd h List.not_mem_nil
    sig_ok := fun _ h => absurd h List.not_mem_nil
    tau_ok := fun _ h => absurd h List.not_mem_nil
  }
  have hst0_wf := addSigOrbits_wf hinit0_wf S.vars
  have hst0_sz : (init0.addSigOrbits S.vars).1.size = 1 + 5 * S.vars :=
    addSigOrbits_size init0 S.vars
  have hcs0 := addSigOrbits_complete r h hinit0_wf cs0_init vs hvs_pos
    (start0 := 10) (stride := 10) (by dsimp [cs0_init]; omega) (by dsimp [cs0_init]; omega)
  rw [hvsV] at hcs0
  obtain ⟨cs0, _, _, _, _, _, _, _, hB0, _, _⟩ := hcs0
  have hholds : ∀ e ∈ S.eqs, e.Holds (fun i : Fin S.vars => vs[i.val]'(by omega)) := by
    intro e he
    have := hveqs e he
    simpa [vs] using this
  obtain ⟨csF, _⟩ := addEqs_complete r h S.eqs (by omega) hst0_wf.1 cs0 hB0 hst0_wf.2 hvsV hholds
  have hF_raw : RawSat r h (interp csF.sigPts) (interp csF.tauPts)
      (fun a => pt r h (seedsTm (csF.val a))) (buildSys S) :=
    cstate_to_rawSat r h csF
  exact ⟨fun i : Fin (comp2Size S) => pt r h (seedsTm (csF.val i.val)),
    rawSat_to_jcop r h (comp2Size_pos S) (buildSys_wf S) hF_raw⟩

end Completeness

/-! ### Main equivalences and H10 corollaries for `movs.length ≤ 2` -/

section MainResults2

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- `S` has a positive-integer solution iff the 2-mover pattern `compile2Pat S` occurs along `ω`. -/
theorem compile2_iff_nat (S : DiophSys) :
    S.HasPosSol ↔ ∃ x : Fin (comp2Size S) → (plus r h).Iter ℕ, JCop r h (compile2Pat S) x :=
  ⟨compile2_complete_nat r h S, fun ⟨_, hx⟩ => compile2_sound r h S hx⟩

/-- `S` has a positive-integer solution iff the 2-mover pattern `compile2Pat S` occurs along
`Set.Iio α` for any infinite ordinal `α ≥ ω`. -/
theorem compile2_iff_ord (S : DiophSys) {α : Ordinal.{v}} (hα : ω ≤ α) :
    S.HasPosSol ↔
      ∃ x : Fin (comp2Size S) → (plus r h).Iter (Set.Iio α), JCop r h (compile2Pat S) x := by
  constructor
  · intro hsol
    exact jcop_nat_to_ord r h hα (compile2_complete_nat r h S hsol)
  · rintro ⟨_, hx⟩
    exact compile2_sound r h S hx

/-- Any decision procedure for occurrence of 2-mover patterns (`P.movs.length ≤ 2`) along `ω`
decides `DiophSys.HasPosSol` (Hilbert's 10th Problem). -/
def decidable_two_movers_occ_implies_h10
    (hdec : ∀ (n : ℕ) (P : JPat n), P.movs.length ≤ 2 →
      Decidable (∃ x : Fin n → (plus r h).Iter ℕ, JCop r h P x)) :
    ∀ S : DiophSys, Decidable S.HasPosSol := fun S =>
  @decidable_of_iff' _ _ (compile2_iff_nat r h S)
    (hdec (comp2Size S) (compile2Pat S) (by rw [compile2Pat_two_movers]))

/-- Any procedure that lists the minimal copies of every 2-mover pattern (`P.movs.length ≤ 2`)
along `ω` decides `DiophSys.HasPosSol` (Hilbert's 10th Problem). -/
def min_list_two_movers_implies_h10
    (listMin : ∀ (n : ℕ) (P : JPat n), P.movs.length ≤ 2 → List (Fin n → Tm ℕ))
    (hlist : ∀ (n : ℕ) (P : JPat n) (hm : P.movs.length ≤ 2) (x : Fin n → (plus r h).Iter ℕ),
      Minimal (JCop r h P) x ↔ ∃ v ∈ listMin n P hm, x = fun a => pt r h (v a)) :
    ∀ S : DiophSys, Decidable S.HasPosSol := fun S => by
  have hm : (compile2Pat S).movs.length ≤ 2 := by rw [compile2Pat_two_movers]
  have hiff : S.HasPosSol ↔ listMin (comp2Size S) (compile2Pat S) hm ≠ [] := by
    rw [compile2_iff_nat r h S, occurs_iff_exists_minimal r h (compile2Pat S)]
    constructor
    · rintro ⟨x, hx⟩ hnil
      obtain ⟨v, hv, _⟩ := (hlist _ _ hm x).mp hx
      rw [hnil] at hv
      exact List.not_mem_nil hv
    · intro hne
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
      exact ⟨fun a => pt r h (v a), (hlist _ _ hm _).mpr ⟨v, hv, rfl⟩⟩
  exact decidable_of_iff' _ hiff

/-- Any computable enumeration of candidate tuples for 2-mover patterns (`P.movs.length ≤ 2`)
guaranteed to contain a copy whenever one exists decides `DiophSys.HasPosSol` (H10). -/
def candidate_space_two_movers_implies_h10
    (cands : ∀ (n : ℕ) (P : JPat n), P.movs.length ≤ 2 → List (Fin n → Tm ℕ))
    (hcands : ∀ (n : ℕ) (P : JPat n) (hm : P.movs.length ≤ 2),
      (∃ x : Fin n → (plus r h).Iter ℕ, JCop r h P x) →
      ∃ v ∈ cands n P hm, JCop r h P (fun a => pt r h (v a))) :
    ∀ S : DiophSys, Decidable S.HasPosSol := fun S => by
  have hm : (compile2Pat S).movs.length ≤ 2 := by rw [compile2Pat_two_movers]
  haveI : ∀ v : Fin (comp2Size S) → Tm ℕ,
      Decidable (JCop r h (compile2Pat S) (fun a => pt r h (v a))) :=
    jcopTupleDecidable r h (compile2Pat S)
  have hiff : S.HasPosSol ↔
      ∃ v ∈ cands (comp2Size S) (compile2Pat S) hm,
        JCop r h (compile2Pat S) (fun a => pt r h (v a)) := by
    rw [compile2_iff_nat r h S]
    exact ⟨hcands _ _ hm, fun ⟨v, _, hv⟩ => ⟨_, hv⟩⟩
  exact decidable_of_iff' _ hiff

end MainResults2

#print axioms compile2Pat_two_movers
#print axioms compile2Pat_no_mul_no_neg_mov
#print axioms compile2_sound
#print axioms compile2_complete_nat
#print axioms compile2_iff_nat
#print axioms compile2_iff_ord
#print axioms decidable_two_movers_occ_implies_h10
#print axioms min_list_two_movers_implies_h10
#print axioms candidate_space_two_movers_implies_h10

end LogicUnity.CrossRepo.GeminiMeasTwoMoversComplete
