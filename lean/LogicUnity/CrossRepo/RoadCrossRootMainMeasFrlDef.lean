import LogicUnity.CrossRepo.RoadCrossRootMainMeasFrlRel

/-!
# Closed sets with free letters

* `Cf S`: **S is closed**: 0, 1, ω are in S; with p in S the last summand b of p that is indecomposable for sums and the least a with a + b = p; with p in S
  indecomposable for sums its last letter l and the least q with q·l = p. Letters are not taken apart: whether a letter is a power of another one is not a matter of
  closure. `Cl.cf`: a set that is closed in the sense of `MainMeasPcl` is closed here if it contains ω.
* `hulf v`: the least closed set around the points of v, finite and computed from names (`hulf_cf`, `hulf_least`, `exists_hulf`).
* `cf_of_parts`, `Cf.rf`: closed means that 0, 1, ω are in S and every point of S is 0, 1, a letter, or a sum or product of smaller points of S of the right kind.
-/

namespace LogicUnity.CrossRepo.MainMeasFrl
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nf_iff nlt)
open LogicUnity.CrossRepo.MainMeasSum (Tm nrm nrm_idem)
open LogicUnity.CrossRepo.MainMeasClos (nrm_pre nrm_one nf_mem)
open LogicUnity.CrossRepo.MainMeasPrd hiding sub_le
open LogicUnity.CrossRepo.MainMeasExp (begs mem_begs)
open LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasPcl

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

/-- **Closed sets of points, with free letters.** -/
structure Cf (S : Set ((times r h).Iter I)) : Prop where
  zero : ptx r h [] ∈ S
  one : ptx r h [[]] ∈ S
  om : ptx r h [[fn 0]] ∈ S
  sum : ∀ p ∈ S, ∀ a b, LastA r h p a b → a ∈ S ∧ b ∈ S
  prd : ∀ p ∈ S, ∀ q l, LastM r h p q l → q ∈ S ∧ l ∈ S

variable {r h} in
theorem _root_.LogicUnity.CrossRepo.MainMeasPcl.Cl.cf {S : Set ((times r h).Iter I)} (H : Cl r h S) (o : ptx r h [[fn 0]] ∈ S) : Cf r h S :=
  ⟨H.zero, H.one, o, H.sum, H.prd⟩

/-! ### The parts of a name -/

/-- The parts of a power of ω: its beginnings and its letters. -/
def pfL (L : Tm I) : List (Tx I) := ((begs L).map fun K => [K]) ++ L.map fun t => [[t]]

/-- **The parts of a name.** -/
def pf (N : Tx I) : List (Tx I) := begs (nx N) ++ (nx N).flatMap pfL

omit [LinearOrder I] in
theorem mem_pfL {L : Tm I} {K : Tx I} : K ∈ pfL L ↔ (∃ M M', L = M ++ M' ∧ K = [M]) ∨ ∃ t ∈ L, K = [[t]] := by
  simp only [pfL, List.mem_append, List.mem_map, mem_begs]
  exact or_congr ⟨fun ⟨l, ⟨l', e⟩, k⟩ => ⟨l, l', e, k.symm⟩, fun ⟨l, l', e, k⟩ => ⟨l, ⟨l', e⟩, k.symm⟩⟩ ⟨fun ⟨t, a, b⟩ => ⟨t, a, b.symm⟩, fun ⟨t, a, b⟩ => ⟨t, a, b.symm⟩⟩

theorem mem_pf {N K : Tx I} (n : Nf N) : K ∈ pf N ↔ (∃ K', N = K ++ K') ∨ ∃ L ∈ N, K ∈ pfL L := by
  simp only [pf, nx_of n, List.mem_append, mem_begs, List.mem_flatMap]

variable {r h} in
theorem Cf.partL {S : Set ((times r h).Iter I)} (H : Cf r h S) (L : Tm I) : nrm L = L → ptx r h [L] ∈ S → ∀ K ∈ pfL L, ptx r h K ∈ S := by
  induction L using List.reverseRecOn with
  | nil =>
    intro _ m K hK
    rcases mem_pfL.mp hK with ⟨M, M', e, rfl⟩ | ⟨t, ht, -⟩
    · rw [(List.append_eq_nil_iff.mp e.symm).1]; exact m
    · exact absurd ht List.not_mem_nil
  | append_singleton Q t ih =>
    intro n m K hK
    obtain ⟨m1, m2⟩ := H.prd _ m _ _ (lastM_mk r h n)
    have ih := ih (nrm_pre n) m1
    rcases mem_pfL.mp hK with ⟨M, M', e, rfl⟩ | ⟨t', ht, rfl⟩
    · rcases last_cases M' with rfl | ⟨k'', x, rfl⟩
      · rw [List.append_nil] at e; rw [← e]; exact m
      · rw [← List.append_assoc] at e
        exact ih _ (mem_pfL.mpr (.inl ⟨M, k'', (List.append_inj' e rfl).1, rfl⟩))
    · rcases List.mem_append.mp ht with ht | ht
      · exact ih _ (mem_pfL.mpr (.inr ⟨t', ht, rfl⟩))
      · rw [List.mem_singleton.mp ht]; exact m2

variable {r h} in
/-- **A closed set contains the parts of its points.** -/
theorem Cf.parts {S : Set ((times r h).Iter I)} (H : Cf r h S) (N : Tx I) : Nf N → ptx r h N ∈ S → ∀ K ∈ pf N, ptx r h K ∈ S := by
  induction N using List.reverseRecOn with
  | nil =>
    intro n _ K hK
    rcases (mem_pf n).mp hK with ⟨K', e⟩ | ⟨L, hL, -⟩
    · rw [(List.append_eq_nil_iff.mp e.symm).1]; exact H.zero
    · exact absurd hL List.not_mem_nil
  | append_singleton P L ih =>
    intro n m K hK
    obtain ⟨m1, m2⟩ := H.sum _ m _ _ (lastA_mk r h n)
    have ih := ih n.pre m1
    rcases (mem_pf n).mp hK with ⟨K', e⟩ | ⟨L', hL, hK⟩
    · rcases last_cases K' with rfl | ⟨k'', x, rfl⟩
      · rw [List.append_nil] at e; rw [← e]; exact m
      · rw [← List.append_assoc] at e
        exact ih _ ((mem_pf n.pre).mpr (.inl ⟨k'', (List.append_inj' e rfl).1⟩))
    · rcases List.mem_append.mp hL with hL | hL
      · exact ih _ ((mem_pf n.pre).mpr (.inr ⟨L', hL, hK⟩))
      · rw [List.mem_singleton.mp hL] at hK
        exact H.partL L (n.1 L (by simp)) m2 K hK

/-- S contains the parts of p. -/
def Pf (S : Set ((times r h).Iter I)) (p : (times r h).Iter I) : Prop := ∀ N, Nf N → ptx r h N = p → ∀ K ∈ pf N, ptx r h K ∈ S

theorem cf_of_parts {S : Set ((times r h).Iter I)} (z : ptx r h [] ∈ S) (o : ptx r h [[]] ∈ S) (w : ptx r h [[fn 0]] ∈ S) (H : ∀ p ∈ S, Pf r h S p) : Cf r h S := by
  refine ⟨z, o, w, fun p hp a b l => ?_, fun p hp q l k => ?_⟩
  · obtain ⟨P, K, n, e, rfl, rfl⟩ := lastA_inv r h l
    have H := H p hp _ n e.symm
    exact ⟨H _ ((mem_pf n).mpr (.inl ⟨_, rfl⟩)), H _ ((mem_pf n).mpr (.inr ⟨K, by simp, mem_pfL.mpr (.inl ⟨K, [], by simp, rfl⟩)⟩))⟩
  · obtain ⟨Q, t, n, e, rfl, rfl⟩ := lastM_inv r h k
    have H := H p hp _ (Nf.one n) e.symm
    have up {K} (hK : K ∈ pfL (Q ++ [t])) := H K ((mem_pf (Nf.one n)).mpr (.inr ⟨_, List.mem_cons_self, hK⟩))
    exact ⟨up (mem_pfL.mpr (.inl ⟨Q, _, rfl, rfl⟩)), up (mem_pfL.mpr (.inr ⟨t, by simp, rfl⟩))⟩

/-! ### The least closed set -/

theorem pf_one {L : Tm I} (n : nrm L = L) {K : Tx I} (hK : K ∈ pf [L]) : K = [] ∨ K ∈ pfL L := by
  rcases (mem_pf (Nf.one n)).mp hK with ⟨K', e⟩ | ⟨L', hL, hK⟩
  · rcases last_cases K' with rfl | ⟨k, x, rfl⟩
    · rw [List.append_nil] at e; rw [← e]; exact .inr (mem_pfL.mpr (.inl ⟨L, [], by simp, rfl⟩))
    · rw [← List.append_assoc] at e
      exact .inl (List.append_eq_nil_iff.mp (List.append_inj' (s₁ := []) e rfl).1.symm).1
  · rw [List.mem_singleton.mp hL] at hK; exact .inr hK

theorem pf_let {t : Nm I} (n : nf t = t) {K : Tx I} (hK : K ∈ pf [[t]]) : K = [] ∨ K = [[]] ∨ K = [[t]] := by
  rcases pf_one (nrm_one n) hK with e | hK
  · exact .inl e
  · rcases mem_pfL.mp hK with ⟨M, M', e, rfl⟩ | ⟨t', ht, rfl⟩
    · rcases last_cases M' with rfl | ⟨k, x, rfl⟩
      · rw [List.append_nil] at e; rw [← e]; exact .inr (.inr rfl)
      · rw [← List.append_assoc] at e
        rw [(List.append_eq_nil_iff.mp (List.append_inj' (s₁ := []) e rfl).1.symm).1]; exact .inr (.inl rfl)
    · rw [List.mem_singleton.mp ht]; exact .inr (.inr rfl)

/-- **The parts of parts are parts.** -/
theorem pf_trans {N K : Tx I} (n : Nf N) (hK : K ∈ pf N) : Nf K ∧ ∀ K' ∈ pf K, K' = [] ∨ K' = [[]] ∨ K' ∈ pf N := by
  rcases (mem_pf n).mp hK with ⟨M, rfl⟩ | ⟨L, hL, hK⟩
  · refine ⟨n.pre, fun K' hK' => .inr (.inr ?_)⟩
    rcases (mem_pf n.pre).mp hK' with ⟨M', rfl⟩ | ⟨L, hL, H⟩
    · exact (mem_pf n).mpr (.inl ⟨M' ++ M, by simp⟩)
    · exact (mem_pf n).mpr (.inr ⟨L, List.mem_append_left _ hL, H⟩)
  · have nL := n.1 L hL
    have up {K'} (H : K' ∈ pfL L) : K' ∈ pf N := (mem_pf n).mpr (.inr ⟨L, hL, H⟩)
    rcases mem_pfL.mp hK with ⟨M, M', rfl, rfl⟩ | ⟨t, ht, rfl⟩
    · have nM := nrm_pre nL
      refine ⟨Nf.one nM, fun K' hK' => ?_⟩
      rcases pf_one nM hK' with e | hK'
      · exact .inl e
      · refine .inr (.inr (up ?_))
        rcases mem_pfL.mp hK' with ⟨A, B, rfl, rfl⟩ | ⟨t, ht, H⟩
        · exact mem_pfL.mpr (.inl ⟨A, B ++ M', by simp, rfl⟩)
        · exact mem_pfL.mpr (.inr ⟨t, List.mem_append_left _ ht, H⟩)
    · have nt := nf_mem nL ht
      refine ⟨Nf.one (nrm_one nt), fun K' hK' => ?_⟩
      rcases pf_let nt hK' with e | e | rfl
      exacts [.inl e, .inr (.inl e), .inr (.inr (up (mem_pfL.mpr (.inr ⟨t, ht, rfl⟩))))]

/-- **The least closed set around the points of v**, as a list of names. -/
def hulf (v : List (Tx I)) : List (Tx I) := [] :: [[]] :: [[fn 0]] :: v.flatMap pf

theorem pf_nx (N : Tx I) : pf N = pf (nx N) := by rw [pf, pf, nx_of (nx_nf N)]

theorem mem_hulf {v : List (Tx I)} {K : Tx I} : K ∈ hulf v ↔ K = [] ∨ K = [[]] ∨ K = [[fn 0]] ∨ ∃ N ∈ v, K ∈ pf N := by simp [hulf]

theorem hulf_nf {v : List (Tx I)} {K : Tx I} (hK : K ∈ hulf v) : Nf K := by
  rcases mem_hulf.mp hK with rfl | rfl | rfl | ⟨N, -, hK⟩
  · exact Nf.nil
  · exact Nf.one rfl
  · exact Nf.one (nrm_one (fn_nf 0))
  · rw [pf_nx] at hK; exact (pf_trans (nx_nf N) hK).1

theorem hulf_cf (v : List (Tx I)) : Cf r h (ptS r h (hulf v)) := by
  refine cf_of_parts r h ⟨_, mem_hulf.mpr (.inl rfl), rfl⟩ ⟨_, mem_hulf.mpr (.inr (.inl rfl)), rfl⟩ ⟨_, mem_hulf.mpr (.inr (.inr (.inl rfl))), rfl⟩ ?_
  rintro _ ⟨K, hK, rfl⟩ N n e K' hK'
  obtain rfl := nf_inj r h n (hulf_nf hK) e
  refine ⟨K', mem_hulf.mpr ?_, rfl⟩
  rcases mem_hulf.mp hK with rfl | rfl | rfl | ⟨M, hM, hK⟩
  · rcases (mem_pf Nf.nil).mp hK' with ⟨K'', e⟩ | ⟨L, hL, -⟩
    · exact .inl (List.append_eq_nil_iff.mp e.symm).1
    · exact absurd hL List.not_mem_nil
  · rcases pf_one rfl hK' with e | H
    · exact .inl e
    · rcases mem_pfL.mp H with ⟨A, B, e, rfl⟩ | ⟨t, ht, -⟩
      · rw [(List.append_eq_nil_iff.mp e.symm).1]; exact .inr (.inl rfl)
      · exact absurd ht List.not_mem_nil
  · rcases pf_let (fn_nf 0) hK' with e | e | e
    exacts [.inl e, .inr (.inl e), .inr (.inr (.inl e))]
  · rw [pf_nx] at hK
    rcases (pf_trans (nx_nf M) hK).2 K' hK' with e | e | H
    exacts [.inl e, .inr (.inl e), .inr (.inr (.inr ⟨M, hM, by rw [pf_nx]; exact H⟩))]

theorem sub_hulf (v : List (Tx I)) : ptS r h v ⊆ ptS r h (hulf v) := by
  rintro _ ⟨N, hN, rfl⟩
  exact ⟨nx N, mem_hulf.mpr (.inr (.inr (.inr ⟨N, hN, by rw [pf_nx]; exact (mem_pf (nx_nf N)).mpr (.inl ⟨[], by simp⟩)⟩))), ptx_nx r h N⟩

/-- **It is the least one**, also among the infinite closed sets. -/
theorem hulf_least (v : List (Tx I)) {S : Set ((times r h).Iter I)} (H : Cf r h S) (sub : ptS r h v ⊆ S) : ptS r h (hulf v) ⊆ S := by
  rintro _ ⟨K, hK, rfl⟩
  rcases mem_hulf.mp hK with rfl | rfl | rfl | ⟨N, hN, hK⟩
  · exact H.zero
  · exact H.one
  · exact H.om
  · rw [pf_nx] at hK
    exact H.parts (nx N) (nx_nf N) (by rw [ptx_nx]; exact sub ⟨N, hN, rfl⟩) K hK

/-- **Every finite set of points lies in a least closed set, and this set is finite.** -/
theorem exists_hulf (S : Set ((times r h).Iter I)) (hS : S.Finite) : ∃ v : List (Tx I), ptS r h v = S ∧ (ptS r h (hulf v)).Finite ∧ Cf r h (ptS r h (hulf v)) ∧
    S ⊆ ptS r h (hulf v) ∧ ∀ S', Cf r h S' → S ⊆ S' → ptS r h (hulf v) ⊆ S' := by
  obtain ⟨v, e, -⟩ := exists_hull r h S hS
  have s := sub_hulf r h v
  rw [e] at s
  exact ⟨v, e, ptS_finite r h _, hulf_cf r h _, s, fun S' H sub => hulf_least r h _ H (by rw [e]; exact sub)⟩

/-! ### Reading the closure from the facts -/

/-- p is 0, 1, a letter, or a sum or product of smaller points of S. -/
def Rf (S : Set ((times r h).Iter I)) (p : (times r h).Iter I) : Prop :=
  p = ptx r h [] ∨ p = ptx r h [[]] ∨ (IndA r h p ∧ IndM r h p) ∨ (∃ a ∈ S, ∃ b ∈ S, a < p ∧ b < p ∧ IndA r h b ∧ Add r h a b p) ∨
    ∃ q ∈ S, ∃ l ∈ S, q < p ∧ l < p ∧ IndA r h q ∧ (IndA r h l ∧ IndM r h l) ∧ Mul r h q l p

theorem rf_part {S : Set ((times r h).Iter I)} (z : ptx r h [] ∈ S) (o : ptx r h [[]] ∈ S) {p : (times r h).Iter I} (hp : p ∈ S)
    (H : ∀ q ∈ S, q < p → Pf r h S q) (R : Rf r h S p) : Pf r h S p := by
  intro N n e K hK
  have single {L : Tm I} (nL : nrm L = L) (eN : N = [L]) (HL : ∀ K ∈ pfL L, ptx r h K ∈ S) : ptx r h K ∈ S := by
    subst eN
    rcases pf_one nL hK with rfl | hK
    exacts [z, HL K hK]
  rcases R with e0 | e1 | il | ⟨a, ha, b, hb, la, lb, ib, k⟩ | ⟨q, hq, l, hl', lq, ll, iq, il, k⟩
  · obtain rfl := nf_inj r h n Nf.nil (e.trans e0)
    rcases (mem_pf n).mp hK with ⟨K', e⟩ | ⟨L, hL, -⟩
    · rw [(List.append_eq_nil_iff.mp e.symm).1]; exact z
    · exact absurd hL List.not_mem_nil
  · refine single (L := []) rfl (nf_inj r h n (Nf.one rfl) (e.trans e1)) fun K hK => ?_
    rcases mem_pfL.mp hK with ⟨A, B, e, rfl⟩ | ⟨t, ht, -⟩
    · rw [(List.append_eq_nil_iff.mp e.symm).1]; exact o
    · exact absurd ht List.not_mem_nil
  · obtain ⟨t, nt, et⟩ := (letter_iff r h p).mp il
    have eN := nf_inj r h n (Nf.one (nrm_one nt)) (e.trans et)
    rw [eN] at hK
    rcases pf_let nt hK with rfl | rfl | rfl
    exacts [z, o, et ▸ hp]
  · obtain ⟨L, nL, rfl⟩ := ind_name r h ib
    obtain ⟨A, nA, rfl⟩ := normal r h a
    obtain ⟨A0, A1, eA, n1, e2⟩ := add_core r h nA nL
    have eN := nf_inj r h n n1 ((e.trans ((add_name r h _ _ _).mp k)).trans e2.symm)
    have HA := H _ ha la A nA rfl
    have HB := H _ hb lb [L] (Nf.one nL) rfl
    rcases (mem_pf n).mp hK with ⟨K', e'⟩ | ⟨M, hM, hK⟩
    · rcases last_cases K' with rfl | ⟨k, x, rfl⟩
      · rw [List.append_nil] at e'; rw [← e', e]; exact hp
      · rw [eN, ← List.append_assoc] at e'
        exact HA _ ((mem_pf nA).mpr (.inl ⟨k ++ A1, by rw [eA, (List.append_inj' e' rfl).1, List.append_assoc]⟩))
    · rw [eN] at hM
      rcases List.mem_append.mp hM with hM | hM
      · exact HA _ ((mem_pf nA).mpr (.inr ⟨M, by rw [eA]; exact List.mem_append_left _ hM, hK⟩))
      · exact HB _ ((mem_pf (Nf.one nL)).mpr (.inr ⟨M, hM, hK⟩))
  · obtain ⟨Q, nQ, rfl⟩ := ind_name r h iq
    obtain ⟨t, nt, rfl⟩ := (letter_iff r h l).mp il
    obtain ⟨Q0, Q1, eQ, n1, e2⟩ := mul_core r h nQ nt
    have eN := nf_inj r h n (Nf.one n1) ((e.trans ((mul_name r h _ _ _).mp k)).trans e2.symm)
    have HQ := fun K hK => H _ hq lq [Q] (Nf.one nQ) rfl K ((mem_pf (Nf.one nQ)).mpr (.inr ⟨Q, List.mem_cons_self, hK⟩))
    refine single n1 eN fun K hK => ?_
    rcases mem_pfL.mp hK with ⟨M, M', e', rfl⟩ | ⟨t', ht, rfl⟩
    · rcases last_cases M' with rfl | ⟨k', x, rfl⟩
      · rw [List.append_nil] at e'; rw [← e', ← eN, e]; exact hp
      · rw [← List.append_assoc] at e'
        exact HQ _ (mem_pfL.mpr (.inl ⟨M, k' ++ Q1, by rw [eQ, (List.append_inj' e' rfl).1, List.append_assoc], rfl⟩))
    · rcases List.mem_append.mp ht with ht | ht
      · exact HQ _ (mem_pfL.mpr (.inr ⟨t', by rw [eQ]; exact List.mem_append_left _ ht, rfl⟩))
      · rw [List.mem_singleton.mp ht]; exact hl'

variable {r h} in
theorem Cf.rf {S : Set ((times r h).Iter I)} (H : Cf r h S) {p : (times r h).Iter I} (hp : p ∈ S) : Rf r h S p := by
  obtain ⟨N, n, rfl⟩ := normal r h p
  rcases last_cases N with rfl | ⟨P, L, rfl⟩
  · exact .inl rfl
  have nL := n.1 L (by simp)
  have k := lastA_mk r h n
  obtain ⟨m1, m2⟩ := H.sum _ hp _ _ k
  by_cases hP : P = []
  swap
  · refine .inr (.inr (.inr (.inl ⟨_, m1, _, m2, ?_, ?_, k.1, k.2.1⟩)))
    · obtain ⟨F, s, g, a, b, -⟩ := three r h P (P ++ [L]) []
      rw [lt_fine r h g a b, evx_append, evx_one]
      exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    · refine lt_of_le_of_ne (part_le r h (by simp)) fun e => hP ?_
      simpa using congrArg List.length (nf_inj r h (Nf.one nL) n e)
  subst hP
  rcases last_cases L with rfl | ⟨Q, t, rfl⟩
  · exact .inr (.inl rfl)
  have k := lastM_mk r h nL
  obtain ⟨m1, m2⟩ := H.prd _ hp _ _ k
  have nt := nf_mem nL (show t ∈ Q ++ [t] by simp)
  by_cases hQ : Q = []
  swap
  · refine .inr (.inr (.inr (.inr ⟨_, m1, _, m2, ?_, ?_, indA_one r h Q, k.2.1, k.2.2.1⟩)))
    · refine lt_of_le_of_ne (ptx_mono_one r h Q [t]) fun e => ?_
      have := congrArg (fun N : Tx I => N.flatten.length) (nf_inj r h (Nf.one (nrm_pre nL)) (Nf.one nL) e)
      simp at this
    · have le : ptx r h [[t]] ≤ ptx r h [Q ++ [t]] := by
        obtain ⟨F, s, g, a, b, -⟩ := three r h [[t]] [Q ++ [t]] []
        rw [le_fine r h g a b, evx_one, evx_one, MainMeasSum.ev_append]
        exact opow_le_opow_right omega0_pos le_add_self
      refine lt_of_le_of_ne le fun e => hQ ?_
      simpa using congrArg (fun N : Tx I => N.flatten.length) (nf_inj r h (Nf.one (nrm_one nt)) (Nf.one nL) e)
  subst hQ
  exact .inr (.inr (.inl ⟨indA_one r h _, indM_let r h _⟩))

end

end LogicUnity.CrossRepo.MainMeasFrl
