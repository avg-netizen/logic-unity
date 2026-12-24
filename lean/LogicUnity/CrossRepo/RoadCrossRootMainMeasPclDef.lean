import LogicUnity.CrossRepo.RoadCrossRootMainMeasPclName

/-!
# Closed finite sets of points for order, sums and products

The structure: the points of the iterates of (order, +, ·). A letter is a point indecomposable for sums and for products. The closure of a set S of points is stated
without patterns and without names, and was fixed in `closed-products/CLOSURE.md` before the calculus. `Cl S`:
* 0 and 1 are in S;
* with p also its last indecomposable summand b and the least a with a + b = p;
* with p indecomposable for sums also its last letter l and the least q with q·l = p;
* with a letter p = x^m also the mark m and the least such x.

* `cl_iff`: closed means: 0, 1 and all parts of the points; `hl N` lists the parts of a name.
* `hull_cl`, `hull_least`, `exists_hull`: **every finite set lies in a least closed set, which is finite**; `hull` is a list of names.
* `rd_part`: closedness can be read from the facts between the points: it is enough that every point of S is 0, 1, a closed letter or a sum, product, power of
  smaller points of S of the right kind. `Cl.rd` is the converse.
* `omega_in`: **ω lies in every closed set with a letter that is not closed**. `no_omega_omega`: ω^ω need not.
-/

namespace LogicUnity.CrossRepo.MainMeasPcl
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nf_iff nlt ren norm norm_dec norm_of_dec val val_norm)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPrd
open LogicUnity.CrossRepo.MainMeasExp (mj mj_iff begs mem_begs)
open LogicUnity.CrossRepo.MainMeasClos (nrm_snoc norm_snoc nrm_pre nf_mem nf_pre nrm_one)
open LogicUnity.CrossRepo.MainMeasFin

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

theorem last_cases {A : Type*} (L : List A) : L = [] ∨ ∃ L' b, L = L' ++ [b] := by
  rcases List.eq_nil_or_concat L with e | ⟨L', b, e⟩
  exacts [.inl e, .inr ⟨L', b, by rw [e, List.concat_eq_append]⟩]

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

/-! ### The definitions -/

/-- b is the last summand of p that is indecomposable for sums, and a is least with a + b = p. -/
def LastA (p a b : (times r h).Iter I) : Prop := IndA r h b ∧ Add r h a b p ∧ ∀ a', Add r h a' b p → a ≤ a'

/-- p is indecomposable for sums, l is its last letter, and q is least with q·l = p. -/
def LastM (p q l : (times r h).Iter I) : Prop := IndA r h p ∧ (IndA r h l ∧ IndM r h l) ∧ Mul r h q l p ∧ ∀ q', Mul r h q' l p → q ≤ q'

/-- p = x^m for a letter x and a mark m, and x is least. -/
def LastP (p x m : (times r h).Iter I) : Prop := PwT r h x m p ∧ ∀ x', PwT r h x' m p → x ≤ x'

/-- **Closed sets of points.** -/
structure Cl (S : Set ((times r h).Iter I)) : Prop where
  zero : ptx r h [] ∈ S
  one : ptx r h [[]] ∈ S
  sum : ∀ p ∈ S, ∀ a b, LastA r h p a b → a ∈ S ∧ b ∈ S
  prd : ∀ p ∈ S, ∀ q l, LastM r h p q l → q ∈ S ∧ l ∈ S
  pow : ∀ p ∈ S, ∀ x m, LastP r h p x m → x ∈ S ∧ m ∈ S

/-! ### The last parts in terms of names -/

theorem add_name (A B : Tx I) (p : (times r h).Iter I) : Add r h (ptx r h A) (ptx r h B) p ↔ p = ptx r h (A ++ B) :=
  ⟨add_eq r h, fun e => by rw [e]; exact (addx_iff r h _ _ _).mpr rfl⟩

theorem mul_name (A B : Tm I) (p : (times r h).Iter I) : Mul r h (ptx r h [A]) (ptx r h [B]) p ↔ p = ptx r h [A ++ B] :=
  ⟨mul_eq r h, fun e => by rw [e]; exact (mulx_iff r h _ _ _).mpr (mul_one_word r h A B)⟩

theorem ind_name {p : (times r h).Iter I} (i : IndA r h p) : ∃ L, nrm L = L ∧ p = ptx r h [L] := by
  obtain ⟨N, rfl⟩ := ptx_onto r h p
  obtain ⟨L, -, e⟩ := (isA_iff r h N).mp ((indA_iff r h N).mp i)
  exact ⟨nrm L, nrm_idem L, by rw [ptx_nrm, e]⟩

theorem lastA_mk {P : Tx I} {K : Tm I} (n : Nf (P ++ [K])) : LastA r h (ptx r h (P ++ [K])) (ptx r h P) (ptx r h [K]) := by
  refine ⟨indA_one r h K, (add_name r h _ _ _).mpr rfl, fun a' H => ?_⟩
  obtain ⟨A, nA, rfl⟩ := normal r h a'
  obtain ⟨A0, A1, e, e1, e2⟩ := add_core r h nA (n.1 K (by simp))
  have := nf_inj r h n e1 (((add_name r h _ _ _).mp H).trans e2.symm)
  rw [e, List.append_cancel_right this]
  exact ptx_mono_app r h _ _

theorem lastA_inv {p a b : (times r h).Iter I} (H : LastA r h p a b) :
    ∃ P K, Nf (P ++ [K]) ∧ p = ptx r h (P ++ [K]) ∧ a = ptx r h P ∧ b = ptx r h [K] := by
  obtain ⟨i, H, least⟩ := H
  obtain ⟨K, nK, rfl⟩ := ind_name r h i
  obtain ⟨A, nA, rfl⟩ := normal r h a
  obtain ⟨A0, A1, e, e1, e2⟩ := add_core r h nA nK
  have ep := ((add_name r h _ _ _).mp H).trans e2.symm
  exact ⟨A0, K, e1, ep, le_antisymm (least _ ((add_name r h _ _ _).mpr ep)) (by rw [e]; exact ptx_mono_app r h _ _), rfl⟩

theorem one_le {A : Tx I} (hA : A ≠ []) : ptx r h [[]] ≤ ptx r h A := by
  cases A with
  | nil => exact absurd rfl hA
  | cons L A => exact (ptx_mono_one r h [] L).trans (ptx_mono_app r h [L] A)

theorem lead_part (A : Tx I) (hA : A ≠ []) : ptx r h [lead A] ≤ ptx r h A := by
  rcases lead_mem (N := A) with m | e
  · exact part_le r h m
  · rw [e]; exact one_le r h hA

theorem lead_nrm {A : Tx I} (n : Nf A) : nrm (lead A) = lead A := by
  rcases lead_mem (N := A) with m | e
  · exact n.1 _ m
  · rw [e]; rfl

/-- What a product with a letter is. -/
theorem mul_let {A : Tx I} (n : Nf A) {t : Nm I} (nt : nf t = t) {p : (times r h).Iter I} (i : IndA r h p) (H : Mul r h (ptx r h A) (ptx r h [[t]]) p) :
    A ≠ [] ∧ ∃ Q0 Q1, lead A = Q0 ++ Q1 ∧ nrm (Q0 ++ [t]) = Q0 ++ [t] ∧ p = ptx r h [Q0 ++ [t]] := by
  obtain ⟨N, rfl⟩ := ptx_onto r h p
  have e := (mulx_iff r h _ _ _).mp H
  have hA : A ≠ [] := by
    rintro rfl
    rw [show mulx ([] : Tx I) [[t]] = [] from rfl] at e
    exact absurd i.1 (by rw [e]; exact lt_irrefl _)
  obtain ⟨Q0, Q1, e1, e2, e3⟩ := mul_core r h (lead_nrm n) nt
  refine ⟨hA, Q0, Q1, e1, e2, ?_⟩
  rw [← e, e3]
  simp [mulx, hA, mulo]

theorem lastM_mk {Q : Tm I} {t : Nm I} (n : nrm (Q ++ [t]) = Q ++ [t]) : LastM r h (ptx r h [Q ++ [t]]) (ptx r h [Q]) (ptx r h [[t]]) := by
  refine ⟨indA_one r h _, ⟨indA_one r h _, indM_let r h t⟩, (mul_name r h _ _ _).mpr rfl, fun q' H => ?_⟩
  obtain ⟨A, nA, rfl⟩ := normal r h q'
  obtain ⟨hA, Q0, Q1, e1, e2, e3⟩ := mul_let r h nA (nf_mem n (by simp)) (indA_one r h _) H
  have := (List.cons.inj (nf_inj r h (Nf.one n) (Nf.one e2) e3)).1
  rw [List.append_cancel_right this]
  exact (e1 ▸ ptx_mono_one r h Q0 Q1).trans (lead_part r h A hA)

theorem lastM_inv {p q l : (times r h).Iter I} (H : LastM r h p q l) :
    ∃ Q t, nrm (Q ++ [t]) = Q ++ [t] ∧ p = ptx r h [Q ++ [t]] ∧ q = ptx r h [Q] ∧ l = ptx r h [[t]] := by
  obtain ⟨i, il, H, least⟩ := H
  obtain ⟨t, nt, rfl⟩ := (letter_iff r h l).mp il
  obtain ⟨A, nA, rfl⟩ := normal r h q
  obtain ⟨hA, Q0, Q1, e1, e2, e3⟩ := mul_let r h nA nt i H
  exact ⟨Q0, t, e2, e3, le_antisymm (least _ ((mul_name r h _ _ _).mpr e3)) ((e1 ▸ ptx_mono_one r h Q0 Q1).trans (lead_part r h A hA)), rfl⟩

/-- What a power is. -/
theorem pow_name {x m p : (times r h).Iter I} (H : PwT r h x m p) : ∃ (o : Option I) (l0 l1 : List ℕ) (j : ℕ), nf ((o, l0 ++ l1) : Nm I) = (o, l0 ++ l1) ∧
    nf ((o, l0 ++ [j]) : Nm I) = (o, l0 ++ [j]) ∧ x = ptx r h [[(o, l0 ++ l1)]] ∧ m = ptx r h [[fn j]] ∧ p = ptx r h [[(o, l0 ++ [j])]] := by
  obtain ⟨t, j, rfl, rfl, rfl⟩ := H
  have e : mj j t = mj j (nf t) := by
    refine (mj_iff (nf_idem _)).mpr ⟨rfl, ?_⟩
    refine Eq.trans ?_ ((mj_iff (t := t) (t' := mj j t) (nf_idem _)).mp rfl).2
    congr 1; exact val_norm t.2
  obtain ⟨l0, l1, e1, e2⟩ := pow_core (nf_idem t) j
  have et : nf t = (t.1, l0 ++ l1) := Prod.ext rfl e1
  refine ⟨t.1, l0, l1, j, ?_, ?_, by rw [ptx_nf, et], rfl, by rw [e, e2]; rfl⟩
  · rw [← et, nf_idem]
  · have : nf (mj j (nf t)) = mj j (nf t) := nf_idem _
    rw [e2] at this; exact this

theorem mj_end {o : Option I} {l : List ℕ} {j : ℕ} (n : nf ((o, l ++ [j]) : Nm I) = (o, l ++ [j])) : mj j ((o, l) : Nm I) = (o, l ++ [j]) := n

theorem lastP_mk {o : Option I} {l : List ℕ} {j : ℕ} (n : nf ((o, l ++ [j]) : Nm I) = (o, l ++ [j])) :
    LastP r h (ptx r h [[(o, l ++ [j])]]) (ptx r h [[(o, l)]]) (ptx r h [[fn j]]) := by
  refine ⟨⟨(o, l), j, rfl, rfl, by rw [mj_end n]⟩, fun x' H => ?_⟩
  obtain ⟨o', l0, l1, i, n1, n2, rfl, e2, e3⟩ := pow_name r h H
  have e3 := (let_eq r h n n2).mp e3
  have a : o = o' := congrArg Prod.fst e3
  have b : l = l0 := (List.append_inj' (show l ++ [j] = l0 ++ [i] from congrArg Prod.snd e3) rfl).1
  rw [a, b]; exact ptx_mono_let r h _ _ _

theorem lastP_inv {p x m : (times r h).Iter I} (H : LastP r h p x m) : ∃ (o : Option I) (l : List ℕ) (j : ℕ), nf ((o, l ++ [j]) : Nm I) = (o, l ++ [j]) ∧
    p = ptx r h [[(o, l ++ [j])]] ∧ x = ptx r h [[(o, l)]] ∧ m = ptx r h [[fn j]] := by
  obtain ⟨H, least⟩ := H
  obtain ⟨o, l0, l1, j, n1, n2, rfl, rfl, rfl⟩ := pow_name r h H
  exact ⟨o, l0, j, n2, rfl, le_antisymm (least _ (lastP_mk r h n2).1) (ptx_mono_let r h _ _ _), rfl⟩

/-! ### The parts of a name -/

omit [LinearOrder I] in
/-- The marks up to j. -/
def mks (j : ℕ) : List (Tx I) := (List.range (j+1)).map fun i => [[fn i]]

/-- The parts of a letter: its beginnings and the marks. -/
def hlt (t : Nm I) : List (Tx I) := ((begs t.2).map fun l => [[(t.1, l)]]) ++ t.2.flatMap mks

/-- The parts of a power of ω: its beginnings and the parts of its letters. -/
def hlL (L : Tm I) : List (Tx I) := ((begs L).map fun K => [K]) ++ L.flatMap hlt

/-- **The parts of a name.** -/
def hl (N : Tx I) : List (Tx I) := begs (nx N) ++ (nx N).flatMap hlL

omit [LinearOrder I] in
theorem mem_mks {j : ℕ} {K : Tx I} : K ∈ mks j ↔ ∃ i ≤ j, K = [[fn i]] := by
  simp only [mks, List.mem_map, List.mem_range]
  exact ⟨fun ⟨i, a, e⟩ => ⟨i, by omega, e.symm⟩, fun ⟨i, a, e⟩ => ⟨i, by omega, e.symm⟩⟩

omit [LinearOrder I] in
theorem mem_hlt {t : Nm I} {K : Tx I} : K ∈ hlt t ↔ (∃ l l', t.2 = l ++ l' ∧ K = [[(t.1, l)]]) ∨ ∃ j ∈ t.2, ∃ i ≤ j, K = [[fn i]] := by
  simp only [hlt, List.mem_append, List.mem_map, mem_begs, List.mem_flatMap, mem_mks]
  exact or_congr ⟨fun ⟨l, ⟨l', e⟩, k⟩ => ⟨l, l', e, k.symm⟩, fun ⟨l, l', e, k⟩ => ⟨l, ⟨l', e⟩, k.symm⟩⟩ Iff.rfl

omit [LinearOrder I] in
theorem mem_hlL {L : Tm I} {K : Tx I} : K ∈ hlL L ↔ (∃ M M', L = M ++ M' ∧ K = [M]) ∨ ∃ t ∈ L, K ∈ hlt t := by
  simp only [hlL, List.mem_append, List.mem_map, mem_begs, List.mem_flatMap]
  exact or_congr ⟨fun ⟨l, ⟨l', e⟩, k⟩ => ⟨l, l', e, k.symm⟩, fun ⟨l, l', e, k⟩ => ⟨l, ⟨l', e⟩, k.symm⟩⟩ Iff.rfl

theorem mem_hl {N K : Tx I} (n : Nf N) : K ∈ hl N ↔ (∃ K', N = K ++ K') ∨ ∃ L ∈ N, K ∈ hlL L := by
  simp only [hl, nx_of n, List.mem_append, mem_begs, List.mem_flatMap]

/-! ### Closed sets contain the parts -/

variable {r h} in
theorem Cl.marks {S : Set ((times r h).Iter I)} (H : Cl r h S) : ∀ j, ptx r h [[fn j]] ∈ S → ∀ i ≤ j, ptx r h [[fn i]] ∈ S
  | 0, m, i, l => by rw [Nat.le_zero.mp l]; exact m
  | j+1, m, i, l => by
    rcases Nat.lt_or_eq_of_le l with l | rfl
    swap
    · exact m
    have e : (fn (j+1) : Nm I) = (none, List.replicate j 0 ++ [0]) := by rw [fn, List.replicate_succ']
    have := lastP_mk r h (I := I) (o := none) (l := List.replicate j 0) (j := 0) (by rw [← e]; exact fn_nf _)
    rw [← e] at this
    exact H.marks j (H.pow _ m _ _ this).1 i (by omega)

variable {r h} in
theorem Cl.partT {S : Set ((times r h).Iter I)} (H : Cl r h S) (o : Option I) (l : List ℕ) : nf ((o, l) : Nm I) = (o, l) → ptx r h [[(o, l)]] ∈ S →
    ∀ K ∈ hlt (o, l), ptx r h K ∈ S := by
  induction l using List.reverseRecOn with
  | nil =>
    intro _ m K hK
    rcases mem_hlt.mp hK with ⟨l, l', e, rfl⟩ | ⟨j, hj, -⟩
    · rw [(List.append_eq_nil_iff.mp e.symm).1]; exact m
    · exact absurd hj List.not_mem_nil
  | append_singleton l j ih =>
    intro n m K hK
    obtain ⟨m1, m2⟩ := H.pow _ m _ _ (lastP_mk r h n)
    have ih := ih (nf_pre n) m1
    rcases mem_hlt.mp hK with ⟨k, k', e, rfl⟩ | ⟨i, hi, i', l', rfl⟩
    · rcases last_cases k' with rfl | ⟨k'', x, rfl⟩
      · rw [List.append_nil] at e; rw [← e]; exact m
      · rw [← List.append_assoc] at e
        exact ih _ (mem_hlt.mpr (.inl ⟨k, k'', (List.append_inj' e rfl).1, rfl⟩))
    · rcases List.mem_append.mp hi with hi | hi
      · exact ih _ (mem_hlt.mpr (.inr ⟨i, hi, i', l', rfl⟩))
      · rw [List.mem_singleton.mp hi] at l'; exact H.marks _ m2 i' l'

variable {r h} in
theorem Cl.partL {S : Set ((times r h).Iter I)} (H : Cl r h S) (L : Tm I) : nrm L = L → ptx r h [L] ∈ S → ∀ K ∈ hlL L, ptx r h K ∈ S := by
  induction L using List.reverseRecOn with
  | nil =>
    intro _ m K hK
    rcases mem_hlL.mp hK with ⟨M, M', e, rfl⟩ | ⟨t, ht, -⟩
    · rw [(List.append_eq_nil_iff.mp e.symm).1]; exact m
    · exact absurd ht List.not_mem_nil
  | append_singleton Q t ih =>
    intro n m K hK
    obtain ⟨m1, m2⟩ := H.prd _ m _ _ (lastM_mk r h n)
    have ih := ih (nrm_pre n) m1
    rcases mem_hlL.mp hK with ⟨M, M', e, rfl⟩ | ⟨t', ht, hK⟩
    · rcases last_cases M' with rfl | ⟨k'', x, rfl⟩
      · rw [List.append_nil] at e; rw [← e]; exact m
      · rw [← List.append_assoc] at e
        exact ih _ (mem_hlL.mpr (.inl ⟨M, k'', (List.append_inj' e rfl).1, rfl⟩))
    · rcases List.mem_append.mp ht with ht | ht
      · exact ih _ (mem_hlL.mpr (.inr ⟨t', ht, hK⟩))
      · rw [List.mem_singleton.mp ht] at hK
        exact H.partT t.1 t.2 (nf_mem n (by simp)) m2 K hK

variable {r h} in
/-- **A closed set contains the parts of its points.** -/
theorem Cl.parts {S : Set ((times r h).Iter I)} (H : Cl r h S) (N : Tx I) : Nf N → ptx r h N ∈ S → ∀ K ∈ hl N, ptx r h K ∈ S := by
  induction N using List.reverseRecOn with
  | nil =>
    intro n _ K hK
    rcases (mem_hl n).mp hK with ⟨K', e⟩ | ⟨L, hL, -⟩
    · rw [(List.append_eq_nil_iff.mp e.symm).1]; exact H.zero
    · exact absurd hL List.not_mem_nil
  | append_singleton P L ih =>
    intro n m K hK
    obtain ⟨m1, m2⟩ := H.sum _ m _ _ (lastA_mk r h n)
    have ih := ih n.pre m1
    rcases (mem_hl n).mp hK with ⟨K', e⟩ | ⟨L', hL, hK⟩
    · rcases last_cases K' with rfl | ⟨k'', x, rfl⟩
      · rw [List.append_nil] at e; rw [← e]; exact m
      · rw [← List.append_assoc] at e
        exact ih _ ((mem_hl n.pre).mpr (.inl ⟨k'', (List.append_inj' e rfl).1⟩))
    · rcases List.mem_append.mp hL with hL | hL
      · exact ih _ ((mem_hl n.pre).mpr (.inr ⟨L', hL, hK⟩))
      · rw [List.mem_singleton.mp hL] at hK
        exact H.partL L (n.1 L (by simp)) m2 K hK

/-- S contains the parts of p. -/
def Pt (S : Set ((times r h).Iter I)) (p : (times r h).Iter I) : Prop := ∀ N, Nf N → ptx r h N = p → ∀ K ∈ hl N, ptx r h K ∈ S

theorem cl_of_parts {S : Set ((times r h).Iter I)} (z : ptx r h [] ∈ S) (o : ptx r h [[]] ∈ S) (H : ∀ p ∈ S, Pt r h S p) : Cl r h S := by
  refine ⟨z, o, fun p hp a b l => ?_, fun p hp q l k => ?_, fun p hp x m k => ?_⟩
  · obtain ⟨P, K, n, e, rfl, rfl⟩ := lastA_inv r h l
    have H := H p hp _ n e.symm
    exact ⟨H _ ((mem_hl n).mpr (.inl ⟨_, rfl⟩)), H _ ((mem_hl n).mpr (.inr ⟨K, by simp, mem_hlL.mpr (.inl ⟨K, [], by simp, rfl⟩)⟩))⟩
  · obtain ⟨Q, t, n, e, rfl, rfl⟩ := lastM_inv r h k
    have H := H p hp _ (Nf.one n) e.symm
    have up {K} (hK : K ∈ hlL (Q ++ [t])) := H K ((mem_hl (Nf.one n)).mpr (.inr ⟨_, List.mem_cons_self, hK⟩))
    exact ⟨up (mem_hlL.mpr (.inl ⟨Q, _, rfl, rfl⟩)), up (mem_hlL.mpr (.inr ⟨t, by simp, mem_hlt.mpr (.inl ⟨t.2, [], by simp, rfl⟩)⟩))⟩
  · obtain ⟨o, l, j, n, e, rfl, rfl⟩ := lastP_inv r h k
    have n1 := Nf.one (nrm_one n)
    have H := H p hp _ n1 e.symm
    have up {K} (hK : K ∈ hlt ((o, l ++ [j]) : Nm I)) := H K ((mem_hl n1).mpr (.inr ⟨_, List.mem_cons_self, mem_hlL.mpr (.inr ⟨_, List.mem_cons_self, hK⟩)⟩))
    exact ⟨up (mem_hlt.mpr (.inl ⟨l, [j], rfl, rfl⟩)), up (mem_hlt.mpr (.inr ⟨j, by simp, j, le_rfl, rfl⟩))⟩

/-- **Closed means: 0, 1 and all parts.** -/
theorem cl_iff (S : Set ((times r h).Iter I)) : Cl r h S ↔ ptx r h [] ∈ S ∧ ptx r h [[]] ∈ S ∧ ∀ p ∈ S, Pt r h S p :=
  ⟨fun H => ⟨H.zero, H.one, fun _ hp N n e => H.parts N n (e ▸ hp)⟩, fun H => cl_of_parts r h H.1 H.2.1 H.2.2⟩

/-! ### The least closed set -/

theorem hlt_nf {t : Nm I} (n : nf t = t) {K : Tx I} (hK : K ∈ hlt t) : ∃ t', nf t' = t' ∧ K = [[t']] ∧ ∀ K' ∈ hlt t', K' ∈ hlt t := by
  rcases mem_hlt.mp hK with ⟨l, l', e, rfl⟩ | ⟨j, hj, i, li, rfl⟩
  · refine ⟨_, nf_pre (l' := l') (by rw [← e]; exact n), rfl, fun K' hK' => ?_⟩
    rcases mem_hlt.mp hK' with ⟨k, k', e', rfl⟩ | ⟨j, hj, H⟩
    · exact mem_hlt.mpr (.inl ⟨k, k' ++ l', by rw [e, show l = k ++ k' from e', List.append_assoc], rfl⟩)
    · exact mem_hlt.mpr (.inr ⟨j, by rw [e]; exact List.mem_append_left _ hj, H⟩)
  · refine ⟨_, fn_nf i, rfl, fun K' hK' => ?_⟩
    rcases mem_hlt.mp hK' with ⟨k, k', e', rfl⟩ | ⟨j', hj', i', li', rfl⟩
    · have e' : List.replicate i 0 = k ++ k' := e'
      have ek : k = List.replicate k.length 0 := List.eq_replicate_iff.mpr ⟨rfl, fun x hx => List.eq_of_mem_replicate (e' ▸ List.mem_append_left _ hx)⟩
      have lk : k.length ≤ i := by have := congrArg List.length e'; simp at this; omega
      exact mem_hlt.mpr (.inr ⟨j, hj, k.length, by omega, by change [[(none, k)]] = [[(none, _)]]; rw [← ek]⟩)
    · have : j' = 0 := List.eq_of_mem_replicate (show j' ∈ List.replicate i 0 from hj')
      exact mem_hlt.mpr (.inr ⟨j, hj, i', by omega, rfl⟩)

/-- The parts of a letter. -/
theorem hl_let {t : Nm I} (n : nf t = t) {K : Tx I} (hK : K ∈ hl [[t]]) : K = [] ∨ K = [[]] ∨ K ∈ hlt t := by
  rcases (mem_hl (Nf.one (nrm_one n))).mp hK with ⟨K', e⟩ | ⟨L, hL, hK⟩
  · rcases last_cases K' with rfl | ⟨k, x, rfl⟩
    · rw [List.append_nil] at e; rw [← e]; exact .inr (.inr (mem_hlt.mpr (.inl ⟨t.2, [], by simp, rfl⟩)))
    · rw [← List.append_assoc] at e
      exact .inl (List.append_eq_nil_iff.mp (List.append_inj' (s₁ := []) e rfl).1.symm).1
  · rw [List.mem_singleton.mp hL] at hK
    rcases mem_hlL.mp hK with ⟨M, M', e, rfl⟩ | ⟨t', ht, hK⟩
    · rcases last_cases M' with rfl | ⟨k, x, rfl⟩
      · rw [List.append_nil] at e; rw [← e]; exact .inr (.inr (mem_hlt.mpr (.inl ⟨t.2, [], by simp, rfl⟩)))
      · rw [← List.append_assoc] at e
        rw [(List.append_eq_nil_iff.mp (List.append_inj' (s₁ := []) e rfl).1.symm).1]; exact .inr (.inl rfl)
    · rw [List.mem_singleton.mp ht] at hK; exact .inr (.inr hK)

theorem hl_one {L : Tm I} (n : nrm L = L) {K : Tx I} (hK : K ∈ hl [L]) : K = [] ∨ K ∈ hlL L := by
  rcases (mem_hl (Nf.one n)).mp hK with ⟨K', e⟩ | ⟨L', hL, hK⟩
  · rcases last_cases K' with rfl | ⟨k, x, rfl⟩
    · rw [List.append_nil] at e; rw [← e]; exact .inr (mem_hlL.mpr (.inl ⟨L, [], by simp, rfl⟩))
    · rw [← List.append_assoc] at e
      exact .inl (List.append_eq_nil_iff.mp (List.append_inj' (s₁ := []) e rfl).1.symm).1
  · rw [List.mem_singleton.mp hL] at hK; exact .inr hK

/-- **The parts of parts are parts.** -/
theorem hl_trans {N K : Tx I} (n : Nf N) (hK : K ∈ hl N) : Nf K ∧ ∀ K' ∈ hl K, K' = [] ∨ K' = [[]] ∨ K' ∈ hl N := by
  rcases (mem_hl n).mp hK with ⟨M, rfl⟩ | ⟨L, hL, hK⟩
  · refine ⟨n.pre, fun K' hK' => .inr (.inr ?_)⟩
    rcases (mem_hl n.pre).mp hK' with ⟨M', rfl⟩ | ⟨L, hL, H⟩
    · exact (mem_hl n).mpr (.inl ⟨M' ++ M, by simp⟩)
    · exact (mem_hl n).mpr (.inr ⟨L, List.mem_append_left _ hL, H⟩)
  · have nL := n.1 L hL
    have up {K'} (H : K' ∈ hlL L) : K' ∈ hl N := (mem_hl n).mpr (.inr ⟨L, hL, H⟩)
    rcases mem_hlL.mp hK with ⟨M, M', rfl, rfl⟩ | ⟨t, ht, hK⟩
    · have nM := nrm_pre nL
      refine ⟨Nf.one nM, fun K' hK' => ?_⟩
      rcases hl_one nM hK' with e | hK'
      · exact .inl e
      · refine .inr (.inr (up ?_))
        rcases mem_hlL.mp hK' with ⟨A, B, rfl, rfl⟩ | ⟨t, ht, H⟩
        · exact mem_hlL.mpr (.inl ⟨A, B ++ M', by simp, rfl⟩)
        · exact mem_hlL.mpr (.inr ⟨t, List.mem_append_left _ ht, H⟩)
    · obtain ⟨t', n', rfl, sub⟩ := hlt_nf (nf_mem nL ht) hK
      refine ⟨Nf.one (nrm_one n'), fun K' hK' => ?_⟩
      rcases hl_let n' hK' with e | e | H
      exacts [.inl e, .inr (.inl e), .inr (.inr (up (mem_hlL.mpr (.inr ⟨t, ht, sub _ H⟩))))]

/-- **The least closed set around the points of v**, as a list of names. -/
def hull (v : List (Tx I)) : List (Tx I) := [] :: [[]] :: v.flatMap hl

/-- The points of a list of names. -/
def ptS (v : List (Tx I)) : Set ((times r h).Iter I) := {p | ∃ K ∈ v, ptx r h K = p}

theorem hl_nx (N : Tx I) : hl N = hl (nx N) := by rw [hl, hl, nx_of (nx_nf N)]

theorem mem_hull {v : List (Tx I)} {K : Tx I} : K ∈ hull v ↔ K = [] ∨ K = [[]] ∨ ∃ N ∈ v, K ∈ hl N := by simp [hull]

theorem hull_nf {v : List (Tx I)} {K : Tx I} (hK : K ∈ hull v) : Nf K := by
  rcases mem_hull.mp hK with rfl | rfl | ⟨N, -, hK⟩
  · exact Nf.nil
  · exact Nf.one rfl
  · rw [hl_nx] at hK; exact (hl_trans (nx_nf N) hK).1

theorem hull_cl (v : List (Tx I)) : Cl r h (ptS r h (hull v)) := by
  refine cl_of_parts r h ⟨_, mem_hull.mpr (.inl rfl), rfl⟩ ⟨_, mem_hull.mpr (.inr (.inl rfl)), rfl⟩ ?_
  rintro _ ⟨K, hK, rfl⟩ N n e K' hK'
  obtain rfl := nf_inj r h n (hull_nf hK) e
  refine ⟨K', mem_hull.mpr ?_, rfl⟩
  have base {K' : Tx I} {L : Tm I} (hL : L = []) (hK' : K' ∈ hl [L]) : K' = [] ∨ K' = [[]] := by
    subst hL
    rcases hl_one rfl hK' with e | H
    · exact .inl e
    · rcases mem_hlL.mp H with ⟨A, B, e, rfl⟩ | ⟨t, ht, -⟩
      · rw [(List.append_eq_nil_iff.mp e.symm).1]; exact .inr rfl
      · exact absurd ht List.not_mem_nil
  rcases mem_hull.mp hK with rfl | rfl | ⟨M, hM, hK⟩
  · rcases (mem_hl Nf.nil).mp hK' with ⟨K'', e⟩ | ⟨L, hL, -⟩
    · exact .inl (List.append_eq_nil_iff.mp e.symm).1
    · exact absurd hL List.not_mem_nil
  · rcases base rfl hK' with e | e
    exacts [.inl e, .inr (.inl e)]
  · rw [hl_nx] at hK
    rcases (hl_trans (nx_nf M) hK).2 K' hK' with e | e | H
    exacts [.inl e, .inr (.inl e), .inr (.inr ⟨M, hM, by rw [hl_nx]; exact H⟩)]

theorem sub_hull (v : List (Tx I)) : ptS r h v ⊆ ptS r h (hull v) := by
  rintro _ ⟨N, hN, rfl⟩
  exact ⟨nx N, mem_hull.mpr (.inr (.inr ⟨N, hN, by rw [hl_nx]; exact (mem_hl (nx_nf N)).mpr (.inl ⟨[], by simp⟩)⟩)), ptx_nx r h N⟩

/-- **It is the least one**, also among the infinite closed sets. -/
theorem hull_least (v : List (Tx I)) {S : Set ((times r h).Iter I)} (H : Cl r h S) (sub : ptS r h v ⊆ S) : ptS r h (hull v) ⊆ S := by
  rintro _ ⟨K, hK, rfl⟩
  rcases mem_hull.mp hK with rfl | rfl | ⟨N, hN, hK⟩
  · exact H.zero
  · exact H.one
  · rw [hl_nx] at hK
    exact H.parts (nx N) (nx_nf N) (by rw [ptx_nx]; exact sub ⟨N, hN, rfl⟩) K hK

theorem ptS_finite (v : List (Tx I)) : (ptS r h v).Finite := ((List.finite_toSet v).image (ptx r h)).subset fun _ ⟨K, hK, e⟩ => ⟨K, hK, e⟩

/-- **Every finite set of points lies in a least closed set, and this set is finite.** -/
theorem exists_hull (S : Set ((times r h).Iter I)) (hS : S.Finite) : ∃ v : List (Tx I), ptS r h v = S ∧ (ptS r h (hull v)).Finite ∧ Cl r h (ptS r h (hull v)) ∧
    S ⊆ ptS r h (hull v) ∧ ∀ S', Cl r h S' → S ⊆ S' → ptS r h (hull v) ⊆ S' := by
  choose nm hnm using fun p : (times r h).Iter I => ptx_onto r h p
  have e : ptS r h (hS.toFinset.toList.map nm) = S := by
    ext p
    constructor
    · rintro ⟨K, hK, rfl⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hK
      rw [hnm]; simpa using hq
    · intro hp
      exact ⟨nm p, List.mem_map.mpr ⟨p, by simpa using hp, rfl⟩, hnm p⟩
  have s := sub_hull r h (hS.toFinset.toList.map nm)
  rw [e] at s
  exact ⟨_, e, ptS_finite r h _, hull_cl r h _, s, fun S' H sub => hull_least r h _ H (by rw [e]; exact sub)⟩

/-! ### Reading the closure from the facts -/

/-- p is 0, 1, a closed letter, or a sum, product or power of smaller points of S. -/
def Rd (S : Set ((times r h).Iter I)) (p : (times r h).Iter I) : Prop :=
  p = ptx r h [] ∨ p = ptx r h [[]] ∨ (IndA r h p ∧ IndM r h p ∧ ClT r h p) ∨
    (∃ a ∈ S, ∃ b ∈ S, a < p ∧ b < p ∧ IndA r h b ∧ Add r h a b p) ∨
    (∃ q ∈ S, ∃ l ∈ S, q < p ∧ l < p ∧ IndA r h q ∧ (IndA r h l ∧ IndM r h l) ∧ Mul r h q l p) ∨
    ∃ x ∈ S, ∃ m ∈ S, x < p ∧ m < p ∧ PwT r h x m p

/-- **If the points of S below p have their parts in S and p has this form, then p has its parts in S.** -/
theorem rd_part {S : Set ((times r h).Iter I)} (z : ptx r h [] ∈ S) (o : ptx r h [[]] ∈ S) {p : (times r h).Iter I} (hp : p ∈ S)
    (H : ∀ q ∈ S, q < p → Pt r h S q) (R : Rd r h S p) : Pt r h S p := by
  intro N n e K hK
  -- the beginnings and the whole
  have beg {P : Tx I} {L : Tm I} (eN : N = P ++ [L]) {K K' : Tx I} (e' : N = K ++ K') : K = N ∨ ∃ K'', P = K ++ K'' := by
    rcases last_cases K' with rfl | ⟨k, x, rfl⟩
    · rw [List.append_nil] at e'; exact .inl e'.symm
    · rw [eN, ← List.append_assoc] at e'; exact .inr ⟨k, (List.append_inj' e' rfl).1⟩
  have single {L : Tm I} (nL : nrm L = L) (eN : N = [L]) (HL : ∀ K ∈ hlL L, ptx r h K ∈ S) : ptx r h K ∈ S := by
    subst eN
    rcases hl_one nL hK with rfl | hK
    exacts [z, HL K hK]
  have letter {t : Nm I} (nt : nf t = t) (eN : N = [[t]]) (HL : ∀ K ∈ hlt t, ptx r h K ∈ S) : ptx r h K ∈ S := by
    subst eN
    rcases hl_let nt hK with rfl | rfl | hK
    exacts [z, o, HL K hK]
  rcases R with e0 | e1 | ⟨iA, iM, c⟩ | ⟨a, ha, b, hb, la, lb, ib, k⟩ | ⟨q, hq, l, hl', lq, ll, iq, il, k⟩ | ⟨x, hx, m, hm, lx, lm, k⟩
  · obtain rfl := nf_inj r h n Nf.nil (e.trans e0)
    rcases (mem_hl n).mp hK with ⟨K', e⟩ | ⟨L, hL, -⟩
    · rw [(List.append_eq_nil_iff.mp e.symm).1]; exact z
    · exact absurd hL List.not_mem_nil
  · refine single (L := []) rfl (nf_inj r h n (Nf.one rfl) (e.trans e1)) fun K hK => ?_
    rcases mem_hlL.mp hK with ⟨A, B, e, rfl⟩ | ⟨t, ht, -⟩
    · rw [(List.append_eq_nil_iff.mp e.symm).1]; exact o
    · exact absurd ht List.not_mem_nil
  · obtain ⟨t, nt, et⟩ := (letter_iff r h p).mp ⟨iA, iM⟩
    rw [et, let_cl r h nt] at c
    refine letter nt (nf_inj r h n (Nf.one (nrm_one nt)) (e.trans et)) fun K hK => ?_
    rcases mem_hlt.mp hK with ⟨l, l', e', rfl⟩ | ⟨j, hj, -⟩
    · rw [c] at e'
      have : ((t.1, l) : Nm I) = t := Prod.ext rfl ((List.append_eq_nil_iff.mp e'.symm).1.trans c.symm)
      rw [this, ← et]; exact hp
    · rw [c] at hj; exact absurd hj List.not_mem_nil
  · obtain ⟨L, nL, rfl⟩ := ind_name r h ib
    obtain ⟨A, nA, rfl⟩ := normal r h a
    obtain ⟨A0, A1, eA, n1, e2⟩ := add_core r h nA nL
    have eN := nf_inj r h n n1 ((e.trans ((add_name r h _ _ _).mp k)).trans e2.symm)
    have HA := H _ ha la A nA rfl
    have HB := H _ hb lb [L] (Nf.one nL) rfl
    rcases (mem_hl n).mp hK with ⟨K', e'⟩ | ⟨M, hM, hK⟩
    · rcases beg eN e' with rfl | ⟨K'', e3⟩
      · rw [e]; exact hp
      · exact HA _ ((mem_hl nA).mpr (.inl ⟨K'' ++ A1, by rw [eA, e3, List.append_assoc]⟩))
    · rw [eN] at hM
      rcases List.mem_append.mp hM with hM | hM
      · exact HA _ ((mem_hl nA).mpr (.inr ⟨M, by rw [eA]; exact List.mem_append_left _ hM, hK⟩))
      · exact HB _ ((mem_hl (Nf.one nL)).mpr (.inr ⟨M, hM, hK⟩))
  · obtain ⟨Q, nQ, rfl⟩ := ind_name r h iq
    obtain ⟨t, nt, rfl⟩ := (letter_iff r h l).mp il
    obtain ⟨Q0, Q1, eQ, n1, e2⟩ := mul_core r h nQ nt
    have eN := nf_inj r h n (Nf.one n1) ((e.trans ((mul_name r h _ _ _).mp k)).trans e2.symm)
    have HQ := fun K hK => H _ hq lq [Q] (Nf.one nQ) rfl K ((mem_hl (Nf.one nQ)).mpr (.inr ⟨Q, List.mem_cons_self, hK⟩))
    have HT := fun K hK => H _ hl' ll [[t]] (Nf.one (nrm_one nt)) rfl K ((mem_hl (Nf.one (nrm_one nt))).mpr (.inr ⟨[t], List.mem_cons_self,
      mem_hlL.mpr (.inr ⟨t, List.mem_cons_self, hK⟩)⟩))
    refine single n1 eN fun K hK => ?_
    rcases mem_hlL.mp hK with ⟨M, M', e', rfl⟩ | ⟨t', ht, hK⟩
    · rcases last_cases M' with rfl | ⟨k', x, rfl⟩
      · rw [List.append_nil] at e'; rw [← e', ← eN, e]; exact hp
      · rw [← List.append_assoc] at e'
        exact HQ _ (mem_hlL.mpr (.inl ⟨M, k' ++ Q1, by rw [eQ, (List.append_inj' e' rfl).1, List.append_assoc], rfl⟩))
    · rcases List.mem_append.mp ht with ht | ht
      · exact HQ _ (mem_hlL.mpr (.inr ⟨t', by rw [eQ]; exact List.mem_append_left _ ht, hK⟩))
      · rw [List.mem_singleton.mp ht] at hK; exact HT K hK
  · obtain ⟨o', l0, l1, j, n1, n2, rfl, rfl, ep⟩ := pow_name r h k
    have eN := nf_inj r h n (Nf.one (nrm_one n2)) (e.trans ep)
    have HX := fun K hK => H _ hx lx _ (Nf.one (nrm_one n1)) rfl K ((mem_hl (Nf.one (nrm_one n1))).mpr (.inr ⟨_, List.mem_cons_self,
      mem_hlL.mpr (.inr ⟨_, List.mem_cons_self, hK⟩)⟩))
    have HM := fun K hK => H _ hm lm _ (Nf.one (nrm_one (fn_nf j))) rfl K ((mem_hl (Nf.one (nrm_one (fn_nf j)))).mpr (.inr ⟨_, List.mem_cons_self,
      mem_hlL.mpr (.inr ⟨_, List.mem_cons_self, hK⟩)⟩))
    refine letter n2 eN fun K hK => ?_
    rcases mem_hlt.mp hK with ⟨l, l', e', rfl⟩ | ⟨i, hi, i', li, rfl⟩
    · rcases last_cases l' with rfl | ⟨k', x, rfl⟩
      · rw [List.append_nil] at e'; rw [← e', ← eN, e]; exact hp
      · rw [← List.append_assoc] at e'
        exact HX _ (mem_hlt.mpr (.inl ⟨l, k' ++ l1, by rw [(List.append_inj' e' rfl).1, List.append_assoc], rfl⟩))
    · rcases List.mem_append.mp hi with hi | hi
      · exact HX _ (mem_hlt.mpr (.inr ⟨i, List.mem_append_left _ hi, i', li, rfl⟩))
      · rw [List.mem_singleton.mp hi] at li
        refine HM _ (mem_hlt.mpr (.inl ⟨List.replicate i' 0, List.replicate (j - i') 0, ?_, rfl⟩))
        change List.replicate j 0 = _
        rw [← List.replicate_add]; congr 1; omega

variable {r h} in
/-- **The points of a closed set have this form.** -/
theorem Cl.rd {S : Set ((times r h).Iter I)} (H : Cl r h S) {p : (times r h).Iter I} (hp : p ∈ S) : Rd r h S p := by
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
    · have le : ptx r h [L] ≤ ptx r h (P ++ [L]) := part_le r h (by simp)
      refine lt_of_le_of_ne le fun e => hP ?_
      have := congrArg List.length (nf_inj r h (Nf.one nL) n e)
      simpa using this
  subst hP
  rcases last_cases L with rfl | ⟨Q, t, rfl⟩
  · exact .inr (.inl rfl)
  have k := lastM_mk r h nL
  obtain ⟨m1, m2⟩ := H.prd _ hp _ _ k
  have nt := nf_mem nL (show t ∈ Q ++ [t] by simp)
  by_cases hQ : Q = []
  swap
  · refine .inr (.inr (.inr (.inr (.inl ⟨_, m1, _, m2, ?_, ?_, indA_one r h Q, k.2.1, k.2.2.1⟩))))
    · refine lt_of_le_of_ne (ptx_mono_one r h Q [t]) fun e => ?_
      have := congrArg (fun N : Tx I => N.flatten.length) (nf_inj r h (Nf.one (nrm_pre nL)) (Nf.one nL) e)
      simp at this
    · have le : ptx r h [[t]] ≤ ptx r h [Q ++ [t]] := by
        obtain ⟨F, s, g, a, b, -⟩ := three r h [[t]] [Q ++ [t]] []
        rw [le_fine r h g a b, evx_one, evx_one, MainMeasSum.ev_append]
        exact opow_le_opow_right omega0_pos le_add_self
      refine lt_of_le_of_ne le fun e => hQ ?_
      have := congrArg (fun N : Tx I => N.flatten.length) (nf_inj r h (Nf.one (nrm_one nt)) (Nf.one nL) e)
      simpa using this
  subst hQ
  obtain ⟨o, l⟩ := t
  rcases last_cases l with rfl | ⟨l, j, rfl⟩
  · exact .inr (.inr (.inl ⟨indA_one r h _, indM_let r h _, (let_cl r h nt).mpr rfl⟩))
  have k := lastP_mk r h nt
  obtain ⟨m1, m2⟩ := H.pow _ hp _ _ k
  refine .inr (.inr (.inr (.inr (.inr ⟨_, m1, _, m2, ?_, ?_, k.1⟩))))
  · refine lt_of_le_of_ne (ptx_mono_let r h o l [j]) fun e => ?_
    have := congrArg (fun t : Nm I => t.2.length) ((let_eq r h (nf_pre nt) nt).mp e)
    simp at this
  · change ptx r h [[fn j]] < ptx r h [[(o, l ++ [j])]]
    rw [let_lt, MainMeasExp.nlt_iff]
    cases o with
    | some i => trivial
    | none =>
      change val.{0} (fn (I := I) j).2 < val (l ++ [j])
      rw [fn_val, MainMeasSum.val_append]
      refine lt_of_lt_of_le ?_ (le_add_self : val.{0} [j] ≤ _)
      rw [val, val, add_zero]
      rcases Nat.eq_zero_or_pos j with rfl | j1
      · rw [W0]; exact_mod_cast one_pos
      · exact (natCast_lt_omega0 j).trans_le (by
          have := opow_le_opow_right (a := (ω : Ordinal.{0})) omega0_pos (show (1 : Ordinal.{0}) ≤ (j : Ordinal.{0}) by exact_mod_cast j1)
          rw [opow_one, opow_natCast] at this; exact this)

/-- **ω lies in every closed set with a letter that is not closed.** -/
theorem omega_in {S : Set ((times r h).Iter I)} (H : Cl r h S) {t : Nm I} (n : nf t = t) (ht : t.2 ≠ []) (hp : ptx r h [[t]] ∈ S) : ptx r h [[fn 0]] ∈ S := by
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ ht
  exact H.partT t.1 t.2 n hp _ (mem_hlt.mpr (.inr ⟨j, hj, 0, Nat.zero_le _, rfl⟩))

/-- **ω^ω does not lie in every such set**: with a seed κ, the least closed set around κ^ω does not contain it. -/
theorem no_omega_omega (i : I) : Cl r h (ptS r h (hull [[[((some i, [0]) : Nm I)]]])) ∧ ptx r h [[((some i, [0]) : Nm I)]] ∈ ptS r h (hull [[[((some i, [0]) : Nm I)]]]) ∧
    ptx r h [[fn 1]] ∉ ptS r h (hull [[[((some i, [0]) : Nm I)]]]) := by
  refine ⟨hull_cl r h _, sub_hull r h _ ⟨_, List.mem_cons_self, rfl⟩, ?_⟩
  rintro ⟨K, hK, e⟩
  have := nf_inj r h (hull_nf hK) (Nf.one (nrm_one (fn_nf 1))) e
  subst this
  rcases mem_hull.mp hK with e | e | ⟨N, hN, hK⟩
  · simp at e
  · simp at e
  · rw [List.mem_singleton.mp hN] at hK
    rcases hl_let (t := (some i, [0])) rfl hK with e | e | hK
    · simp at e
    · simp at e
    · rcases mem_hlt.mp hK with ⟨l, l', -, e⟩ | ⟨j, hj, i', li, e⟩
      · simp [fn] at e
      · have : j = 0 := by simpa using hj
        have e : (fn 1 : Nm I) = fn i' := by simpa using e
        have := fn_inj e
        omega

end

end LogicUnity.CrossRepo.MainMeasPcl
