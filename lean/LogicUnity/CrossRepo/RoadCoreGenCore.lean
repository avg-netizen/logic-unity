import LogicUnity.CrossRepo.RoadCoreGenLeast
import LogicUnity.CrossRepo.RoadPatMatAddCore

/-!
# The core of order 2 with addition, from Carlson's generated orders

`Ck k` is the pattern of a chain of `k` points, `free emp (Ck k) e` its free extension by the generating rules along the list `e` of tasks. `Cx k e` is the order
`C_k^∞`: the non-increasing lists over the set of rational numbers that name the generated indecomposables, in the lexicographic order.

* `core_generated`: for a fair list, each `Cx k e` is isomorphic to an initial segment of the core of `R₂⁺`, and the core is the union of these segments.
* `cx_wo`: `Cx k e` is well-ordered.
* `core_type`: the type of the core is the supremum of the types of the `Cx k e`.
-/

namespace LogicUnity.CrossRepo.RoadCoreGen

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61 RoadWallsAddDef RoadWallsAddHat RoadWallsAddCore
open RoadFree (emp Ck ck_clo mem_ck1 mem_ck2 ck_x Pt Str Tm Rea Fair free io iq iq_lt io_or_iq w0 ev map_lt_on)

variable {S : Rows} {a b x y : O} {e : ℕ → RoadFree.Tri O} {k : ℕ}

/-- The names of the indecomposables generated from a chain of `k` points. -/
def Zk (k : ℕ) (e : ℕ → RoadFree.Tri O) : Set ℚ := {q | iq q ∈ (free emp (Ck k) e).E}

/-- **`C_k^∞`**: the non-increasing lists over `Zk k e`, ordered lexicographically. -/
def Cx (k : ℕ) (e : ℕ → RoadFree.Tri O) : Set (List ℚ) := {l | (∀ q ∈ l, q ∈ Zk k e) ∧ l.Pairwise (· ≥ ·)}

/-- The ordinal of a list. -/
noncomputable def val (S : Rows) (k : ℕ) (e : ℕ → RoadFree.Tri O) (l : List ℚ) : O := (l.map fun q => mp S (Ck k) e (iq q)).sum

/-- The part of the core that belongs to `k`. -/
def Hk (S : Rows) (k : ℕ) (e : ℕ → RoadFree.Tri O) : Set O := Im (free emp (Ck k) e) (mp S (Ck k) e)

lemma rea_chain (hS : presents (· ≤ 2) true S) (k : ℕ) : ∃ g, Rea (strOf S Set.univ) (Ck k) id g := by
  obtain ⟨g, hg⟩ := PatMat.Add.exists_chain hS (k + 1)
  have hi : ∀ i : Fin k, Ind (g i) := fun i =>
    PatMat.Add.principal_of_row hS (by norm_num) ((hg i k i.2 (by omega)).2 1 le_rfl one_le_two) (hg i k i.2 (by omega)).1
  have hE : ∀ i : Fin k, g i ∈ (strOf S Set.univ).E := fun i => ⟨trivial, hi i⟩
  have lt : ∀ i j : Fin k, i < j → g i < g j := fun i j h => (hg i j h (by omega)).1
  refine ⟨fun i => g i, fun i j h => lt i j h, hE, fun i t h => ?_, fun i j h => ?_, fun x i h => (ck_x h).elim⟩
  · obtain ⟨j, ij, rfl⟩ := mem_ck1.1 h
    have := (hg i j ij (by omega)).2 1 le_rfl one_le_two
    exact ⟨hE i, RoadFree.pt_single.2 (hE j), RoadFree.single_lt_single.2 (lt i j ij), by
      show S 1 (g i) ([g j] : List O).sum; simpa using this⟩
  · have ij := mem_ck2.1 h
    exact ⟨hE i, hE j, lt i j ij, (hg i j ij (by omega)).2 2 one_le_two le_rfl⟩

lemma ne_k (hS : presents (· ≤ 2) true S) (k : ℕ) (e) : (Cvs S (Ck k) e).Nonempty := by
  obtain ⟨g, hg⟩ := rea_chain hS k
  obtain ⟨f, hf, -⟩ := cov_of_rea (e := e) hS (ck_clo _ k) hg
  exact ⟨f, hf⟩

theorem emb_k (hS : presents (· ≤ 2) true S) (k : ℕ) (e) : Emb S (free emp (Ck k) e) (mp S (Ck k) e) := emb hS (ck_clo _ k) (ne_k hS k e)

theorem good_k (hS : presents (· ≤ 2) true S) (he : Fair emp e) (k : ℕ) : Good S (Hk S k e) := good hS (ck_clo _ k) he (ne_k hS k e)

lemma nf_val (hS : presents (· ≤ 2) true S) {l : List ℚ} (hl : l ∈ Cx k e) : nf (val S k e l) = l.map fun q => mp S (Ck k) e (iq q) :=
  nf_eq (Pt.map (E := Zk k e) hl (fun _ hx _ hy l => (emb_k hS k e).mono _ hx _ hy (iq_lt.2 l)) fun x hx => (emb_k hS k e).ind _ hx)

lemma val_lt (hS : presents (· ≤ 2) true S) {l l' : List ℚ} (hl : l ∈ Cx k e) (hl' : l' ∈ Cx k e) (h : l < l') : val S k e l < val S k e l' := by
  rw [← nf_lt_iff, nf_val hS hl, nf_val hS hl']
  exact map_lt_on (f := fun q => mp S (Ck k) e (iq q)) (s := Zk k e) (fun _ hx _ hy l => (emb_k hS k e).mono _ hx _ hy (iq_lt.2 l)) hl.1 hl'.1 h

lemma val_image (hS : presents (· ≤ 2) true S) (k : ℕ) (e) : val S k e '' Cx k e = Hk S k e := by
  ext x; constructor
  · rintro ⟨l, hl, rfl⟩ c hc
    rw [nf_val hS hl] at hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
    exact ⟨iq q, hl.1 q hq, rfl⟩
  · intro hx
    have E := emb_k hS k e
    have p := E.lst_pt hx
    have nw : ∀ y ∈ (free emp (Ck k) e).E, ∃ q, y = iq q := fun y ⟨n, hy⟩ => (run_new (ck_clo _ k) hy).imp fun _ h => h.2
    let u : O ⊕ₗ ℚ → ℚ := fun y => Sum.elim (fun _ => 0) id (ofLex y)
    have uq : ∀ y ∈ (free emp (Ck k) e).E, iq (u y) = y := fun y hy => by obtain ⟨q, rfl⟩ := nw y hy; rfl
    refine ⟨(lst (free emp (Ck k) e) (mp S (Ck k) e) x).map u, Pt.map (E' := Zk k e) p (fun y hy z hz l => ?_) fun y hy => ?_, ?_⟩
    · rw [← iq_lt (A := O), uq y hy, uq z hz]; exact l
    · show iq (u y) ∈ (free emp (Ck k) e).E; rw [uq y hy]; exact hy
    · refine Eq.trans ?_ ((congrArg List.sum (Emb.lst_map hx)).trans (nf_sum x))
      rw [val, List.map_map]
      refine congrArg _ (List.map_congr_left fun y hy => ?_)
      simp only [Function.comp_apply]; rw [uq y (p.1 y hy)]

/-- **The core of `R₂⁺` is the union of the generated orders** (Carlson 2009, 14.8 (3), (8)): the map `val S k e` is an isomorphism of the order `Cx k e` onto an
initial segment of the core, and each point of the core lies in one of these segments. -/
theorem core_generated (hS : presents (· ≤ 2) true S) (he : Fair emp e) :
    (∀ k, ∀ l ∈ Cx k e, ∀ l' ∈ Cx k e, l < l' → val S k e l < val S k e l') ∧ (∀ k, ∀ l ∈ Cx k e, val S k e l ∈ sourceCore 2 true S) ∧
    (∀ k, ∀ l ∈ Cx k e, ∀ x ∈ sourceCore 2 true S, x < val S k e l → ∃ l' ∈ Cx k e, val S k e l' = x) ∧
    ∀ x, x ∈ sourceCore 2 true S ↔ ∃ k, ∃ l ∈ Cx k e, val S k e l = x := by
  have ex := exists_good hS he
  have im : ∀ k x, x ∈ Hk S k e ↔ ∃ l ∈ Cx k e, val S k e l = x := fun k x => by rw [← val_image hS]; rfl
  have mem : ∀ k, ∀ l ∈ Cx k e, val S k e l ∈ Hk S k e := fun k l hl => (im k _).2 ⟨l, hl, rfl⟩
  refine ⟨fun k l hl l' hl' h => val_lt hS hl hl' h, fun k l hl => (core_eq_two hS _).1 ((good_k hS he k).core (mem k l hl)), fun k l hl x hx h =>
    (im k x).1 ((good_k hS he k).init hS ex (mem k l hl) ((core_eq_two hS x).2 hx) h), fun x => ?_⟩
  rw [← core_eq_two hS, core_iff_union hS ex (good_k hS he) (fun L => ?_)]
  · exact exists_congr fun k => im k x
  · -- a chain in the least copy of `Ck (L + 1)`
    have E := emb_k hS (L + 1) e
    have st := start_rea (e := e) (ck_clo emp (L + 1))
    have me : ∀ i : Fin (L + 1), mp S (Ck (L + 1)) e (w0 i) ∈ Hk S (L + 1) e := fun i => (E.mem_im (E.ind _ (st.mem i))).2 ⟨_, st.mem i, rfl⟩
    refine ⟨L + 1, fun i => if h : i < L + 1 then mp S (Ck (L + 1)) e (w0 (⟨i, h⟩ : Fin (L + 1))) else 0, fun i j ij jL => ?_, ?_⟩
    · have hi : i < L + 1 := by omega
      have hj : j < L + 1 := by omega
      simp only [dif_pos hi, dif_pos hj]
      have r := st.r2 ⟨i, hi⟩ ⟨j, hj⟩ (mem_ck2.2 (show (⟨i, hi⟩ : Fin (L + 1)) < ⟨j, hj⟩ from ij))
      have p := E.laws.s2 r
      have s := (E.r2 _ p.1 _ p.2.1 p.2.2).1 r
      exact ⟨E.mono _ p.1 _ p.2.1 p.2.2, fun k _ k2 => presented_row_down hS k2 le_rfl k2 s⟩
    · have h : L - 1 < L + 1 := by omega
      simp only [dif_pos h]; exact me _

/-- The indecomposables of `Cx k e` with their relations: `val` keeps and reflects both relations. -/
theorem val_rel (hS : presents (· ≤ 2) true S) {q : ℚ} (hq : q ∈ Zk k e) : (∀ l ∈ Cx k e, [q] < l →
      ((free emp (Ck k) e).R1 (iq q) (l.map iq) ↔ S 1 (val S k e [q]) (val S k e l))) ∧
    ∀ p ∈ Zk k e, q < p → ((free emp (Ck k) e).R2 (iq q) (iq p) ↔ S 2 (val S k e [q]) (val S k e [p])) := by
  have E := emb_k hS k e
  refine ⟨fun l hl h => ?_, fun p hp h => ?_⟩
  · rw [E.r1 _ hq _ (Pt.map (E := Zk k e) (E' := (free emp (Ck k) e).E) hl (fun x _ y _ l => iq_lt.2 l) fun _ h => h)
      (map_lt_on (l := [q]) (s := Zk k e) (fun x _ y _ l => iq_lt.2 l) (by simpa using hq) hl.1 h)]
    simp [val, List.map_map, Function.comp_def]
  · rw [E.r2 _ hq _ hp (iq_lt.2 h)]; simp [val]

/-- **Each `C_k^∞` is well-ordered.** -/
theorem cx_wo (k : ℕ) (e) : IsWellOrder (Cx k e) (· < ·) := by
  have hS := presents_canon (· ≤ 2) true
  exact (RelEmbedding.ofMonotone (r := ((· < ·) : Cx k e → Cx k e → Prop)) (s := ((· < ·) : O → O → Prop)) (fun l => val _ k e l.1)
    fun l l' h => val_lt hS l.2 l'.2 h).isWellOrder

/-- **The type of the core of `R₂⁺` is the supremum of the types of the orders `C_k^∞`.** -/
theorem core_type (he : Fair emp e) : canonicalCoreType 2 true = ⨆ k, haveI := cx_wo k e; Ordinal.type ((· < ·) : Cx k e → Cx k e → Prop) := by
  have hS := presents_canon (· ≤ 2) true
  obtain ⟨g1, g2, g3, g4⟩ := core_generated hS he
  haveI := fun k => cx_wo k e
  obtain ⟨u⟩ := canonicalCore_orderIso 2 true
  have t1 : Ordinal.type (α := canonicalCore 2 true) (· < ·) = Ordinal.lift.{1} (canonicalCoreType 2 true) := by
    rw [← Ordinal.type_lt_Iio]
    exact Ordinal.type_eq.2 ⟨u.toRelIsoLT⟩
  have t2 := type_union (K := canonicalCore 2 true) (C := fun k => val _ k e '' Cx k e) (fun x => g4 x) (by
    rintro k _ ⟨l, hl, rfl⟩ x hx h; exact g3 k l hl x hx h)
  have t3 : ∀ k, Ordinal.type (α := val (canon (· ≤ 2) true) k e '' Cx k e) (· < ·) = Ordinal.lift.{1} (Ordinal.type ((· < ·) : Cx k e → Cx k e → Prop)) := fun k => by
    have m : StrictMonoOn (val (canon (· ≤ 2) true) k e) (Cx k e) := fun l hl l' hl' h => g1 k l hl l' hl' h
    rw [← Ordinal.lift_id'.{0, 1} (Ordinal.type (α := val (canon (· ≤ 2) true) k e '' Cx k e) (· < ·))]
    exact (Ordinal.lift_type_eq.2 ⟨(m.orderIso _ _).toRelIsoLT⟩).symm
  have t4 := t1.symm.trans (t2.trans (iSup_congr t3))
  refine le_antisymm (le_of_forall_lt fun c hc => ?_) (ciSup_le' fun k => ?_)
  · have := Ordinal.lift_lt.{1}.2 hc
    rw [t4] at this
    obtain ⟨k, hk⟩ := (lt_ciSup_iff Ordinal.bddAbove_of_small).1 this
    exact (Ordinal.lift_lt.1 hk).trans_le (le_ciSup (f := fun k => Ordinal.type ((· < ·) : Cx k e → Cx k e → Prop)) Ordinal.bddAbove_of_small k)
  · refine Ordinal.lift_le.{1}.1 ?_
    rw [t4]
    exact le_ciSup (f := fun k => Ordinal.lift.{1} (Ordinal.type ((· < ·) : Cx k e → Cx k e → Prop))) Ordinal.bddAbove_of_small k

/-- There is a fair list. -/
theorem fair_ex : ∃ e, Fair emp e := RoadFree.exists_fair Set.countable_empty

#print axioms core_generated
#print axioms val_rel
#print axioms cx_wo
#print axioms core_type
#print axioms fair_ex

end LogicUnity.CrossRepo.RoadCoreGen
