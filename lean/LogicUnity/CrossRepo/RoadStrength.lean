import LogicUnity.CrossRepo.RoadPatMatAddSup
import LogicUnity.CrossRepo.RoadWalls3Unique
import LogicUnity.CrossRepo.DotWalls3TransfiniteFirstIndex

/-!
# Patterns of order N against matrices with N rows

`κ_N = canonicalAnswer N` is the order type of the values of the pure patterns of order `N`, `τ_N = type (StdLt N)` that of
the standard matrices with `N` rows; `τ_N ≤ κ_N` is `type_std_le`.

* `exists_matrix`: every pattern of order `N` is the pattern of ancestors of a matrix with `N` rows, standard or not: the
  entry in row `r` is the number of points that are `≤ᵣ₊₁` this one. So the values are those of all matrices (`exists_val`).
* **`answer_eq_iff`**: `κ_N = τ_N` iff for each `k` the number of the value of `(0…0)(1…1)…(k…k)` is less than `τ_N`.
* `exact_label`, `label_lt`, `label_order`: for three rows each matrix has a least stable label, it is an exact copy of its pattern of
  ancestors, and on standard matrices its last value follows the order of the matrices.
-/

namespace LogicUnity.CrossRepo.RoadStrength

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 PatMat
open Proofs.N61 hiding push

variable {N c k r i j l x : ℕ}

/-! ### Every pattern is the pattern of a matrix -/

theorem rel_zero : rel c 0 i j ↔ i ≤ j := by simp [rel]

theorem rel_down (hc : pattern N c) (hr : r + 1 ≤ N) (hi : i < size c) (hj : j < size c) (h : rel c (r + 1) i j) : rel c r i j :=
  (hc.2 r hr i hi j hj j hj).2.1 h

theorem rel_le (hc : pattern N c) (hr : r ≤ N) (hi : i < size c) (hj : j < size c) (h : rel c r i j) : i ≤ j := by
  induction r with
  | zero => exact rel_zero.1 h
  | succ r ih => exact ih (by omega) (rel_down hc hr hi hj h)

theorem rel_trans (hc : pattern N c) (hr : r ≤ N) (hi : i < size c) (hj : j < size c) (hl : l < size c)
    (h : rel c r i j) (h' : rel c r j l) : rel c r i l := by
  rcases r with _ | r
  · exact rel_zero.2 ((rel_zero.1 h).trans (rel_zero.1 h'))
  · exact (hc.2 r hr i hi j hj l hl).2.2.1 h h'

/-- Two points below a third in the same row are related. -/
theorem rel_lin (hc : pattern N c) (hr : r ≤ N) (hi : i < size c) (hj : j < size c) (hl : l < size c)
    (h : rel c r i l) (h' : rel c r j l) (ij : i ≤ j) : rel c r i j := by
  induction r with
  | zero => exact rel_zero.2 ij
  | succ r ih =>
    exact (hc.2 r hr i hi j hj l hl).2.2.2 (ih (by omega) (rel_down hc hr hi hl h) (rel_down hc hr hj hl h')) (rel_down hc hr hj hl h') h

/-- The points before `j` that are related to `j` in row `k`. -/
noncomputable def under (c k j : ℕ) : Finset ℕ := (Finset.range j).filter fun q => rel c k q j

theorem mem_under : i ∈ under c k j ↔ i < j ∧ rel c k i j := by simp [under]

theorem under_sub (hc : pattern N c) (hr : r ≤ N) (hj : j < size c) (ij : i < j) (h : rel c r i j) :
    insert i (under c r i) ⊆ under c r j := fun q hq => by
  rcases Finset.mem_insert.1 hq with rfl | hq
  · exact mem_under.2 ⟨ij, h⟩
  · obtain ⟨a, b⟩ := mem_under.1 hq
    exact mem_under.2 ⟨a.trans ij, rel_trans hc hr (by omega) (by omega) hj b h⟩

theorem card_lt (hc : pattern N c) (hr : r ≤ N) (hj : j < size c) (ij : i < j) (h : rel c r i j) :
    (under c r i).card < (under c r j).card := by
  have := Finset.card_le_card (under_sub hc hr hj ij h)
  rw [Finset.card_insert_of_notMem fun m => lt_irrefl _ (mem_under.1 m).1] at this
  omega

/-- The matrix of a pattern: entry `r` of column `j` is the number of points before `j` related to `j` in row `r+1`. -/
noncomputable def mat (N c : ℕ) : Mx N := (List.range (size c)).map fun j r => (under c (r + 1) j).card

@[simp] theorem length_mat : (mat N c).length = size c := by simp [mat]

theorem ent_mat (hj : j < size c) (hr : r < N) : ent (mat N c) j r = (under c (r + 1) j).card := by
  rw [ent_eq (by simpa using hj) ⟨r, hr⟩]; simp [mat]

theorem anc_mat (hc : pattern N c) (hr : r ≤ N) (hj : j < size c) : Anc (ent (mat N c)) r i j ↔ i < j ∧ rel c r i j := by
  induction r generalizing i j with
  | zero => exact ⟨fun h => ⟨h, rel_zero.2 (le_of_lt h)⟩, fun h => h.1⟩
  | succ r ih =>
    rw [anc_succ, ih (by omega) hj]
    constructor
    · rintro ⟨⟨ij, rij⟩, d1, d2⟩
      refine ⟨ij, by_contra fun no => ?_⟩
      have hi : i < size c := ij.trans hj
      -- the first point after `i` that is `j` or related to `j` in row `r+1`
      have ex : ∃ x, i < x ∧ x ≤ j ∧ rel c (r + 1) x j := ⟨j, ij, le_rfl, (hc.2 r hr j hj j hj j hj).1⟩
      obtain ⟨h1, h2, h3⟩ := Nat.find_spec ex
      have first : ∀ y, i < y → y < Nat.find ex → ¬ rel c (r + 1) y j := fun y a b h => Nat.find_min ex b ⟨a, by omega, h⟩
      generalize Nat.find ex = x at h1 h2 h3 first
      have hx : x < size c := by omega
      have lt : ent (mat N c) i r < ent (mat N c) x r := by
        rcases h2.eq_or_lt with rfl | h2
        · exact d1
        · exact d2 x h1 ((ih (by omega) hj).2 ⟨h2, rel_down hc hr hx hj h3⟩)
      rw [ent_mat hi (by omega), ent_mat hx (by omega)] at lt
      refine lt.not_ge (Finset.card_le_card fun q hq => ?_)
      obtain ⟨q1, q2⟩ := mem_under.1 hq
      have hq : q < size c := by omega
      have q3 := rel_trans hc hr hq hx hj q2 h3
      have q4 : q < i := by
        rcases lt_trichotomy q i with a | a | a
        · exact a
        · exact absurd (a ▸ q3) no
        · exact absurd q3 (first q a q1)
      exact mem_under.2 ⟨q4, (hc.2 r hr q hq i hi j hj).2.2.2
        (rel_lin hc (by omega) hq hi hj (rel_down hc hr hq hj q3) rij q4.le) rij q3⟩
    · rintro ⟨ij, h⟩
      have hi : i < size c := ij.trans hj
      refine ⟨⟨ij, rel_down hc hr hi hj h⟩, ?_, fun x ix hx => ?_⟩
      · rw [ent_mat hi (by omega), ent_mat hj (by omega)]; exact card_lt hc hr hj ij h
      · obtain ⟨xj, rx⟩ := (ih (by omega) hj).1 hx
        have hx : x < size c := xj.trans hj
        rw [ent_mat hi (by omega), ent_mat hx (by omega)]
        exact card_lt hc hr hx ix ((hc.2 r hr i hi x hx j hj).2.2.2
          (rel_lin hc (by omega) hi hx hj (rel_down hc hr hi hj h) rx ix.le) rx h)

/-- **Every pattern of order `N` is the pattern of ancestors of a matrix with `N` rows.** -/
theorem exists_matrix (hc : pattern N c) : ∃ A : Mx N, A.length = size c ∧
    ∀ r ≤ N, ∀ i j, j < size c → (Anc (ent A) r i j ↔ i < j ∧ rel c r i j) :=
  ⟨mat N c, length_mat, fun _ hr _ _ hj => anc_mat hc hr hj⟩

/-- The value of this matrix is that of the pattern with one point on top. -/
theorem val_mat (hc : pattern N c) : val (mat N c) = canonicalValue N c + 1 := by
  apply le_antisymm
  · obtain ⟨f, ⟨h1, h2⟩, hg⟩ := (canonicalValue_spec hc).1
    refine val_le _ (f := fun i => if h : i < size c then f ⟨i, h⟩ else 0) ⟨fun i j ij hj => ?_, fun k k1 k2 i j hj h => ?_⟩ fun i hi => ?_
    · rw [length_mat] at hj
      simp only [dif_pos hj, dif_pos (ij.trans hj)]; exact h1 ij
    · rw [length_mat] at hj
      obtain ⟨ij, h⟩ := (anc_mat hc k2 hj).1 h
      simp only [dif_pos hj, dif_pos (ij.trans hj)]; exact h2 k k2 _ _ h
    · rw [length_mat] at hi
      simp only [dif_pos hi]; exact Order.lt_add_one_iff.2 (hg.2 ⟨_, rfl⟩)
  · obtain ⟨f, ⟨h1, h2⟩, h3⟩ := exists_cov (mat N c)
    rw [length_mat] at h1 h2 h3
    have mo : StrictMono fun i : Fin (size c) => f i := fun i j h => h1 i j h j.2
    refine Order.add_one_le_of_lt (((canonicalValue_spec hc).2 ⟨fun i => f i, ⟨mo, fun r hr i j h => ?_⟩, Add.top_isGreatest mo hc.1⟩).trans_lt
      (h3 _ (by have := hc.1; simp only; omega)))
    have hij := rel_le hc hr i.2 j.2 h
    rcases Nat.eq_zero_or_pos r with rfl | r1
    · exact (hRw.1 _ _).2 (mo.monotone hij)
    rcases hij.eq_or_lt with e | e
    · rw [Fin.ext e]; exact row_reflexive hRw r1 trivial _
    · exact h2 r r1 hr i j j.2 ((anc_mat hc hr j.2).2 ⟨e, h⟩)

/-! ### The numbers of the chain values decide the length -/

/-- The number of a value. -/
noncomputable def num (v : canonicalRange N) : Ord := (canonicalAnswer_iso N v).1

theorem num_lt (v : canonicalRange N) : num v < canonicalAnswer N := (canonicalAnswer_iso N v).2
theorem num_mono {v v' : canonicalRange N} (h : (v : Ord) ≤ v') : num v ≤ num v' :=
  (canonicalAnswer_iso N).monotone (show v ≤ v' from h)

/-- **`κ_N = τ_N` iff the number of the value of each `(0…0)…(k…k)` is less than `τ_N`.** -/
theorem answer_eq_iff (N : ℕ) : canonicalAnswer N = type (StdLt N) ↔
    ∀ k, num ⟨val (chain N k), val_mem _⟩ < type (StdLt N) := by
  refine ⟨fun h k => h ▸ num_lt _, fun H => le_antisymm (not_lt.1 fun lt => ?_) (type_std_le N)⟩
  obtain ⟨⟨v, d, hd, e⟩, hv⟩ : ∃ v : canonicalRange N, num v = type (StdLt N) :=
    ⟨(canonicalAnswer_iso N).symm ⟨_, lt⟩, by unfold num; rw [OrderIso.apply_symm_apply]⟩
  have hs : size d = size d - 1 + 1 := by have := hd.1; omega
  have := num_mono (v := ⟨v, d, hd, e⟩) (v' := ⟨_, val_mem (chain N (size d - 1))⟩) (e ▸ value_le_chain hd hs)
  exact (this.trans_lt (H _)).ne hv

/-- The same with a map: `κ_N = τ_N` iff there is a map from patterns to standard matrices that keeps `<` between values. -/
theorem answer_eq_iff_map (N : ℕ) : canonicalAnswer N = type (StdLt N) ↔
    ∃ F : canonicalRange N → {M : Mx N // Std N M}, ∀ v v' : canonicalRange N, v < v' → StdLt N (F v) (F v') := by
  constructor
  · intro h
    have lt : ∀ v : canonicalRange N, num v < type (StdLt N) := fun v => h ▸ num_lt v
    refine ⟨fun v => enum (StdLt N) ⟨num v, lt v⟩, fun v v' l => ?_⟩
    exact (enum_lt_enum (r := StdLt N)).2 (Subtype.mk_lt_mk.2 ((canonicalAnswer_iso N).strictMono l))
  · rintro ⟨F, hF⟩
    refine le_antisymm (not_lt.1 fun lt => ?_) (type_std_le N)
    let G : canonicalRange N → Ordinal := fun v => typein (StdLt N) (F v)
    have mo : ∀ v v' : canonicalRange N, v < v' → G v < G v' := fun v v' l => (typein_lt_typein _).2 (hF v v' l)
    have ge : ∀ v : canonicalRange N, num v ≤ G v := fun v => by
      induction v using WellFoundedLT.induction with
      | ind v ih =>
        refine le_of_forall_lt fun o ho => ?_
        let u := (canonicalAnswer_iso N).symm ⟨o, ho.trans (num_lt v)⟩
        have hu : num u = o := by unfold num u; rw [OrderIso.apply_symm_apply]
        have uv : u < v := (canonicalAnswer_iso N).lt_iff_lt.1 (show num u < num v from hu ▸ ho)
        exact hu ▸ (ih u uv).trans_lt (mo u v uv)
    let v := (canonicalAnswer_iso N).symm ⟨type (StdLt N), lt⟩
    have hv : num v = type (StdLt N) := by unfold num v; rw [OrderIso.apply_symm_apply]
    exact ((ge v).trans_lt (typein_lt_type _ _)).ne hv

/-! ### Three rows: the least stable label is an exact copy -/

section Three
open RoadWalls3Patterns

variable {R : Rows} {A B : Mx 3} {f g : ℕ → Ord}

/-- The pattern of a matrix with three rows. -/
def rows3 (A : Mx 3) : Rel (Fin A.length) := fun r i j => i = j ∨ Anc (ent A) r i j

theorem row3_mat (A : Mx 3) : Row3 (rows3 A) where
  refl _ _ _ := .inl rfl
  tr _ _ x y z h h' := by
    rcases h with rfl | h
    · exact h'
    rcases h' with rfl | h'
    · exact .inr h
    · exact .inr (h.trans h')
  dn _ kl _ x y h := h.imp id fun h => h.mono kl

theorem laws_mat (A : Mx 3) : Laws (rows3 A) where
  le {x y} h := by
    rcases h with rfl | h
    · exact le_rfl
    · exact (show x < y from h.lt).le
  bet {x y z} h1 h2 h := by
    rcases h with rfl | h
    · exact .inl (le_antisymm h1 h2)
    rcases h1.eq_or_lt with e | l1
    · exact .inl e
    rcases h2.eq_or_lt with rfl | l2
    · exact .inr h
    · exact .inr (h.of_prev (j := y) l2 l1)
  resp {k} _ _ x y z h1 h h2 := by
    rcases h1.eq_or_lt with e | l1
    · exact .inl e
    rcases h2 with rfl | h2
    · exact h
    rcases h with rfl | h
    · exact absurd (show y < x from h2.lt) (not_lt.2 h1)
    · exact .inr (h.of_prev h2 l1)

/-- `f` is the pointwise least stable label of `A`. -/
def Least (R : Rows) (A : Mx 3) (f : ℕ → Ord) : Prop :=
  CovF R 3 (ent A) A.length f ∧ ∀ g, CovF R 3 (ent A) A.length g → ∀ i < A.length, f i ≤ g i

theorem exists_chain (hR : presents (· ≤ 3) false R) : ∃ e : ℕ → Ord, StrictMono e ∧ ∀ k, 1 ≤ k → k ≤ 3 → ∀ i j, i < j → R k (e i) (e j) := by
  choose u u1 u2 using exists_reflecting_above R (· ≤ 3) false
  let e : ℕ → Ord := fun i => Nat.rec (u 0) (fun _ x => u x) i
  have lt : StrictMono e := strictMono_nat_of_lt_succ fun i => u1 (e i)
  have cl : ∀ i, WitnessClosed R (· ≤ 3) false (e i) := fun i => by cases i <;> exact u2 _
  exact ⟨e, lt, fun k k1 k3 i j h => presenting_row_of_closed hR (lt h).le (cl i) (cl j) k1 k3⟩

/-- **Every matrix with three rows has a least stable label, and it is an exact copy of the pattern of ancestors.** -/
theorem exact_label (hR : presents (· ≤ 3) false R) (A : Mx 3) : ∃ f, Least R A f ∧
    ∀ k, 1 ≤ k → k ≤ 3 → ∀ i j, i < j → j < A.length → (R k (f i) (f j) ↔ Anc (ent A) k i j) := by
  have := row3_mat A
  have := row3_of_presents hR
  obtain ⟨e, e1, e2⟩ := exists_chain hR
  have cov : ∀ g : ℕ → Ord, CovF R 3 (ent A) A.length g → Cov (rows3 A) R fun i => g i := fun g hg =>
    ⟨fun i j h => hg.1 i j h j.2, fun i j k k1 k3 h => by
      rcases h with rfl | h
      · exact Row3.refl k1 k3 _
      · exact hg.2 k k1 k3 i j j.2 h⟩
  obtain ⟨f, hf, le⟩ := RoadWalls3Unique.least (laws_mat A) hR le_rfl
    (cov e ⟨fun i j h _ => e1 h, fun k k1 k3 i j _ h => e2 k k1 k3 i j h.lt⟩)
  let F : ℕ → Ord := fun i => if h : i < A.length then f ⟨i, h⟩ else 0
  have Fe : ∀ i (h : i < A.length), F i = f ⟨i, h⟩ := fun i h => dif_pos h
  refine ⟨F, ⟨⟨fun i j ij hj => ?_, fun k k1 k3 i j hj h => ?_⟩, fun g hg i hi => ?_⟩, fun k k1 k3 i j ij hj => ?_⟩
  · rw [Fe i (ij.trans hj), Fe j hj]; exact hf.1 ij
  · rw [Fe i (h.lt.trans hj), Fe j hj]; exact hf.2 _ _ k k1 k3 (.inr h)
  · rw [Fe i hi]; exact le _ (cov g hg) _
  · rw [Fe i (ij.trans hj), Fe j hj, min_exact (laws_mat A) hR ⟨hf, fun g hg _ => le g hg⟩ k1 k3]
    exact ⟨fun h => h.resolve_left fun e => ij.ne (Fin.mk.inj e), .inr⟩

theorem cov_lt (hR : presents (· ≤ 3) false R) (h : Lt B A) (hA : CovF R 3 (ent A) A.length f) :
    ∃ g, CovF R 3 (ent B) B.length g ∧ ∀ i < B.length, g i < f (A.length - 1) := by
  induction h using Relation.TransGen.head_induction_on with
  | single h => obtain ⟨h0, n, rfl⟩ := h; exact cov_expand hR (fun _ _ h => h) A h0 hA n
  | head h _ ih =>
    obtain ⟨h0, n, rfl⟩ := h
    obtain ⟨g, hg, l⟩ := ih
    obtain ⟨e, he, m⟩ := cov_expand hR (fun _ _ h => h) _ h0 hg n
    exact ⟨e, he, fun i hi => (m i hi).trans (l _ (by have := List.length_pos_iff.2 h0; omega))⟩

/-- **Expansion lowers the last value of the least stable label.** -/
theorem label_lt (hR : presents (· ≤ 3) false R) (h : Lt B A) (hB : B ≠ []) (hf : Least R A f) (hg : Least R B g) :
    g (B.length - 1) < f (A.length - 1) := by
  obtain ⟨e, he, l⟩ := cov_lt hR h hf.1
  have : B.length - 1 < B.length := by have := List.length_pos_iff.2 hB; omega
  exact (hg.2 e he _ this).trans_lt (l _ this)

/-- **On standard matrices with three rows the last value of the least stable label follows the lexicographic order.** -/
theorem label_order (hR : presents (· ≤ 3) false R) (sA : Std 3 A) (sB : Std 3 B) (hA : A ≠ []) (hB : B ≠ [])
    (hf : Least R A f) (hg : Least R B g) : g (B.length - 1) < f (A.length - 1) ↔ Lt B A := by
  refine ⟨fun h => ?_, fun h => label_lt hR h hB hf hg⟩
  rcases std_total sB sA with c | rfl | c
  · exact c
  · have : B.length - 1 < B.length := by have := List.length_pos_iff.2 hB; omega
    exact absurd h (not_lt.2 (hf.2 g hg.1 _ this))
  · exact absurd h (not_lt.2 (label_lt hR c hA hg hf).le)

end Three

#print axioms exact_label
#print axioms label_order
#print axioms exists_matrix
#print axioms val_mat
#print axioms answer_eq_iff
#print axioms answer_eq_iff_map

end LogicUnity.CrossRepo.RoadStrength
