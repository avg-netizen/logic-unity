-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadWallsAddHat; 320 of 393 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RnHardWall
import LogicUnity.CrossRepo.RoadPatMatAddDiag
import LogicUnity.CrossRepo.RoadWallsAddDef
import Proofs.N61.CoreExtraction

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Coverings of finite sets with addition are given by their values on the indecomposable points

`U` is a finite set of ordinals, closed under the terms of normal forms; `η : ι → O` lists it, `tm i` is the list of the
terms of `η i`. A map `g` of the indecomposable points extends to `U` by sums (`hat g`). If each value of `g` is absorbed
by the later ones (`Ab`), `hat g` keeps the order (`Frame.hat_lt`) and the sums (`Frame.hat_add`). An additive covering is
the extension of its values on the indecomposable points (`Frame.cov_eq`), and `Frame.glue` gives a covering back.
-/

namespace LogicUnity.CrossRepo.RoadWallsAddHat

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef

open PatMat.Add (lead lead_pos lead_le lead_principal lead_of_principal lt_lead principal_of_row target_principal)

abbrev O := Ordinal.{0}

set_option linter.unusedSectionVars false

/-- Additively indecomposable: a power of `ω`. -/
def Ind (x : O) : Prop := x ≠ 0 ∧ IsPrincipal (· + ·) x

lemma Ind.absorb {x y : O} (hy : Ind y) (h : x < y) : x + y = y := (isPrincipal_add_iff_add_left_eq_self.1 hy.2) x h

lemma ind_lead {x : O} : Ind (lead x) := ⟨(lead_pos x).ne', lead_principal x⟩

section Lists

variable {ι : Type} [LinearOrder ι]

/-- On `D` the values of `g` are positive, and each one is absorbed by the later ones. -/
def Ab (D : ι → Prop) (g : ι → O) : Prop := ∀ i, D i → 0 < g i ∧ ∀ j, D j → i < j → g i + g j = g j

variable {D : ι → Prop} {g g' : ι → O}

lemma Ab.mono {D' : ι → Prop} (h : Ab D g) (hD : ∀ i, D' i → D i) : Ab D' g :=
  fun i hi => ⟨(h i (hD i hi)).1, fun j hj => (h i (hD i hi)).2 j (hD j hj)⟩

lemma Ab.congr (h : Ab D g) (e : ∀ i, D i → g i = g' i) : Ab D g' := fun i hi => by
  rw [← e i hi]; exact ⟨(h i hi).1, fun j hj ij => by rw [← e j hj]; exact (h i hi).2 j hj ij⟩

lemma Ab.absorb (h : Ab D g) {j : ι} (hj : D j) : ∀ L : List ι, (∀ s ∈ L, D s ∧ s < j) → (L.map g).sum + g j = g j
  | [], _ => by simp
  | s :: L, hL => by
    have hs := hL s (by simp)
    rw [List.map_cons, List.sum_cons, add_assoc, h.absorb hj L fun t ht => hL t (by simp [ht])]
    exact (h s hs.1).2 j hj hs.2

lemma Ab.pos (h : Ab D g) {L : List ι} (hL : ∀ s ∈ L, D s) (ne : L ≠ []) : 0 < (L.map g).sum := by
  cases L with
  | nil => exact absurd rfl ne
  | cons s L =>
    rw [List.map_cons, List.sum_cons]
    exact (h s (hL s (by simp))).1.trans_le le_self_add

lemma Ab.lt (h : Ab D g) {j : ι} (hj : D j) {L : List ι} (hL : ∀ s ∈ L, D s ∧ s < j) : (L.map g).sum < g j := by
  rcases eq_or_ne L [] with rfl | ne
  · simpa using (h j hj).1
  have a := h.absorb hj L hL
  have p := h.pos (fun s hs => (hL s hs).1) ne
  calc (L.map g).sum < (L.map g).sum + (L.map g).sum := lt_add_of_pos_right _ p
    _ ≤ (L.map g).sum + ((L.map g).sum + g j) := by gcongr; exact le_self_add
    _ = g j := by rw [a, a]

lemma hat_le_hat {L : List ι} (h : ∀ s ∈ L, g s ≤ g' s) : (L.map g).sum ≤ (L.map g').sum := by
  induction L with
  | nil => simp
  | cons s L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h s (by simp)) (ih fun t ht => h t (by simp [ht]))

/-- Two lists that do not increase: they are equal, or their sums are ordered in the same way for all `g`. -/
lemma tri (D : ι → Prop) : ∀ L M : List ι, L.Pairwise (· ≥ ·) → M.Pairwise (· ≥ ·) → (∀ s ∈ L, D s) → (∀ s ∈ M, D s) →
    L = M ∨ (∀ g : ι → O, Ab D g → (L.map g).sum < (M.map g).sum) ∨ ∀ g : ι → O, Ab D g → (M.map g).sum < (L.map g).sum
  | [], [], _, _, _, _ => .inl rfl
  | [], t :: M, _, _, _, hM => .inr (.inl fun g h => by simpa using h.pos hM (by simp))
  | s :: L, [], _, _, hL, _ => .inr (.inr fun g h => by simpa using h.pos hL (by simp))
  | s :: L, t :: M, sL, sM, hL, hM => by
    rcases lt_trichotomy s t with st | rfl | ts
    · refine .inr (.inl fun g h => (h.lt (hM t (by simp)) fun u hu => ⟨hL u hu, ?_⟩).trans_le (by simp))
      rcases List.mem_cons.1 hu with rfl | hu
      · exact st
      · exact ((List.pairwise_cons.1 sL).1 u hu).trans_lt st
    · rcases tri D L M (List.pairwise_cons.1 sL).2 (List.pairwise_cons.1 sM).2 (fun u hu => hL u (by simp [hu]))
        (fun u hu => hM u (by simp [hu])) with rfl | h | h
      · exact .inl rfl
      · exact .inr (.inl fun g hg => by simpa using h g hg)
      · exact .inr (.inr fun g hg => by simpa using h g hg)
    · refine .inr (.inr fun g h => (h.lt (hL s (by simp)) fun u hu => ⟨hM u hu, ?_⟩).trans_le (by simp))
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ts
      · exact ((List.pairwise_cons.1 sM).1 u hu).trans_lt ts

/-- Every list has the same sum as one that does not increase. -/
lemma norm (D : ι → Prop) : ∀ L : List ι, (∀ s ∈ L, D s) → ∃ M : List ι, M.Pairwise (· ≥ ·) ∧ (∀ s ∈ M, s ∈ L) ∧
    ∀ g : ι → O, Ab D g → (L.map g).sum = (M.map g).sum
  | [], _ => ⟨[], .nil, by simp, fun _ _ => rfl⟩
  | s :: L, hL => by
    obtain ⟨M, h1, h2, h3⟩ := norm D L fun t ht => hL t (by simp [ht])
    cases M with
    | nil => exact ⟨[s], by simp, by simp, fun g h => by simp [h3 g h]⟩
    | cons t M =>
      by_cases st : s < t
      · refine ⟨t :: M, h1, fun u hu => by simp [h2 u hu], fun g h => ?_⟩
        have := (h s (hL s (by simp))).2 t (hL t (by simp [h2 t (by simp)])) st
        rw [List.map_cons, List.sum_cons, h3 g h, List.map_cons, List.sum_cons, ← add_assoc, this]
      · refine ⟨s :: t :: M, List.pairwise_cons.2 ⟨fun u hu => ?_, h1⟩, fun u hu => ?_, fun g h => by simp [h3 g h]⟩
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact not_lt.1 st
          · exact ((List.pairwise_cons.1 h1).1 u hu).trans (not_lt.1 st)
        · rcases List.mem_cons.1 hu with rfl | hu
          · simp
          · simp [h2 u hu]

end Lists

variable {R : Rows} {n : ℕ} {U : Finset O} {f : O → O}

/-- `f` is a covering of `U` with addition: it keeps the order, zero, sums, indecomposable points and the rows. -/
structure ACov (R : Rows) (n : ℕ) (U : Finset O) (f : O → O) : Prop where
  mono : ∀ x ∈ U, ∀ y ∈ U, x < y → f x < f y
  zero : (0 : O) ∈ U → f 0 = 0
  add : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x + y = z → f x + f y = f z
  ind : ∀ x ∈ U, Ind x → Ind (f x)
  row : ∀ x ∈ U, ∀ y ∈ U, ∀ k, 1 ≤ k → k ≤ n → R k x y → R k (f x) (f y)

/-- `f` is a pointwise minimal covering. -/
def AMin (R : Rows) (n : ℕ) (U : Finset O) (f : O → O) : Prop :=
  ACov R n U f ∧ ∀ g, ACov R n U g → (∀ x ∈ U, g x ≤ f x) → ∀ x ∈ U, f x ≤ g x

theorem exists_min_below (hf : ACov R n U f) : ∃ g, AMin R n U g ∧ ∀ x ∈ U, g x ≤ f x := by
  let A : Set (U → O) := {u | ∃ g : O → O, ACov R n U g ∧ (∀ x ∈ U, g x ≤ f x) ∧ u = fun x => g x.1}
  haveI : WellFoundedLT (U → O) := WellQuasiOrderedLE.to_wellFoundedLT
  obtain ⟨u, ⟨g, hg, le, rfl⟩, hmin⟩ := wellFounded_lt.has_min A ⟨_, f, hf, fun _ _ => le_rfl, rfl⟩
  refine ⟨g, ⟨hg, fun h hh hl x hx => ?_⟩, le⟩
  by_contra no
  refine hmin (fun x => h x.1) ⟨h, hh, fun x hx => (hl x hx).trans (le x hx), rfl⟩ ?_
  exact Pi.lt_def.2 ⟨fun y => hl y y.2, ⟨x, hx⟩, not_le.1 no⟩

section Frame

variable {ι : Type} [LinearOrder ι]

/-- `η` lists `U`, and `tm i` is the list of the terms of `η i`. -/
structure Frame (U : Finset O) (η : ι → O) (tm : ι → List ι) : Prop where
  inc : StrictMono η
  rng : ∀ x, x ∈ U ↔ ∃ i, η i = x
  cl : AddClosed (U : Set O)
  ind : ∀ i, ∀ s ∈ tm i, Ind (η s)
  srt : ∀ i, (tm i).Pairwise (· ≥ ·)
  sum : ∀ i, ((tm i).map η).sum = η i

/-- The extension of `g` by sums. -/
def hat (tm : ι → List ι) (g : ι → O) (i : ι) : O := ((tm i).map g).sum

variable {η : ι → O} {tm : ι → List ι} {g g' : ι → O}

theorem exists_frame (hU : AddClosed (U : Set O)) (inc : StrictMono η) (rng : ∀ x, x ∈ U ↔ ∃ i, η i = x) :
    ∃ tm : ι → List ι, Frame U η tm := by
  have ab : Ab (fun i => Ind (η i)) η := fun i hi => ⟨pos_iff_ne_zero.2 hi.1, fun j hj ij => hj.absorb (inc ij)⟩
  have key : ∀ x ∈ U, ∃ L : List ι, (∀ s ∈ L, Ind (η s)) ∧ (L.map η).sum = x := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro hx
      by_cases h0 : x = 0
      · exact ⟨[], by simp, by simp [h0]⟩
      by_cases hi : Ind x
      · obtain ⟨i, rfl⟩ := (rng x).1 hx
        exact ⟨[i], by simpa using hi, by simp⟩
      have : ∃ a b, a < x ∧ b < x ∧ a + b = x := by
        by_contra no
        push Not at no
        exact hi ⟨h0, isPrincipal_add_iff_add_lt_ne_self.2 fun a ha b hb => no a b ha hb⟩
      obtain ⟨a, ha, b, hb, l1, l2, e⟩ := hU x hx this
      obtain ⟨L, h1, h2⟩ := ih a l1 ha
      obtain ⟨M, h3, h4⟩ := ih b l2 hb
      exact ⟨L ++ M, fun s hs => (List.mem_append.1 hs).elim (h1 s) (h3 s), by simp [h2, h4, e]⟩
  have : ∀ i, ∃ L : List ι, (∀ s ∈ L, Ind (η s)) ∧ L.Pairwise (· ≥ ·) ∧ (L.map η).sum = η i := fun i => by
    obtain ⟨L, h1, h2⟩ := key (η i) ((rng _).2 ⟨i, rfl⟩)
    obtain ⟨M, h3, h4, h5⟩ := norm _ L h1
    exact ⟨M, fun s hs => h1 s (h4 s hs), h3, (h5 η ab).symm.trans h2⟩
  choose tm h1 h2 h3 using this
  exact ⟨tm, ⟨inc, rng, hU, h1, h2, h3⟩⟩

namespace Frame

variable (F : Frame U η tm)

include F

lemma ab : Ab (fun i => Ind (η i)) η :=
  fun i hi => ⟨pos_iff_ne_zero.2 hi.1, fun j hj ij => hj.absorb (F.inc ij)⟩

/-- The extension keeps the order. `D` contains the terms. -/
lemma hat_lt {D : ι → Prop} (hD : ∀ i, D i → Ind (η i)) (h : Ab D g) {i x : ι} (hi : ∀ s ∈ tm i, D s) (hx : ∀ s ∈ tm x, D s)
    (ix : i < x) : hat tm g i < hat tm g x := by
  have l := F.inc ix
  rw [← F.sum i, ← F.sum x] at l
  rcases tri D _ _ (F.srt i) (F.srt x) hi hx with e | e | e
  · rw [e] at l; exact absurd l (lt_irrefl _)
  · exact e g h
  · exact absurd l (e η (F.ab.mono hD)).not_gt

lemma tm_ind {i : ι} (hi : Ind (η i)) : tm i = [i] := by
  rcases tri (fun i => Ind (η i)) _ _ (F.srt i) (List.pairwise_singleton _ i) (F.ind i) (by simpa using hi) with e | e | e
  · exact e
  · have := e η F.ab; rw [F.sum] at this; simp at this
  · have := e η F.ab; rw [F.sum] at this; simp at this

lemma hat_ind {i : ι} (hi : Ind (η i)) (g : ι → O) : hat tm g i = g i := by simp [hat, F.tm_ind hi]

lemma tm_le {i s : ι} (hs : s ∈ tm i) : s ≤ i := by
  refine F.inc.le_iff_le.1 ?_
  rw [← F.sum i]
  generalize tm i = L at hs
  induction L with
  | nil => simp at hs
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hs with rfl | h
    · exact le_self_add
    · exact (ih h).trans le_add_self

lemma hat_add (h : Ab (fun i => Ind (η i)) g) {i j l : ι} (e : η i + η j = η l) : hat tm g i + hat tm g j = hat tm g l := by
  have hd : ∀ s ∈ tm i ++ tm j, Ind (η s) := fun s hs => (List.mem_append.1 hs).elim (F.ind i s) (F.ind j s)
  obtain ⟨M, h1, h2, h3⟩ := norm _ _ hd
  have e1 : ∀ g : ι → O, hat tm g i + hat tm g j = ((tm i ++ tm j).map g).sum := fun g => by simp [hat]
  have e2 : (M.map η).sum = ((tm l).map η).sum := by
    rw [← h3 η F.ab, ← e1 η, F.sum l, ← e, ← F.sum i, ← F.sum j]; rfl
  rw [e1, h3 g h]
  rcases tri (fun i => Ind (η i)) M (tm l) h1 (F.srt l) (fun s hs => hd s (h2 s hs)) (F.ind l) with e | e | e
  · rw [e]; rfl
  · exact absurd e2 (e η F.ab).ne
  · exact absurd e2 (e η F.ab).ne'

lemma mem (i : ι) : η i ∈ U := (F.rng _).2 ⟨i, rfl⟩

lemma cov_ab (c : ACov R n U f) : Ab (fun i => Ind (η i)) fun i => f (η i) := fun i hi =>
  ⟨pos_iff_ne_zero.2 (c.ind _ (F.mem i) hi).1, fun j hj ij => (c.ind _ (F.mem j) hj).absorb (c.mono _ (F.mem i) _ (F.mem j) (F.inc ij))⟩

/-- An additive covering is the extension of its values on the indecomposable points. -/
lemma cov_eq (c : ACov R n U f) (i : ι) : f (η i) = hat tm (fun i => f (η i)) i := by
  suffices ∀ x, ∀ i, η i = x → f (η i) = hat tm (fun i => f (η i)) i from this _ i rfl
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rintro i rfl
    by_cases h0 : η i = 0
    · have : tm i = [] := by
        by_contra ne
        have := F.ab.pos (F.ind i) ne
        rw [F.sum, h0] at this; exact this.false
      rw [h0, c.zero (h0 ▸ F.mem i), hat, this]; simp
    by_cases hi : Ind (η i)
    · rw [F.hat_ind hi]
    have : ∃ a b, a < η i ∧ b < η i ∧ a + b = η i := by
      by_contra no
      push Not at no
      exact hi ⟨h0, isPrincipal_add_iff_add_lt_ne_self.2 fun a ha b hb => no a b ha hb⟩
    obtain ⟨a, ha, b, hb, l1, l2, e⟩ := F.cl _ (F.mem i) this
    obtain ⟨j, rfl⟩ := (F.rng a).1 ha
    obtain ⟨l, rfl⟩ := (F.rng b).1 hb
    rw [← F.hat_add (F.cov_ab c) e, ← ih _ l1 j rfl, ← ih _ l2 l rfl]
    exact (c.add _ ha _ hb _ (F.mem i) e).symm

/-- **Putting a covering together.** `G` gives new places to the indecomposable points, none higher and one lower. Then `f`
is not minimal, if the rows are kept (1) from the points that moved, to all points, also sums, and (2) from the others in
the rows `k ≥ 2`, to the points that moved. Row one from a point that has not moved is kept by itself. -/
theorem glue (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) (m : AMin R n U f) (G : ι → O) (hG : Ab (fun i => Ind (η i)) G)
    (le : ∀ i, Ind (η i) → G i ≤ f (η i)) (c : ι) (hc : Ind (η c)) (lt : G c < f (η c))
    (mv : ∀ i x, Ind (η i) → i < x → G i < f (η i) → ∀ k, 1 ≤ k → k ≤ n → R k (η i) (η x) → R k (G i) (hat tm G x))
    (fx : ∀ i x, Ind (η i) → Ind (η x) → i < x → G i = f (η i) → G x < f (η x) →
      ∀ k, 2 ≤ k → k ≤ n → R k (η i) (η x) → R k (G i) (G x)) : False := by
  have ci := m.1
  have hle : ∀ x, hat tm G x ≤ f (η x) := fun x => by
    rw [F.cov_eq ci x]; exact hat_le_hat fun s hs => le s (F.ind x s hs)
  have hlt : ∀ i x, Ind (η i) → i < x → G i < hat tm G x := fun i x hi ix => by
    have := F.hat_lt (fun _ h => h) hG (F.ind i) (F.ind x) ix
    rwa [F.hat_ind hi] at this
  have row : ∀ i x, i < x → ∀ k, 1 ≤ k → k ≤ n → R k (η i) (η x) → Ind (η i) ∧ (2 ≤ k → Ind (η x)) ∧
      R k (G i) (hat tm G x) := by
    intro i x ix k k1 kn r
    have hi : Ind (η i) := principal_of_row hR h1 (presented_row_down hR h1 kn k1 r) (F.inc ix)
    have hx : 2 ≤ k → Ind (η x) := fun k2 => ⟨(zero_le.trans_lt (F.inc ix)).ne', target_principal hR h1 k2 kn r (F.inc ix)⟩
    refine ⟨hi, hx, ?_⟩
    rcases (le i hi).lt_or_eq with l | e
    · exact mv i x hi ix l k k1 kn r
    have cv := ci.row _ (F.mem i) _ (F.mem x) k k1 kn r
    rcases k1.lt_or_eq with k2 | rfl
    · have hx := hx k2
      rw [F.hat_ind hx]
      rcases (le x hx).lt_or_eq with l | e'
      · exact fx i x hi hx ix e l k k2 kn r
      · rw [e, e']; exact cv
    · rw [e]; rw [← e] at cv ⊢
      exact rowOne_between hR h1 (hlt i x hi ix).le (hle x) cv
  let H : ι → O := fun i => lead (G i)
  have G0 : ∀ i, Ind (η i) → G i ≠ 0 := fun i hi => (hG i hi).1.ne'
  have hH : Ab (fun i => Ind (η i)) H := fun i hi => ⟨lead_pos _, fun j hj ij =>
    ind_lead.absorb ((lead_le (G0 i hi)).trans_lt (lt_lead (G0 j hj) ((hG i hi).2 j hj ij)))⟩
  have HG : ∀ x, hat tm H x ≤ hat tm G x := fun x => hat_le_hat fun s hs => lead_le (G0 s (F.ind x s hs))
  let g : O → O := fun x => if h : ∃ i, η i = x then hat tm H h.choose else x
  have eg : ∀ i, g (η i) = hat tm H i := fun i => by
    have h : ∃ j, η j = η i := ⟨i, rfl⟩
    simp only [g, h, dif_pos]
    exact congrArg (hat tm H) (F.inc.injective h.choose_spec)
  have Hlt : ∀ i x, i < x → hat tm H i < hat tm H x := fun i x ix => F.hat_lt (fun _ h => h) hH (F.ind i) (F.ind x) ix
  have cg : ACov R n U g := by
    refine ⟨?_, fun h0 => ?_, ?_, ?_, ?_⟩
    · intro x hx y hy xy
      obtain ⟨i, rfl⟩ := (F.rng x).1 hx
      obtain ⟨j, rfl⟩ := (F.rng y).1 hy
      rw [eg, eg]; exact Hlt i j (F.inc.lt_iff_lt.1 xy)
    · obtain ⟨i, hi⟩ := (F.rng 0).1 h0
      have : tm i = [] := by
        by_contra ne
        have := F.ab.pos (F.ind i) ne
        rw [F.sum, hi] at this; exact this.false
      rw [← hi, eg, hat, this]; simp [hi]
    · intro x hx y hy z hz e
      obtain ⟨i, rfl⟩ := (F.rng x).1 hx
      obtain ⟨j, rfl⟩ := (F.rng y).1 hy
      obtain ⟨l, rfl⟩ := (F.rng z).1 hz
      rw [eg, eg, eg]; exact F.hat_add hH e
    · intro x hx hi
      obtain ⟨i, rfl⟩ := (F.rng x).1 hx
      rw [eg, F.hat_ind hi]; exact ind_lead
    · intro x hx y hy k k1 kn r
      obtain ⟨i, rfl⟩ := (F.rng x).1 hx
      obtain ⟨j, rfl⟩ := (F.rng y).1 hy
      rw [eg, eg]
      rcases (F.inc.le_iff_le.1 (presented_row_le hR kn r)).eq_or_lt with rfl | ij
      · exact RnHardWall.rows_refl_of_allowed hR k1 kn _
      obtain ⟨hi, hj, r'⟩ := row i j ij k k1 kn r
      have l := hlt i j hi ij
      have pi := principal_of_row hR h1 (presented_row_down hR h1 kn k1 r') l
      have ei : hat tm H i = G i := (F.hat_ind hi H).trans (lead_of_principal pi.1 pi.2)
      have l' := Hlt i j ij
      rw [ei] at l' ⊢
      rcases k1.lt_or_eq with k2 | rfl
      · have e : hat tm G j = G j := F.hat_ind (hj k2) G
        have pj := target_principal hR h1 k2 kn r' l
        rw [F.hat_ind (hj k2)]; rw [e] at r' pj
        rwa [show H j = G j from lead_of_principal (G0 j (hj k2)) pj]
      · exact rowOne_between hR h1 l'.le (HG j) r'
  have := m.2 g cg (fun x hx => by
    obtain ⟨i, rfl⟩ := (F.rng x).1 hx
    rw [eg]; exact (HG i).trans (hle i)) _ (F.mem c)
  rw [eg, F.hat_ind hc] at this
  exact (this.trans (lead_le (G0 c hc))).not_gt lt

end Frame

end Frame

/-- `p` has row-two targets cofinally below the limit `L`: then `p ≤₂ L`. For every presentation. -/
theorem rowTwo_of_cofinal {A : ℕ → Prop} {ad : Bool} (hR : presents A ad R) (h2 : A 2) {p L : O} (pL : p < L)
    (h : ∀ y < L, ∃ z, y < z ∧ z < L ∧ R 2 p z) : R 2 p L := by
  have L0 : (0 : O) < L := (zero_le : (0 : O) ≤ p).trans_lt pL
  have bd {k : ℕ} (a : Fin k → O) (ha : ∀ i, a i < L) : ∃ z, z < L ∧ R 2 p z ∧ ∀ i, a i < z := by
    obtain ⟨z, h1, h2, h3⟩ := h (Finset.univ.sup a) ((Finset.sup_lt_iff L0).2 fun i _ => ha i)
    exact ⟨z, h2, h3, fun i => (Finset.le_sup (f := a) (Finset.mem_univ i)).trans_lt h1⟩
  refine (hR.2 2 (by decide) h2 p L).2 ⟨pL.le, fun bs hbs r q hq v hv => ?_⟩
  match bs with
  | [] => simp [sigma]
  | [k₁] =>
    constructor
    · rintro ⟨a, ha, s⟩
      exact ⟨a, fun i => (ha i).trans pL, s⟩
    · rintro ⟨a, ha, s⟩
      obtain ⟨z, -, r2, az⟩ := bd a ha
      exact (((hR.2 2 (by decide) h2 p z).1 r2).2 [k₁] hbs r q hq v hv).2 ⟨a, az, s⟩
  | [k₁, k₂] =>
    constructor
    · rintro ⟨a, ha, no⟩
      refine ⟨a, fun i => (ha i).trans pL, ?_⟩
      rintro ⟨b, hb, s⟩
      obtain ⟨z, -, r2, bz⟩ := bd b hb
      refine no ((((hR.2 2 (by decide) h2 p z).1 r2).2 [k₂] (by simp) (k₁ + r) q ?_ _ ?_).2 ⟨b, bz, s⟩)
      · have : [k₂].sum + (k₁ + r) = [k₁, k₂].sum + r := by simp; omega
        rw [this]; exact hq
      · intro i hi
        split
        · exact ha _
        · exact hv _ (by omega)
    · rintro ⟨a, ha, no⟩
      obtain ⟨z, zL, r2, az⟩ := bd a ha
      refine (((hR.2 2 (by decide) h2 p z).1 r2).2 [k₁, k₂] hbs r q hq v hv).2 ⟨a, az, ?_⟩
      rintro ⟨b, hb, s⟩
      exact no ⟨b, fun j => (hb j).trans zL, s⟩
  | _ :: _ :: _ :: _ => simp at hbs

end LogicUnity.CrossRepo.RoadWallsAddHat
