import LogicUnity.CrossRepo.GenLos

/-! Finite-support iterated ultrapowers along a well-ordered index set, with a normal measure
for each index.

`Q S L T b`: for `S i₁`-almost every `x₁`, …, for `S iₖ`-almost every `xₖ`, the sample point
`b` with the values `x₁, …, xₖ` at the coordinates `L = [i₁, …, iₖ]` lies in `T`.
`AE S T`: `T` contains a set with finite support that is large along the increasing list of
its support.  Sets with finite support are decided (`dich`) and countably many large sets have
a common point (`fusion`; the point is built by recursion along the index set).

`Ult S`: functions with finite support modulo equality on a large set, a well-order.
`pres S`: the presentation of `Ult S` as a reduced power, so that Łoś's theorem holds for it
for the image system with completion and for all first-order formulas (`GenLos.los'`,
`GenLos.los_fm`). -/

namespace LogicUnity.CrossRepo.MixedIter

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.TriplesMeasureSeeds (fodor bounded_const nonempty_of_normalMeasure)

set_option linter.unusedSectionVars false

universe u v

variable {Ω : Type u} [LinearOrder Ω] {I : Type v} [LinearOrder I]

section Quantifier

variable (S : I → NormalMeasure Ω)

/-- The iterated measure quantifier along a list of coordinates. -/
def Q : List I → Set (I → Ω) → (I → Ω) → Prop
  | [], T, b => b ∈ T
  | i :: L, T, b => {x | Q L T (Function.update b i x)} ∈ (S i).U

theorem Q_mono : ∀ (L : List I) {T T' : Set (I → Ω)}, T ⊆ T' → ∀ b, Q S L T b → Q S L T' b
  | [], _, _, sub, _, h => sub h
  | _ :: L, _, _, sub, _, h => Filter.mem_of_superset h fun _ hx => Q_mono L sub _ hx

theorem Q_inter : ∀ (L : List I) {T T' : Set (I → Ω)} (b : I → Ω),
    Q S L T b → Q S L T' b → Q S L (T ∩ T') b
  | [], _, _, _, h, h' => ⟨h, h'⟩
  | i :: L, _, _, _, h, h' =>
    Filter.mem_of_superset ((S i).U.inter_mem h h') fun _ hx => Q_inter L _ hx.1 hx.2

theorem Q_all : ∀ (L : List I) {T : Set (I → Ω)}, (∀ s, s ∈ T) → ∀ b, Q S L T b
  | [], _, h, b => h b
  | _ :: L, _, h, _ => Filter.mem_of_superset Filter.univ_mem fun _ _ => Q_all L h _

theorem Q_compl : ∀ (L : List I) (T : Set (I → Ω)) (b : I → Ω), Q S L Tᶜ b ↔ ¬ Q S L T b
  | [], _, _ => Iff.rfl
  | i :: L, T, b => by
    have e : {x | Q S L Tᶜ (Function.update b i x)} =
        {x | Q S L T (Function.update b i x)}ᶜ := by
      ext x
      exact Q_compl L T _
    change {x | Q S L Tᶜ (Function.update b i x)} ∈ (S i).U ↔
      ¬ {x | Q S L T (Function.update b i x)} ∈ (S i).U
    rw [e]
    exact Ultrafilter.compl_mem_iff_notMem

theorem Q_nonempty : ∀ (L : List I) {T : Set (I → Ω)} (b : I → Ω), Q S L T b → T.Nonempty
  | [], _, b, h => ⟨b, h⟩
  | i :: L, _, _, h => by
    obtain ⟨x, hx⟩ := (S i).U.nonempty_of_mem h
    exact Q_nonempty L _ hx

/-- The coordinates outside the list keep their values. -/
theorem Q_fix : ∀ (L : List I) (T : Set (I → Ω)) (b : I → Ω), Q S L T b →
    Q S L {s | s ∈ T ∧ ∀ j, j ∉ L → s j = b j} b
  | [], _, _, h => ⟨h, fun _ _ => rfl⟩
  | i :: L, T, b, h => by
    refine Filter.mem_of_superset h fun x hx => ?_
    refine Q_mono S L ?_ _ (Q_fix L T _ hx)
    rintro s ⟨hs, fx⟩
    refine ⟨hs, fun j hj => ?_⟩
    have hji : j ≠ i := fun e => hj (by simp [e])
    rw [fx j (fun m => hj (by simp [m])), Function.update_of_ne hji]

theorem Q_append : ∀ (L L' : List I) (T : Set (I → Ω)) (b : I → Ω),
    Q S (L ++ L') T b ↔ Q S L {s | Q S L' T s} b
  | [], _, _, _ => Iff.rfl
  | i :: L, L', T, b => by
    have es : {x | Q S (L ++ L') T (Function.update b i x)} =
        {x | Q S L {s | Q S L' T s} (Function.update b i x)} := by
      ext x
      exact Q_append L L' T _
    change {x | Q S (L ++ L') T (Function.update b i x)} ∈ (S i).U ↔
      {x | Q S L {s | Q S L' T s} (Function.update b i x)} ∈ (S i).U
    rw [es]

/-- `T` depends only on the coordinates in `F`. -/
def Sup (F : Finset I) (T : Set (I → Ω)) : Prop :=
  ∀ s s' : I → Ω, (∀ i ∈ F, s i = s' i) → s ∈ T → s' ∈ T

theorem Sup.compl {F : Finset I} {T : Set (I → Ω)} (h : Sup F T) : Sup F Tᶜ :=
  fun s s' a hs hs' => hs (h s' s (fun i hi => (a i hi).symm) hs')

theorem Sup.mono {F G : Finset I} {T : Set (I → Ω)} (h : Sup F T) (le : F ⊆ G) : Sup G T :=
  fun s s' a => h s s' fun i hi => a i (le hi)

theorem Sup.inter {F : Finset I} {T T' : Set (I → Ω)} (h : Sup F T) (h' : Sup F T') :
    Sup F (T ∩ T') := fun s s' a hs => ⟨h s s' a hs.1, h' s s' a hs.2⟩

theorem Q_cong {F : Finset I} {T : Set (I → Ω)} (hS : Sup F T) : ∀ (L : List I) (b b' : I → Ω),
    (∀ i ∈ F, i ∉ L → b i = b' i) → Q S L T b → Q S L T b'
  | [], b, b', a, h => hS b b' (fun i hi => a i hi (by simp)) h
  | j :: L, b, b', a, h => by
    refine Filter.mem_of_superset h fun x hx => ?_
    refine Q_cong hS L _ _ (fun i hi hiL => ?_) hx
    by_cases e : i = j
    · subst e
      simp
    · rw [Function.update_of_ne e, Function.update_of_ne e]
      exact a i hi (by simp [e, hiL])

theorem Q_dummy {F : Finset I} {T : Set (I → Ω)} (hS : Sup F T) {j : I} (hj : j ∉ F)
    (L : List I) (b : I → Ω) : Q S (j :: L) T b ↔ Q S L T b := by
  have ne : ∀ i ∈ F, i ≠ j := fun i hi e => hj (e ▸ hi)
  have key : ∀ x, Q S L T (Function.update b j x) ↔ Q S L T b := fun x =>
    ⟨Q_cong S hS L _ _ fun i hi _ => Function.update_of_ne (ne i hi) _ _,
     Q_cong S hS L _ _ fun i hi _ => (Function.update_of_ne (ne i hi) _ _).symm⟩
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (S j).U.nonempty_of_mem h
    exact (key x).mp hx
  · intro h
    exact Filter.mem_of_superset Filter.univ_mem fun x _ => (key x).mpr h

theorem Q_filter {F : Finset I} {T : Set (I → Ω)} (hS : Sup F T) : ∀ (L : List I) (b : I → Ω),
    Q S L T b ↔ Q S (L.filter (· ∈ F)) T b
  | [], _ => Iff.rfl
  | j :: L, b => by
    by_cases hj : j ∈ F
    · have e : (j :: L).filter (· ∈ F) = j :: L.filter (· ∈ F) := by simp [hj]
      rw [e]
      have es : {x | Q S L T (Function.update b j x)} =
          {x | Q S (L.filter (· ∈ F)) T (Function.update b j x)} := by
        ext x
        exact Q_filter hS L _
      change {x | Q S L T (Function.update b j x)} ∈ (S j).U ↔
        {x | Q S (L.filter (· ∈ F)) T (Function.update b j x)} ∈ (S j).U
      rw [es]
    · have e : (j :: L).filter (· ∈ F) = L.filter (· ∈ F) := by simp [hj]
      rw [e, Q_dummy S hS hj]
      exact Q_filter hS L b

/-! ### Increasing lists -/

/-- The increasing list of a finite set of coordinates. -/
def srt (F : Finset I) : List I := F.sort (· ≤ ·)

theorem mem_srt {F : Finset I} {i : I} : i ∈ srt F ↔ i ∈ F := Finset.mem_sort _

theorem srt_pairwise (F : Finset I) : (srt F).Pairwise (· < ·) := (Finset.sortedLT_sort F).pairwise

theorem srt_unique {L : List I} {F : Finset I} (pw : L.Pairwise (· < ·))
    (mem : ∀ i, i ∈ L ↔ i ∈ F) : L = srt F :=
  pw.eq_of_mem_iff (srt_pairwise F) fun i => (mem i).trans mem_srt.symm

theorem srt_filter {F G : Finset I} (sub : F ⊆ G) : (srt G).filter (· ∈ F) = srt F :=
  srt_unique ((srt_pairwise G).filter _) fun i => by
    simp only [List.mem_filter, mem_srt, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨sub h, h⟩⟩

theorem filter_ge_cons : ∀ {L : List I}, L.Pairwise (· < ·) → ∀ {i : I}, i ∈ L →
    L.filter (i ≤ ·) = i :: L.filter (i < ·)
  | [], _, _, hi => by simp at hi
  | a :: L, pw, i, hi => by
    obtain ⟨ha, pw'⟩ := List.pairwise_cons.mp pw
    by_cases e : i = a
    · subst e
      rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_neg (by simp)]
      congr 1
      rw [List.filter_eq_self.mpr (fun x hx => by simpa using (ha x hx).le),
        List.filter_eq_self.mpr (fun x hx => by simpa using ha x hx)]
    · have hiL : i ∈ L := by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd h e
        · exact h
      have ai : a < i := ha i hiL
      rw [List.filter_cons_of_neg (by simpa using ai),
        List.filter_cons_of_neg (by simpa using ai.le)]
      exact filter_ge_cons pw' hiL

/-! ### Large sets of sample points -/

/-- `T` contains a set with finite support that is large along its support. -/
def AE (T : Set (I → Ω)) : Prop :=
  ∃ (F : Finset I) (T' : Set (I → Ω)), T' ⊆ T ∧ Sup F T' ∧ ∀ b, Q S (srt F) T' b

theorem raise {F G : Finset I} {T : Set (I → Ω)} (hS : Sup F T) (sub : F ⊆ G)
    (h : ∀ b, Q S (srt F) T b) : ∀ b, Q S (srt G) T b := by
  intro b
  rw [Q_filter S hS, srt_filter sub]
  exact h b

end Quantifier

section Large

variable {S : I → NormalMeasure Ω}

theorem AE.mono {T T' : Set (I → Ω)} (h : AE S T) (sub : T ⊆ T') : AE S T' := by
  obtain ⟨F, T0, s0, hS, hQ⟩ := h
  exact ⟨F, T0, s0.trans sub, hS, hQ⟩

theorem AE.inter {T T' : Set (I → Ω)} (h : AE S T) (h' : AE S T') : AE S (T ∩ T') := by
  classical
  obtain ⟨F, T0, s0, hS, hQ⟩ := h
  obtain ⟨F', T0', s0', hS', hQ'⟩ := h'
  refine ⟨F ∪ F', T0 ∩ T0', Set.inter_subset_inter s0 s0',
    (hS.mono Finset.subset_union_left).inter (hS'.mono Finset.subset_union_right), fun b => ?_⟩
  exact Q_inter S _ b (raise S hS Finset.subset_union_left hQ b)
    (raise S hS' Finset.subset_union_right hQ' b)

theorem ae_of_sup {F : Finset I} {T : Set (I → Ω)} (hS : Sup F T)
    (h : ∀ b, Q S (srt F) T b) : AE S T := ⟨F, T, subset_rfl, hS, h⟩

theorem AE.at {F : Finset I} {T : Set (I → Ω)} (h : AE S T) (hS : Sup F T) :
    ∀ b, Q S (srt F) T b := by
  classical
  intro b
  obtain ⟨F0, T0, s0, hS0, hQ0⟩ := h
  have big := Q_mono S _ s0 b (raise S hS0 (Finset.subset_union_right (s₁ := F)) hQ0 b)
  rw [Q_filter S hS, srt_filter Finset.subset_union_left] at big
  exact big

variable (S)

theorem ae_univ : AE S (Set.univ : Set (I → Ω)) :=
  ⟨∅, Set.univ, subset_rfl, fun _ _ _ _ => trivial, fun _ => Q_all S _ (fun _ => trivial) _⟩

theorem ae_of_forall {T : Set (I → Ω)} (h : ∀ s, s ∈ T) : AE S T :=
  (ae_univ S).mono fun s _ => h s

/-- **A set with finite support is decided.** -/
theorem dich {F : Finset I} {T : Set (I → Ω)} (hS : Sup F T) : AE S T ∨ AE S Tᶜ := by
  by_cases h : ∀ b, Q S (srt F) T b
  · exact Or.inl (ae_of_sup hS h)
  · right
    obtain ⟨b, hb⟩ := not_forall.mp h
    refine ae_of_sup hS.compl fun b' => ?_
    exact Q_cong S hS.compl _ b b' (fun i hi hn => absurd (mem_srt.mpr hi) hn)
      ((Q_compl S _ _ _).mpr hb)

theorem AE.nonempty {T : Set (I → Ω)} (h : AE S T) (b : I → Ω) : T.Nonempty := by
  obtain ⟨F, T0, s0, -, hQ⟩ := h
  obtain ⟨s, hs⟩ := Q_nonempty S _ b (hQ b)
  exact ⟨s, s0 hs⟩

end Large

/-! ### A common point of countably many large sets -/

section Fusion

variable (S : I → NormalMeasure Ω) [WellFoundedLT I]

/-- A default value for each coordinate. -/
noncomputable def dflt (i : I) : Ω := Classical.choice (nonempty_of_normalMeasure (S i))

/-- The sample point built below `i`. -/
noncomputable def baseAt (i : I) (prev : (j : I) → j < i → Ω) : I → Ω :=
  fun j => if h : j < i then prev j h else dflt S j

open Classical in
noncomputable def pickAt (F : ℕ → Finset I) (T : ℕ → Set (I → Ω)) (i : I)
    (prev : (j : I) → j < i → Ω) : Ω :=
  if h : (⋂ k, {x | Q S ((srt (F k)).filter (i < ·)) (T k)
      (Function.update (baseAt S i prev) i x)}).Nonempty then h.choose else dflt S i

noncomputable def fus (F : ℕ → Finset I) (T : ℕ → Set (I → Ω)) : I → Ω :=
  WellFounded.fix (C := fun _ => Ω) wellFounded_lt (pickAt S F T)

theorem fus_eq (F : ℕ → Finset I) (T : ℕ → Set (I → Ω)) (i : I) :
    fus S F T i = pickAt S F T i (fun j _ => fus S F T j) := WellFounded.fix_eq _ _ _

theorem fusion_aux (F : ℕ → Finset I) (T : ℕ → Set (I → Ω)) (hS : ∀ k, Sup (F k) (T k))
    (hQ : ∀ k b, Q S (srt (F k)) (T k) b) (i : I) :
    ∀ k, Q S ((srt (F k)).filter (i < ·)) (T k)
      (fun j => if j ≤ i then fus S F T j else dflt S j) := by
  classical
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let bi : I → Ω := baseAt S i (fun j _ => fus S F T j)
    have step : ∀ k, {x | Q S ((srt (F k)).filter (i < ·)) (T k) (Function.update bi i x)} ∈
        (S i).U := by
      intro k
      have P : Q S ((srt (F k)).filter (i ≤ ·)) (T k) bi := by
        by_cases hex : ∃ j ∈ F k, j < i
        · let G := (F k).filter (· < i)
          have Gne : G.Nonempty := by
            obtain ⟨j, hj, hji⟩ := hex
            exact ⟨j, Finset.mem_filter.mpr ⟨hj, hji⟩⟩
          let m := G.max' Gne
          have mi : m < i := (Finset.mem_filter.mp (Finset.max'_mem G Gne)).2
          have le_m : ∀ x ∈ F k, x < i → x ≤ m := fun x hx hxi =>
            Finset.le_max' G x (Finset.mem_filter.mpr ⟨hx, hxi⟩)
          have el : (srt (F k)).filter (m < ·) = (srt (F k)).filter (i ≤ ·) := by
            apply List.filter_congr
            intro x hx
            have hxF := mem_srt.mp hx
            rw [decide_eq_decide]
            constructor
            · intro h
              by_contra n
              exact absurd (le_m x hxF (not_le.mp n)) (not_le.mpr h)
            · intro h
              exact mi.trans_le h
          rw [← el]
          refine Q_cong S (hS k) _ _ _ (fun x hx hn => ?_) (ih m mi k)
          have hxi : x < i := by
            by_contra n
            exact hn (List.mem_filter.mpr ⟨mem_srt.mpr hx, by simpa using mi.trans_le (not_lt.mp n)⟩)
          have hxm := le_m x hx hxi
          simp only [bi, baseAt, if_pos hxm, dif_pos hxi]
        · have el : (srt (F k)).filter (i ≤ ·) = srt (F k) := by
            apply List.filter_eq_self.mpr
            intro x hx
            simpa using not_lt.mp fun h => hex ⟨x, mem_srt.mp hx, h⟩
          rw [el]
          exact hQ k bi
      by_cases hi : i ∈ F k
      · rw [filter_ge_cons (srt_pairwise (F k)) (mem_srt.mpr hi)] at P
        exact P
      · have el : (srt (F k)).filter (i ≤ ·) = (srt (F k)).filter (i < ·) := by
          apply List.filter_congr
          intro x hx
          have ne : i ≠ x := fun e => hi (e ▸ mem_srt.mp hx)
          rw [decide_eq_decide]
          exact ⟨fun h => lt_of_le_of_ne h ne, le_of_lt⟩
        rw [el] at P
        refine Filter.mem_of_superset Filter.univ_mem fun x _ => ?_
        exact Q_cong S (hS k) _ _ _
          (fun j hj _ => (Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _).symm) P
    have ne := (S i).U.nonempty_of_mem ((S i).countable _ step)
    have si : fus S F T i = ne.choose := by
      rw [fus_eq]
      unfold pickAt
      exact dif_pos ne
    have ci : (fun j => if j ≤ i then fus S F T j else dflt S j) =
        Function.update bi i (fus S F T i) := by
      funext j
      by_cases e : j = i
      · subst e
        simp
      · rw [Function.update_of_ne e]
        by_cases h : j < i
        · simp [bi, baseAt, h, h.le]
        · have nle : ¬ j ≤ i := fun le => h (lt_of_le_of_ne le e)
          simp [bi, baseAt, h, nle]
    intro k
    rw [ci, si]
    exact Set.mem_iInter.mp ne.choose_spec k

/-- **Countably many large sets have a common point.** -/
theorem fusion (T : ℕ → Set (I → Ω)) (h : ∀ k, AE S (T k)) : ∃ s, ∀ k, s ∈ T k := by
  classical
  choose F T' sub hS hQ using h
  refine ⟨fus S F T', fun k => sub k ?_⟩
  by_cases hne : (F k).Nonempty
  · have h1 := fusion_aux S F T' hS hQ ((F k).max' hne) k
    have el : (srt (F k)).filter ((F k).max' hne < ·) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      rw [decide_eq_true_eq]
      exact not_lt.mpr (Finset.le_max' (F k) x (mem_srt.mp hx))
    rw [el] at h1
    exact hS k _ _ (fun i hi => if_pos (Finset.le_max' (F k) i hi)) h1
  · have h1 := hQ k (fus S F T')
    have e : srt (F k) = [] := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp [srt]
    rw [e] at h1
    exact h1

end Fusion

end LogicUnity.CrossRepo.MixedIter
