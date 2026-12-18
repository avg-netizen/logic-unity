import LogicUnity.CrossRepo.FactLogic

/-! Łoś's theorem for the reflection clause over an abstract ultrapower.

`Pres Ω X D P`: `P` is presented as a reduced power of `Ω`.  `X` is the set of sample points,
`AE` is the family of large sets of sample points, `val p s` is the value of `p` at `s`, and
every element and every function used to build an element depends on a finite part of the
sample point, measured by a support in `D`.  The fields are the properties used by the proof of
A-R1525: large sets are closed under supersets and finite intersections, a set with a support
is decided, countably many large sets have a common point, order and equality of elements are
decided on a large set, and every function with a support is the value of an element.

Under these fields the reflection clause transfers (`refl_up`, `refl_down`), with the proofs of
`CompletionLosRefl`. -/

namespace LogicUnity.CrossRepo.GenLos

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.CompletionLos (Keeps Place answer_iff kList_map fList_map Resp pick
  pick_spec bad bad_spec)

set_option linter.unusedSectionVars false

universe u v w x

structure Pres (Ω : Type u) [LinearOrder Ω] (X : Type v) (D : Type w) [SemilatticeSup D]
    [OrderBot D] (P : Type x) [LinearOrder P] where
  Agr : D → X → X → Prop
  agr_mono : ∀ {d d' : D} {s s' : X}, d ≤ d' → Agr d' s s' → Agr d s s'
  agr_symm : ∀ {d : D} {s s' : X}, Agr d s s' → Agr d s' s
  AE : Set X → Prop
  ae_mono : ∀ {T T' : Set X}, AE T → T ⊆ T' → AE T'
  ae_inter : ∀ {T T' : Set X}, AE T → AE T' → AE (T ∩ T')
  ae_univ : AE Set.univ
  dich : ∀ {d : D} {T : Set X}, (∀ s s', Agr d s s' → s ∈ T → s' ∈ T) → AE T ∨ AE Tᶜ
  fusion : ∀ T : ℕ → Set X, (∀ k, AE (T k)) → ∃ s, ∀ k, s ∈ T k
  val : P → X → Ω
  sup : P → D
  val_congr : ∀ (p : P) {s s' : X}, Agr (sup p) s s' → val p s = val p s'
  lt_iff_ae : ∀ p q : P, p < q ↔ AE {s | val p s < val q s}
  eq_iff_ae : ∀ p q : P, p = q ↔ AE {s | val p s = val q s}
  ofFn : D → (X → Ω) → P
  val_ofFn : ∀ {d : D} {g : X → Ω}, (∀ s s', Agr d s s' → g s = g s') →
    AE {s | val (ofFn d g) s = g s}
  ne : Nonempty Ω

variable {Ω : Type u} [LinearOrder Ω] {X : Type v} {D : Type w} [SemilatticeSup D] [OrderBot D]
  {P : Type x} [LinearOrder P]

theorem Pres.AE.mono {E : Pres Ω X D P} {T T' : Set X} (h : E.AE T) (sub : T ⊆ T') : E.AE T' :=
  E.ae_mono h sub

theorem Pres.AE.inter {E : Pres Ω X D P} {T T' : Set X} (h : E.AE T) (h' : E.AE T') :
    E.AE (T ∩ T') := E.ae_inter h h'

theorem Pres.AE.nonempty {E : Pres Ω X D P} {T : Set X} (h : E.AE T) : T.Nonempty := by
  obtain ⟨s, hs⟩ := E.fusion (fun _ => T) fun _ => h
  exact ⟨s, hs 0⟩

theorem Pres.AE.not_compl {E : Pres Ω X D P} {T : Set X} (h : E.AE T) (h' : E.AE Tᶜ) : False := by
  obtain ⟨s, hs, hs'⟩ := (h.inter h').nonempty
  exact hs' hs

variable (E : Pres Ω X D P)

/-- `T` depends only on the part `d` of the sample point. -/
def Pres.Supp (d : D) (T : Set X) : Prop := ∀ s s' : X, E.Agr d s s' → s ∈ T → s' ∈ T

theorem Pres.ae_of_forall {T : Set X} (h : ∀ s, s ∈ T) : E.AE T :=
  E.ae_mono E.ae_univ fun s _ => h s

theorem Pres.supp_dich {d : D} {T : Set X} (hS : E.Supp d T) : E.AE T ∨ E.AE Tᶜ := E.dich hS

theorem Pres.ae_of_not {d : D} {T : Set X} (hS : E.Supp d T) (h : ¬ E.AE Tᶜ) : E.AE T := by
  rcases E.supp_dich hS with a | a
  · exact a
  · exact absurd a h

theorem Pres.ae_list {ι : Type*} (L : List ι) (T : ι → Set X) (h : ∀ i ∈ L, E.AE (T i)) :
    E.AE {s | ∀ i ∈ L, s ∈ T i} := by
  induction L with
  | nil => exact E.ae_of_forall fun s i hi => by simp at hi
  | cons a L ih =>
    refine ((h a (by simp)).inter (ih fun i hi => h i (by simp [hi]))).mono ?_
    rintro s ⟨h1, h2⟩ i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h1
    · exact h2 i hi

/-- A function to `ℕ` with a support is constant on a large set. -/
theorem Pres.ae_nat_const {d : D} (g : X → ℕ) (hg : ∀ s s' : X, E.Agr d s s' → g s = g s') :
    ∃ n, E.AE {s | g s = n} := by
  by_contra no
  have all : ∀ n, E.AE {s | g s = n}ᶜ := by
    intro n
    rcases E.supp_dich (d := d) (T := {s | g s = n})
      (fun s s' a (e : g s = n) => show g s' = n from (hg s s' a) ▸ e) with a | a
    · exact absurd ⟨n, a⟩ no
    · exact a
  obtain ⟨s, hs⟩ := E.fusion _ all
  exact hs (g s) rfl

theorem Pres.fusion' {ι : Type*} [Countable ι] [Nonempty ι] (T : ι → Set X)
    (h : ∀ k, E.AE (T k)) : ∃ s, ∀ k, s ∈ T k := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  obtain ⟨s, hs⟩ := E.fusion (fun k => T (e k)) fun k => h (e k)
  exact ⟨s, fun k => by obtain ⟨j, rfl⟩ := he k; exact hs j⟩

theorem Pres.pair_ae (p q : P) : E.AE {s | p < q ↔ E.val p s < E.val q s} := by
  rcases lt_trichotomy p q with h | h | h
  · exact ((E.lt_iff_ae p q).mp h).mono fun s hs => ⟨fun _ => hs, fun _ => h⟩
  · exact ((E.eq_iff_ae p q).mp h).mono fun s (hs : E.val p s = E.val q s) =>
      ⟨fun l => absurd h l.ne, fun l => absurd hs l.ne⟩
  · exact ((E.lt_iff_ae q p).mp h).mono fun s (hs : E.val q s < E.val p s) =>
      ⟨fun l => absurd l (lt_asymm h), fun l => absurd l (lt_asymm hs)⟩

/-- **Almost every sample point keeps the order of a finite list of elements.** -/
theorem Pres.mono_ae (A : List P) : E.AE {s | Keeps A (E.val · s)} :=
  E.ae_list A _ fun p _ => E.ae_list A (fun q => {s | p < q ↔ E.val p s < E.val q s})
    fun q _ => E.pair_ae p q

/-- A support for all members of a list. -/
def Pres.ar (A : List P) : D := A.foldr (fun p n => E.sup p ⊔ n) ⊥

theorem Pres.le_ar {A : List P} {p : P} (h : p ∈ A) : E.sup p ≤ E.ar A := by
  induction A with
  | nil => simp at h
  | cons a A ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_sup_left
    · exact (ih h).trans le_sup_right

theorem Pres.val_supp {A : List P} {N : D} (hN : E.ar A ≤ N) {s s' : X}
    (a : E.Agr N s s') {p : P} (hp : p ∈ A) : E.val p s = E.val p s' :=
  E.val_congr p (E.agr_mono ((E.le_ar hp).trans hN) a)

theorem Pres.map_supp {A : List P} {N : D} (hN : E.ar A ≤ N) {s s' : X}
    (a : E.Agr N s s') : A.map (E.val · s) = A.map (E.val · s') :=
  List.map_congr_left fun _ hp => E.val_supp hN a hp

structure LowLos (E : Pres Ω X D P) (Low : Data P) (Low' : X → Data Ω) :
    Prop where
  iff : ∀ ys m, Low ys m ↔ E.AE {s | Low' s (ys.map (E.val · s)) m}
  supp : ∃ N₀, ∀ s s' : X, E.Agr N₀ s s' → Low' s = Low' s'

theorem lowSupp {Low' : X → Data Ω} {N₀ : D}
    (hN₀ : ∀ s s' : X, E.Agr N₀ s s' → Low' s = Low' s')
    (ys : List (P)) (m : ℕ) :
    E.Supp (N₀ ⊔ (E.ar ys)) {s | Low' s (ys.map (E.val · s)) m} := by
  intro s s' a hs
  change Low' s' (ys.map (E.val · s')) m
  rw [← hN₀ s s' (E.agr_mono le_sup_left a),
    ← E.map_supp (le_sup_right : E.ar ys ≤ N₀ ⊔ E.ar ys) a]
  exact hs

/-- **Pointwise reflection almost everywhere gives reflection in the ultrapower.** -/
theorem refl_up {Low : Data (P)} {Low' : X → Data Ω} (H : LowLos E Low Low')
    {xs : List (P)} {c : P} {l : ℕ}
    (h : E.AE {s | Refl (Low' s) (xs.map (E.val · s)) (E.val c s) l}) : Refl Low xs c l := by
  classical
  intro F lt
  obtain ⟨d⟩ := E.ne
  obtain ⟨N₀, hN₀⟩ := H.supp
  let A : List (P) := c :: (xs ++ F.toList)
  let N₁ := N₀ ⊔ (E.ar A)
  let G : X → Ω → Ω := fun s =>
    pick (Low' s) (xs.map (E.val · s)) (E.val c s) l (F.image (E.val · s))
  have memA_c : c ∈ A := by simp [A]
  have memA_x : ∀ x ∈ xs, x ∈ A := fun x hx => by simp [A, hx]
  have memA_F : ∀ x ∈ F, x ∈ A := fun x hx => by simp [A, hx]
  have vs : ∀ {s s' : X}, E.Agr N₁ s s' → ∀ p ∈ A, E.val p s = E.val p s' :=
    fun a p hp => E.val_supp (le_sup_right : E.ar A ≤ N₀ ⊔ E.ar A) a hp
  have Gs : ∀ s s' : X, E.Agr N₁ s s' → G s = G s' := by
    intro s s' a
    have e1 : Low' s = Low' s' := hN₀ s s' (E.agr_mono le_sup_left a)
    have e2 : xs.map (E.val · s) = xs.map (E.val · s') :=
      List.map_congr_left fun x hx => vs a x (memA_x x hx)
    have e3 : E.val c s = E.val c s' := vs a c memA_c
    have e4 : F.image (E.val · s) = F.image (E.val · s') :=
      Finset.image_congr fun x hx => vs a x (memA_F x hx)
    simp only [G, e1, e2, e3, e4]
  let hU : P → P := fun p =>
    if p ∈ F then E.ofFn N₁ (fun s => G s (E.val p s)) else p
  have hUval : ∀ p ∈ F, E.AE {s | E.val (hU p) s = G s (E.val p s)} := by
    intro p hp
    have e : hU p = E.ofFn N₁ (fun s => G s (E.val p s)) := if_pos hp
    rw [e]
    exact E.val_ofFn fun s s' a => by rw [Gs s s' a, vs a p (memA_F p hp)]
  have good : E.AE {s | Refl (Low' s) (xs.map (E.val · s)) (E.val c s) l ∧ Keeps A (E.val · s) ∧
      ∀ p ∈ F.toList, E.val (hU p) s = G s (E.val p s)} := by
    refine (h.inter ((E.mono_ae A).inter (E.ae_list F.toList
      (fun p => {s | E.val (hU p) s = G s (E.val p s)})
      fun p hp => hUval p (Finset.mem_toList.mp hp)))).mono ?_
    rintro s ⟨a, b, c⟩
    exact ⟨a, b, c⟩
  have resp : ∀ s, Refl (Low' s) (xs.map (E.val · s)) (E.val c s) l → Keeps A (E.val · s) →
      Resp (Low' s) (xs.map (E.val · s)) (E.val c s) l (F.image (E.val · s)) (G s) := by
    intro s r k
    apply pick_spec
    apply r
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact (k p (memA_F p hp) c memA_c).mp (lt p hp)
  refine ⟨hU, ?_, ?_, ?_, ?_⟩
  · intro y hy z hz yz
    refine (E.lt_iff_ae _ _).mpr (good.mono ?_)
    rintro s ⟨r, k, e⟩
    change E.val (hU y) s < E.val (hU z) s
    rw [e y (Finset.mem_toList.mpr hy), e z (Finset.mem_toList.mpr hz)]
    exact (resp s r k).1 _ (Finset.mem_image_of_mem _ hy) _ (Finset.mem_image_of_mem _ hz)
      ((k y (memA_F y hy) z (memA_F z hz)).mp yz)
  · intro y hy below
    refine (E.eq_iff_ae _ _).mpr (good.mono ?_)
    rintro s ⟨r, k, e⟩
    change E.val (hU y) s = E.val y s
    rw [e y (Finset.mem_toList.mpr hy)]
    refine (resp s r k).2.1 _ (Finset.mem_image_of_mem _ hy) ?_
    intro z' hz'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz'
    exact (k y (memA_F y hy) z (memA_x z hz)).mp (below z hz)
  · intro i a b ha hb bF
    refine (E.eq_iff_ae _ _).mpr (good.mono ?_)
    rintro s ⟨r, k, e⟩
    change E.val (hU b) s = E.val a s
    rw [e b (Finset.mem_toList.mpr bF)]
    exact (resp s r k).2.2.1 i (E.val a s) (E.val b s) (by simp [ha]) (by simp [hb])
      (Finset.mem_image_of_mem _ bF)
  · intro ys m low sub
    refine (H.iff _ _).mpr ((((H.iff ys m).mp low).inter good).mono ?_)
    rintro s ⟨lo, r, k, e⟩
    have keep := (resp s r k).2.2.2 _ m lo (by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_image_of_mem _ (sub p hp))
    have el : (ys.map hU).map (E.val · s) = (ys.map (E.val · s)).map (G s) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p hp => e p (Finset.mem_toList.mpr (sub p hp))
    change Low' s ((ys.map hU).map (E.val · s)) m
    rw [el]
    exact keep

/-- **Reflection in the ultrapower gives pointwise reflection almost everywhere.** -/
theorem refl_down {Low : Data (P)} {Low' : X → Data Ω} (H : LowLos E Low Low')
    {xs : List (P)} {c : P} {l : ℕ} (h : Refl Low xs c l) :
    E.AE {s | Refl (Low' s) (xs.map (E.val · s)) (E.val c s) l} := by
  classical
  obtain ⟨d⟩ := E.ne
  obtain ⟨N₀, hN₀⟩ := H.supp
  let N₁ := N₀ ⊔ (E.ar (c :: xs))
  have eqs : ∀ s s' : X, E.Agr N₁ s s' →
      Low' s = Low' s' ∧ xs.map (E.val · s) = xs.map (E.val · s') ∧ E.val c s = E.val c s' := by
    intro s s' a
    refine ⟨hN₀ s s' (E.agr_mono le_sup_left a),
      List.map_congr_left fun x hx => E.val_supp (le_sup_right : E.ar (c :: xs) ≤ N₀ ⊔ E.ar (c :: xs)) a (by simp [hx]),
      E.val_supp (le_sup_right : E.ar (c :: xs) ≤ N₀ ⊔ E.ar (c :: xs)) a (by simp)⟩
  let B : X → Finset Ω := fun s => bad (Low' s) (xs.map (E.val · s)) (E.val c s) l
  have Bs : ∀ s s' : X, E.Agr N₁ s s' → B s = B s' := by
    intro s s' a
    obtain ⟨e1, e2, e3⟩ := eqs s s' a
    simp only [B, e1, e2, e3]
  have Ts : E.Supp N₁ {s | Refl (Low' s) (xs.map (E.val · s)) (E.val c s) l} := by
    intro s s' a hs
    obtain ⟨e1, e2, e3⟩ := eqs s s' a
    change Refl (Low' s') (xs.map (E.val · s')) (E.val c s') l
    rw [← e1, ← e2, ← e3]
    exact hs
  refine E.ae_of_not Ts fun hbad => ?_
  obtain ⟨n, hn⟩ := E.ae_nat_const (d := N₁) (fun s => (B s).card)
    fun s s' a => by rw [Bs s s' a]
  let e : ℕ → X → Ω := fun j s => ((B s).sort (· ≤ ·)).getD j d
  let p : ℕ → P := fun j => E.ofFn N₁ (e j)
  have pval : ∀ j, E.AE {s | E.val (p j) s = e j s} := fun j =>
    E.val_ofFn fun s s' a => by simp only [e, Bs s s' a]
  have memB : ∀ s, (B s).card = n → ∀ y, y ∈ B s ↔ ∃ j, j < n ∧ e j s = y := by
    intro s hc y
    have len : ((B s).sort (· ≤ ·)).length = n := by rw [Finset.length_sort]; exact hc
    rw [← Finset.mem_sort (· ≤ ·), List.mem_iff_getElem]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, len ▸ hj, List.getD_eq_getElem _ _ hj⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, len ▸ hj, (List.getD_eq_getElem _ _ (len ▸ hj)).symm⟩
  let F : Finset (P) := (Finset.range n).image p
  have pF : ∀ j < n, p j ∈ F := fun j hj =>
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  have Flt : ∀ y ∈ F, y < c := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    refine (E.lt_iff_ae _ _).mpr ((hbad.inter (hn.inter (pval j))).mono ?_)
    rintro s ⟨nr, hc, ev⟩
    change E.val (p j) s < E.val c s
    rw [show E.val (p j) s = e j s from ev]
    exact (bad_spec nr).1 _ ((memB s hc _).mpr ⟨j, Finset.mem_range.mp hj, rfl⟩)
  obtain ⟨hU, um, uf, up, uk⟩ := h F Flt
  let A : List (P) := c :: (xs ++ (F.toList ++ F.toList.map hU))
  have memA_x : ∀ x ∈ xs, x ∈ A := fun x hx => by simp [A, hx]
  have memA_F : ∀ x ∈ F, x ∈ A := fun x hx => by simp [A, hx]
  have memA_hF : ∀ x ∈ F, hU x ∈ A := fun x hx => by
    simp only [A, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList]
    exact Or.inr (Or.inr (Or.inr ⟨x, hx, rfl⟩))
  let K : List ℕ × ℕ → Set X := fun q => {s | (∀ j ∈ q.1, j < n) →
    Low' s ((q.1.map p).map (E.val · s)) q.2 → Low' s (((q.1.map p).map hU).map (E.val · s)) q.2}
  have hK : ∀ q, E.AE (K q) := by
    intro q
    by_cases hq : ∀ j ∈ q.1, j < n
    · by_cases lo : Low (q.1.map p) q.2
      · have keep := uk _ _ lo (by
          intro y hy
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
          exact pF j (hq j hj))
        exact ((H.iff _ _).mp keep).mono fun s hs _ _ => hs
      · have no : E.AE {s | Low' s ((q.1.map p).map (E.val · s)) q.2}ᶜ := by
          rcases E.supp_dich (lowSupp E hN₀ (q.1.map p) q.2) with a | a
          · exact absurd ((H.iff _ _).mpr a) lo
          · exact a
        exact no.mono fun s hs _ l' => absurd l' hs
    · exact E.ae_of_forall fun s h' => absurd h' hq
  let T₀ : Set X := {s | ¬ Refl (Low' s) (xs.map (E.val · s)) (E.val c s) l ∧
    (B s).card = n ∧ Keeps A (E.val · s) ∧ ∀ j ∈ List.range n, E.val (p j) s = e j s}
  have base : E.AE T₀ := by
    refine (hbad.inter (hn.inter ((E.mono_ae A).inter (E.ae_list (List.range n)
      (fun j => {s | E.val (p j) s = e j s}) fun j _ => pval j)))).mono ?_
    rintro s ⟨a, b, c, d⟩
    exact ⟨a, b, c, d⟩
  let Fam : Option (List ℕ × ℕ) → Set X := fun o => o.elim T₀ K
  obtain ⟨s, hs⟩ := E.fusion' Fam fun o => by
    cases o with
    | none => exact base
    | some q => exact hK q
  obtain ⟨nr, hc, k, ev⟩ : s ∈ T₀ := hs none
  have ev' : ∀ j < n, E.val (p j) s = e j s := fun j hj => ev j (List.mem_range.mpr hj)
  let idx : Ω → ℕ := fun y => if hy : ∃ j, j < n ∧ e j s = y then hy.choose else 0
  have idx_spec : ∀ y ∈ B s, idx y < n ∧ e (idx y) s = y := by
    intro y hy
    have hy' := (memB s hc y).mp hy
    simp only [idx, dif_pos hy']
    exact hy'.choose_spec
  have valp : ∀ y ∈ B s, E.val (p (idx y)) s = y := fun y hy => by
    rw [ev' _ (idx_spec y hy).1, (idx_spec y hy).2]
  let h' : Ω → Ω := fun y => if y ∈ B s then E.val (hU (p (idx y))) s else y
  refine (bad_spec nr).2 ⟨h', ?_, ?_, ?_, ?_⟩
  · intro y hy z hz yz
    have iy := (idx_spec y hy).1
    have iz := (idx_spec z hz).1
    have e1 : h' y = E.val (hU (p (idx y))) s := if_pos hy
    have e2 : h' z = E.val (hU (p (idx z))) s := if_pos hz
    rw [e1, e2]
    have lt1 : p (idx y) < p (idx z) :=
      (k _ (memA_F _ (pF _ iy)) _ (memA_F _ (pF _ iz))).mpr (by
        change E.val (p (idx y)) s < E.val (p (idx z)) s
        rw [valp y hy, valp z hz]; exact yz)
    exact (k _ (memA_hF _ (pF _ iy)) _ (memA_hF _ (pF _ iz))).mp (um _ (pF _ iy) _ (pF _ iz) lt1)
  · intro y hy below
    have iy := (idx_spec y hy).1
    have e1 : h' y = E.val (hU (p (idx y))) s := if_pos hy
    have fixU : hU (p (idx y)) = p (idx y) := uf _ (pF _ iy) fun z hz =>
      (k _ (memA_F _ (pF _ iy)) z (memA_x z hz)).mpr (by
        change E.val (p (idx y)) s < E.val z s
        rw [valp y hy]; exact below _ (List.mem_map_of_mem hz))
    rw [e1, fixU, valp y hy]
  · intro i a' b' ha hb bB
    rw [List.getElem?_map] at ha hb
    obtain ⟨za, hza, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨zb, hzb, rfl⟩ := Option.map_eq_some_iff.mp hb
    have ib := (idx_spec _ bB).1
    have zbeq : zb = p (idx (E.val zb s)) :=
      k.inj (memA_x zb (List.mem_of_getElem? hzb)) (memA_F _ (pF _ ib)) (valp _ bB).symm
    have zbF : zb ∈ F := by rw [zbeq]; exact pF _ ib
    have e1 : h' (E.val zb s) = E.val (hU (p (idx (E.val zb s)))) s := if_pos bB
    rw [e1, ← zbeq, up i za zb hza hzb zbF]
  · intro ys' m lo sub
    let J := ys'.map idx
    have hJ : ∀ j ∈ J, j < n := by
      intro j hj
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hj
      exact (idx_spec y (sub y hy)).1
    have e1 : (J.map p).map (E.val · s) = ys' := by
      simp only [J, List.map_map]
      conv_rhs => rw [← List.map_id ys']
      exact List.map_congr_left fun y hy => valp y (sub y hy)
    have e2 : ((J.map p).map hU).map (E.val · s) = ys'.map h' := by
      simp only [J, List.map_map]
      exact List.map_congr_left fun y hy => (if_pos (sub y hy)).symm
    have hk : s ∈ K (J, m) := hs (some (J, m))
    have out := hk hJ (by rw [e1]; exact lo)
    rw [e2] at out
    exact out

end LogicUnity.CrossRepo.GenLos

#print axioms LogicUnity.CrossRepo.GenLos.refl_up
#print axioms LogicUnity.CrossRepo.GenLos.refl_down
