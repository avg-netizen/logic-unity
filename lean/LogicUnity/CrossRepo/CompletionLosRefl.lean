import LogicUnity.CrossRepo.CompletionLosBase

/-! Łoś's theorem for the reflection clause, relative to a family of lower facts.

`LowLos M Low Low'`: the family `Low` on the iterated ultrapower holds exactly when the
pointwise family `Low' s` holds on the values for almost every `s`, and `Low' s` depends on
finitely many values of `s`.  Under that hypothesis the reflection clause `Refl Low xs c l`
holds exactly when it holds pointwise almost everywhere (`refl_up`, `refl_down`). -/

namespace LogicUnity.CrossRepo.CompletionLos

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.CrossRepo.SubtleReflection

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] {M : NormalMeasure Ω}

theorem fusion' {ι : Type*} [Countable ι] [Nonempty ι] (T : ι → Set (ℕ → Ω))
    (h : ∀ k, AE M (T k)) : ∃ s, ∀ k, s ∈ T k := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  obtain ⟨s, hs⟩ := fusion (M := M) (fun k => T (e k)) fun k => h (e k)
  exact ⟨s, fun k => by obtain ⟨j, rfl⟩ := he k; exact hs j⟩

/-- A response to one finite set. -/
def Resp {α : Type*} [LinearOrder α] (R : Data α) (xs : List α) (top : α) (l : ℕ)
    (F : Finset α) (h : α → α) : Prop :=
  (∀ y ∈ F, ∀ z ∈ F, y < z → h y < h z) ∧
  (∀ y ∈ F, (∀ z ∈ xs, y < z) → h y = y) ∧
  (∀ i a b, xs[i]? = some a → xs[i + l]? = some b → b ∈ F → h b = a) ∧
  (∀ ys m, R ys m → (∀ y ∈ ys, y ∈ F) → R (ys.map h) m)

theorem refl_iff {α : Type*} [LinearOrder α] (R : Data α) (xs : List α) (top : α) (l : ℕ) :
    Refl R xs top l ↔ ∀ F : Finset α, (∀ y ∈ F, y < top) → ∃ h, Resp R xs top l F h := Iff.rfl

/-- A bound for the arities of the chosen representatives of a list. -/
noncomputable def ar (A : List (IterUlt M)) : ℕ := A.foldr (fun p n => max (rep p).arity n) 0

theorem le_ar {A : List (IterUlt M)} {p : IterUlt M} (h : p ∈ A) : (rep p).arity ≤ ar A := by
  induction A with
  | nil => simp at h
  | cons a A ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem val_supp {A : List (IterUlt M)} {N : ℕ} (hN : ar A ≤ N) {s s' : ℕ → Ω}
    (a : ∀ i < N, s i = s' i) {p : IterUlt M} (hp : p ∈ A) : val p s = val p s' :=
  val_congr p fun i hi => a i (hi.trans_le ((le_ar hp).trans hN))

theorem map_supp {A : List (IterUlt M)} {N : ℕ} (hN : ar A ≤ N) {s s' : ℕ → Ω}
    (a : ∀ i < N, s i = s' i) : A.map (val · s) = A.map (val · s') :=
  List.map_congr_left fun _ hp => val_supp hN a hp

structure LowLos (M : NormalMeasure Ω) (Low : Data (IterUlt M)) (Low' : (ℕ → Ω) → Data Ω) :
    Prop where
  iff : ∀ ys m, Low ys m ↔ AE M {s | Low' s (ys.map (val · s)) m}
  supp : ∃ N₀, ∀ s s' : ℕ → Ω, (∀ i < N₀, s i = s' i) → Low' s = Low' s'

theorem lowSupp {Low' : (ℕ → Ω) → Data Ω} {N₀ : ℕ}
    (hN₀ : ∀ s s' : ℕ → Ω, (∀ i < N₀, s i = s' i) → Low' s = Low' s')
    (ys : List (IterUlt M)) (m : ℕ) :
    Supp (max N₀ (ar ys)) {s | Low' s (ys.map (val · s)) m} := by
  intro s s' a hs
  change Low' s' (ys.map (val · s')) m
  rw [← hN₀ s s' fun i hi => a i (hi.trans_le (le_max_left _ _)),
    ← map_supp (le_max_right N₀ (ar ys)) a]
  exact hs

open Classical in
noncomputable def pick (R : Data Ω) (xs : List Ω) (c : Ω) (l : ℕ) (F : Finset Ω) : Ω → Ω :=
  if hex : ∃ h, Resp R xs c l F h then hex.choose else id

theorem pick_spec {R : Data Ω} {xs : List Ω} {c : Ω} {l : ℕ} {F : Finset Ω}
    (hex : ∃ h, Resp R xs c l F h) : Resp R xs c l F (pick R xs c l F) := by
  unfold pick
  rw [dif_pos hex]
  exact hex.choose_spec

open Classical in
noncomputable def bad (R : Data Ω) (xs : List Ω) (c : Ω) (l : ℕ) : Finset Ω :=
  if hex : ∃ F : Finset Ω, (∀ y ∈ F, y < c) ∧ ¬ ∃ h, Resp R xs c l F h then hex.choose else ∅

theorem bad_spec {R : Data Ω} {xs : List Ω} {c : Ω} {l : ℕ} (h : ¬ Refl R xs c l) :
    (∀ y ∈ bad R xs c l, y < c) ∧ ¬ ∃ h, Resp R xs c l (bad R xs c l) h := by
  have hex : ∃ F : Finset Ω, (∀ y ∈ F, y < c) ∧ ¬ ∃ h, Resp R xs c l F h := by
    by_contra no
    apply h
    intro F lt
    by_contra no'
    exact no ⟨F, lt, no'⟩
  unfold bad
  rw [dif_pos hex]
  exact hex.choose_spec

/-- **Pointwise reflection almost everywhere gives reflection in the ultrapower.** -/
theorem refl_up {Low : Data (IterUlt M)} {Low' : (ℕ → Ω) → Data Ω} (H : LowLos M Low Low')
    {xs : List (IterUlt M)} {c : IterUlt M} {l : ℕ}
    (h : AE M {s | Refl (Low' s) (xs.map (val · s)) (val c s) l}) : Refl Low xs c l := by
  classical
  intro F lt
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  obtain ⟨N₀, hN₀⟩ := H.supp
  let A : List (IterUlt M) := c :: (xs ++ F.toList)
  let N₁ := max N₀ (ar A)
  let G : (ℕ → Ω) → Ω → Ω := fun s =>
    pick (Low' s) (xs.map (val · s)) (val c s) l (F.image (val · s))
  have memA_c : c ∈ A := by simp [A]
  have memA_x : ∀ x ∈ xs, x ∈ A := fun x hx => by simp [A, hx]
  have memA_F : ∀ x ∈ F, x ∈ A := fun x hx => by simp [A, hx]
  have vs : ∀ {s s' : ℕ → Ω}, (∀ i < N₁, s i = s' i) → ∀ p ∈ A, val p s = val p s' :=
    fun a p hp => val_supp (le_max_right N₀ (ar A)) a hp
  have Gs : ∀ s s' : ℕ → Ω, (∀ i < N₁, s i = s' i) → G s = G s' := by
    intro s s' a
    have e1 : Low' s = Low' s' := hN₀ s s' fun i hi => a i (hi.trans_le (le_max_left _ _))
    have e2 : xs.map (val · s) = xs.map (val · s') :=
      List.map_congr_left fun x hx => vs a x (memA_x x hx)
    have e3 : val c s = val c s' := vs a c memA_c
    have e4 : F.image (val · s) = F.image (val · s') :=
      Finset.image_congr fun x hx => vs a x (memA_F x hx)
    simp only [G, e1, e2, e3, e4]
  let hU : IterUlt M → IterUlt M := fun p =>
    if p ∈ F then ofFn M N₁ d (fun s => G s (val p s)) else p
  have hUval : ∀ p ∈ F, AE M {s | val (hU p) s = G s (val p s)} := by
    intro p hp
    have e : hU p = ofFn M N₁ d (fun s => G s (val p s)) := if_pos hp
    rw [e]
    exact val_ofFn d fun s s' a => by rw [Gs s s' a, vs a p (memA_F p hp)]
  have good : AE M {s | Refl (Low' s) (xs.map (val · s)) (val c s) l ∧ Keeps A (val · s) ∧
      ∀ p ∈ F.toList, val (hU p) s = G s (val p s)} := by
    refine (h.inter ((mono_ae A).inter (AE.list F.toList
      (fun p => {s | val (hU p) s = G s (val p s)})
      fun p hp => hUval p (Finset.mem_toList.mp hp)))).mono ?_
    rintro s ⟨a, b, c⟩
    exact ⟨a, b, c⟩
  have resp : ∀ s, Refl (Low' s) (xs.map (val · s)) (val c s) l → Keeps A (val · s) →
      Resp (Low' s) (xs.map (val · s)) (val c s) l (F.image (val · s)) (G s) := by
    intro s r k
    apply pick_spec
    apply r
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact (k p (memA_F p hp) c memA_c).mp (lt p hp)
  refine ⟨hU, ?_, ?_, ?_, ?_⟩
  · intro y hy z hz yz
    refine (lt_iff_ae _ _).mpr (good.mono ?_)
    rintro s ⟨r, k, e⟩
    change val (hU y) s < val (hU z) s
    rw [e y (Finset.mem_toList.mpr hy), e z (Finset.mem_toList.mpr hz)]
    exact (resp s r k).1 _ (Finset.mem_image_of_mem _ hy) _ (Finset.mem_image_of_mem _ hz)
      ((k y (memA_F y hy) z (memA_F z hz)).mp yz)
  · intro y hy below
    refine (eq_iff_ae _ _).mpr (good.mono ?_)
    rintro s ⟨r, k, e⟩
    change val (hU y) s = val y s
    rw [e y (Finset.mem_toList.mpr hy)]
    refine (resp s r k).2.1 _ (Finset.mem_image_of_mem _ hy) ?_
    intro z' hz'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz'
    exact (k y (memA_F y hy) z (memA_x z hz)).mp (below z hz)
  · intro i a b ha hb bF
    refine (eq_iff_ae _ _).mpr (good.mono ?_)
    rintro s ⟨r, k, e⟩
    change val (hU b) s = val a s
    rw [e b (Finset.mem_toList.mpr bF)]
    exact (resp s r k).2.2.1 i (val a s) (val b s) (by simp [ha]) (by simp [hb])
      (Finset.mem_image_of_mem _ bF)
  · intro ys m low sub
    refine (H.iff _ _).mpr ((((H.iff ys m).mp low).inter good).mono ?_)
    rintro s ⟨lo, r, k, e⟩
    have keep := (resp s r k).2.2.2 _ m lo (by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_image_of_mem _ (sub p hp))
    have el : (ys.map hU).map (val · s) = (ys.map (val · s)).map (G s) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p hp => e p (Finset.mem_toList.mpr (sub p hp))
    change Low' s ((ys.map hU).map (val · s)) m
    rw [el]
    exact keep

/-- **Reflection in the ultrapower gives pointwise reflection almost everywhere.** -/
theorem refl_down {Low : Data (IterUlt M)} {Low' : (ℕ → Ω) → Data Ω} (H : LowLos M Low Low')
    {xs : List (IterUlt M)} {c : IterUlt M} {l : ℕ} (h : Refl Low xs c l) :
    AE M {s | Refl (Low' s) (xs.map (val · s)) (val c s) l} := by
  classical
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  obtain ⟨N₀, hN₀⟩ := H.supp
  let N₁ := max N₀ (ar (c :: xs))
  have eqs : ∀ s s' : ℕ → Ω, (∀ i < N₁, s i = s' i) →
      Low' s = Low' s' ∧ xs.map (val · s) = xs.map (val · s') ∧ val c s = val c s' := by
    intro s s' a
    refine ⟨hN₀ s s' fun i hi => a i (hi.trans_le (le_max_left _ _)),
      List.map_congr_left fun x hx => val_supp (le_max_right N₀ _) a (by simp [hx]),
      val_supp (le_max_right N₀ _) a (by simp)⟩
  let B : (ℕ → Ω) → Finset Ω := fun s => bad (Low' s) (xs.map (val · s)) (val c s) l
  have Bs : ∀ s s' : ℕ → Ω, (∀ i < N₁, s i = s' i) → B s = B s' := by
    intro s s' a
    obtain ⟨e1, e2, e3⟩ := eqs s s' a
    simp only [B, e1, e2, e3]
  have Ts : Supp N₁ {s | Refl (Low' s) (xs.map (val · s)) (val c s) l} := by
    intro s s' a hs
    obtain ⟨e1, e2, e3⟩ := eqs s s' a
    change Refl (Low' s') (xs.map (val · s')) (val c s') l
    rw [← e1, ← e2, ← e3]
    exact hs
  refine ae_of_not Ts fun hbad => ?_
  obtain ⟨n, hn⟩ := ae_nat_const (M := M) (N := N₁) (fun s => (B s).card)
    fun s s' a => by rw [Bs s s' a]
  let e : ℕ → (ℕ → Ω) → Ω := fun j s => ((B s).sort (· ≤ ·)).getD j d
  let p : ℕ → IterUlt M := fun j => ofFn M N₁ d (e j)
  have pval : ∀ j, AE M {s | val (p j) s = e j s} := fun j =>
    val_ofFn d fun s s' a => by simp only [e, Bs s s' a]
  have memB : ∀ s, (B s).card = n → ∀ y, y ∈ B s ↔ ∃ j, j < n ∧ e j s = y := by
    intro s hc y
    have len : ((B s).sort (· ≤ ·)).length = n := by rw [Finset.length_sort]; exact hc
    rw [← Finset.mem_sort (· ≤ ·), List.mem_iff_getElem]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, len ▸ hj, List.getD_eq_getElem _ _ hj⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, len ▸ hj, (List.getD_eq_getElem _ _ (len ▸ hj)).symm⟩
  let F : Finset (IterUlt M) := (Finset.range n).image p
  have pF : ∀ j < n, p j ∈ F := fun j hj =>
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  have Flt : ∀ y ∈ F, y < c := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    refine (lt_iff_ae _ _).mpr ((hbad.inter (hn.inter (pval j))).mono ?_)
    rintro s ⟨nr, hc, ev⟩
    change val (p j) s < val c s
    rw [show val (p j) s = e j s from ev]
    exact (bad_spec nr).1 _ ((memB s hc _).mpr ⟨j, Finset.mem_range.mp hj, rfl⟩)
  obtain ⟨hU, um, uf, up, uk⟩ := h F Flt
  let A : List (IterUlt M) := c :: (xs ++ (F.toList ++ F.toList.map hU))
  have memA_x : ∀ x ∈ xs, x ∈ A := fun x hx => by simp [A, hx]
  have memA_F : ∀ x ∈ F, x ∈ A := fun x hx => by simp [A, hx]
  have memA_hF : ∀ x ∈ F, hU x ∈ A := fun x hx => by
    simp only [A, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList]
    exact Or.inr (Or.inr (Or.inr ⟨x, hx, rfl⟩))
  let K : List ℕ × ℕ → Set (ℕ → Ω) := fun q => {s | (∀ j ∈ q.1, j < n) →
    Low' s ((q.1.map p).map (val · s)) q.2 → Low' s (((q.1.map p).map hU).map (val · s)) q.2}
  have hK : ∀ q, AE M (K q) := by
    intro q
    by_cases hq : ∀ j ∈ q.1, j < n
    · by_cases lo : Low (q.1.map p) q.2
      · have keep := uk _ _ lo (by
          intro y hy
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
          exact pF j (hq j hj))
        exact ((H.iff _ _).mp keep).mono fun s hs _ _ => hs
      · have no : AE M {s | Low' s ((q.1.map p).map (val · s)) q.2}ᶜ := by
          rcases supp_dich (M := M) (lowSupp hN₀ (q.1.map p) q.2) with a | a
          · exact absurd ((H.iff _ _).mpr a) lo
          · exact a
        exact no.mono fun s hs _ l' => absurd l' hs
    · exact ae_of_forall fun s h' => absurd h' hq
  let T₀ : Set (ℕ → Ω) := {s | ¬ Refl (Low' s) (xs.map (val · s)) (val c s) l ∧
    (B s).card = n ∧ Keeps A (val · s) ∧ ∀ j ∈ List.range n, val (p j) s = e j s}
  have base : AE M T₀ := by
    refine (hbad.inter (hn.inter ((mono_ae A).inter (AE.list (List.range n)
      (fun j => {s | val (p j) s = e j s}) fun j _ => pval j)))).mono ?_
    rintro s ⟨a, b, c, d⟩
    exact ⟨a, b, c, d⟩
  let Fam : Option (List ℕ × ℕ) → Set (ℕ → Ω) := fun o => o.elim T₀ K
  obtain ⟨s, hs⟩ := fusion' (M := M) Fam fun o => by
    cases o with
    | none => exact base
    | some q => exact hK q
  obtain ⟨nr, hc, k, ev⟩ : s ∈ T₀ := hs none
  have ev' : ∀ j < n, val (p j) s = e j s := fun j hj => ev j (List.mem_range.mpr hj)
  let idx : Ω → ℕ := fun y => if hy : ∃ j, j < n ∧ e j s = y then hy.choose else 0
  have idx_spec : ∀ y ∈ B s, idx y < n ∧ e (idx y) s = y := by
    intro y hy
    have hy' := (memB s hc y).mp hy
    simp only [idx, dif_pos hy']
    exact hy'.choose_spec
  have valp : ∀ y ∈ B s, val (p (idx y)) s = y := fun y hy => by
    rw [ev' _ (idx_spec y hy).1, (idx_spec y hy).2]
  let h' : Ω → Ω := fun y => if y ∈ B s then val (hU (p (idx y))) s else y
  refine (bad_spec nr).2 ⟨h', ?_, ?_, ?_, ?_⟩
  · intro y hy z hz yz
    have iy := (idx_spec y hy).1
    have iz := (idx_spec z hz).1
    have e1 : h' y = val (hU (p (idx y))) s := if_pos hy
    have e2 : h' z = val (hU (p (idx z))) s := if_pos hz
    rw [e1, e2]
    have lt1 : p (idx y) < p (idx z) :=
      (k _ (memA_F _ (pF _ iy)) _ (memA_F _ (pF _ iz))).mpr (by
        change val (p (idx y)) s < val (p (idx z)) s
        rw [valp y hy, valp z hz]; exact yz)
    exact (k _ (memA_hF _ (pF _ iy)) _ (memA_hF _ (pF _ iz))).mp (um _ (pF _ iy) _ (pF _ iz) lt1)
  · intro y hy below
    have iy := (idx_spec y hy).1
    have e1 : h' y = val (hU (p (idx y))) s := if_pos hy
    have fixU : hU (p (idx y)) = p (idx y) := uf _ (pF _ iy) fun z hz =>
      (k _ (memA_F _ (pF _ iy)) z (memA_x z hz)).mpr (by
        change val (p (idx y)) s < val z s
        rw [valp y hy]; exact below _ (List.mem_map_of_mem hz))
    rw [e1, fixU, valp y hy]
  · intro i a' b' ha hb bB
    rw [List.getElem?_map] at ha hb
    obtain ⟨za, hza, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨zb, hzb, rfl⟩ := Option.map_eq_some_iff.mp hb
    have ib := (idx_spec _ bB).1
    have zbeq : zb = p (idx (val zb s)) :=
      k.inj (memA_x zb (List.mem_of_getElem? hzb)) (memA_F _ (pF _ ib)) (valp _ bB).symm
    have zbF : zb ∈ F := by rw [zbeq]; exact pF _ ib
    have e1 : h' (val zb s) = val (hU (p (idx (val zb s)))) s := if_pos bB
    rw [e1, ← zbeq, up i za zb hza hzb zbF]
  · intro ys' m lo sub
    let J := ys'.map idx
    have hJ : ∀ j ∈ J, j < n := by
      intro j hj
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hj
      exact (idx_spec y (sub y hy)).1
    have e1 : (J.map p).map (val · s) = ys' := by
      simp only [J, List.map_map]
      conv_rhs => rw [← List.map_id ys']
      exact List.map_congr_left fun y hy => valp y (sub y hy)
    have e2 : ((J.map p).map hU).map (val · s) = ys'.map h' := by
      simp only [J, List.map_map]
      exact List.map_congr_left fun y hy => (if_pos (sub y hy)).symm
    have hk : s ∈ K (J, m) := hs (some (J, m))
    have out := hk hJ (by rw [e1]; exact lo)
    rw [e2] at out
    exact out

end LogicUnity.CrossRepo.CompletionLos
