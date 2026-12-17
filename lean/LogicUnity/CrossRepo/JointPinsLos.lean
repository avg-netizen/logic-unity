import LogicUnity.CrossRepo.JointPinsInvariance
import LogicUnity.CrossRepo.JointPinsChart
import LogicUnity.CrossRepo.TriplesMeasureSeeds

/-! Łoś's theorem for joint pins on the finite-support iterated ultrapower of a normal measure.

A row of `E` holds between elements of `IterUlt M` exactly when it holds between their
representatives on a set of measure one (`los`).  The proof shows that the pointwise relation
satisfies the defining condition of `E` and uses uniqueness (`E_unique`). -/
namespace LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.TriplesMeasureSeeds

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

/-- The element represented by a function of `N` seeds. -/
def cls (M : NormalMeasure Ω) (N : ℕ) (g : (Fin N → Ω) → Ω) : IterUlt M := IterUlt.mk ⟨N, g⟩

theorem cls_lt {N : ℕ} {g h : (Fin N → Ω) → Ω} :
    cls M N g < cls M N h ↔ prodMem M N {xs | g xs < h xs} :=
  PreUlt.lt_iff_at M ⟨N, g⟩ ⟨N, h⟩ le_rfl le_rfl

theorem cls_eq {N : ℕ} {g h : (Fin N → Ω) → Ω} :
    cls M N g = cls M N h ↔ prodMem M N {xs | g xs = h xs} :=
  (IterUlt.mk_eq_iff (M := M) ⟨N, g⟩ ⟨N, h⟩).trans
    (PreUlt.equiv_iff_at M ⟨N, g⟩ ⟨N, h⟩ le_rfl le_rfl)

theorem cls_le {N : ℕ} {g h : (Fin N → Ω) → Ω} :
    cls M N g ≤ cls M N h ↔ prodMem M N {xs | g xs ≤ h xs} := by
  rw [← not_lt, cls_lt, ← prodMem_compl_iff]
  exact ⟨prodMem_mono M fun xs hx => not_lt.mp hx, prodMem_mono M fun xs hx => not_lt.mpr hx⟩

theorem cls_lift {N N' : ℕ} (h : N ≤ N') (g : (Fin N → Ω) → Ω) :
    cls M N g = cls M N' (liftFn h g) := by
  refine (IterUlt.mk_eq_iff (M := M) _ _).mpr
    ((PreUlt.equiv_iff_at M ⟨N, g⟩ ⟨N', liftFn h g⟩ h le_rfl).mpr ?_)
  exact prodMem_mono M (fun _ _ => rfl) (prodMem_univ M N')

/-- Finitely many elements have representatives of one common arity. -/
theorem common (A : Finset (IterUlt M)) (N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ ∃ R : IterUlt M → (Fin N → Ω) → Ω, ∀ a ∈ A, a = cls M N (R a) := by
  classical
  haveI : Nonempty Ω := nonempty_of_normalMeasure M
  let rep : IterUlt M → PreUlt Ω := fun x => (Quotient.exists_rep x).choose
  have hrep : ∀ x, IterUlt.mk (M := M) (rep x) = x := fun x => (Quotient.exists_rep x).choose_spec
  let N := max N₀ (A.sup fun x => (rep x).arity)
  have le (a) (ha : a ∈ A) : (rep a).arity ≤ N :=
    (Finset.le_sup (f := fun x => (rep x).arity) ha).trans (le_max_right _ _)
  refine ⟨N, le_max_left _ _, fun a => if h : (rep a).arity ≤ N then liftFn h (rep a).fn
    else fun _ => Classical.arbitrary Ω, fun a ha => ?_⟩
  dsimp only
  rw [dif_pos (le a ha)]
  exact (hrep a).symm.trans (cls_lift (le a ha) (rep a).fn)

theorem prodMem_countable {N : ℕ} {ι : Type*} [Countable ι] [Nonempty ι]
    (S : ι → Set (Fin N → Ω)) (h : ∀ q, prodMem M N (S q)) : prodMem M N {xs | ∀ q, xs ∈ S q} := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  refine prodMem_mono M (fun xs hx q => ?_) (prodMem_iInter_nat M fun k => h (e k))
  obtain ⟨k, rfl⟩ := he q
  exact Set.mem_iInter.mp hx k

theorem getD_range {α : Type*} (f : ℕ → α) (d : α) {m i : ℕ} (h : i ≤ m) :
    ((List.range (m + 1)).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- The pointwise relation. -/
def EU (M : NormalMeasure Ω) (n : ℕ) (x y : ℕ → IterUlt M) : Prop :=
  ∃ N, ∃ f g : ℕ → (Fin N → Ω) → Ω, (∀ i ≤ n, x i = cls M N (f i)) ∧
    (∀ i ≤ n, y i = cls M N (g i)) ∧ prodMem M N {xs | E n (fun i => f i xs) (fun i => g i xs)}

theorem EU.congr {n : ℕ} {x y x' y' : ℕ → IterUlt M} (h : EU M n x y)
    (hx : ∀ i ≤ n, x i = x' i) (hy : ∀ i ≤ n, y i = y' i) : EU M n x' y' := by
  obtain ⟨N, f, g, a, b, c⟩ := h
  exact ⟨N, f, g, fun i hi => (hx i hi) ▸ a i hi, fun i hi => (hy i hi) ▸ b i hi, c⟩

/-- The pointwise relation does not depend on the representatives. -/
theorem EU.at {n : ℕ} {x y : ℕ → IterUlt M} (h : EU M n x y) {N' : ℕ}
    {f' g' : ℕ → (Fin N' → Ω) → Ω} (hx : ∀ i ≤ n, x i = cls M N' (f' i))
    (hy : ∀ i ≤ n, y i = cls M N' (g' i)) :
    prodMem M N' {xs | E n (fun i => f' i xs) (fun i => g' i xs)} := by
  classical
  obtain ⟨N, f, g, a, b, c⟩ := h
  let K := max N N'
  have hN : N ≤ K := le_max_left _ _
  have hN' : N' ≤ K := le_max_right _ _
  have same (p : ℕ → (Fin N → Ω) → Ω) (p' : ℕ → (Fin N' → Ω) → Ω)
      (e : ∀ i ≤ n, cls M N (p i) = cls M N' (p' i)) :
      prodMem M K {xs | ∀ i ∈ Finset.range (n + 1), liftFn hN (p i) xs = liftFn hN' (p' i) xs} := by
    refine prodMem_biInter_finset M _ fun i hi => ?_
    have := e i (by have := Finset.mem_range.mp hi; omega)
    rw [cls_lift hN, cls_lift hN'] at this
    exact cls_eq.mp this
  have sf := same f f' fun i hi => (a i hi).symm.trans (hx i hi)
  have sg := same g g' fun i hi => (b i hi).symm.trans (hy i hi)
  have big := prodMem_inter M (prodMem_inter M ((prodMem_lift_iff M hN).mpr c) sf) sg
  refine (prodMem_lift_iff M hN').mp (prodMem_mono M (fun xs hxs => ?_) big)
  obtain ⟨⟨row, ef⟩, eg⟩ := hxs
  exact E.congr row (fun i hi => ef i (Finset.mem_range.mpr (by omega)))
    fun i hi => eg i (Finset.mem_range.mpr (by omega))

theorem shape_of_ae {n N : ℕ} {f g : ℕ → (Fin N → Ω) → Ω}
    (h : prodMem M N {xs | Shape n (fun i => f i xs) (fun i => g i xs)}) :
    Shape n (fun i => cls M N (f i)) (fun i => cls M N (g i)) :=
  ⟨fun i j ij jn => cls_lt.mpr (prodMem_mono M (fun _ s => s.left i j ij jn) h),
    fun i j ij jn => cls_lt.mpr (prodMem_mono M (fun _ s => s.right i j ij jn) h),
    fun i hi => cls_le.mpr (prodMem_mono M (fun _ s => s.le i hi) h)⟩

theorem ae_of_shape {n N : ℕ} {f g : ℕ → (Fin N → Ω) → Ω}
    (h : Shape n (fun i => cls M N (f i)) (fun i => cls M N (g i))) :
    prodMem M N {xs | Shape n (fun i => f i xs) (fun i => g i xs)} := by
  classical
  have pair (p : ℕ → (Fin N → Ω) → Ω) (inc : ∀ i j, i < j → j ≤ n → cls M N (p i) < cls M N (p j)) :
      prodMem M N {xs | ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1), i < j →
        p i xs < p j xs} := by
    refine prodMem_biInter_finset M _ fun i _ => prodMem_biInter_finset M _ fun j hj => ?_
    by_cases ij : i < j
    · exact prodMem_mono M (fun _ hx _ => hx)
        (cls_lt.mp (inc i j ij (by have := Finset.mem_range.mp hj; omega)))
    · exact prodMem_mono M (fun _ _ c => absurd c ij) (prodMem_univ M N)
  have le : prodMem M N {xs | ∀ i ∈ Finset.range (n + 1), f i xs ≤ g i xs} :=
    prodMem_biInter_finset M _ fun i hi =>
      cls_le.mp (h.le i (by have := Finset.mem_range.mp hi; omega))
  refine prodMem_mono M (fun xs hxs => ?_)
    (prodMem_inter M (prodMem_inter M (pair f h.left) (pair g h.right)) le)
  obtain ⟨⟨a, b⟩, c⟩ := hxs
  have r (i) (hi : i ≤ n) : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  exact ⟨fun i j ij jn => a i (r i (by omega)) j (r j jn) ij,
    fun i j ij jn => b i (r i (by omega)) j (r j jn) ij, fun i hi => c i (r i hi)⟩

/-- The pointwise relation has responses. -/
theorem EU.forward {n : ℕ} {x y : ℕ → IterUlt M} (h : EU M n x y) :
    Shape n x y ∧ ∀ F : Finset (IterUlt M), (∀ p ∈ F, p < y n) →
      ∃ r, Response n x y (EU M) (EU M) F r := by
  classical
  obtain ⟨N₀, f₀, g₀, hx₀, hy₀, row₀⟩ := id h
  constructor
  · have s := shape_of_ae (prodMem_mono M (fun _ (e : E n _ _) => e.shape) row₀)
    exact ⟨fun i j ij jn => by rw [hx₀ i (by omega), hx₀ j jn]; exact s.left i j ij jn,
      fun i j ij jn => by rw [hy₀ i (by omega), hy₀ j jn]; exact s.right i j ij jn,
      fun i hi => by rw [hx₀ i hi, hy₀ i hi]; exact s.le i hi⟩
  intro F low
  rcases F.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · exact ⟨id, by simp, by simp, by simp, by simp, fun m u v _ inF => by simpa using (inF 0 (Nat.zero_le _)).1⟩
  obtain ⟨N, hN, R, hR⟩ := common F N₀
  let f : ℕ → (Fin N → Ω) → Ω := fun i => liftFn hN (f₀ i)
  let g : ℕ → (Fin N → Ω) → Ω := fun i => liftFn hN (g₀ i)
  have hx (i) (hi : i ≤ n) : x i = cls M N (f i) := (hx₀ i hi).trans (cls_lift hN _)
  have hy (i) (hi : i ≤ n) : y i = cls M N (g i) := (hy₀ i hi).trans (cls_lift hN _)
  have H0 : prodMem M N {xs | E n (fun i => f i xs) (fun i => g i xs)} :=
    (prodMem_lift_iff M hN).mpr row₀
  have H1 : prodMem M N {xs | ∀ a ∈ F, R a xs < g n xs} :=
    prodMem_biInter_finset M F fun a ha => by
      have := low a ha
      rw [hR a ha, hy n le_rfl] at this
      exact cls_lt.mp this
  have H2 : prodMem M N {xs | ∀ a ∈ F, ∀ b ∈ F, a < b → R a xs < R b xs} :=
    prodMem_biInter_finset M F fun a ha => prodMem_biInter_finset M F fun b hb => by
      by_cases ab : a < b
      · have := ab
        rw [hR a ha, hR b hb] at this
        exact prodMem_mono M (fun _ hx _ => hx) (cls_lt.mp this)
      · exact prodMem_mono M (fun _ _ c => absurd c ab) (prodMem_univ M N)
  have H3 : prodMem M N {xs | ∀ a ∈ F, a < x 0 → R a xs < f 0 xs} :=
    prodMem_biInter_finset M F fun a ha => by
      by_cases ax : a < x 0
      · have := ax
        rw [hR a ha, hx 0 (Nat.zero_le _)] at this
        exact prodMem_mono M (fun _ hx _ => hx) (cls_lt.mp this)
      · exact prodMem_mono M (fun _ _ c => absurd c ax) (prodMem_univ M N)
  have H4 : prodMem M N {xs | ∀ a ∈ F, ∀ i ∈ Finset.range (n + 1), a = y i → R a xs = g i xs} :=
    prodMem_biInter_finset M F fun a ha => prodMem_biInter_finset M _ fun i hi => by
      by_cases e : a = y i
      · have := e
        rw [hR a ha, hy i (by have := Finset.mem_range.mp hi; omega)] at this
        exact prodMem_mono M (fun _ hx _ => hx) (cls_eq.mp this)
      · exact prodMem_mono M (fun _ _ c => absurd c e) (prodMem_univ M N)
  -- all rows inside `F`
  let F' := {a // a ∈ F}
  let d : F' := ⟨a₀, ha₀⟩
  let dec (us : List F') : ℕ → IterUlt M := fun i => (us.getD i d).1
  have decF (us : List F') (i : ℕ) : dec us i ∈ F := (us.getD i d).2
  have H5 : prodMem M N {xs | ∀ q : ℕ × List F' × List F', EU M q.1 (dec q.2.1) (dec q.2.2) →
      E q.1 (fun i => R (dec q.2.1 i) xs) (fun i => R (dec q.2.2 i) xs)} := by
    refine prodMem_countable (ι := ℕ × List F' × List F')
      (fun q => {xs | EU M q.1 (dec q.2.1) (dec q.2.2) →
        E q.1 (fun i => R (dec q.2.1 i) xs) (fun i => R (dec q.2.2 i) xs)}) fun q => ?_
    by_cases e : EU M q.1 (dec q.2.1) (dec q.2.2)
    · exact prodMem_mono M (fun _ hx _ => hx)
        (e.at (fun i _ => hR _ (decF _ i)) fun i _ => hR _ (decF _ i))
    · exact prodMem_mono M (fun _ _ c => absurd c e) (prodMem_univ M N)
  let G : Set (Fin N → Ω) := {xs | E n (fun i => f i xs) (fun i => g i xs)} ∩
    {xs | ∀ a ∈ F, R a xs < g n xs} ∩ {xs | ∀ a ∈ F, ∀ b ∈ F, a < b → R a xs < R b xs} ∩
    {xs | ∀ a ∈ F, a < x 0 → R a xs < f 0 xs} ∩
    {xs | ∀ a ∈ F, ∀ i ∈ Finset.range (n + 1), a = y i → R a xs = g i xs} ∩
    {xs | ∀ q : ℕ × List F' × List F', EU M q.1 (dec q.2.1) (dec q.2.2) →
      E q.1 (fun i => R (dec q.2.1 i) xs) (fun i => R (dec q.2.2 i) xs)}
  have hG : prodMem M N G := prodMem_inter M (prodMem_inter M (prodMem_inter M
    (prodMem_inter M (prodMem_inter M H0 H1) H2) H3) H4) H5
  have ex (xs) (hxs : xs ∈ G) : ∃ r, Response n (fun i => f i xs) (fun i => g i xs) E E
      (F.image fun a => R a xs) r := by
    refine E.respond hxs.1.1.1.1.1 _ fun p hp => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    exact hxs.1.1.1.1.2 a ha
  let pt (xs : Fin N → Ω) : Ω → Ω := if hxs : xs ∈ G then (ex xs hxs).choose else id
  have spec (xs) (hxs : xs ∈ G) : Response n (fun i => f i xs) (fun i => g i xs) E E
      (F.image fun a => R a xs) (pt xs) := by
    simp only [pt, dif_pos hxs]; exact (ex xs hxs).choose_spec
  have im (xs : Fin N → Ω) (a) (ha : a ∈ F) : R a xs ∈ F.image fun a => R a xs :=
    Finset.mem_image_of_mem _ ha
  let r : IterUlt M → IterUlt M := fun a => cls M N fun xs => pt xs (R a xs)
  refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb ab
    exact cls_lt.mpr (prodMem_mono M (fun xs hxs =>
      (spec xs hxs).mono _ (im xs a ha) _ (im xs b hb) (hxs.1.1.1.2 a ha b hb ab)) hG)
  · intro a ha ax
    refine (cls_eq.mpr (prodMem_mono M (fun xs hxs => ?_) hG)).trans (hR a ha).symm
    exact (spec xs hxs).fix _ (im xs a ha) (hxs.1.1.2 a ha ax)
  · intro i hi hyF
    rw [hx i hi]
    refine cls_eq.mpr (prodMem_mono M (fun xs hxs => ?_) hG)
    have e : R (y i) xs = g i xs := hxs.1.2 _ hyF i (Finset.mem_range.mpr (by omega)) rfl
    have := (spec xs hxs).pin i hi (by rw [← e]; exact im xs _ hyF)
    change pt xs (R (y i) xs) = f i xs
    rw [e]; exact this
  · intro a ha
    rw [hx n le_rfl]
    exact cls_lt.mpr (prodMem_mono M (fun xs hxs => (spec xs hxs).bound _ (im xs a ha)) hG)
  · intro m u v old inF
    let us : List F' := (List.range (m + 1)).map fun i => if c : u i ∈ F then ⟨u i, c⟩ else d
    let vs : List F' := (List.range (m + 1)).map fun i => if c : v i ∈ F then ⟨v i, c⟩ else d
    have du (i) (hi : i ≤ m) : dec us i = u i := by
      simp only [dec, us]; rw [getD_range _ _ hi, dif_pos (inF i hi).1]
    have dv (i) (hi : i ≤ m) : dec vs i = v i := by
      simp only [dec, vs]; rw [getD_range _ _ hi, dif_pos (inF i hi).2]
    have old' : EU M m (dec us) (dec vs) :=
      old.congr (fun i hi => (du i hi).symm) fun i hi => (dv i hi).symm
    refine ⟨N, fun i xs => pt xs (R (u i) xs), fun i xs => pt xs (R (v i) xs), fun _ _ => rfl,
      fun _ _ => rfl, prodMem_mono M (fun xs hxs => ?_) hG⟩
    have here : E m (fun i => R (u i) xs) (fun i => R (v i) xs) :=
      (hxs.2 (m, us, vs) old').congr (fun i hi => by rw [du i hi]) fun i hi => by rw [dv i hi]
    exact (spec xs hxs).keep m _ _ here fun i hi => ⟨im xs _ (inF i hi).1, im xs _ (inF i hi).2⟩

/-- A relation with responses holds pointwise. -/
theorem EU.backward {n : ℕ} {x y : ℕ → IterUlt M} (sh : Shape n x y)
    (resp : ∀ F : Finset (IterUlt M), (∀ p ∈ F, p < y n) → ∃ r, Response n x y (EU M) (EU M) F r) :
    EU M n x y := by
  classical
  obtain ⟨N, -, R, hR⟩ := common (M := M)
    ((Finset.range (n + 1)).image x ∪ (Finset.range (n + 1)).image y) 0
  let f : ℕ → (Fin N → Ω) → Ω := fun i => R (x i)
  let g : ℕ → (Fin N → Ω) → Ω := fun i => R (y i)
  have rg (i) (hi : i ≤ n) : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hx (i) (hi : i ≤ n) : x i = cls M N (f i) :=
    hR _ (Finset.mem_union_left _ (Finset.mem_image_of_mem x (rg i hi)))
  have hy (i) (hi : i ≤ n) : y i = cls M N (g i) :=
    hR _ (Finset.mem_union_right _ (Finset.mem_image_of_mem y (rg i hi)))
  by_contra no
  have c1 : prodMem M N {xs | E n (fun i => f i xs) (fun i => g i xs)}ᶜ :=
    (prodMem_compl_iff M).mpr fun c => no ⟨N, f, g, hx, hy, c⟩
  have c2 : prodMem M N {xs | Shape n (fun i => f i xs) (fun i => g i xs)} :=
    ae_of_shape ⟨fun i j ij jn => by rw [← hx i (by omega), ← hx j jn]; exact sh.left i j ij jn,
      fun i j ij jn => by rw [← hy i (by omega), ← hy j jn]; exact sh.right i j ij jn,
      fun i hi => by rw [← hx i hi, ← hy i hi]; exact sh.le i hi⟩
  let S₁ : Set (Fin N → Ω) := {xs | E n (fun i => f i xs) (fun i => g i xs)}ᶜ ∩
    {xs | Shape n (fun i => f i xs) (fun i => g i xs)}
  have hS₁ : prodMem M N S₁ := prodMem_inter M c1 c2
  have exF (xs) (hxs : xs ∈ S₁) : ∃ Fx : Finset Ω, (∀ p ∈ Fx, p < g n xs) ∧
      ¬ ∃ r, Response n (fun i => f i xs) (fun i => g i xs) E E Fx r := by
    by_contra none
    push Not at none
    exact hxs.1 (unfold_E.mpr ⟨hxs.2, fun F low => none F low⟩)
  let Fpt (xs : Fin N → Ω) : Finset Ω := if hxs : xs ∈ S₁ then (exF xs hxs).choose else ∅
  obtain ⟨k, hk⟩ := prodMem_nat_const M fun xs => (Fpt xs).card
  let S₂ : Set (Fin N → Ω) := S₁ ∩ {xs | (Fpt xs).card = k}
  have hS₂ : prodMem M N S₂ := prodMem_inter M hS₁ hk
  let e (j : ℕ) : (Fin N → Ω) → Ω := fun xs =>
    if hxs : xs ∈ S₂ then (if hj : j < k then (Fpt xs).orderEmbOfFin hxs.2 ⟨j, hj⟩ else f 0 xs)
    else f 0 xs
  have e_eq (xs) (hxs : xs ∈ S₂) (j) (hj : j < k) :
      e j xs = (Fpt xs).orderEmbOfFin hxs.2 ⟨j, hj⟩ := by simp only [e, dif_pos hxs, dif_pos hj]
  have lowF (xs) (hxs : xs ∈ S₂) : ∀ p ∈ Fpt xs, p < g n xs := by
    have q : Fpt xs = (exF xs hxs.1).choose := dif_pos hxs.1
    rw [q]; exact (exF xs hxs.1).choose_spec.1
  let a (j : ℕ) : IterUlt M := cls M N (e j)
  let F : Finset (IterUlt M) := (Finset.range k).image a
  have aF (j) (hj : j < k) : a j ∈ F := Finset.mem_image_of_mem a (Finset.mem_range.mpr hj)
  have hF : ∀ p ∈ F, p < y n := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    rw [hy n le_rfl]
    refine cls_lt.mpr (prodMem_mono M (fun xs hxs => ?_) hS₂)
    change e j xs < g n xs
    rw [e_eq xs hxs j (Finset.mem_range.mp hj)]
    exact lowF xs hxs _ (Finset.orderEmbOfFin_mem _ hxs.2 _)
  obtain ⟨r, rr⟩ := resp F hF
  have astrict (j₁ j₂) (l : j₁ < j₂) (h₂ : j₂ < k) : a j₁ < a j₂ := by
    refine cls_lt.mpr (prodMem_mono M (fun xs hxs => ?_) hS₂)
    change e j₁ xs < e j₂ xs
    rw [e_eq xs hxs j₁ (by omega), e_eq xs hxs j₂ h₂]
    exact ((Fpt xs).orderEmbOfFin hxs.2).strictMono (by simpa using l)
  obtain ⟨N', hN, R', hR'⟩ := common (M := M) ((Finset.range k).image fun j => r (a j)) N
  let p (j : ℕ) : (Fin N' → Ω) → Ω := R' (r (a j))
  have hp (j) (hj : j < k) : r (a j) = cls M N' (p j) :=
    hR' _ (Finset.mem_image_of_mem (fun j => r (a j)) (Finset.mem_range.mpr hj))
  let e' (j : ℕ) : (Fin N' → Ω) → Ω := liftFn hN (e j)
  let f' (i : ℕ) : (Fin N' → Ω) → Ω := liftFn hN (f i)
  let g' (i : ℕ) : (Fin N' → Ω) → Ω := liftFn hN (g i)
  have ha (j) : a j = cls M N' (e' j) := cls_lift hN _
  have hx' (i) (hi : i ≤ n) : x i = cls M N' (f' i) := (hx i hi).trans (cls_lift hN _)
  have hy' (i) (hi : i ≤ n) : y i = cls M N' (g' i) := (hy i hi).trans (cls_lift hN _)
  have G0 : prodMem M N' {ys | ys ∘ Fin.castLE hN ∈ S₂} := (prodMem_lift_iff M hN).mpr hS₂
  have G1 : prodMem M N' {ys | ∀ j₁ ∈ Finset.range k, ∀ j₂ ∈ Finset.range k, j₁ < j₂ →
      p j₁ ys < p j₂ ys} :=
    prodMem_biInter_finset M _ fun j₁ h₁ => prodMem_biInter_finset M _ fun j₂ h₂ => by
      have k₁ := Finset.mem_range.mp h₁
      have k₂ := Finset.mem_range.mp h₂
      by_cases l : j₁ < j₂
      · have := rr.mono _ (aF j₁ k₁) _ (aF j₂ k₂) (astrict j₁ j₂ l k₂)
        rw [hp j₁ k₁, hp j₂ k₂] at this
        exact prodMem_mono M (fun _ hx _ => hx) (cls_lt.mp this)
      · exact prodMem_mono M (fun _ _ c => absurd c l) (prodMem_univ M N')
  have G2 : prodMem M N' {ys | ∀ j ∈ Finset.range k, e' j ys < f' 0 ys → p j ys = e' j ys} :=
    prodMem_biInter_finset M _ fun j hj => by
      have kj := Finset.mem_range.mp hj
      by_cases l : a j < x 0
      · have := rr.fix _ (aF j kj) l
        rw [hp j kj, ha j] at this
        exact prodMem_mono M (fun _ hx _ => hx) (cls_eq.mp this)
      · have : ¬ prodMem M N' {ys | e' j ys < f' 0 ys} := fun c =>
          l (by rw [ha j, hx' 0 (Nat.zero_le _)]; exact cls_lt.mpr c)
        exact prodMem_mono M (fun _ hx c => absurd c hx) ((prodMem_compl_iff M).mpr this)
  have G3 : prodMem M N' {ys | ∀ j ∈ Finset.range k, ∀ i ∈ Finset.range (n + 1),
      e' j ys = g' i ys → p j ys = f' i ys} :=
    prodMem_biInter_finset M _ fun j hj => prodMem_biInter_finset M _ fun i hi => by
      have kj := Finset.mem_range.mp hj
      have ni : i ≤ n := by have := Finset.mem_range.mp hi; omega
      by_cases l : a j = y i
      · have := rr.pin i ni (l ▸ aF j kj)
        rw [← l, hp j kj, hx' i ni] at this
        exact prodMem_mono M (fun _ hx _ => hx) (cls_eq.mp this)
      · have : ¬ prodMem M N' {ys | e' j ys = g' i ys} := fun c =>
          l (by rw [ha j, hy' i ni]; exact cls_eq.mpr c)
        exact prodMem_mono M (fun _ hx c => absurd c hx) ((prodMem_compl_iff M).mpr this)
  have G4 : prodMem M N' {ys | ∀ j ∈ Finset.range k, p j ys < f' n ys} :=
    prodMem_biInter_finset M _ fun j hj => by
      have kj := Finset.mem_range.mp hj
      have := rr.bound _ (aF j kj)
      rw [hp j kj, hx' n le_rfl] at this
      exact cls_lt.mp this
  let at_ (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0
  have G5 : prodMem M N' {ys | ∀ q : ℕ × List ℕ × List ℕ,
      (∀ i ≤ q.1, at_ q.2.1 i < k ∧ at_ q.2.2 i < k) →
      E q.1 (fun i => e' (at_ q.2.1 i) ys) (fun i => e' (at_ q.2.2 i) ys) →
      E q.1 (fun i => p (at_ q.2.1 i) ys) (fun i => p (at_ q.2.2 i) ys)} := by
    refine prodMem_countable (ι := ℕ × List ℕ × List ℕ) (fun q => {ys |
      (∀ i ≤ q.1, at_ q.2.1 i < k ∧ at_ q.2.2 i < k) →
      E q.1 (fun i => e' (at_ q.2.1 i) ys) (fun i => e' (at_ q.2.2 i) ys) →
      E q.1 (fun i => p (at_ q.2.1 i) ys) (fun i => p (at_ q.2.2 i) ys)}) fun q => ?_
    by_cases bd : ∀ i ≤ q.1, at_ q.2.1 i < k ∧ at_ q.2.2 i < k
    · by_cases eu : EU M q.1 (fun i => a (at_ q.2.1 i)) (fun i => a (at_ q.2.2 i))
      · have kept := rr.keep q.1 _ _ eu fun i hi => ⟨aF _ (bd i hi).1, aF _ (bd i hi).2⟩
        exact prodMem_mono M (fun _ hx _ _ => hx)
          (kept.at (fun i hi => hp _ (bd i hi).1) fun i hi => hp _ (bd i hi).2)
      · have : ¬ prodMem M N' {ys | E q.1 (fun i => e' (at_ q.2.1 i) ys)
            (fun i => e' (at_ q.2.2 i) ys)} := fun c =>
          eu ⟨N', fun i => e' (at_ q.2.1 i), fun i => e' (at_ q.2.2 i), fun i _ => ha _,
            fun i _ => ha _, c⟩
        exact prodMem_mono M (fun _ hx _ c => absurd c hx) ((prodMem_compl_iff M).mpr this)
    · exact prodMem_mono M (fun _ _ c => absurd c bd) (prodMem_univ M N')
  obtain ⟨ys, hys⟩ := prodMem_nonempty M (prodMem_inter M (prodMem_inter M (prodMem_inter M
    (prodMem_inter M (prodMem_inter M G0 G1) G2) G3) G4) G5)
  obtain ⟨⟨⟨⟨⟨m0, m1⟩, m2⟩, m3⟩, m4⟩, m5⟩ := hys
  let xs : Fin N → Ω := ys ∘ Fin.castLE hN
  have hxs : xs ∈ S₂ := m0
  let emb := (Fpt xs).orderEmbOfFin hxs.2
  have ee (j) (hj : j < k) : e' j ys = emb ⟨j, hj⟩ := e_eq xs hxs j hj
  have onto (w) (hw : w ∈ Fpt xs) : ∃ j : Fin k, emb j = w := by
    have : w ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hw
    exact this
  let idx (w : Ω) : ℕ := if hw : ∃ j : Fin k, emb j = w then hw.choose.1 else 0
  have idx_lt (w) (hw : w ∈ Fpt xs) : idx w < k := by
    simp only [idx, dif_pos (onto w hw)]; exact (onto w hw).choose.2
  have idx_eq (w) (hw : w ∈ Fpt xs) : e' (idx w) ys = w := by
    rw [ee _ (idx_lt w hw)]
    have := (onto w hw).choose_spec
    simp only [idx, dif_pos (onto w hw)]
    exact this
  have rk (j) (hj : j < k) : j ∈ Finset.range k := Finset.mem_range.mpr hj
  have bad : Response n (fun i => f i xs) (fun i => g i xs) E E (Fpt xs) fun w => p (idx w) ys := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro w₁ h₁ w₂ h₂ l
      refine m1 _ (rk _ (idx_lt w₁ h₁)) _ (rk _ (idx_lt w₂ h₂)) ?_
      have : emb ⟨idx w₁, idx_lt w₁ h₁⟩ < emb ⟨idx w₂, idx_lt w₂ h₂⟩ := by
        rw [← ee, ← ee, idx_eq w₁ h₁, idx_eq w₂ h₂]; exact l
      simpa using emb.lt_iff_lt.mp this
    · intro w hw l
      have := m2 _ (rk _ (idx_lt w hw)) (by rw [idx_eq w hw]; exact l)
      rw [idx_eq w hw] at this
      exact this
    · intro i hi hw
      exact m3 _ (rk _ (idx_lt _ hw)) i (Finset.mem_range.mpr (by omega)) (idx_eq _ hw)
    · exact fun w hw => m4 _ (rk _ (idx_lt w hw))
    · intro m u v old inF
      let q : ℕ × List ℕ × List ℕ :=
        (m, (List.range (m + 1)).map fun i => idx (u i), (List.range (m + 1)).map fun i => idx (v i))
      have su (i) (hi : i ≤ m) : at_ q.2.1 i = idx (u i) := getD_range _ _ hi
      have sv (i) (hi : i ≤ m) : at_ q.2.2 i = idx (v i) := getD_range _ _ hi
      have out := m5 q (fun i hi => ⟨by rw [su i hi]; exact idx_lt _ (inF i hi).1,
        by rw [sv i hi]; exact idx_lt _ (inF i hi).2⟩)
        (old.congr (fun i hi => by rw [su i hi, idx_eq _ (inF i hi).1])
          fun i hi => by rw [sv i hi, idx_eq _ (inF i hi).2])
      exact out.congr (fun i hi => by rw [su i hi]; rfl) fun i hi => by rw [sv i hi]; rfl
  have q : Fpt xs = (exF xs hxs.1).choose := dif_pos hxs.1
  rw [q] at bad
  exact (exF xs hxs.1).choose_spec.2 ⟨_, bad⟩

/-- **Łoś's theorem for joint pins.** -/
theorem los (n : ℕ) (x y : ℕ → IterUlt M) : E n x y ↔ EU M n x y :=
  (E_unique (EU M) (fun n x y => ⟨EU.forward, fun h => EU.backward h.1 h.2⟩) n x y).symm

theorem los_cls {n N : ℕ} {f g : ℕ → (Fin N → Ω) → Ω} :
    E n (fun i => cls M N (f i)) (fun i => cls M N (g i)) ↔
      prodMem M N {xs | E n (fun i => f i xs) (fun i => g i xs)} :=
  ⟨fun h => ((los _ _ _).mp h).at (fun _ _ => rfl) fun _ _ => rfl,
    fun h => (los _ _ _).mpr ⟨N, f, g, fun _ _ => rfl, fun _ _ => rfl, h⟩⟩

/-! ### The seeds carry every comparable row -/

theorem prodMem_all_mem {D : Set Ω} (hD : D ∈ M.U) :
    ∀ N : ℕ, prodMem M N {xs | ∀ i, xs i ∈ D}
  | 0 => fun i => i.elim0
  | N + 1 => by
    change {x : Ω | prodMem M N {xs | Fin.cons x xs ∈ {xs : Fin (N + 1) → Ω | ∀ i, xs i ∈ D}}} ∈ M.U
    refine Filter.mem_of_superset hD fun x hx => ?_
    refine prodMem_mono M (fun xs hxs => ?_) (prodMem_all_mem hD N)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hx
    · simpa using hxs j

open LogicUnity.CrossRepo.SubtleReflection (HomogFor) in
/-- A measure-one set all of whose increasing lists are charts for the types of `E`. -/
theorem chart_set (M : NormalMeasure Ω) : ∃ G ∈ M.U, ∀ (N : ℕ) (X : ℕ → Ω),
    (∀ i j, i < j → j ≤ N → X i < X j) → (∀ i ≤ N, X i ∈ G) → HomogFor (types (Ω := Ω)) N X := by
  classical
  choose R RU hom using fun (q : ℕ × ℕ × List Ω) =>
    M.rowbottom q.1 (fun s => (q.2.2, q.2.1) ∈ types (Ω := Ω) s)
  let L : ℕ × ℕ → Set Ω := fun nm =>
    {x | ∀ p : List Ω, (∀ y ∈ p, y < x) → x ∈ R (nm.1, nm.2, p)}
  have LU : ∀ nm, L nm ∈ M.U := fun nm => M.diag_list _ fun p => RU _
  refine ⟨⋂ k, L (Nat.unpair k), M.countable _ fun k => LU _, fun N X inc XG => ⟨inc, ?_⟩⟩
  intro I J pI pJ IJ bdJ i₀ hd p m lo mem
  have XL (k) (hk : k ≤ N) (a b : ℕ) : X k ∈ L (a, b) := by
    have := Set.mem_iInter.mp (XG k hk) (Nat.pair a b)
    rwa [Nat.unpair_pair] at this
  have mono (i j) (ij : i ≤ j) (hj : j ≤ N) : X i ≤ X j := by
    rcases ij.eq_or_lt with rfl | l
    exacts [le_rfl, (inc i j l hj).le]
  have len := IJ.length_eq
  have bdI : ∀ i ∈ I, i ≤ N := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    have := (List.forall₂_iff_get.mp IJ).2 k hk (by omega)
    simp only [List.get_eq_getElem] at this
    exact this.trans (bdJ _ (List.getElem_mem _))
  have i0le : ∀ i ∈ I, i₀ ≤ i := by
    intro i hi
    cases I with
    | nil => simp at hi
    | cons a I' =>
      simp at hd; subst hd
      rcases List.mem_cons.mp hi with rfl | hi
      · exact le_rfl
      · exact (List.rel_of_pairwise_cons pI hi).le
  have j0le : ∀ j ∈ J, i₀ ≤ j := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
    have := (List.forall₂_iff_get.mp IJ).2 k (by omega) hk
    simp only [List.get_eq_getElem] at this
    exact (i0le _ (List.getElem_mem _)).trans this
  have inR : ∀ (K : List ℕ), (∀ i ∈ K, i₀ ≤ i) → (∀ i ∈ K, i ≤ N) →
      ∀ x ∈ K.map X, x ∈ R (I.length, m, p) := by
    intro K hK bK x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact XL i (bK i hi) _ _ p fun y hy => lt_of_lt_of_le (lo y hy) (mono _ _ (hK i hi) (bK i hi))
  have pw (K : List ℕ) (pK : K.Pairwise (· < ·)) (bK : ∀ i ∈ K, i ≤ N) :
      (K.map X).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact pK.imp_of_mem fun {a b} _ hb ab => inc a b ab (bK b hb)
  exact (hom (I.length, m, p) (I.map X) (J.map X) (by simp) (by simp [len]) (pw I pI bdI)
    (pw J pJ bdJ) (inR I i0le bdI) (inR J j0le bdJ)).mpr mem

/-- **Every comparable pair of index lists is a row on the seeds**, at every width. -/
theorem seed_rows (M : NormalMeasure Ω) {n : ℕ} {I K : ℕ → ℕ}
    (hI : ∀ i j, i < j → j ≤ n → I i < I j) (hK : ∀ i j, i < j → j ≤ n → K i < K j)
    (le : ∀ i ≤ n, I i ≤ K i) :
    E n (fun i => seed (M := M) (I i)) (fun i => seed (M := M) (K i)) := by
  let N := K n + 1
  let π (i : ℕ) : (Fin N → Ω) → Ω := fun xs => xs ⟨min i (K n), by omega⟩
  have sd (i) (hi : i ≤ K n) : seed (M := M) i = cls M N (π i) := by
    refine (cls_lift (M := M) (show i + 1 ≤ N by omega) fun xs => xs (Fin.last i)).trans ?_
    refine congrArg (cls M N) (funext fun xs => ?_)
    change xs (Fin.castLE _ (Fin.last i)) = xs ⟨min i (K n), _⟩
    congr 1
    exact Fin.ext (by simp [Nat.min_eq_left hi])
  have Kn (i) (hi : i ≤ n) : K i ≤ K n := by
    rcases hi.eq_or_lt with rfl | l
    exacts [le_rfl, (hK i n l le_rfl).le]
  obtain ⟨G, GU, charts⟩ := chart_set M
  have row : E n (fun i => cls M N (π (I i))) (fun i => cls M N (π (K i))) := by
    refine los_cls.mpr (prodMem_mono M (fun xs hxs => ?_)
      (prodMem_inter M (prodMem_strictMono M N) (prodMem_all_mem GU N)))
    obtain ⟨sm, inG⟩ := hxs
    let X : ℕ → Ω := fun j => π j xs
    have H := charts (K n) X (fun i j ij jn => sm (by
      change (⟨min i (K n), _⟩ : Fin N) < ⟨min j (K n), _⟩
      simp only [Fin.mk_lt_mk]; omega)) fun i _ => inG _
    exact chart H hI hK le le_rfl
  exact row.congr (fun i hi => (sd _ ((le i hi).trans (Kn i hi))).symm)
    fun i hi => (sd _ (Kn i hi)).symm

/-- The seeds form a path with any number of joint pins. -/
theorem seed_path (M : NormalMeasure Ω) (k N : ℕ) : Path k N (seed (M := M)) :=
  ⟨fun _ _ ij _ => seed_strictMono M ij, fun i _ =>
    seed_rows M (I := fun j => i + j) (K := fun j => i + 1 + j) (by intros; omega)
      (by intros; omega) (by intros; omega)⟩

/-- So the first seed is not the least start of such a path. -/
theorem seed_not_least (M : NormalMeasure Ω) (k N : ℕ) (kN : k + 2 ≤ N) :
    ∃ Y : ℕ → IterUlt M, Path k N Y ∧ Y 0 < seed (M := M) 0 :=
  (seed_path M k N).smaller kN ((seed_path M (k + 1) (k + 2)).2 0 (by omega))

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed in
/-- **Every valid Qi pattern is certified on the seeds** by the joint-pin relation. -/
theorem seed_cert (M : NormalMeasure Ω) {P : Pat} (v : Valid P) :
    ReflectionCertificates.CleanRows.Cert (system (IterUlt M)) P (seed (M := M)) := by
  have act {L : List ℕ} {l : ℕ} (inc : L.Pairwise (· < ·)) (l0 : 0 < l) (fit : l < L.length) :
      Act (L.map (seed (M := M))) l := by
    obtain ⟨n, hn⟩ : ∃ n, L.length = n + l + 1 := ⟨L.length - l - 1, by omega⟩
    have get (i) (hi : i < L.length) : L.getD i 0 = L[i] := List.getD_eq_getElem _ _ hi
    have mono (i j) (ij : i < j) (hj : j < L.length) : L.getD i 0 < L.getD j 0 := by
      rw [get i (by omega), get j hj]
      exact List.pairwise_iff_getElem.mp inc _ _ _ hj ij
    refine ⟨l0, n, fun i => seed (M := M) (L.getD i 0), ?_, ?_⟩
    · apply List.ext_getElem (by simp [hn])
      intro i h1 h2
      simp only [List.length_map] at h1
      simp [List.getElem?_eq_getElem h1]
    · exact seed_rows M (I := fun i => L.getD i 0) (K := fun i => L.getD (i + l) 0)
        (fun i j ij jn => mono i j ij (by omega)) (fun i j ij jn => mono _ _ (by omega) (by omega))
        fun i hi => (mono i (i + l) (by omega) (by omega)).le
  refine ⟨fun i j ij _ => seed_strictMono M ij, ?_⟩
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have row := v.rows i hi
  refine ⟨fun _ => act row.increasing row.step_pos (by have := row.step_fits; omega), ?_⟩
  intro p a b eq
  have inc := row.increasing
  rw [eq] at inc
  exact act (L := [p, a, b]) (inc.sublist (List.sublist_append_right [0, 1, 2] [p, a, b]))
    (by omega) (by simp)

end LogicUnity.CrossRepo.JointPins

#print axioms LogicUnity.CrossRepo.JointPins.seed_cert
#print axioms LogicUnity.CrossRepo.JointPins.los
#print axioms LogicUnity.CrossRepo.JointPins.seed_rows
#print axioms LogicUnity.CrossRepo.JointPins.seed_path
