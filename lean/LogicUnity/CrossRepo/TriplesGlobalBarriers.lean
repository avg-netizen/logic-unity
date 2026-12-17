import LogicUnity.CrossRepo.RoadmapTriples
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# `TRIPLES` — Unconditional `Fin 4` Intersection Closure, Minimal-Base Barriers,
# `HasDisjointRoofs` Divisibility, and `ω ^ (ω + 1)` Chain Lower Bounds

For `ROADMAP.md` active target `TRIPLES` (explicitly excluding the shelved 4-point clique
`(T, T, T, T)` and G35), this standalone module compiles directly against repo HEAD `f8e6e50`
and proves:

1. **General reflection & barrier laws** for `RecursiveTriples.T` over any well-order `Ω`:
   - `T_limit_roof_iff`: for any limit-like `c` and `a < b < c`,
     `T a b c ↔ ∀ z, b < z → z < c → T a b z`.
   - `not_T_of_minimal_base`: if `w : Fin (m + 1) → Ω` realizes a positive `T`-diagram `P`
     with `w 0` minimal among all realizations of `P`, then `∀ b c, w (Fin.last m) < c → ¬ T (w 0) b c`.
   - `HasDisjointRoofs k a` and `cofinal_pred_of_hasDisjointRoofs`: if `a` starts `k + 1`
     triples with strictly increasing roofs, then `{ x < a | HasDisjointRoofs k x }` is cofinal in `a`.
   - `limit_of_limits_of_two_triples` & `unique_triple_of_not_limit_of_limits`: any `a` that is
     not a limit of limit-like points starts at most one `T`-triple `(b, c)` in all of `Ω`, and
     its roof `c` is an immediate successor of `b`.
   - `cofinal_left_of_two_roofs`: if `T a b c` and `T a b d` (`c < d`), then
     `{ x < a | ∃ y, a < y ∧ y < b ∧ T x a y }` is cofinal in `a`.
   - `cofinal_limit_roof_of_chain`: if `T a b c` and `T a c d`, then
     `{ x < a | ∃ y, x < y ∧ y < a ∧ T x y a }` is cofinal in `a`.

2. **Unconditional `Fin 4` intersection closure (`IntersectionClosed Ordinal.{0} 4`):**
   - `fin4_inter_cases`: every pairwise intersection of two `fourLawsClosed` tables on `Fin 4`
     is either one of the two tables or one of `∅`, `{(0,1,2)}`, `{(0,2,3)}`.
   - `intersectionClosed_fin4_of_three` and `intersectionClosed_ordinal_fin4`:
     `IntersectionClosed Ordinal.{0} 4` holds unconditionally in ZFC (via explicit realizations
     below `ω ^ 2 + 5`).

3. **`Ordinal.{0}` divisibility, unique-triple law at `α + ω`, and `ω ^ (ω + 1)` chain bound:**
   - `omega_pow_dvd_of_hasDisjointRoofs`: `HasDisjointRoofs k a → (ω : O) ^ (k : O) ∣ a`.
   - `unique_triple_at_add_omega`: for every `α : Ordinal.{0}`, `α + ω` starts at most one
     `T`-triple `(b, c)` in all of `Ordinal.{0}`, and `c = b + 1`.
   - `omega_pow_omega_dvd_of_limit_roof`: `T a b c → IsLimitLike c → ω ^ ω ∣ a ∧ 0 < a`.
   - `omega_pow_omega_add_one_dvd_of_chain`: `T a b c → T a c d → ω ^ (ω + 1) ∣ a ∧ 0 < a`,
     sharpening the lower bound for `(T, F, T, F)` and `(T, T, T, F)` from `ω^ω + ω·2` to
     `ω ^ (ω + 1) ≤ v 0`.
   - `omega_sq_dvd_of_two_roofs`: `T a b c → T a b d → c < d → ω ^ 2 ∣ a ∧ 0 < a`.
   - Global `ω ^ ω` and `ω ^ ω + ω` classification corollaries (`not_T_W_of_gt_sharedTop`,
     `T_W_add_omega_unique_of_witness`) directly connecting `not_T_of_minimal_base` and
     `unique_triple_at_add_omega` to the `[ω ^ ω, ω ^ ω + ω + 3]` witness theorems.
-/

namespace LogicUnity.CrossRepo.TriplesGlobalBarriers
open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples
open LogicUnity.CrossRepo.RoadmapTriples
open Ordinal

private abbrev O := Ordinal.{0}

/-! ## 1. General reflection, barrier, and cofinality laws over any well-order -/

/-- A point `a` in a linear order is limit-like: nonzero with no immediate predecessor. -/
def IsLimitLike {Ω : Type*} [LinearOrder Ω] (a : Ω) : Prop :=
  (∃ z, z < a) ∧ (∀ x < a, ∃ y, x < y ∧ y < a)

/-- A point `a` is a limit of limit-like points. -/
def IsLimitOfLimits {Ω : Type*} [LinearOrder Ω] (a : Ω) : Prop :=
  ∀ z < a, ∃ x, z < x ∧ x < a ∧ IsLimitLike x

/-- Every first coordinate of a `T`-triple is limit-like. -/
theorem limit_like_of_T {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b c : Ω} (h : T a b c) : IsLimitLike a := by
  classical
  obtain ⟨ab, bc, r⟩ := (unfold_T a b c).mp h
  constructor
  · obtain ⟨f, hm, _, hpin, _, _⟩ := r {a, b} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [ab.trans bc, bc])
    exact ⟨f a, (hm a (by simp) b (by simp) ab).trans_eq (hpin (by simp))⟩
  · intro x xa
    obtain ⟨f, hm, hfix, hpin, _, _⟩ := r {x, a, b} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [xa.trans (ab.trans bc), ab.trans bc, bc])
    exact ⟨f a, (hfix x (by simp) xa).symm.trans_lt (hm x (by simp) a (by simp) xa),
      (hm a (by simp) b (by simp) ab).trans_eq (hpin (by simp))⟩

/-- **Limit-roof characterization:** for any limit-like `c` and `a < b < c`,
    `T a b c` holds iff `T a b z` holds for every `z` with `b < z < c`. -/
theorem T_limit_roof_iff {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b c : Ω} (hc : IsLimitLike c) (hab : a < b) (hbc : b < c) :
    T a b c ↔ ∀ z, b < z → z < c → T a b z := by
  classical
  constructor
  · intro h z hbz hzc
    exact top_down h hbz hzc
  · intro hall
    refine (unfold_T a b c).mpr ⟨hab, hbc, ?_⟩
    intro F hF
    let G : Finset Ω := insert b F
    have hGne : G.Nonempty := Finset.insert_nonempty b F
    let m : Ω := G.max' hGne
    have hm_lt : m < c := by
      have hm_mem : m ∈ G := Finset.max'_mem G hGne
      rcases Finset.mem_insert.mp hm_mem with hmb | hmF
      · exact hmb ▸ hbc
      · exact hF m hmF
    obtain ⟨z, hmz, hzc⟩ := hc.2 m hm_lt
    have hbz : b < z := (Finset.le_max' G b (Finset.mem_insert_self b F)).trans_lt hmz
    have hFz : ∀ x ∈ F, x < z := fun x hx =>
      (Finset.le_max' G x (Finset.mem_insert_of_mem hx)).trans_lt hmz
    obtain ⟨_, _, r⟩ := (unfold_T a b z).mp (hall z hbz hzc)
    obtain ⟨f, hmono, hfix, hpin, hbd, hkeep⟩ := r F hFz
    refine ⟨f, hmono, hfix, hpin, hbd, ?_⟩
    intro i hi j hj k hk ⟨_, ht⟩
    have hres := hkeep i hi j hj k hk ⟨hFz k hk, ht⟩
    exact ⟨hres.1.trans hzc, hres.2⟩

/-- A finite positive `T`-diagram on `Fin (m + 1)`. -/
def RealizesPos {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] {m : ℕ}
    (P : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Prop) (w : Fin (m + 1) → Ω) : Prop :=
  StrictMono w ∧ ∀ i j k, P i j k → T (w i) (w j) (w k)

/-- **General minimal-base barrier theorem:** if `w` realizes a positive `T`-diagram `P`
    and `w 0` is minimal among all realizations of `P`, then no `T`-triple starting at `w 0`
    can have roof strictly above `w (Fin.last m)`. -/
theorem not_T_of_minimal_base {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] {m : ℕ}
    {P : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Prop} {w : Fin (m + 1) → Ω}
    (hw : RealizesPos P w)
    (hmin : ∀ v : Fin (m + 1) → Ω, RealizesPos P v → w 0 ≤ v 0)
    {b c : Ω} (hlast : w (Fin.last m) < c) : ¬ T (w 0) b c := by
  classical
  intro ht
  obtain ⟨hab, hbc, r⟩ := (unfold_T (w 0) b c).mp ht
  let F : Finset Ω := insert b (Finset.univ.image w)
  have hFlt : ∀ x ∈ F, x < c := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hbc
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hw.1.monotone (Fin.le_last i)).trans_lt hlast
  obtain ⟨f, hmono, _, hpin, _, hkeep⟩ := r F hFlt
  have hwmem : ∀ i : Fin (m + 1), w i ∈ F := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem w (Finset.mem_univ i))
  have hbmem : b ∈ F := Finset.mem_insert_self b _
  have hv_real : RealizesPos P (fun i => f (w i)) := by
    refine ⟨fun i j hij => hmono (w i) (hwmem i) (w j) (hwmem j) (hw.1 hij), ?_⟩
    intro i j k hp
    have hti := hw.2 i j k hp
    exact (hkeep (w i) (hwmem i) (w j) (hwmem j) (w k) (hwmem k) ⟨hFlt (w k) (hwmem k), hti⟩).2
  have hle : w 0 ≤ f (w 0) := hmin (fun i => f (w i)) hv_real
  have hlt : f (w 0) < w 0 := (hmono (w 0) (hwmem 0) b hbmem hab).trans_eq (hpin hbmem)
  exact not_lt_of_ge hle hlt

/-- `a` starts `k` `T`-triples with strictly increasing roofs. -/
def HasDisjointRoofs {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] (k : ℕ) (a : Ω) : Prop :=
  ∃ b c : Fin k → Ω, StrictMono c ∧ ∀ i : Fin k, T a (b i) (c i)

/-- **Cofinal predecessor law for `HasDisjointRoofs`:** if `a` starts `k + 1` triples with
    strictly increasing roofs, then points `x < a` starting `k` triples with strictly
    increasing roofs are cofinal in `a`. -/
theorem cofinal_pred_of_hasDisjointRoofs {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {k : ℕ} {a : Ω} (h : HasDisjointRoofs (k + 1) a) :
    ∀ z < a, ∃ x, z < x ∧ x < a ∧ HasDisjointRoofs k x := by
  classical
  obtain ⟨b, c, hc, ht⟩ := h
  intro z hz
  let bL := b (Fin.last k)
  let cL := c (Fin.last k)
  have hlast : T a bL cL := ht (Fin.last k)
  obtain ⟨habL, hbLcL, r⟩ := (unfold_T a bL cL).mp hlast
  let F : Finset Ω :=
    insert z (insert a (insert bL
      ((Finset.univ.image (fun i : Fin k => b i.castSucc)) ∪
       (Finset.univ.image (fun i : Fin k => c i.castSucc)))))
  have hFlt : ∀ x ∈ F, x < cL := by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hx
    rcases hx with rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hz.trans (habL.trans hbLcL)
    · exact habL.trans hbLcL
    · exact hbLcL
    · have hi := ((unfold_T _ _ _).mp (ht i.castSucc)).2.1
      exact hi.trans (hc (Fin.castSucc_lt_last i))
    · exact hc (Fin.castSucc_lt_last i)
  obtain ⟨f, hmono, hfix, hpin, _, hkeep⟩ := r F hFlt
  have hzF : z ∈ F := by simp [F]
  have haF : a ∈ F := by simp [F]
  have hbLF : bL ∈ F := by simp [F]
  have hbiF : ∀ i : Fin k, b i.castSucc ∈ F := fun i => by
    simp only [F, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
  have hciF : ∀ i : Fin k, c i.castSucc ∈ F := fun i => by
    simp only [F, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
  refine ⟨f a, ?_, ?_, fun i => f (b i.castSucc), fun i => f (c i.castSucc), ?_, ?_⟩
  · exact (hfix z hzF hz).symm.trans_lt (hmono z hzF a haF hz)
  · exact (hmono a haF bL hbLF habL).trans_eq (hpin hbLF)
  · intro i j hij
    exact hmono _ (hciF i) _ (hciF j) (hc (Fin.castSucc_lt_castSucc_iff.mpr hij))
  · intro i
    exact (hkeep a haF (b i.castSucc) (hbiF i) (c i.castSucc) (hciF i)
      ⟨hFlt _ (hciF i), ht i.castSucc⟩).2

/-- If `a` starts two `T`-triples with distinct roofs `c₁ < c₂`, then `a` is a limit of
    limit-like points. -/
theorem limit_of_limits_of_two_triples {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b₁ c₁ b₂ c₂ : Ω} (h₁ : T a b₁ c₁) (h₂ : T a b₂ c₂) (hc : c₁ < c₂) :
    IsLimitOfLimits a := by
  have h2 : HasDisjointRoofs 2 a := by
    refine ⟨![b₁, b₂], ![c₁, c₂], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hij <;> try omega
      exact hc
    · intro i; fin_cases i; exact h₁; exact h₂
  intro z hz
  obtain ⟨x, hzx, hxa, b', c', _, ht'⟩ := cofinal_pred_of_hasDisjointRoofs h2 z hz
  exact ⟨x, hzx, hxa, limit_like_of_T (ht' 0)⟩

/-- **Unique-triple law for non-limit-of-limits:** if `¬ IsLimitOfLimits a`, then `a` has at
    most one roof `c`, every roof `c` is an immediate successor of `b` (no element lies strictly
    between `b` and `c`), and `a` starts at most one `T`-triple `(b, c)` in all of `Ω`. -/
theorem unique_triple_of_not_limit_of_limits {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a : Ω} (hna : ¬ IsLimitOfLimits a) :
    (∀ b₁ c₁ b₂ c₂, T a b₁ c₁ → T a b₂ c₂ → c₁ = c₂) ∧
    (∀ b c, T a b c → ∀ w, b < w → w < c → False) ∧
    (∀ b₁ c₁ b₂ c₂, T a b₁ c₁ → T a b₂ c₂ → b₁ = b₂ ∧ c₁ = c₂) := by
  have hroof : ∀ b₁ c₁ b₂ c₂, T a b₁ c₁ → T a b₂ c₂ → c₁ = c₂ := by
    intro b₁ c₁ b₂ c₂ h₁ h₂
    rcases lt_trichotomy c₁ c₂ with hlt | heq | hgt
    · exact (hna (limit_of_limits_of_two_triples h₁ h₂ hlt)).elim
    · exact heq
    · exact (hna (limit_of_limits_of_two_triples h₂ h₁ hgt)).elim
  have himm : ∀ b c, T a b c → ∀ w, b < w → w < c → False := by
    intro b c h w hbw hwc
    have h' : T a b w := top_down h hbw hwc
    exact ne_of_lt hwc (hroof b w b c h' h)
  refine ⟨hroof, himm, ?_⟩
  intro b₁ c₁ b₂ c₂ h₁ h₂
  have hc : c₁ = c₂ := hroof b₁ c₁ b₂ c₂ h₁ h₂
  refine ⟨?_, hc⟩
  rcases lt_trichotomy b₁ b₂ with hlt | heq | hgt
  · have hb₂c₁ : b₂ < c₁ := hc ▸ ((unfold_T _ _ _).mp h₂).2.1
    exact (himm b₁ c₁ h₁ b₂ hlt hb₂c₁).elim
  · exact heq
  · have hb₁c₂ : b₁ < c₂ := hc ▸ ((unfold_T _ _ _).mp h₁).2.1
    exact (himm b₂ c₂ h₂ b₁ hgt hb₁c₂).elim

/-- **Cofinal-left-triple law for two roofs (`(T, T, F, F)` / `(T, T, T, F)`):**
    if `T a b c` and `T a b d` with `c < d`, then `{ x < a | ∃ y, a < y ∧ y < b ∧ T x a y }`
    is cofinal in `a`. -/
theorem cofinal_left_of_two_roofs {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b c d : Ω} (h₁ : T a b c) (h₂ : T a b d) (hcd : c < d) :
    ∀ z < a, ∃ x y, z < x ∧ x < a ∧ a < y ∧ y < b ∧ T x a y := by
  classical
  obtain ⟨hab, hbc, _⟩ := (unfold_T a b c).mp h₁
  obtain ⟨_, hbd, r⟩ := (unfold_T a b d).mp h₂
  intro z hz
  obtain ⟨f, hmono, hfix, hpin, hbd', hkeep⟩ := r {z, a, b, c} (by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hz.trans (hab.trans hbd)
    · exact hab.trans hbd
    · exact hbd
    · exact hcd)
  have hfz : f z = z := hfix z (by simp) hz
  have hfb : f b = a := hpin (by simp)
  have ht : T (f a) (f b) (f c) :=
    (hkeep a (by simp) b (by simp) c (by simp) ⟨hcd, h₁⟩).2
  rw [hfb] at ht
  exact ⟨f a, f c,
    hfz ▸ hmono z (by simp) a (by simp) hz,
    (hmono a (by simp) b (by simp) hab).trans_eq hfb,
    hfb ▸ hmono b (by simp) c (by simp) hbc,
    hbd' c (by simp),
    ht⟩

/-- **Cofinal-limit-roof law for chains (`(T, F, T, F)` / `(T, T, T, F)`):**
    if `T a b c` and `T a c d`, then `{ x < a | ∃ y, x < y ∧ y < a ∧ T x y a }`
    is cofinal in `a` (and `a` is limit-like). -/
theorem cofinal_limit_roof_of_chain {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b c d : Ω} (h₁ : T a b c) (h₂ : T a c d) :
    IsLimitLike a ∧ ∀ z < a, ∃ x y, z < x ∧ x < y ∧ y < a ∧ T x y a := by
  classical
  obtain ⟨hab, hbc, _⟩ := (unfold_T a b c).mp h₁
  obtain ⟨_, hcd, r⟩ := (unfold_T a c d).mp h₂
  refine ⟨limit_like_of_T h₁, ?_⟩
  intro z hz
  obtain ⟨f, hmono, hfix, hpin, _, hkeep⟩ := r {z, a, b, c} (by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hz.trans ((hab.trans hbc).trans hcd)
    · exact (hab.trans hbc).trans hcd
    · exact hbc.trans hcd
    · exact hcd)
  have hfz : f z = z := hfix z (by simp) hz
  have hfc : f c = a := hpin (by simp)
  have ht : T (f a) (f b) (f c) :=
    (hkeep a (by simp) b (by simp) c (by simp) ⟨hcd, h₁⟩).2
  rw [hfc] at ht
  exact ⟨f a, f b,
    hfz ▸ hmono z (by simp) a (by simp) hz,
    hmono a (by simp) b (by simp) hab,
    (hmono b (by simp) c (by simp) hbc).trans_eq hfc,
    ht⟩

/-! ## 2. `Ordinal.{0}` divisibility, unique-triple law at `α + ω`, and `ω ^ (ω + 1)` chain bound -/

/-- No `T`-triple in `Ordinal.{0}` with middle `a + 1` can have roof `> a + 2`. -/
theorem not_T_succ_gt_two {a c : O} (hc : a + 2 < c) : ¬ T a (a + 1) c := by
  intro h
  have h12 : a + 1 < a + 2 := by
    rw [add_lt_add_iff_left]; norm_num
  have h0 : T a (a + 1) (a + 2) := top_down h h12 hc
  have hpos : (0 : O) < a := by
    obtain ⟨z, hz⟩ := (limit_like_of_T h).1
    exact (zero_le : (0 : O) ≤ z).trans_lt hz
  obtain ⟨_, y, _, _, hay, hyb, _⟩ := cofinal_left_of_two_roofs h0 h hc 0 hpos
  rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hyb
  exact not_lt_of_ge hyb hay

private lemma omegaPow_pos (n : ℕ) : (0 : O) < (ω : O) ^ (n : O) :=
  Ordinal.opow_pos (n : O) Ordinal.omega0_pos

private lemma omegaPow_ne_zero (n : ℕ) : (ω : O) ^ (n : O) ≠ 0 :=
  ne_of_gt (omegaPow_pos n)

private lemma omegaPow_succ (n : ℕ) :
    (ω : O) ^ ((n + 1 : ℕ) : O) = (ω : O) ^ (n : O) * ω := by
  rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]

private lemma lt_add_omega_iff {α x : O} :
    x < α + ω ↔ x < α ∨ ∃ n : ℕ, x = α + (n : O) := by
  constructor
  · intro hx
    by_cases h : x < α
    · exact Or.inl h
    · right
      have hle : α ≤ x := le_of_not_gt h
      have hsub : x - α < ω := by
        by_contra hge
        have hle' : α + ω ≤ α + (x - α) := add_le_add_right (le_of_not_gt hge) α
        rw [Ordinal.add_sub_cancel_of_le hle] at hle'
        exact not_lt_of_ge hle' hx
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hsub
      exact ⟨n, by rw [← hn, Ordinal.add_sub_cancel_of_le hle]⟩
  · rintro (h | ⟨n, rfl⟩)
    · exact h.trans (lt_add_of_pos_right α Ordinal.omega0_pos)
    · exact (add_lt_add_iff_left α).mpr (Ordinal.natCast_lt_omega0 n)

private lemma not_limit_like_add_nat_succ (α : O) (n : ℕ) :
    ¬ IsLimitLike (α + ((n + 1 : ℕ) : O)) := by
  intro h
  have hlt : α + (n : O) < α + ((n + 1 : ℕ) : O) := by
    rw [add_lt_add_iff_left, Nat.cast_lt]; omega
  obtain ⟨y, hy1, hy2⟩ := h.2 (α + (n : O)) hlt
  have hsucc : α + ((n + 1 : ℕ) : O) = Order.succ (α + (n : O)) := by
    rw [Order.succ_eq_add_one, add_assoc, Nat.cast_add, Nat.cast_one]
  rw [hsucc, Order.lt_succ_iff] at hy2
  exact not_lt_of_ge hy2 hy1

private lemma not_limit_of_limits_add_omega (α : O) :
    ¬ IsLimitOfLimits (α + ω) := by
  intro h
  obtain ⟨x, hαx, hxω, hlim⟩ := h α (lt_add_of_pos_right α Ordinal.omega0_pos)
  rcases lt_add_omega_iff.mp hxω with hlt | ⟨n, rfl⟩
  · exact not_lt_of_ge hαx.le hlt
  · cases n with
    | zero => simp at hαx
    | succ m => exact not_limit_like_add_nat_succ α m hlim

/-- **Unique-triple law at `α + ω`:** for every `α : Ordinal.{0}`, `α + ω` starts at most
    one `T`-triple `(b, c)` in all of `Ordinal.{0}`, and its roof satisfies `c = b + 1`. -/
theorem unique_triple_at_add_omega (α : O) :
    (∀ b₁ c₁ b₂ c₂, T (α + ω) b₁ c₁ → T (α + ω) b₂ c₂ → b₁ = b₂ ∧ c₁ = c₂) ∧
    (∀ b c, T (α + ω) b c → c = b + 1) := by
  have ⟨_, himm, huniq⟩ := unique_triple_of_not_limit_of_limits (not_limit_of_limits_add_omega α)
  refine ⟨huniq, ?_⟩
  intro b c h
  have hbc : b < c := ((unfold_T _ _ _).mp h).2.1
  have hle : b + 1 ≤ c := by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt hbc
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq.symm
  · exact (himm b c h (b + 1) (lt_add_of_pos_right b zero_lt_one) hlt).elim

/-- In `Ordinal.{0}`, every limit-like ordinal is divisible by `ω` and positive. -/
theorem omega_dvd_of_limit_like {a : O} (h : IsLimitLike a) : (ω : O) ∣ a ∧ (0 : O) < a := by
  have hpos : (0 : O) < a := by
    obtain ⟨z, hz⟩ := h.1
    exact (zero_le : (0 : O) ≤ z).trans_lt hz
  refine ⟨?_, hpos⟩
  have hmod : a % ω = 0 := by
    by_contra hne
    have hlt : a % ω < ω := Ordinal.mod_lt a (ne_of_gt Ordinal.omega0_pos)
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hlt
    cases n with
    | zero => exact hne (by simpa using hn)
    | succ m =>
      have hdiv : ω * (a / ω) + ((m + 1 : ℕ) : O) = a := by
        rw [← hn, Ordinal.div_add_mod]
      exact not_limit_like_add_nat_succ (ω * (a / ω)) m (hdiv.symm ▸ h)
  have hdiv := Ordinal.div_add_mod a ω
  rw [hmod, add_zero] at hdiv
  exact ⟨a / ω, hdiv.symm⟩

/-- If `d > 0` and multiples of `d` are cofinal below `a > 0`, then `d * ω ∣ a`. -/
private lemma mul_omega_dvd_of_cofinal_dvd {d a : O} (hd : 0 < d) (_ha : 0 < a)
    (hcof : ∀ z < a, ∃ x, z < x ∧ x < a ∧ d ∣ x) : d * ω ∣ a := by
  have hdne : d ≠ 0 := ne_of_gt hd
  have hdwne : d * ω ≠ 0 := mul_ne_zero hdne (ne_of_gt Ordinal.omega0_pos)
  have hmod : a % (d * ω) = 0 := by
    by_contra hne
    let q := a / (d * ω)
    let r := a % (d * ω)
    have hr_pos : 0 < r := lt_of_le_of_ne zero_le (Ne.symm hne)
    have hr_lt : r < d * ω := Ordinal.mod_lt a hdwne
    have ha_eq : d * ω * q + r = a := Ordinal.div_add_mod a (d * ω)
    let m := r / d
    let s := r % d
    have hr_eq : d * m + s = r := Ordinal.div_add_mod r d
    have hs_lt : s < d := Ordinal.mod_lt r hdne
    have hm_lt : m < ω := by
      by_contra hge
      have hle : d * ω ≤ d * m := mul_le_mul_right (le_of_not_gt hge) d
      have : d * ω ≤ r := hle.trans (by rw [← hr_eq]; exact le_self_add)
      exact not_lt_of_ge this hr_lt
    by_cases hs0 : s = 0
    · -- r = d * m with 0 < m < ω
      have hm_pos : 0 < m := by
        by_contra hz
        have hm0 : m = 0 := le_antisymm (le_of_not_gt hz) zero_le
        rw [hm0, mul_zero, hs0, add_zero] at hr_eq
        exact ne_of_gt hr_pos hr_eq.symm
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hm_lt
      cases k with
      | zero => exact (ne_of_gt hm_pos) (by simpa using hk)
      | succ k' =>
        let z := d * ω * q + d * (k' : O)
        have hz_lt : z < a := by
          rw [← ha_eq, ← hr_eq, hs0, add_zero, hk]
          rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hd, Nat.cast_lt]
          omega
        obtain ⟨x, hzx, hxa, ⟨u, rfl⟩⟩ := hcof z hz_lt
        have hz_eq : z = d * (ω * q + (k' : O)) := by
          simp only [z, mul_add, mul_assoc]
        have ha_eq' : a = d * (ω * q + ((k' + 1 : ℕ) : O)) := by
          rw [← ha_eq, ← hr_eq, hs0, add_zero, hk, mul_add, mul_assoc]
        rw [hz_eq, mul_lt_mul_iff_right₀ hd] at hzx
        rw [ha_eq', mul_lt_mul_iff_right₀ hd] at hxa
        have hsucc : ω * q + ((k' + 1 : ℕ) : O) = Order.succ (ω * q + (k' : O)) := by
          rw [Order.succ_eq_add_one, add_assoc, Nat.cast_add, Nat.cast_one]
        rw [hsucc, Order.lt_succ_iff] at hxa
        exact not_lt_of_ge hxa hzx
    · -- s > 0: z = d * ω * q + d * m < a, and a < z + d
      let z := d * ω * q + d * m
      have hz_lt : z < a := by
        rw [← ha_eq, ← hr_eq, ← add_assoc]
        exact lt_add_of_pos_right z (lt_of_le_of_ne zero_le (Ne.symm hs0))
      obtain ⟨x, hzx, hxa, ⟨u, rfl⟩⟩ := hcof z hz_lt
      have hz_eq : z = d * (ω * q + m) := by simp only [z, mul_add, mul_assoc]
      rw [hz_eq, mul_lt_mul_iff_right₀ hd] at hzx
      have hsucc : ω * q + m + 1 ≤ u := by
        rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hzx
      have hx_ge : z + d ≤ d * u := by
        have : d * (ω * q + m + 1) ≤ d * u := mul_le_mul_right hsucc d
        simpa [hz_eq, mul_add] using this
      have ha_lt : a < z + d := by
        rw [← ha_eq, ← hr_eq, ← add_assoc]
        exact (add_lt_add_iff_left z).mpr hs_lt
      exact not_lt_of_ge hx_ge (hxa.trans ha_lt)
  have hdiv := Ordinal.div_add_mod a (d * ω)
  rw [hmod, add_zero] at hdiv
  exact ⟨a / (d * ω), hdiv.symm⟩

/-- **`HasDisjointRoofs` divisibility theorem:** if `a : Ordinal.{0}` starts `k` `T`-triples
    with strictly increasing roofs, then `ω ^ k ∣ a` (and `0 < a` when `k ≥ 1`). -/
theorem omega_pow_dvd_of_hasDisjointRoofs :
    ∀ k : ℕ, ∀ a : O, HasDisjointRoofs k a →
      ((ω : O) ^ (k : O) ∣ a) ∧ (0 < k → (0 : O) < a) := by
  intro k
  induction k with
  | zero =>
    intro a _
    exact ⟨by simp, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | succ k ih =>
    intro a h
    cases k with
    | zero =>
      obtain ⟨b, c, _, ht⟩ := h
      have ⟨hdvd, hpos⟩ := omega_dvd_of_limit_like (limit_like_of_T (ht 0))
      exact ⟨by simpa using hdvd, fun _ => hpos⟩
    | succ k' =>
      obtain ⟨b, c, hc', ht⟩ := h
      have hpos : 0 < a := (omega_dvd_of_limit_like (limit_like_of_T (ht 0))).2
      refine ⟨?_, fun _ => hpos⟩
      rw [omegaPow_succ (k' + 1)]
      apply mul_omega_dvd_of_cofinal_dvd (omegaPow_pos (k' + 1)) hpos
      intro z hz
      obtain ⟨x, hzx, hxa, hx⟩ := cofinal_pred_of_hasDisjointRoofs ⟨b, c, hc', ht⟩ z hz
      exact ⟨x, hzx, hxa, (ih x hx).1⟩

/-- If `ω ^ k ∣ a` for every `k : ℕ`, then `ω ^ ω ∣ a`. -/
private lemma omega_pow_omega_dvd_of_all_nat {a : O}
    (h : ∀ k : ℕ, (ω : O) ^ (k : O) ∣ a) : (ω : O) ^ (ω : O) ∣ a := by
  have hWpos : (0 : O) < (ω : O) ^ (ω : O) := Ordinal.opow_pos ω Ordinal.omega0_pos
  have hmod : a % ((ω : O) ^ (ω : O)) = 0 := by
    by_contra hne
    let r := a % ((ω : O) ^ (ω : O))
    have hr_pos : 0 < r := lt_of_le_of_ne zero_le (Ne.symm hne)
    have hr_lt : r < (ω : O) ^ (ω : O) := Ordinal.mod_lt a (ne_of_gt hWpos)
    have hlog_lt : Ordinal.log ω r < ω := by
      by_contra hge
      have h1 : (ω : O) ^ (ω : O) ≤ (ω : O) ^ (Ordinal.log ω r) :=
        (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone (le_of_not_gt hge)
      have h2 : (ω : O) ^ (Ordinal.log ω r) ≤ r :=
        Ordinal.opow_log_le_self ω (ne_of_gt hr_pos)
      exact not_lt_of_ge (h1.trans h2) hr_lt
    obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hlog_lt
    have hrk : r < (ω : O) ^ ((m + 1 : ℕ) : O) := by
      have h1 := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 r
      rw [hm, Order.succ_eq_add_one] at h1
      simpa [Nat.cast_add, Nat.cast_one] using h1
    let k := m + 1
    have hk_dvd_W : (ω : O) ^ (k : O) ∣ (ω : O) ^ (ω : O) := by
      refine ⟨(ω : O) ^ ((ω : O) - (k : O)), ?_⟩
      rw [← Ordinal.opow_add, Ordinal.add_sub_cancel_of_le (Ordinal.natCast_lt_omega0 k).le]
    have hk_dvd_q : (ω : O) ^ (k : O) ∣ (ω : O) ^ (ω : O) * (a / ((ω : O) ^ (ω : O))) :=
      dvd_mul_of_dvd_left hk_dvd_W _
    obtain ⟨u, hu⟩ := h k
    obtain ⟨v, hv⟩ := hk_dvd_q
    have ha_eq : (ω : O) ^ (ω : O) * (a / ((ω : O) ^ (ω : O))) + r = a :=
      Ordinal.div_add_mod a ((ω : O) ^ (ω : O))
    rw [hv, hu] at ha_eq
    have hv_lt_u : v < u := by
      by_contra hge
      have hle : (ω : O) ^ (k : O) * u ≤ (ω : O) ^ (k : O) * v :=
        mul_le_mul_right (le_of_not_gt hge) _
      have : (ω : O) ^ (k : O) * v < (ω : O) ^ (k : O) * u := by
        rw [← ha_eq]; exact lt_add_of_pos_right _ hr_pos
      exact not_lt_of_ge hle this
    have hv1 : v + 1 ≤ u := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hv_lt_u
    have hle_a : (ω : O) ^ (k : O) * v + (ω : O) ^ (k : O) ≤ (ω : O) ^ (k : O) * u := by
      simpa [mul_add] using mul_le_mul_right hv1 ((ω : O) ^ (k : O))
    rw [← ha_eq, add_le_add_iff_left] at hle_a
    exact not_lt_of_ge hle_a hrk
  have hdiv := Ordinal.div_add_mod a ((ω : O) ^ (ω : O))
  rw [hmod, add_zero] at hdiv
  exact ⟨a / ((ω : O) ^ (ω : O)), hdiv.symm⟩

/-- **Limit-roof divisibility theorem:** if `T a b c` holds in `Ordinal.{0}` and `c` is
    limit-like, then `ω ^ ω ∣ a` and `0 < a` (hence `ω ^ ω ≤ a`). -/
theorem omega_pow_omega_dvd_of_limit_roof {a b c : O} (h : T a b c) (hc : IsLimitLike c) :
    (ω : O) ^ (ω : O) ∣ a ∧ (0 : O) < a := by
  have hbc : b < c := ((unfold_T _ _ _).mp h).2.1
  have hpos : 0 < a := (omega_dvd_of_limit_like (limit_like_of_T h)).2
  have hadd_lt : ∀ k : ℕ, b + ((k + 1 : ℕ) : O) < c := by
    intro k
    induction k with
    | zero =>
      obtain ⟨y, hby, hyc⟩ := hc.2 b hbc
      have hle : b + 1 ≤ y := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hby
      simpa using hle.trans_lt hyc
    | succ k ih =>
      obtain ⟨y, hby, hyc⟩ := hc.2 (b + ((k + 1 : ℕ) : O)) ih
      have hle : b + ((k + 2 : ℕ) : O) ≤ y := by
        have hs : Order.succ (b + ((k + 1 : ℕ) : O)) ≤ y := Order.succ_le_of_lt hby
        rw [Order.succ_eq_add_one, add_assoc] at hs
        have hcast : ((k + 2 : ℕ) : O) = ((k + 1 : ℕ) : O) + 1 := by
          rw [show k + 2 = (k + 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
        rwa [hcast]
      exact hle.trans_lt hyc
  refine ⟨omega_pow_omega_dvd_of_all_nat fun k => ?_, hpos⟩
  have hdisj : HasDisjointRoofs k a := by
    refine ⟨fun _ => b, fun i : Fin k => b + ((i.val + 1 : ℕ) : O), ?_, ?_⟩
    · intro i j hij
      rw [add_lt_add_iff_left, Nat.cast_lt]
      exact Nat.add_lt_add_right hij 1
    · intro i
      have hbi : b < b + ((i.val + 1 : ℕ) : O) :=
        lt_add_of_pos_right b (by exact_mod_cast Nat.succ_pos i.val)
      exact top_down h hbi (hadd_lt i.val)
  exact (omega_pow_dvd_of_hasDisjointRoofs k a hdisj).1

/-- **`ω ^ (ω + 1)` chain lower bound:** if `T a b c` and `T a c d` in `Ordinal.{0}`, then
    `ω ^ (ω + 1) ∣ a` and `0 < a` (hence `ω ^ (ω + 1) ≤ a`).
    This sharpens the lower bound for `(T, F, T, F)` and `(T, T, T, F)` from `ω^ω + ω·2` to
    `ω ^ (ω + 1) ≤ v 0`. -/
theorem omega_pow_omega_add_one_dvd_of_chain {a b c d : O} (h₁ : T a b c) (h₂ : T a c d) :
    (ω : O) ^ ((ω : O) + 1) ∣ a ∧ (0 : O) < a := by
  obtain ⟨hlim, hcof⟩ := cofinal_limit_roof_of_chain h₁ h₂
  have hpos : 0 < a := (omega_dvd_of_limit_like hlim).2
  refine ⟨?_, hpos⟩
  rw [Ordinal.opow_add, Ordinal.opow_one]
  apply mul_omega_dvd_of_cofinal_dvd (Ordinal.opow_pos ω Ordinal.omega0_pos) hpos
  intro z hz
  obtain ⟨x, y, hzx, _, _, hxy⟩ := hcof z hz
  exact ⟨x, hzx, (by
    have hxy_lt := ((unfold_T _ _ _).mp hxy).1
    have hya_lt := ((unfold_T _ _ _).mp hxy).2.1
    exact hxy_lt.trans hya_lt), (omega_pow_omega_dvd_of_limit_roof hxy hlim).1⟩

theorem omega_pow_omega_add_one_le_of_chain {a b c d : O} (h₁ : T a b c) (h₂ : T a c d) :
    (ω : O) ^ ((ω : O) + 1) ≤ a := by
  obtain ⟨⟨q, hq⟩, hpos⟩ := omega_pow_omega_add_one_dvd_of_chain h₁ h₂
  have hq_pos : 0 < q := by
    by_contra hz
    have hq0 : q = 0 := le_antisymm (le_of_not_gt hz) zero_le
    rw [hq0, mul_zero] at hq
    exact ne_of_gt hpos hq
  have h1q : (1 : O) ≤ q := by simpa using Order.succ_le_of_lt hq_pos
  calc (ω : O) ^ ((ω : O) + 1)
      = (ω : O) ^ ((ω : O) + 1) * 1 := (mul_one _).symm
    _ ≤ (ω : O) ^ ((ω : O) + 1) * q := mul_le_mul_right h1q _
    _ = a := hq.symm

/-- If `T a b c` and `T a b d` with `c < d` in `Ordinal.{0}`, then `ω ^ 2 ∣ a` and `0 < a`. -/
theorem omega_sq_dvd_of_two_roofs {a b c d : O} (h₁ : T a b c) (h₂ : T a b d) (hcd : c < d) :
    (ω : O) ^ (2 : O) ∣ a ∧ (0 : O) < a := by
  have hdisj : HasDisjointRoofs 2 a := by
    refine ⟨![b, b], ![c, d], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hij <;> try omega
      exact hcd
    · intro i; fin_cases i; exact h₁; exact h₂
  have ⟨hdvd, hpos⟩ := omega_pow_dvd_of_hasDisjointRoofs 2 a hdisj
  exact ⟨by simpa using hdvd, hpos (by omega)⟩

/-! ## 3. Unconditional `Fin 4` intersection closure (`IntersectionClosed Ordinal.{0} 4`) -/

/-- The four universal laws of `RecursiveTriples.T` on a finite order `Fin n`. -/
def FourLawsClosed {n : ℕ} (R : Fin n → Fin n → Fin n → Prop) : Prop :=
  (∀ i j k, R i j k → i < j ∧ j < k) ∧
  (∀ i j k l, R i j k → j < l → l < k → R i j l) ∧
  (∀ i j k l, R i j k → R j k l → R i k l) ∧
  (∀ i j k l m, R i j k → R k l m → R i j m) ∧
  (∀ i j k l m, R k l m → i < k → R i j l → R i j m)

/-- A ternary table `R` on `Fin n` occurs in `Ω` if some strictly increasing `v : Fin n → Ω`
    realizes `R` exactly for `RecursiveTriples.T`. -/
def Occurs (Ω : Type*) [LinearOrder Ω] [WellFoundedLT Ω] (n : ℕ)
    (R : Fin n → Fin n → Fin n → Prop) : Prop :=
  ∃ v : Fin n → Ω, StrictMono v ∧ ∀ i j k : Fin n, R i j k ↔ T (v i) (v j) (v k)

/-- Occurring tables on `Fin n` in `Ω` are closed under pairwise intersection. -/
def IntersectionClosed (Ω : Type*) [LinearOrder Ω] [WellFoundedLT Ω] (n : ℕ) : Prop :=
  ∀ R₁ R₂ : Fin n → Fin n → Fin n → Prop,
    Occurs Ω n R₁ → Occurs Ω n R₂ → Occurs Ω n (fun i j k => R₁ i j k ∧ R₂ i j k)

/-- Every occurring `T`-table satisfies `FourLawsClosed`. -/
theorem fourLawsClosed_of_occurs {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] {n : ℕ}
    {R : Fin n → Fin n → Fin n → Prop} (h : Occurs Ω n R) : FourLawsClosed R := by
  obtain ⟨v, hv, hR⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j k hijk
    obtain ⟨hab, hbc, _⟩ := (unfold_T _ _ _).mp ((hR i j k).mp hijk)
    exact ⟨hv.lt_iff_lt.mp hab, hv.lt_iff_lt.mp hbc⟩
  · intro i j k l hijk hjl hlk
    exact (hR i j l).mpr (top_down ((hR i j k).mp hijk) (hv hjl) (hv hlk))
  · intro i j k l hijk hjkl
    exact (hR i k l).mpr (fuse_at_roof ((hR i j k).mp hijk) ((hR j k l).mp hjkl))
  · intro i j k l m hijk hklm
    exact (hR i j m).mpr (fixedPair ((hR k l m).mp hklm) ((hR i j k).mp hijk))
  · intro i j k l m hklm hik hijl
    exact (hR i j m).mpr (incoming ((hR k l m).mp hklm) (hv hik) ((hR i j l).mp hijl))

def tableEmpty (_ _ _ : Fin 4) : Prop := False
def table012 (i j k : Fin 4) : Prop := i = 0 ∧ j = 1 ∧ k = 2
def table023 (i j k : Fin 4) : Prop := i = 0 ∧ j = 2 ∧ k = 3

private lemma fin4_table_ext {R₁ R₂ : Fin 4 → Fin 4 → Fin 4 → Prop}
    (h1 : ∀ i j k, R₁ i j k → i < j ∧ j < k)
    (h2 : ∀ i j k, R₂ i j k → i < j ∧ j < k)
    (e012 : R₁ 0 1 2 ↔ R₂ 0 1 2)
    (e013 : R₁ 0 1 3 ↔ R₂ 0 1 3)
    (e023 : R₁ 0 2 3 ↔ R₂ 0 2 3)
    (e123 : R₁ 1 2 3 ↔ R₂ 1 2 3) : R₁ = R₂ := by
  funext i j k
  apply propext
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals
    first
    | exact e012
    | exact e013
    | exact e023
    | exact e123
    | (constructor <;> intro h <;> [have := h1 _ _ _ h; have := h2 _ _ _ h] <;>
        (simp only [Fin.mk_lt_mk] at this; omega))

/-- Every pairwise intersection of `FourLawsClosed` tables on `Fin 4` is either one of the two
    tables or one of `tableEmpty`, `table012`, `table023`. -/
theorem fin4_inter_cases {R₁ R₂ : Fin 4 → Fin 4 → Fin 4 → Prop}
    (h₁ : FourLawsClosed R₁) (h₂ : FourLawsClosed R₂) :
    let I : Fin 4 → Fin 4 → Fin 4 → Prop := fun i j k => R₁ i j k ∧ R₂ i j k
    I = R₁ ∨ I = R₂ ∨ I = tableEmpty ∨ I = table012 ∨ I = table023 := by
  intro I
  have hI_ord : ∀ i j k, I i j k → i < j ∧ j < k := fun i j k h => h₁.1 i j k h.1
  have h_imp : ∀ {R : Fin 4 → Fin 4 → Fin 4 → Prop}, FourLawsClosed R →
      (R 0 1 3 → R 0 1 2) ∧
      (R 0 1 2 → R 1 2 3 → R 0 1 3) ∧
      (R 0 1 2 → R 1 2 3 → R 0 2 3) := by
    intro R hR
    refine ⟨fun h => hR.2.1 0 1 3 2 h (by decide) (by decide),
      fun h1 h2 => hR.2.2.2.2 0 1 1 2 3 h2 (by decide) h1,
      fun h1 h2 => hR.2.2.1 0 1 2 3 h1 h2⟩
  have ⟨td1, inc1, fus1⟩ := h_imp h₁
  have ⟨td2, inc2, fus2⟩ := h_imp h₂
  by_cases h123 : I 1 2 3
  · -- I 1 2 3 holds
    by_cases h012 : I 0 1 2
    · -- I = FullTable, so I = R₁
      left
      refine fin4_table_ext hI_ord h₁.1 ?_ ?_ ?_ ?_
      · exact ⟨fun h => h.1, fun _ => h012⟩
      · exact ⟨fun h => h.1, fun _ => ⟨inc1 h012.1 h123.1, inc2 h012.2 h123.2⟩⟩
      · exact ⟨fun h => h.1, fun _ =>
          ⟨fus1 h012.1 h123.1, fus2 h012.2 h123.2⟩⟩
      · exact ⟨fun h => h.1, fun _ => h123⟩
    · -- ¬ I 0 1 2, so ¬ R₁ 0 1 2 or ¬ R₂ 0 1 2
      by_cases h023 : I 0 2 3
      · -- I = (F, F, T, T): whichever of R₁, R₂ lacks 012 equals I
        have hnot : ¬ R₁ 0 1 2 ∨ ¬ R₂ 0 1 2 := not_and_or.mp h012
        rcases hnot with hn1 | hn2
        · left
          refine fin4_table_ext hI_ord h₁.1 ?_ ?_ ?_ ?_
          · exact ⟨fun h => h.1, fun h => (hn1 h).elim⟩
          · exact ⟨fun h => h.1, fun h => (hn1 (td1 h)).elim⟩
          · exact ⟨fun h => h.1, fun _ => h023⟩
          · exact ⟨fun h => h.1, fun _ => h123⟩
        · right; left
          refine fin4_table_ext hI_ord h₂.1 ?_ ?_ ?_ ?_
          · exact ⟨fun h => h.2, fun h => (hn2 h).elim⟩
          · exact ⟨fun h => h.2, fun h => (hn2 (td2 h)).elim⟩
          · exact ⟨fun h => h.2, fun _ => h023⟩
          · exact ⟨fun h => h.2, fun _ => h123⟩
      · -- I = (F, F, F, T): whichever of R₁, R₂ lacks 023 also lacks 012, 013 (since it has 123)
        have hnot : ¬ R₁ 0 2 3 ∨ ¬ R₂ 0 2 3 := not_and_or.mp h023
        rcases hnot with hn1 | hn2
        · left
          refine fin4_table_ext hI_ord h₁.1 ?_ ?_ ?_ ?_
          · exact ⟨fun h => h.1, fun h => (hn1 (fus1 h h123.1)).elim⟩
          · exact ⟨fun h => h.1, fun h => (hn1 (fus1 (td1 h) h123.1)).elim⟩
          · exact ⟨fun h => h.1, fun h => (hn1 h).elim⟩
          · exact ⟨fun h => h.1, fun _ => h123⟩
        · right; left
          refine fin4_table_ext hI_ord h₂.1 ?_ ?_ ?_ ?_
          · exact ⟨fun h => h.2, fun h => (hn2 (fus2 h h123.2)).elim⟩
          · exact ⟨fun h => h.2, fun h => (hn2 (fus2 (td2 h) h123.2)).elim⟩
          · exact ⟨fun h => h.2, fun h => (hn2 h).elim⟩
          · exact ⟨fun h => h.2, fun _ => h123⟩
  · -- ¬ I 1 2 3
    by_cases h012 : I 0 1 2
    · by_cases h013 : I 0 1 3
      · by_cases h023 : I 0 2 3
        · -- I = (T, T, T, F): whichever of R₁, R₂ lacks 123 equals I
          rcases not_and_or.mp h123 with hn1 | hn2
          · left
            refine fin4_table_ext hI_ord h₁.1 ?_ ?_ ?_ ?_
            · exact ⟨fun h => h.1, fun _ => h012⟩
            · exact ⟨fun h => h.1, fun _ => h013⟩
            · exact ⟨fun h => h.1, fun _ => h023⟩
            · exact ⟨fun h => h.1, fun h => (hn1 h).elim⟩
          · right; left
            refine fin4_table_ext hI_ord h₂.1 ?_ ?_ ?_ ?_
            · exact ⟨fun h => h.2, fun _ => h012⟩
            · exact ⟨fun h => h.2, fun _ => h013⟩
            · exact ⟨fun h => h.2, fun _ => h023⟩
            · exact ⟨fun h => h.2, fun h => (hn2 h).elim⟩
        · -- I = (T, T, F, F): whichever of R₁, R₂ lacks 023 also lacks 123 (since it has 012)
          rcases not_and_or.mp h023 with hn1 | hn2
          · left
            refine fin4_table_ext hI_ord h₁.1 ?_ ?_ ?_ ?_
            · exact ⟨fun h => h.1, fun _ => h012⟩
            · exact ⟨fun h => h.1, fun _ => h013⟩
            · exact ⟨fun h => h.1, fun h => (hn1 h).elim⟩
            · exact ⟨fun h => h.1, fun h => (hn1 (fus1 h012.1 h)).elim⟩
          · right; left
            refine fin4_table_ext hI_ord h₂.1 ?_ ?_ ?_ ?_
            · exact ⟨fun h => h.2, fun _ => h012⟩
            · exact ⟨fun h => h.2, fun _ => h013⟩
            · exact ⟨fun h => h.2, fun h => (hn2 h).elim⟩
            · exact ⟨fun h => h.2, fun h => (hn2 (fus2 h012.2 h)).elim⟩
      · -- ¬ I 0 1 3
        by_cases h023 : I 0 2 3
        · -- I = (T, F, T, F): whichever of R₁, R₂ lacks 013 also lacks 123 (since it has 012)
          rcases not_and_or.mp h013 with hn1 | hn2
          · left
            refine fin4_table_ext hI_ord h₁.1 ?_ ?_ ?_ ?_
            · exact ⟨fun h => h.1, fun _ => h012⟩
            · exact ⟨fun h => h.1, fun h => (hn1 h).elim⟩
            · exact ⟨fun h => h.1, fun _ => h023⟩
            · exact ⟨fun h => h.1, fun h => (hn1 (inc1 h012.1 h)).elim⟩
          · right; left
            refine fin4_table_ext hI_ord h₂.1 ?_ ?_ ?_ ?_
            · exact ⟨fun h => h.2, fun _ => h012⟩
            · exact ⟨fun h => h.2, fun h => (hn2 h).elim⟩
            · exact ⟨fun h => h.2, fun _ => h023⟩
            · exact ⟨fun h => h.2, fun h => (hn2 (inc2 h012.2 h)).elim⟩
        · -- I = (T, F, F, F) = table012
          right; right; right; left
          refine fin4_table_ext hI_ord (by rintro i j k ⟨rfl, rfl, rfl⟩; decide) ?_ ?_ ?_ ?_
          · exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ => h012⟩
          · exact ⟨fun h => (h013 h).elim, by rintro ⟨_, _, h⟩; exact absurd h (by decide)⟩
          · exact ⟨fun h => (h023 h).elim, by rintro ⟨_, h, _⟩; exact absurd h (by decide)⟩
          · exact ⟨fun h => (h123 h).elim, by rintro ⟨h, _, _⟩; exact absurd h (by decide)⟩
    · -- ¬ I 0 1 2 (hence ¬ I 0 1 3)
      have h013 : ¬ I 0 1 3 := fun h => h012 ⟨td1 h.1, td2 h.2⟩
      by_cases h023 : I 0 2 3
      · -- I = (F, F, T, F) = table023
        right; right; right; right
        refine fin4_table_ext hI_ord (by rintro i j k ⟨rfl, rfl, rfl⟩; decide) ?_ ?_ ?_ ?_
        · exact ⟨fun h => (h012 h).elim, by rintro ⟨_, h, _⟩; exact absurd h (by decide)⟩
        · exact ⟨fun h => (h013 h).elim, by rintro ⟨_, h, _⟩; exact absurd h (by decide)⟩
        · exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ => h023⟩
        · exact ⟨fun h => (h123 h).elim, by rintro ⟨h, _, _⟩; exact absurd h (by decide)⟩
      · -- I = (F, F, F, F) = tableEmpty
        right; right; left
        refine fin4_table_ext hI_ord (fun _ _ _ h => h.elim) ?_ ?_ ?_ ?_
        · exact ⟨fun h => h012 h, False.elim⟩
        · exact ⟨fun h => h013 h, False.elim⟩
        · exact ⟨fun h => h023 h, False.elim⟩
        · exact ⟨fun h => h123 h, False.elim⟩

/-- In any well-order `Ω` where `tableEmpty`, `table012`, and `table023` occur,
    `IntersectionClosed Ω 4` holds. -/
theorem intersectionClosed_fin4_of_three {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    (hE : Occurs Ω 4 tableEmpty) (h012 : Occurs Ω 4 table012) (h023 : Occurs Ω 4 table023) :
    IntersectionClosed Ω 4 := by
  intro R₁ R₂ h₁ h₂
  rcases fin4_inter_cases (fourLawsClosed_of_occurs h₁) (fourLawsClosed_of_occurs h₂) with
    h | h | h | h | h
  · simpa [h] using h₁
  · simpa [h] using h₂
  · simpa [h] using hE
  · simpa [h] using h012
  · simpa [h] using h023

/-! ### Explicit realizations of `tableEmpty`, `table012`, `table023` in `Ordinal.{0}` -/

private lemma not_limit_like_nat (n : ℕ) : ¬ IsLimitLike (n : O) := by
  cases n with
  | zero =>
    intro h
    obtain ⟨z, hz⟩ := h.1
    exact not_lt_of_ge (zero_le : (0 : O) ≤ z) hz
  | succ m =>
    have h := not_limit_like_add_nat_succ 0 m
    simpa using h

/-- For any positive multiple of `ω` below `ω ^ 2` (and in fact any `ω * (m + 1)`),
    `T (ω * (m + 1)) (ω * (m + 1) + 1) (ω * (m + 1) + 2)` holds. -/
private lemma T_omega_mul_succ :
    ∀ m : ℕ, T ((ω : O) * ((m + 1 : ℕ) : O))
      ((ω : O) * ((m + 1 : ℕ) : O) + 1)
      ((ω : O) * ((m + 1 : ℕ) : O) + 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  classical
  let a : O := (ω : O) * ((m + 1 : ℕ) : O)
  have ha_eq : a = (ω : O) * (m : O) + ω := by
    simp only [a, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hab : a < a + 1 := lt_add_of_pos_right a zero_lt_one
  have hbc : a + 1 < a + 2 := by rw [add_lt_add_iff_left]; norm_num
  refine (unfold_T a (a + 1) (a + 2)).mpr ⟨hab, hbc, ?_⟩
  intro F hF
  -- Find a natural offset N above all elements of F below a
  have hex : ∃ N : ℕ, ∀ x ∈ F, x < a → x < (ω : O) * (m : O) + (N : O) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert y s _ ih =>
      obtain ⟨N, hN⟩ := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
      by_cases hy : y < a
      · rw [ha_eq] at hy
        rcases lt_add_omega_iff.mp hy with hy1 | ⟨k, rfl⟩
        · refine ⟨N, fun x hx hxa => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact hy1.trans_le le_self_add
          · exact hN x hxs hxa
        · refine ⟨max N (k + 1), fun x hx hxa => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · rw [add_lt_add_iff_left, Nat.cast_lt]; omega
          · exact (hN x hxs hxa).trans_le (by rw [add_le_add_iff_left, Nat.cast_le]; omega)
      · refine ⟨N, fun x hx hxa => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact absurd hxa hy
        · exact hN x hxs hxa
  obtain ⟨N, hN⟩ := hex
  let f : O → O := fun x =>
    if x < a then x
    else if x = a then (ω : O) * (m : O) + (N : O)
    else a
  have hf_lt : ∀ x, x < a → f x = x := fun x hx => by simp [f, hx]
  have hf_a : f a = (ω : O) * (m : O) + (N : O) := by simp [f]
  have hf_a1 : f (a + 1) = a := by
    have h1 : ¬ a + 1 < a := not_lt_of_ge le_self_add
    have h2 : a + 1 ≠ a := ne_of_gt hab
    simp [f, h1, h2]
  have hN_lt_a : (ω : O) * (m : O) + (N : O) < a := by
    rw [ha_eq]; exact (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 N)
  have hcases : ∀ x ∈ F, x < a ∨ x = a ∨ x = a + 1 := by
    intro x hx
    have hlt := hF x hx
    by_cases h1 : x < a
    · exact Or.inl h1
    · by_cases h2 : x = a
      · exact Or.inr (Or.inl h2)
      · right; right
        have hgt : a < x := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
        have hge : a + 1 ≤ x := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hgt
        have hle : x ≤ a + 1 := by
          have hsucc : a + 2 = Order.succ (a + 1) := by
            rw [Order.succ_eq_add_one, add_assoc]; norm_num
          rw [hsucc, Order.lt_succ_iff] at hlt
          exact hlt
        exact le_antisymm hle hge
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases hcases x hx with hx1 | rfl | rfl <;> rcases hcases y hy with hy1 | rfl | rfl
    · rw [hf_lt x hx1, hf_lt y hy1]; exact hxy
    · rw [hf_lt x hx1, hf_a]; exact hN x hx hx1
    · rw [hf_lt x hx1, hf_a1]; exact hx1
    · exact absurd (hxy.trans hy1) (lt_irrefl a)
    · exact absurd hxy (lt_irrefl a)
    · rw [hf_a, hf_a1]; exact hN_lt_a
    · exact absurd (hab.trans (hxy.trans hy1)) (lt_irrefl a)
    · exact absurd (hab.trans hxy) (lt_irrefl a)
    · exact absurd hxy (lt_irrefl _)
  · intro x _ hxa; exact hf_lt x hxa
  · intro _; exact hf_a1
  · intro x hx
    rcases hcases x hx with hx1 | rfl | rfl
    · rw [hf_lt x hx1]; exact hx1.trans hab
    · rw [hf_a]; exact hN_lt_a.trans hab
    · rw [hf_a1]; exact hab
  · -- Preserve T on triples in F: any triple (i,j,k) in F has k < a + 2.
    -- If k < a then f fixes all three; if k ≥ a then i < j < k ≤ a + 1 so i < a.
    -- We show no T-triple has i < a and k ≥ a (in fact, i < a ⇒ k < a)!
    intro i hi j hj k hk ⟨_, ht⟩
    have hik : i < k := (((unfold_T _ _ _).mp ht).1).trans (((unfold_T _ _ _).mp ht).2.1)
    rcases hcases k hk with hk1 | rfl | rfl
    · rw [hf_lt i (hik.trans hk1), hf_lt j (((unfold_T _ _ _).mp ht).2.1.trans hk1), hf_lt k hk1]
      exact ⟨hk1.trans (hab.trans hbc), ht⟩
    · -- k = a: impossible since a = ω * m + ω is limit-like, so ω^ω ≤ i < a < ω^2!
      exfalso
      have hlim_a : IsLimitLike a := by
        rw [ha_eq]
        refine ⟨⟨(ω : O) * (m : O), lt_add_of_pos_right _ Ordinal.omega0_pos⟩, fun x hx => ?_⟩
        rcases lt_add_omega_iff.mp hx with hx1 | ⟨r, rfl⟩
        · exact ⟨(ω : O) * (m : O), hx1, lt_add_of_pos_right _ Ordinal.omega0_pos⟩
        · exact ⟨(ω : O) * (m : O) + ((r + 1 : ℕ) : O),
            by rw [add_lt_add_iff_left, Nat.cast_lt]; omega,
            (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 (r + 1))⟩
      obtain ⟨⟨q, hq⟩, hpos⟩ := omega_pow_omega_dvd_of_limit_roof ht hlim_a
      have hq_pos : 0 < q := by
        by_contra hz
        have hq0 : q = 0 := le_antisymm (le_of_not_gt hz) zero_le
        rw [hq0, mul_zero] at hq; exact ne_of_gt hpos hq
      have h1q : (1 : O) ≤ q := by simpa using Order.succ_le_of_lt hq_pos
      have hW_le : (ω : O) ^ (ω : O) ≤ i := by
        calc (ω : O) ^ (ω : O) = (ω : O) ^ (ω : O) * 1 := (mul_one _).symm
          _ ≤ (ω : O) ^ (ω : O) * q := mul_le_mul_right h1q _
          _ = i := hq.symm
      have ha_lt_W : a < (ω : O) ^ (ω : O) := by
        have h1 : a < (ω : O) ^ (2 : O) := by
          have h2 : (ω : O) ^ (2 : O) = (ω : O) * (ω : O) := by
            rw [show (2 : O) = (1 : O) + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
          rw [h2]
          exact (mul_lt_mul_iff_right₀ Ordinal.omega0_pos).mpr (Ordinal.natCast_lt_omega0 (m + 1))
        exact h1.trans ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
          (show (2 : O) < ω from Ordinal.natCast_lt_omega0 2))
      exact not_lt_of_ge hW_le (hik.trans ha_lt_W)
    · -- k = a + 1: i < j < a + 1 so i < a; since ω ∣ i and 0 < i, i = ω * (p + 1) with p < m.
      -- By IH, T i (i + 1) (i + 2) holds, so by unique_triple_at_add_omega, a + 1 = i + 2 < a!
      exfalso
      have hi_lt_a : i < a := by
        have hij := ((unfold_T _ _ _).mp ht).1
        have hja := ((unfold_T _ _ _).mp ht).2.1
        rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hja
        exact hij.trans_le hja
      obtain ⟨⟨q, hq⟩, hipos⟩ := omega_dvd_of_limit_like (limit_like_of_T ht)
      have hq_lt : q < ((m + 1 : ℕ) : O) := by
        have h1 : (ω : O) * q < (ω : O) * ((m + 1 : ℕ) : O) := hq ▸ hi_lt_a
        exact (mul_lt_mul_iff_right₀ Ordinal.omega0_pos).mp h1
      obtain ⟨r, hr⟩ := Ordinal.lt_omega0.mp (hq_lt.trans (Ordinal.natCast_lt_omega0 (m + 1)))
      cases r with
      | zero =>
        rw [hr, Nat.cast_zero, mul_zero] at hq
        exact ne_of_gt hipos hq
      | succ p =>
        have hpm : p < m := by
          rw [hr, Nat.cast_lt] at hq_lt; omega
        have hi_eq : i = (ω : O) * ((p + 1 : ℕ) : O) := by rw [hq, hr]
        have hih := ih p hpm
        have h_add : (ω : O) * ((p + 1 : ℕ) : O) = (ω : O) * (p : O) + ω := by
          simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        have huniq := (unique_triple_at_add_omega ((ω : O) * (p : O))).1
        rw [← h_add] at huniq
        have hc_eq : a + 1 = i + 2 := by
          rw [hi_eq] at ht ⊢
          exact (huniq j (a + 1) _ _ ht hih).2
        have hi2_lt : i + 2 < a := by
          rw [hi_eq]
          have h1 : (ω : O) * ((p + 1 : ℕ) : O) + 2 < (ω : O) * ((p + 1 : ℕ) : O) + ω :=
            (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 2)
          have h2 : (ω : O) * ((p + 1 : ℕ) : O) + ω = (ω : O) * ((p + 2 : ℕ) : O) := by
            conv_rhs => rw [show p + 2 = (p + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
          have h3 : (ω : O) * ((p + 2 : ℕ) : O) ≤ (ω : O) * ((m + 1 : ℕ) : O) :=
            mul_le_mul_right (Nat.cast_le.mpr (by omega)) ω
          exact h1.trans_le (h2 ▸ h3)
        exact not_lt_of_ge (le_self_add : a ≤ a + 1) (hc_eq ▸ hi2_lt)

/-- Every `T`-triple starting strictly below `ω ^ 2` stays strictly below `ω ^ 2`
    and has `b = a + 1, c = a + 2`. -/
private lemma T_of_lt_omega_sq {a b c : O} (ha : a < (ω : O) ^ (2 : O)) (h : T a b c) :
    b = a + 1 ∧ c = a + 2 ∧ c < (ω : O) ^ (2 : O) := by
  have h2 : (ω : O) ^ (2 : O) = (ω : O) * (ω : O) := by
    rw [show (2 : O) = (1 : O) + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
  obtain ⟨⟨q, hq⟩, hapos⟩ := omega_dvd_of_limit_like (limit_like_of_T h)
  have hq_lt : q < ω := by
    have h1 : (ω : O) * q < (ω : O) * ω := by rw [← hq, ← h2]; exact ha
    exact (mul_lt_mul_iff_right₀ Ordinal.omega0_pos).mp h1
  obtain ⟨r, hr⟩ := Ordinal.lt_omega0.mp hq_lt
  cases r with
  | zero =>
    rw [hr, Nat.cast_zero, mul_zero] at hq
    exact absurd hq (ne_of_gt hapos)
  | succ p =>
    have ha_eq : a = (ω : O) * ((p + 1 : ℕ) : O) := by rw [hq, hr]
    have h_add : (ω : O) * ((p + 1 : ℕ) : O) = (ω : O) * (p : O) + ω := by
      simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have huniq := (unique_triple_at_add_omega ((ω : O) * (p : O))).1
    rw [← h_add] at huniq
    have ⟨hb, hc⟩ := huniq b c _ _ (ha_eq ▸ h) (T_omega_mul_succ p)
    refine ⟨ha_eq.symm ▸ hb, ha_eq.symm ▸ hc, ?_⟩
    rw [hc, h2]
    have h1 : (ω : O) * ((p + 1 : ℕ) : O) + 2 < (ω : O) * ((p + 1 : ℕ) : O) + ω :=
      (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 2)
    have h2' : (ω : O) * ((p + 1 : ℕ) : O) + ω = (ω : O) * ((p + 2 : ℕ) : O) := by
      conv_rhs => rw [show p + 2 = (p + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact h1.trans (h2' ▸ (mul_lt_mul_iff_right₀ Ordinal.omega0_pos).mpr
      (Ordinal.natCast_lt_omega0 (p + 2)))

private lemma T_omega_sq_1_2 :
    T ((ω : O) ^ (2 : O)) ((ω : O) ^ (2 : O) + 1) ((ω : O) ^ (2 : O) + 2) := by
  classical
  let a : O := (ω : O) ^ (2 : O)
  have ha_eq : a = (ω : O) * ω := by
    simp only [a, show (2 : O) = (1 : O) + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
  have hab : a < a + 1 := lt_add_of_pos_right a zero_lt_one
  have hbc : a + 1 < a + 2 := by rw [add_lt_add_iff_left]; norm_num
  refine (unfold_T a (a + 1) (a + 2)).mpr ⟨hab, hbc, ?_⟩
  intro F hF
  have hex : ∃ N : ℕ, ∀ x ∈ F, x < a → x < (ω : O) * (N : O) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert y s _ ih =>
      obtain ⟨N, hN⟩ := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
      by_cases hy : y < a
      · rw [ha_eq] at hy
        have hq : y / ω < ω :=
          (Ordinal.lt_mul_iff_div_lt (ne_of_gt Ordinal.omega0_pos)).mp hy
        obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hq
        refine ⟨max N (k + 1), fun x hx hxa => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · have hx1 : x < (ω : O) * ((k + 1 : ℕ) : O) := by
            have hdiv := Ordinal.div_add_mod x ω
            have hmod := Ordinal.mod_lt x (ne_of_gt Ordinal.omega0_pos)
            rw [← hdiv, hk]
            have : (ω : O) * (k : O) + x % ω < (ω : O) * (k : O) + ω :=
              (add_lt_add_iff_left _).mpr hmod
            simpa [Nat.cast_add, Nat.cast_one, mul_add, mul_one] using this
          exact hx1.trans_le (mul_le_mul_right (Nat.cast_le.mpr (le_max_right _ _)) ω)
        · exact (hN x hxs hxa).trans_le (mul_le_mul_right (Nat.cast_le.mpr (le_max_left _ _)) ω)
      · refine ⟨N, fun x hx hxa => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact absurd hxa hy
        · exact hN x hxs hxa
  obtain ⟨N, hN⟩ := hex
  let f : O → O := fun x =>
    if x < a then x
    else if x = a then (ω : O) * (N : O)
    else a
  have hf_lt : ∀ x, x < a → f x = x := fun x hx => by simp [f, hx]
  have hf_a : f a = (ω : O) * (N : O) := by simp [f]
  have hf_a1 : f (a + 1) = a := by
    have h1 : ¬ a + 1 < a := not_lt_of_ge le_self_add
    have h2 : a + 1 ≠ a := ne_of_gt hab
    simp [f, h1, h2]
  have hN_lt_a : (ω : O) * (N : O) < a := by
    rw [ha_eq]; exact (mul_lt_mul_iff_right₀ Ordinal.omega0_pos).mpr (Ordinal.natCast_lt_omega0 N)
  have hcases : ∀ x ∈ F, x < a ∨ x = a ∨ x = a + 1 := by
    intro x hx
    have hlt := hF x hx
    by_cases h1 : x < a
    · exact Or.inl h1
    · by_cases h2 : x = a
      · exact Or.inr (Or.inl h2)
      · right; right
        have hgt : a < x := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
        have hge : a + 1 ≤ x := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hgt
        have hle : x ≤ a + 1 := by
          have hsucc : a + 2 = Order.succ (a + 1) := by
            rw [Order.succ_eq_add_one, add_assoc]; norm_num
          rw [hsucc, Order.lt_succ_iff] at hlt; exact hlt
        exact le_antisymm hle hge
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases hcases x hx with hx1 | rfl | rfl <;> rcases hcases y hy with hy1 | rfl | rfl
    · rw [hf_lt x hx1, hf_lt y hy1]; exact hxy
    · rw [hf_lt x hx1, hf_a]; exact hN x hx hx1
    · rw [hf_lt x hx1, hf_a1]; exact hx1
    · exact absurd (hxy.trans hy1) (lt_irrefl a)
    · exact absurd hxy (lt_irrefl a)
    · rw [hf_a, hf_a1]; exact hN_lt_a
    · exact absurd (hab.trans (hxy.trans hy1)) (lt_irrefl a)
    · exact absurd (hab.trans hxy) (lt_irrefl a)
    · exact absurd hxy (lt_irrefl _)
  · intro x _ hxa; exact hf_lt x hxa
  · intro _; exact hf_a1
  · intro x hx
    rcases hcases x hx with hx1 | rfl | rfl
    · rw [hf_lt x hx1]; exact hx1.trans hab
    · rw [hf_a]; exact hN_lt_a.trans hab
    · rw [hf_a1]; exact hab
  · intro i hi j hj k hk ⟨_, ht⟩
    have hij := ((unfold_T _ _ _).mp ht).1
    have hjk := ((unfold_T _ _ _).mp ht).2.1
    rcases hcases k hk with hk1 | rfl | rfl
    · rw [hf_lt i (hij.trans (hjk.trans hk1)), hf_lt j (hjk.trans hk1), hf_lt k hk1]
      exact ⟨hk1.trans (hab.trans hbc), ht⟩
    · exfalso
      exact not_lt_of_ge (le_refl a) (T_of_lt_omega_sq (hij.trans hjk) ht).2.2
    · exfalso
      have hi_lt : i < a := by
        rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hjk
        exact hij.trans_le hjk
      exact not_lt_of_ge (le_self_add : a ≤ a + 1) (T_of_lt_omega_sq hi_lt ht).2.2

private lemma T_omega_sq_3_4 :
    T ((ω : O) ^ (2 : O)) ((ω : O) ^ (2 : O) + 3) ((ω : O) ^ (2 : O) + 4) := by
  classical
  let a : O := (ω : O) ^ (2 : O)
  have ha_eq : a = (ω : O) * ω := by
    simp only [a, show (2 : O) = (1 : O) + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
  have hab : a < a + 3 := lt_add_of_pos_right a (by norm_num)
  have hbc : a + 3 < a + 4 := by rw [add_lt_add_iff_left]; norm_num
  refine (unfold_T a (a + 3) (a + 4)).mpr ⟨hab, hbc, ?_⟩
  intro F hF
  have hex : ∃ N : ℕ, ∀ x ∈ F, x < a → x < (ω : O) * ((N + 1 : ℕ) : O) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert y s _ ih =>
      obtain ⟨N, hN⟩ := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
      by_cases hy : y < a
      · rw [ha_eq] at hy
        have hq : y / ω < ω :=
          (Ordinal.lt_mul_iff_div_lt (ne_of_gt Ordinal.omega0_pos)).mp hy
        obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hq
        refine ⟨max N k, fun x hx hxa => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · have hx1 : x < (ω : O) * ((k + 1 : ℕ) : O) := by
            have hdiv := Ordinal.div_add_mod x ω
            have hmod := Ordinal.mod_lt x (ne_of_gt Ordinal.omega0_pos)
            rw [← hdiv, hk]
            have : (ω : O) * (k : O) + x % ω < (ω : O) * (k : O) + ω :=
              (add_lt_add_iff_left _).mpr hmod
            simpa [Nat.cast_add, Nat.cast_one, mul_add, mul_one] using this
          exact hx1.trans_le (mul_le_mul_right (Nat.cast_le.mpr (Nat.add_le_add_right (le_max_right N k) 1)) ω)
        · exact (hN x hxs hxa).trans_le (mul_le_mul_right (Nat.cast_le.mpr (Nat.add_le_add_right (le_max_left N k) 1)) ω)
      · refine ⟨N, fun x hx hxa => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact absurd hxa hy
        · exact hN x hxs hxa
  obtain ⟨N, hN⟩ := hex
  let m : O := (ω : O) * ((N + 1 : ℕ) : O)
  let f : O → O := fun x =>
    if x < a then x
    else if x = a then m
    else if x = a + 1 then m + 1
    else if x = a + 2 then m + 2
    else a
  have hf_lt : ∀ x, x < a → f x = x := fun x hx => by simp [f, hx]
  have hf0 : f a = m := by simp [f]
  have hf1 : f (a + 1) = m + 1 := by
    have h1 : ¬ a + 1 < a := not_lt_of_ge le_self_add
    have h2 : a + 1 ≠ a := ne_of_gt (lt_add_of_pos_right a zero_lt_one)
    simp [f, h1, h2]
  have hf2 : f (a + 2) = m + 2 := by
    have h1 : ¬ a + 2 < a := not_lt_of_ge le_self_add
    have h2 : a + 2 ≠ a := ne_of_gt (lt_add_of_pos_right a (by norm_num))
    have h3 : a + 2 ≠ a + 1 := ne_of_gt (by rw [add_lt_add_iff_left]; norm_num)
    simp [f, h1, h2, h3]
  have hf3 : f (a + 3) = a := by
    have h1 : ¬ a + 3 < a := not_lt_of_ge le_self_add
    have h2 : a + 3 ≠ a := ne_of_gt hab
    have h3 : a + 3 ≠ a + 1 := ne_of_gt (by rw [add_lt_add_iff_left]; norm_num)
    have h4 : a + 3 ≠ a + 2 := ne_of_gt (by rw [add_lt_add_iff_left]; norm_num)
    simp [f, h1, h2, h3, h4]
  have hm2_lt_a : m + 2 < a := by
    rw [ha_eq]
    have h1 : m + 2 < m + ω := (add_lt_add_iff_left m).mpr (Ordinal.natCast_lt_omega0 2)
    have h2 : m + ω = (ω : O) * ((N + 2 : ℕ) : O) := by
      simp only [m]
      conv_rhs => rw [show N + 2 = (N + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact h1.trans (h2 ▸ (mul_lt_mul_iff_right₀ Ordinal.omega0_pos).mpr
      (Ordinal.natCast_lt_omega0 (N + 2)))
  have hcases : ∀ x ∈ F, x < a ∨ x = a ∨ x = a + 1 ∨ x = a + 2 ∨ x = a + 3 := by
    intro x hx
    have hlt := hF x hx
    by_cases h0 : x < a
    · exact Or.inl h0
    · have hle : a ≤ x := le_of_not_gt h0
      have hsub : x - a < ((4 : ℕ) : O) := by
        by_contra hge
        have hle' : a + ((4 : ℕ) : O) ≤ a + (x - a) := add_le_add_right (le_of_not_gt hge) a
        rw [Ordinal.add_sub_cancel_of_le hle] at hle'
        exact not_lt_of_ge hle' (by simpa using hlt)
      obtain ⟨r, hr⟩ := Ordinal.lt_omega0.mp (hsub.trans (Ordinal.natCast_lt_omega0 4))
      have hr4 : r < 4 := by rw [hr, Nat.cast_lt] at hsub; exact hsub
      have hx_eq : x = a + (r : O) := by rw [← hr, Ordinal.add_sub_cancel_of_le hle]
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (by simpa using hx_eq))
      · exact Or.inr (Or.inr (Or.inl (by simpa using hx_eq)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa using hx_eq))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa using hx_eq))))
  have hm_lt1 : m < m + 1 := lt_add_of_pos_right m zero_lt_one
  have hm1_lt2 : m + 1 < m + 2 := by rw [add_lt_add_iff_left]; norm_num
  have ha01 : a < a + 1 := lt_add_of_pos_right a zero_lt_one
  have ha12 : a + 1 < a + 2 := by rw [add_lt_add_iff_left]; norm_num
  have ha23 : a + 2 < a + 3 := by rw [add_lt_add_iff_left]; norm_num
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases hcases x hx with hx0 | rfl | rfl | rfl | rfl <;>
    rcases hcases y hy with hy0 | rfl | rfl | rfl | rfl
    · rw [hf_lt x hx0, hf_lt y hy0]; exact hxy
    · rw [hf_lt x hx0, hf0]; exact hN x hx hx0
    · rw [hf_lt x hx0, hf1]; exact (hN x hx hx0).trans hm_lt1
    · rw [hf_lt x hx0, hf2]; exact (hN x hx hx0).trans (hm_lt1.trans hm1_lt2)
    · rw [hf_lt x hx0, hf3]; exact hx0
    · exact absurd (hxy.trans hy0) (lt_irrefl a)
    · exact absurd hxy (lt_irrefl a)
    · rw [hf0, hf1]; exact hm_lt1
    · rw [hf0, hf2]; exact hm_lt1.trans hm1_lt2
    · rw [hf0, hf3]; exact (hm_lt1.trans hm1_lt2).trans hm2_lt_a
    · exact absurd (ha01.trans (hxy.trans hy0)) (lt_irrefl a)
    · exact absurd (ha01.trans hxy) (lt_irrefl a)
    · exact absurd hxy (lt_irrefl _)
    · rw [hf1, hf2]; exact hm1_lt2
    · rw [hf1, hf3]; exact hm1_lt2.trans hm2_lt_a
    · exact absurd ((ha01.trans ha12).trans (hxy.trans hy0)) (lt_irrefl a)
    · exact absurd ((ha01.trans ha12).trans hxy) (lt_irrefl a)
    · exact absurd (ha12.trans hxy) (lt_irrefl _)
    · exact absurd hxy (lt_irrefl _)
    · rw [hf2, hf3]; exact hm2_lt_a
    · exact absurd (hab.trans (hxy.trans hy0)) (lt_irrefl a)
    · exact absurd (hab.trans hxy) (lt_irrefl a)
    · exact absurd ((ha12.trans ha23).trans hxy) (lt_irrefl _)
    · exact absurd (ha23.trans hxy) (lt_irrefl _)
    · exact absurd hxy (lt_irrefl _)
  · intro x _ hxa; exact hf_lt x hxa
  · intro _; exact hf3
  · intro x hx
    rcases hcases x hx with hx0 | rfl | rfl | rfl | rfl
    · rw [hf_lt x hx0]; exact hx0.trans hab
    · rw [hf0]; exact ((hm_lt1.trans hm1_lt2).trans hm2_lt_a).trans hab
    · rw [hf1]; exact (hm1_lt2.trans hm2_lt_a).trans hab
    · rw [hf2]; exact hm2_lt_a.trans hab
    · rw [hf3]; exact hab
  · intro i hi j hj k hk ⟨_, ht⟩
    have hij := ((unfold_T _ _ _).mp ht).1
    have hjk := ((unfold_T _ _ _).mp ht).2.1
    rcases hcases k hk with hk0 | rfl | rfl | rfl | rfl
    · rw [hf_lt i (hij.trans (hjk.trans hk0)), hf_lt j (hjk.trans hk0), hf_lt k hk0]
      exact ⟨hk0.trans (hab.trans hbc), ht⟩
    · exfalso; exact not_lt_of_ge (le_refl a) (T_of_lt_omega_sq (hij.trans hjk) ht).2.2
    · exfalso
      have hi_lt : i < a := by
        rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hjk; exact hij.trans_le hjk
      exact not_lt_of_ge (le_self_add : a ≤ a + 1) (T_of_lt_omega_sq hi_lt ht).2.2
    · -- k = a + 2: either i < a (impossible) or i = a, j = a + 1 (maps to T m (m+1) (m+2)!)
      by_cases hi_lt : i < a
      · exfalso
        exact not_lt_of_ge (le_self_add : a ≤ a + 2) (T_of_lt_omega_sq hi_lt ht).2.2
      · have hi_eq : i = a := by
          rcases hcases i hi with h | h | h | h | h
          · exact absurd h hi_lt
          · exact h
          · exfalso; exact not_limit_like_add_nat_succ a 0 (by simpa [h] using limit_like_of_T ht)
          · exfalso; rw [h] at hij; exact lt_irrefl (a + 2) (hij.trans hjk)
          · exfalso; rw [h] at hij; exact not_lt_of_ge ha23.le (hij.trans hjk)
        have hj_eq : j = a + 1 := by
          rcases hcases j hj with h | h | h | h | h
          · rw [hi_eq] at hij; exact absurd hij (not_lt_of_ge h.le)
          · rw [hi_eq, h] at hij; exact absurd hij (lt_irrefl a)
          · exact h
          · rw [h] at hjk; exact absurd hjk (lt_irrefl _)
          · rw [h] at hjk; exact absurd (ha23.trans hjk) (lt_irrefl _)
        rw [hi_eq, hj_eq, hf0, hf1, hf2]
        exact ⟨hm2_lt_a.trans (hab.trans hbc), T_omega_mul_succ N⟩
    · -- k = a + 3: i < a impossible; i = a gives either j = a + 1 (not_T_succ_gt_two)
      -- or j = a + 2 (chain with T a (a+1) (a+2) gives ω^(ω+1) ≤ a = ω^2, impossible!)
      exfalso
      by_cases hi_lt : i < a
      · exact not_lt_of_ge (le_self_add : a ≤ a + 3) (T_of_lt_omega_sq hi_lt ht).2.2
      · have hi_eq : i = a := by
          rcases hcases i hi with h | h | h | h | h
          · exact absurd h hi_lt
          · exact h
          · exact (not_limit_like_add_nat_succ a 0 (by simpa [h] using limit_like_of_T ht)).elim
          · exact (not_limit_like_add_nat_succ a 1 (by simpa [h] using limit_like_of_T ht)).elim
          · rw [h] at hij; exact (lt_irrefl (a + 3) (hij.trans hjk)).elim
        rcases hcases j hj with h | h | h | h | h
        · rw [hi_eq] at hij; exact not_lt_of_ge h.le hij
        · rw [hi_eq, h] at hij; exact lt_irrefl a hij
        · rw [hi_eq, h] at ht
          exact not_T_succ_gt_two ha23 ht
        · rw [hi_eq, h] at ht
          have hle := omega_pow_omega_add_one_le_of_chain T_omega_sq_1_2 ht
          have hlt : a < (ω : O) ^ ((ω : O) + 1) :=
            (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
              ((Ordinal.natCast_lt_omega0 2).trans (lt_add_of_pos_right ω zero_lt_one))
          exact not_lt_of_ge hle hlt
        · rw [h] at hjk; exact lt_irrefl (a + 3) hjk

theorem occurs_tableEmpty : Occurs O 4 tableEmpty := by
  refine ⟨![0, 1, 2, 3], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hij <;> try omega
    all_goals norm_num
  · intro i j k
    constructor
    · intro h; exact h.elim
    · intro ht
      have hlim := limit_like_of_T ht
      fin_cases i
      · exact (not_limit_like_nat 0 (by simpa using hlim)).elim
      · exact (not_limit_like_nat 1 (by simpa using hlim)).elim
      · exact (not_limit_like_nat 2 (by simpa using hlim)).elim
      · exact (not_limit_like_nat 3 (by simpa using hlim)).elim

theorem occurs_table012 : Occurs O 4 table012 := by
  let v : Fin 4 → O := ![ω, ω + 1, ω + 2, ω + 3]
  have h01 : (ω : O) < ω + 1 := lt_add_of_pos_right ω zero_lt_one
  have h12 : (ω : O) + 1 < ω + 2 := by rw [add_lt_add_iff_left]; norm_num
  have h23 : (ω : O) + 2 < ω + 3 := by rw [add_lt_add_iff_left]; norm_num
  have hv : StrictMono v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hij <;> try omega
    all_goals dsimp [v]
    · exact h01
    · exact h01.trans h12
    · exact (h01.trans h12).trans h23
    · exact h12
    · exact h12.trans h23
    · exact h23
  have hT012 : T (ω : O) (ω + 1) (ω + 2) := by simpa using T_omega_mul_succ 0
  refine ⟨v, hv, fun i j k => ?_⟩
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; exact hT012
  · intro ht
    have hij := hv.lt_iff_lt.mp ((unfold_T _ _ _).mp ht).1
    have hjk := hv.lt_iff_lt.mp ((unfold_T _ _ _).mp ht).2.1
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.mk_lt_mk] at hij hjk <;> try omega
    · exact ⟨rfl, rfl, rfl⟩
    · exfalso; exact not_T_succ_gt_two h23 ht
    · exfalso
      have huniq := (unique_triple_at_add_omega 0).1
      simp only [zero_add] at huniq
      have hne : (ω : O) + 2 ≠ ω + 3 := ne_of_lt h23
      exact hne (huniq _ _ _ _ hT012 ht).2
    · exfalso
      exact not_limit_like_add_nat_succ ω 0 (by simpa [v] using limit_like_of_T ht)

theorem occurs_table023 : Occurs O 4 table023 := by
  let a : O := (ω : O) ^ (2 : O)
  let v : Fin 4 → O := ![a, a + 1, a + 3, a + 4]
  have h01 : a < a + 1 := lt_add_of_pos_right a zero_lt_one
  have h12 : a + 1 < a + 3 := by rw [add_lt_add_iff_left]; norm_num
  have h23 : a + 3 < a + 4 := by rw [add_lt_add_iff_left]; norm_num
  have hv : StrictMono v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hij <;> try omega
    all_goals dsimp [v]
    · exact h01
    · exact h01.trans h12
    · exact (h01.trans h12).trans h23
    · exact h12
    · exact h12.trans h23
    · exact h23
  refine ⟨v, hv, fun i j k => ?_⟩
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; exact T_omega_sq_3_4
  · intro ht
    have hij := hv.lt_iff_lt.mp ((unfold_T _ _ _).mp ht).1
    have hjk := hv.lt_iff_lt.mp ((unfold_T _ _ _).mp ht).2.1
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.mk_lt_mk] at hij hjk <;> try omega
    · exfalso
      exact not_T_succ_gt_two (by rw [add_lt_add_iff_left]; norm_num : a + 2 < a + 3) ht
    · exfalso
      exact not_T_succ_gt_two (by rw [add_lt_add_iff_left]; norm_num : a + 2 < a + 4) ht
    · exact ⟨rfl, rfl, rfl⟩
    · exfalso
      exact not_limit_like_add_nat_succ a 0 (by simpa [v] using limit_like_of_T ht)

/-- **Unconditional `Fin 4` intersection closure in `Ordinal.{0}`:**
    for any two occurring `Fin 4` `T`-tables in `Ordinal.{0}`, their intersection also occurs. -/
theorem intersectionClosed_ordinal_fin4 : IntersectionClosed O 4 :=
  intersectionClosed_fin4_of_three occurs_tableEmpty occurs_table012 occurs_table023

/-! ## 4. Global `ω ^ ω` and `ω ^ ω + ω` classification corollaries -/

private noncomputable abbrev W : O := (ω : O) ^ (ω : O)

/-- **Global `ω ^ ω` barrier corollary:** given the pointwise-least witness for `(F, F, T, T)`
    at `![W, W + ω, W + ω + 2, W + ω + 3]` (proved in `TriplesSharedTopExact`), no `T`-triple
    starting at `W = ω ^ ω` can have roof strictly above `W + ω + 3` in all of `Ordinal.{0}`. -/
theorem not_T_W_of_gt_sharedTop
    (h023 : T W (W + ω + 2) (W + ω + 3))
    (h123 : T (W + ω) (W + ω + 2) (W + ω + 3))
    (hmin : ∀ v : Fin 4 → O, StrictMono v →
      T (v 0) (v 2) (v 3) → T (v 1) (v 2) (v 3) → W ≤ v 0)
    {b c : O} (hc : W + ω + 3 < c) : ¬ T W b c := by
  let P : Fin 4 → Fin 4 → Fin 4 → Prop :=
    fun i j k => (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3)
  let w : Fin 4 → O := ![W, W + ω, W + ω + 2, W + ω + 3]
  have hw_mono : StrictMono w := by
    have h01 : W < W + ω := lt_add_of_pos_right W Ordinal.omega0_pos
    have h12 : W + ω < W + ω + 2 := lt_add_of_pos_right (W + ω) (by norm_num)
    have h23 : W + ω + 2 < W + ω + 3 := by
      rw [add_assoc W ω 2, add_assoc W ω 3, add_lt_add_iff_left, add_lt_add_iff_left]; norm_num
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hij <;> try omega
    all_goals dsimp [w]
    · exact h01
    · exact h01.trans h12
    · exact (h01.trans h12).trans h23
    · exact h12
    · exact h12.trans h23
    · exact h23
  have hw_real : RealizesPos P w := by
    refine ⟨hw_mono, ?_⟩
    rintro i j k (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact h023
    · exact h123
  have hw_min : ∀ v : Fin 4 → O, RealizesPos P v → w 0 ≤ v 0 := fun v hv =>
    hmin v hv.1 (hv.2 0 2 3 (Or.inl ⟨rfl, rfl, rfl⟩)) (hv.2 1 2 3 (Or.inr ⟨rfl, rfl, rfl⟩))
  exact not_T_of_minimal_base hw_real hw_min hc

/-- **Global `ω ^ ω + ω` unique-triple corollary:** given the single witness
    `T (W + ω) (W + ω + 2) (W + ω + 3)` (proved in `TriplesSharedTopExact`), `(W + ω + 2, W + ω + 3)`
    is the **unique** `T`-triple starting at `W + ω` in all of `Ordinal.{0}`. -/
theorem T_W_add_omega_unique_of_witness
    (h123 : T (W + ω) (W + ω + 2) (W + ω + 3)) (b c : O) :
    T (W + ω) b c ↔ b = W + ω + 2 ∧ c = W + ω + 3 := by
  constructor
  · intro h
    exact (unique_triple_at_add_omega W).1 b c (W + ω + 2) (W + ω + 3) h h123
  · rintro ⟨rfl, rfl⟩
    exact h123

/-- Sharpened `ω ^ ω + ω ^ 2` lower bound for two roofs `(T, T, F, F)` given `ω ^ ω < a`
    (proved in `TriplesBelowOmegaPowOmega` / `TriplesFirstLimitMid`). -/
theorem omega_pow_omega_add_omega_sq_le_of_two_roofs {a b c d : O}
    (h₁ : T a b c) (h₂ : T a b d) (hcd : c < d) (hgt : W < a) :
    W + (ω : O) ^ (2 : O) ≤ a := by
  obtain ⟨⟨q, hq⟩, _⟩ := omega_sq_dvd_of_two_roofs h₁ h₂ hcd
  have h2_le_ω : (2 : O) ≤ ω := by exact_mod_cast (Ordinal.natCast_lt_omega0 2).le
  have h2_dvd_W : (ω : O) ^ (2 : O) ∣ W := by
    refine ⟨(ω : O) ^ ((ω : O) - (2 : O)), ?_⟩
    rw [← Ordinal.opow_add, Ordinal.add_sub_cancel_of_le h2_le_ω]
  obtain ⟨u, hu⟩ := h2_dvd_W
  have hu_lt_q : u < q := by
    rw [hu, hq, mul_lt_mul_iff_right₀ (Ordinal.opow_pos (2 : O) Ordinal.omega0_pos)] at hgt
    exact hgt
  have hu1 : u + 1 ≤ q := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hu_lt_q
  calc W + (ω : O) ^ (2 : O)
      = (ω : O) ^ (2 : O) * u + (ω : O) ^ (2 : O) * 1 := by rw [← hu, mul_one]
    _ = (ω : O) ^ (2 : O) * (u + 1) := (mul_add _ _ _).symm
    _ ≤ (ω : O) ^ (2 : O) * q := mul_le_mul_right hu1 _
    _ = a := hq.symm

end LogicUnity.CrossRepo.TriplesGlobalBarriers

#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.limit_like_of_T
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.T_limit_roof_iff
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.not_T_of_minimal_base
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.cofinal_pred_of_hasDisjointRoofs
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.limit_of_limits_of_two_triples
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.unique_triple_of_not_limit_of_limits
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.cofinal_left_of_two_roofs
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.cofinal_limit_roof_of_chain
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.not_T_succ_gt_two
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.unique_triple_at_add_omega
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.omega_dvd_of_limit_like
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.omega_pow_dvd_of_hasDisjointRoofs
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.omega_pow_omega_dvd_of_limit_roof
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.omega_pow_omega_add_one_dvd_of_chain
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.omega_pow_omega_add_one_le_of_chain
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.omega_sq_dvd_of_two_roofs
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.fourLawsClosed_of_occurs
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.fin4_inter_cases
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.intersectionClosed_fin4_of_three
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.occurs_tableEmpty
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.occurs_table012
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.occurs_table023
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.intersectionClosed_ordinal_fin4
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.not_T_W_of_gt_sharedTop
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.T_W_add_omega_unique_of_witness
#print axioms LogicUnity.CrossRepo.TriplesGlobalBarriers.omega_pow_omega_add_omega_sq_le_of_two_roofs
