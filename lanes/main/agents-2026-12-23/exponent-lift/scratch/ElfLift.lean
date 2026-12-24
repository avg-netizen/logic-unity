import ElfCal
import Mathlib.Data.Set.Finite.List

/-!
# The step from exponents to points

`lift C : Cal (ω ^ γ)` for `C : Cal γ`: **the general step.** A pattern is a pattern D of C with a list of indices: its copies are 0, then steps x + ω^(e i), e a copy of D, i the next index of the list.
Each index occurs, and first after all smaller ones, so the points ω^(e i) are in the copy.

* `lift_closed`: the closed sets: finite; 0 is in S (if S is not empty); closure of `mrp`; sizes are seen from 0; and the exponents ε with ω^ε in S are a closed set for C.
* the embeddings: 0 stays, x + ω^ε ↦ g x + ω^(h ε), h an embedding for C.
-/

namespace LogicUnity.CrossRepo.MainBenchElf
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp (stp stp_le sub_pos' lt_add_pw)
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos Right)
open LogicUnity.CrossRepo.MainMeasMov

set_option autoImplicit false

universe u v

variable {γ : Ordinal.{u}} (C : Cal γ)

/-- The index of step s. The first entry of the list belongs to the point 0 and is not used. -/
def st {P : Type} (p : P × List ℕ) (s : ℕ) : ℕ := p.2.getD (s+1) 0

/-- Which lists belong to patterns. -/
def GoodL (p : C.Pat × List ℕ) : Prop := p.2.getD 0 0 = 0 ∧ (∀ s < p.2.length - 1, st p s < C.size p.1) ∧ ∀ i < C.size p.1, ∃ s < p.2.length - 1, st p s = i ∧ ∀ q < s, st p q < i

/-- The points of a copy that belongs to e. -/
noncomputable def pt {P : Type} (p : P × List ℕ) (e : ℕ → Ordinal.{u}) (i : ℕ) : Ordinal.{u} := su (fun s => e (st p s)) i

/-- Copies. -/
def CopyL (p : C.Pat × List ℕ) (x : ℕ → Ordinal.{u}) : Prop := ∃ e, C.Copy p.1 e ∧ ∀ i < p.2.length, x i = pt p e i

variable {C}

theorem copy_ij {D : C.Pat} {e : ℕ → Ordinal.{u}} (h : C.Copy D e) {i j : ℕ} (hi : i < C.size D) (hj : j < C.size D) : e i < e j ↔ i < j := by
  refine ⟨fun l => ?_, fun l => C.mono h l hj⟩
  by_contra q
  rcases (not_lt.mp q).eq_or_lt with rfl | q
  exacts [lt_irrefl _ l, lt_asymm l (C.mono h q hi)]

theorem copy_inj {D : C.Pat} {e : ℕ → Ordinal.{u}} (h : C.Copy D e) {i j : ℕ} (hi : i < C.size D) (hj : j < C.size D) (q : e i = e j) : i = j := by
  have a := (copy_ij h hi hj).not.mp q.not_lt
  have b := (copy_ij h hj hi).not.mp q.not_gt
  omega

/-- Two lists of values with the same order of indices. -/
theorem lt_st {p : C.Pat × List ℕ} (G : GoodL C p) {e : ℕ → Ordinal.{u}} (h : C.Copy p.1 e) {s t : ℕ} (hs : s < p.2.length - 1) (ht : t < p.2.length - 1) : e (st p s) < e (st p t) ↔ st p s < st p t :=
  copy_ij h (G.2.1 s hs) (G.2.1 t ht)

/-- The point ω^(e i) is in the copy. -/
theorem anchor {p : C.Pat × List ℕ} (G : GoodL C p) {i : ℕ} (hi : i < C.size p.1) : ∃ s, s + 1 < p.2.length ∧ st p s = i ∧ ∀ e, C.Copy p.1 e → pt p e (s+1) = ω ^ e i := by
  obtain ⟨s, hs, rfl, k⟩ := G.2.2 i hi
  exact ⟨s, by omega, rfl, fun e h => su_pow.mpr ⟨s, rfl, rfl, fun q hq => (lt_st G h (by omega) hs).mpr (k q hq)⟩⟩

section
variable {p : C.Pat × List ℕ} (G : GoodL C p) {e : ℕ → Ordinal.{u}} (h : C.Copy p.1 e)
include G

theorem pt_vv : rng p.2.length (pt p e) ⊆ VV (rng (C.size p.1) e) := by
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, _, fun s hs => ⟨_, G.2.1 s (by omega), rfl⟩, rfl⟩

omit G in
theorem pt_cl : ClA (rng p.2.length (pt p e)) := by
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ l
  have ij : i < j := (su_mono _).lt_iff_lt.mp l
  obtain ⟨r, hr, a, b⟩ := su_log (φ := fun s => (fun s => e (st p s)) (i + s)) (n := j - i) (by omega)
  refine ⟨i + r + 1, by omega, ?_⟩
  rw [stp, pt, pt, pt, su_sub _ ij.le, a]
  exact su_step' (φ := fun s => e (st p s)) b

include h
theorem pt_exp (ε : Ordinal.{u}) : ω ^ ε ∈ rng p.2.length (pt p e) ↔ ε ∈ rng (C.size p.1) e := by
  constructor
  · intro k
    have := vv_log (pt_vv G k) (pw_pos ε)
    rwa [Ordinal.sub_zero, log_opow one_lt_omega0] at this
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨s, hs, -, k⟩ := anchor G hi
    exact ⟨s+1, hs, k e h⟩
end

/-- **From sets to patterns.** -/
theorem build {D : C.Pat} {e : ℕ → Ordinal.{u}} (h : C.Copy D e) {S : Set Ordinal.{u}} (hS : S.Finite) (c : ClA S) (z : 0 ∈ S) (sub : S ⊆ VV (rng (C.size D) e))
    (an : ∀ ε ∈ rng (C.size D) e, ω ^ ε ∈ S) : ∃ W : List ℕ, GoodL C (D, W) ∧ rng W.length (pt (D, W) e) = S := by
  classical
  obtain ⟨n, φ, rfl⟩ := steps_of hS c z
  have ex : ∀ s : ℕ, ∃ i, s < n → i < C.size D ∧ e i = φ s := fun s => by
    by_cases hs : s < n
    · have := vv_log (sub ⟨s+1, hs, rfl⟩) (su_mono φ (Nat.lt_succ_self s))
      rw [su, Ordinal.add_sub_cancel, log_opow one_lt_omega0] at this
      obtain ⟨i, hi, k⟩ := this
      exact ⟨i, fun _ => ⟨hi, k⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose w hw using ex
  have len : (0 :: (List.range n).map w).length = n + 1 := by simp
  have wv (s : ℕ) (hs : s < n) : st (D, 0 :: (List.range n).map w) s = w s := by simp [st, hs]
  have pv (i : ℕ) (hi : i ≤ n) : pt (D, 0 :: (List.range n).map w) e i = su φ i := su_congr fun s hs => by rw [wv s (by omega), (hw s (by omega)).2]
  refine ⟨0 :: (List.range n).map w, ⟨rfl, fun s hs => ?_, fun i hi => ?_⟩, ?_⟩
  · have hs : s < n := by have := hs; simp only [len] at this; omega
    rw [wv s hs]; exact (hw s hs).1
  · obtain ⟨j, hj, k⟩ := an _ ⟨i, hi, rfl⟩
    obtain ⟨r, rfl, a, b⟩ := su_pow.mp k
    refine ⟨r, by simp only [len]; omega, ?_, fun q hq => ?_⟩
    · rw [wv r (by omega)]; exact copy_inj h (hw r (by omega)).1 hi ((hw r (by omega)).2.trans a)
    · rw [wv q (by omega)]; exact (copy_ij h (hw q (by omega)).1 hi).mp (by rw [(hw q (by omega)).2]; exact b q hq)
  · rw [len]
    ext y; constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, (pv i (by omega)).symm⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, pv i hi⟩

variable (C)

/-- The empty pattern of the lifted calculus. -/
theorem exists_empty : ∃ D : C.Pat, C.size D = 0 := by
  obtain ⟨D, c, -, -, b, -⟩ := C.hull ∅ Set.finite_empty
  refine ⟨D, Nat.eq_zero_of_not_pos fun h => ?_⟩
  obtain ⟨y, hy, -⟩ := b 0 h; exact hy

/-- **Finite sets have finite hulls.** -/
theorem hullL (F : Set Ordinal.{u}) (hF : F.Finite) : ∃ p, GoodL C p ∧ ∃ x, CopyL C p x ∧ F ⊆ rng p.2.length x ∧ (∀ i < p.2.length, ∃ y ∈ F, x i ≤ y) ∧
    ∀ p' x', GoodL C p' → CopyL C p' x' → F ⊆ rng p'.2.length x' → rng p.2.length x ⊆ rng p'.2.length x' := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨f, hf⟩
  · obtain ⟨D, e⟩ := exists_empty C
    refine ⟨(D, []), ⟨rfl, fun s hs => absurd hs (Nat.not_lt_zero _), fun i hi => absurd hi (by change ¬ i < C.size D; omega)⟩, pt (D, []) (C.low D), ⟨_, C.low_copy D, fun _ _ => rfl⟩, Set.empty_subset _,
      fun i hi => absurd hi (Nat.not_lt_zero _), fun p' x' _ _ _ => ?_⟩
    rintro _ ⟨i, hi, -⟩; exact absurd hi (Nat.not_lt_zero _)
  · obtain ⟨S₁, s1, s2, s3, s4⟩ := hullA (hF.insert 0)
    obtain ⟨n, φ, eS⟩ := steps_of s1 s2 (s3 (Set.mem_insert _ _))
    -- the exponents of the steps, and their hull
    obtain ⟨D, e, hD, sub, bd, mn⟩ := C.hull (rng n φ) (rng_fin n φ)
    let T := rng (C.size D) e
    have an : ∀ ε ∈ T, ω ^ ε ∈ (fun ε => ω ^ ε) '' T := fun ε h => ⟨ε, h, rfl⟩
    obtain ⟨S, t1, t2, t3, t4⟩ := hullA ((hF.insert 0).union ((rng_fin (C.size D) e).image fun ε : Ordinal.{u} => ω ^ ε))
    have S1V : S₁ ⊆ VV T := by
      rw [eS]; rintro _ ⟨i, hi, rfl⟩
      exact ⟨i, φ, fun s hs => sub ⟨s, by omega, rfl⟩, rfl⟩
    have SV : S ⊆ VV T := t4 _ (vv_cl T) (Set.union_subset (s3.trans S1V) (by rintro _ ⟨ε, h, rfl⟩; exact vv_pw h))
    obtain ⟨W, G, eW⟩ := build hD t1 t2 (t3 (.inl (Set.mem_insert _ _))) SV fun ε h => t3 (.inr (an ε h))
    refine ⟨(D, W), G, pt (D, W) e, ⟨e, hD, fun _ _ => rfl⟩, fun y hy => eW ▸ t3 (.inl (Set.mem_insert_of_mem _ hy)), fun i hi => ?_, fun p' x' G' ⟨e', h', k'⟩ F' => ?_⟩
    · -- nothing above F
      have low {S' : Set Ordinal.{u}} : S' ⊆ {z | ∃ y ∈ F, z ≤ y} → ∀ z ∈ S', ∃ y ∈ F, z ≤ y := fun h z hz => h hz
      have cl : ClA {z : Ordinal.{u} | ∃ y ∈ F, z ≤ y} := fun _ _ b ⟨y, hy, l⟩ k => ⟨y, hy, (stp_le k).trans l⟩
      have F0 : insert 0 F ⊆ {z : Ordinal.{u} | ∃ y ∈ F, z ≤ y} := by
        rintro z (rfl | h)
        exacts [⟨f, hf, zero_le⟩, ⟨z, h, le_rfl⟩]
      have S1b := s4 _ cl F0
      refine t4 _ cl (Set.union_subset F0 ?_) (eW ▸ ⟨i, hi, rfl⟩ : pt (D, W) e i ∈ S)
      rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      obtain ⟨_, ⟨r, hr, rfl⟩, l⟩ := bd j hj
      obtain ⟨y, hy, l'⟩ := S1b (eS ▸ ⟨r+1, hr, rfl⟩ : su φ (r+1) ∈ S₁)
      exact ⟨y, hy, ((pwle.mpr l).trans le_add_self).trans l'⟩
    · -- least
      rw [rng_congr k'] at F' ⊢
      have F0 : insert 0 F ⊆ rng p'.2.length (pt p' e') := by
        rintro z (rfl | h)
        · obtain ⟨i, hi, -⟩ := F' hf; exact ⟨0, by omega, rfl⟩
        · exact F' h
      have S1' := s4 _ pt_cl F0
      have T' : rng n φ ⊆ rng (C.size p'.1) e' := by
        rintro _ ⟨s, hs, rfl⟩
        have := vv_log (pt_vv G' (S1' (eS ▸ ⟨s+1, hs, rfl⟩ : su φ (s+1) ∈ S₁))) (su_mono φ (Nat.lt_succ_self s))
        rwa [su, Ordinal.add_sub_cancel, log_opow one_lt_omega0] at this
      have T' := mn _ _ h' T'
      have : S ⊆ rng p'.2.length (pt p' e') := t4 _ pt_cl (Set.union_subset F0 (by rintro _ ⟨ε, h, rfl⟩; exact (pt_exp G' h' ε).mpr (T' h)))
      exact eW ▸ this

theorem monoL {p : C.Pat × List ℕ} {x : ℕ → Ordinal.{u}} (h : CopyL C p x) {i j : ℕ} (l : i < j) (hj : j < p.2.length) : x i < x j := by
  obtain ⟨e, -, k⟩ := h
  rw [k i (by omega), k j hj]; exact su_mono _ l

/-! ### Embeddings -/

/-- **The embeddings of the lifted calculus**: 0 stays, and x + ω^ε goes to g x + ω^(h ε), h an embedding of the calculus on the exponents. -/
def EmbL (A : Set Ordinal.{u}) (g : Ordinal.{u} → Ordinal.{u}) : Prop := ∃ h, C.Emb {ε | ω ^ ε ∈ A} h ∧ (0 ∈ A → g 0 = 0) ∧ ∀ x ε : Ordinal.{u}, x + ω ^ ε ∈ A → g (x + ω ^ ε) = g x + ω ^ h ε

theorem lower_exp {A : Set Ordinal.{u}} (hA : IsLowerSet A) : IsLowerSet {ε : Ordinal.{u} | ω ^ ε ∈ A} := fun _ _ l h => hA (pwle.mpr l) h

variable {C}

theorem emb_pt {p : C.Pat × List ℕ} {A : Set Ordinal.{u}} {g h : Ordinal.{u} → Ordinal.{u}} (hA : IsLowerSet A) (g0 : 0 ∈ A → g 0 = 0)
    (H : ∀ x ε : Ordinal.{u}, x + ω ^ ε ∈ A → g (x + ω ^ ε) = g x + ω ^ h ε) (e : ℕ → Ordinal.{u}) : ∀ i, pt p e i ∈ A → g (pt p e i) = pt p (h ∘ e) i
  | 0, m => g0 m
  | i+1, m => by
    change g (pt p e i + ω ^ e (st p i)) = pt p (h ∘ e) i + ω ^ h (e (st p i))
    have m' : pt p e i + ω ^ e (st p i) ∈ A := m
    rw [H _ _ m', emb_pt hA g0 H e i (hA le_self_add m')]

theorem embL_iff {A : Set Ordinal.{u}} {g : Ordinal.{u} → Ordinal.{u}} (hA : IsLowerSet A) :
    EmbL C A g ↔ ∀ p x, GoodL C p → CopyL C p x → (∀ i < p.2.length, x i ∈ A) → CopyL C p (g ∘ x) := by
  constructor
  · rintro ⟨h, h1, h2, h3⟩ p x G ⟨e, he, k⟩ b
    refine ⟨h ∘ e, (C.emb_iff (lower_exp hA)).mp h1 _ e he fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨s, hs, -, a⟩ := anchor G hi
      have := b (s+1) hs
      rw [k _ hs, a e he] at this; exact this
    · have := b i hi
      rw [Function.comp, k i hi] at *
      exact emb_pt (h := h) hA h2 h3 e i this
  · intro H
    -- the map of exponents, read off the anchors
    let h : Ordinal.{u} → Ordinal.{u} := fun ε => log ω (g (ω ^ ε))
    have hv {p : C.Pat × List ℕ} (G : GoodL C p) {e e' : ℕ → Ordinal.{u}} (he : C.Copy p.1 e) (he' : C.Copy p.1 e') (k : ∀ i < p.2.length, g (pt p e i) = pt p e' i) :
        ∀ i < C.size p.1, h (e i) = e' i := fun i hi => by
      obtain ⟨s, hs, -, a⟩ := anchor G hi
      change log ω (g (ω ^ e i)) = _
      rw [← a e he, k _ hs, a e' he', log_opow one_lt_omega0]
    have run {p : C.Pat × List ℕ} (G : GoodL C p) {e : ℕ → Ordinal.{u}} (he : C.Copy p.1 e) (b : ∀ i < p.2.length, pt p e i ∈ A) :
        ∃ e', C.Copy p.1 e' ∧ (∀ i < p.2.length, g (pt p e i) = pt p e' i) ∧ ∀ i < C.size p.1, h (e i) = e' i := by
      obtain ⟨e', he', k⟩ := H p _ G ⟨e, he, fun _ _ => rfl⟩ b
      exact ⟨e', he', k, hv G he he' k⟩
    have cover (F : Set Ordinal.{u}) (hF : F.Finite) (FA : F ⊆ A) : ∃ p e, GoodL C p ∧ C.Copy p.1 e ∧ F ⊆ rng p.2.length (pt p e) ∧ ∀ i < p.2.length, pt p e i ∈ A := by
      obtain ⟨p, G, x, ⟨e, he, k⟩, sub, bd, -⟩ := hullL C F hF
      rw [rng_congr k] at sub
      exact ⟨p, e, G, he, sub, fun i hi => by obtain ⟨y, hy, l⟩ := bd i hi; exact hA (k i hi ▸ l) (FA hy)⟩
    refine ⟨h, (C.emb_iff (lower_exp hA)).mpr fun D e he b => ?_, fun z => ?_, fun x ε m => ?_⟩
    · -- a copy of D lies on the anchors of one copy
      let W : List ℕ := 0 :: List.range (C.size D)
      have len : W.length = C.size D + 1 := by simp [W]
      have sv (s : ℕ) (hs : s < C.size D) : st (D, W) s = s := by simp [st, W, hs]
      have G : GoodL C (D, W) := by
        refine ⟨rfl, fun s hs => ?_, fun i hi => ⟨i, by simp only [len]; exact hi, sv i hi, fun q hq => by rw [sv q (hq.trans hi)]; exact hq⟩⟩
        have hs : s < C.size D := by simp only [len] at hs; omega
        rw [sv s hs]; exact hs
      have val (s : ℕ) (hs : s < C.size D) : pt (D, W) e (s+1) = ω ^ e s :=
        su_pow.mpr ⟨s, rfl, by rw [sv s hs], fun q hq => by rw [sv q (hq.trans hs)]; exact C.mono he hq hs⟩
      rcases Nat.eq_zero_or_pos (C.size D) with z | pos
      · exact C.congr he fun i hi => absurd hi (by omega)
      · obtain ⟨e', he', -, k⟩ := run G he fun i hi => by
          rcases i with _ | s
          · exact hA (zero_le : (0 : Ordinal.{u}) ≤ _) (b 0 pos)
          · have hs : s < C.size D := by simp only [len] at hi; omega
            rw [val s hs]; exact b s hs
        exact C.congr he' fun i hi => (k i hi).symm
    · obtain ⟨p, e, G, he, sub, b⟩ := cover {0} (Set.finite_singleton _) (Set.singleton_subset_iff.mpr z)
      obtain ⟨i, hi, -⟩ := sub rfl
      obtain ⟨e', -, k, -⟩ := run G he b
      exact k 0 (by omega)
    · obtain ⟨p, e, G, he, sub, b⟩ := cover {x, x + ω ^ ε} (Set.toFinite _) (by rintro z (rfl | rfl); exacts [hA le_self_add m, m])
      obtain ⟨i, hi, ei⟩ := sub (Or.inl rfl)
      obtain ⟨j, hj, ej⟩ := sub (Or.inr rfl)
      obtain ⟨e', he', k, k'⟩ := run G he b
      have : su (fun s => e (st p s)) j = su (fun s => e (st p s)) i + ω ^ ε := by change pt p e j = pt p e i + _; rw [ei, ej]
      obtain ⟨r, rfl, a, l⟩ := su_step this
      have a : e (st p (i + r)) = ε := a
      rw [← ej, ← ei, k _ hj, k _ hi, ← a, k' _ (G.2.1 _ (by omega))]
      exact su_step' (φ := fun s => e' (st p s)) fun q hq => (lt_st G he' (by omega) (by omega)).mpr ((lt_st G he (by omega) (by omega)).mp (by rw [a]; exact l q hq))

/-- **Each copy is the image of the least one.** -/
theorem embedL {p : C.Pat × List ℕ} (G : GoodL C p) {x : ℕ → Ordinal.{u}} (hx : CopyL C p x) : ∃ g, EmbL C (Iio (ω ^ γ)) g ∧ ∀ i < p.2.length, g (pt p (C.low p.1) i) = x i := by
  obtain ⟨e, he, k⟩ := hx
  obtain ⟨h, hh, v⟩ := C.embed he
  obtain ⟨g, g0, hg⟩ := exists_ext (C.emb_mono (isLowerSet_Iio γ) hh)
  have dom : {ε : Ordinal.{u} | ω ^ ε ∈ Iio (ω ^ γ)} = Iio γ := Set.ext fun ε => pwlt
  refine ⟨g, ⟨h, by rw [dom]; exact hh, fun _ => g0, hg⟩, fun i hi => ?_⟩
  rw [k i hi, emb_pt (h := h) (isLowerSet_Iio _) (fun _ => g0) hg (C.low p.1) i (su_lt.mpr fun s hs => C.low_lt _ _ (G.2.1 s (by omega)))]
  exact su_congr fun s hs => v _ (G.2.1 s (by omega))

/-! ### Programs -/

theorem st_primrec {P : Type} [Primcodable P] {A : Type*} [Primcodable A] {p : A → P × List ℕ} {s : A → ℕ} (hp : Primrec p) (hs : Primrec s) : Primrec fun a => st (p a) (s a) :=
  (Primrec.list_getD 0).comp (Primrec.snd.comp hp) (Primrec.succ.comp hs)

variable (C)

theorem goodL_primrec : PrimrecPred (GoodL C) := by
  have P1 : Primrec fun x : (C.Pat × List ℕ) × ℕ => x.1 := Primrec.fst
  have P2 : Primrec fun x : ((C.Pat × List ℕ) × ℕ) × ℕ => x.1.1 := P1.comp Primrec.fst
  have P3 : Primrec fun x : (((C.Pat × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1 := P2.comp Primrec.fst
  have top {A : Type _} [Primcodable A] {p : A → C.Pat × List ℕ} (hp : Primrec p) : Primrec fun a => (p a).2.length - 1 :=
    Primrec.nat_sub.comp (Primrec.list_length.comp (Primrec.snd.comp hp)) (Primrec.const 1)
  have sz {A : Type _} [Primcodable A] {p : A → C.Pat × List ℕ} (hp : Primrec p) : Primrec fun a => C.size (p a).1 := C.size_prim.comp (Primrec.fst.comp hp)
  have S1 : Primrec fun x : (C.Pat × List ℕ) × ℕ => x.2 := Primrec.snd
  have S2 : Primrec fun x : ((C.Pat × List ℕ) × ℕ) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have S3 : Primrec fun x : (((C.Pat × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.2 := S2.comp Primrec.fst
  refine (Primrec.eq.comp ((Primrec.list_getD 0).comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)).and (PrimrecPred.and ?_ ?_)
  · exact pr_all_lt (P := fun (p : C.Pat × List ℕ) s => st p s < C.size p.1) (top Primrec.id) (pr_lt (st_primrec P1 S1) (sz P1))
  · refine pr_all_lt (P := fun (p : C.Pat × List ℕ) i => ∃ s < p.2.length - 1, st p s = i ∧ ∀ q < s, st p q < i) (sz Primrec.id) ?_
    refine pr_ex_lt (P := fun (y : (C.Pat × List ℕ) × ℕ) s => st y.1 s = y.2 ∧ ∀ q < s, st y.1 q < y.2) (top P1) ?_
    refine (Primrec.eq.comp (st_primrec P2 Primrec.snd) S2).and ?_
    exact pr_all_lt (P := fun (z : ((C.Pat × List ℕ) × ℕ) × ℕ) q => st z.1.1 q < z.1.2) Primrec.snd (pr_lt (st_primrec P3 Primrec.snd) S3)

/-- The exponents of a point, as names of C. -/
def ns {P : Type} (q : (P × List ℕ) × ℕ) : List (P × ℕ) := (List.range q.2).map fun s => (q.1.1, st q.1 s)

theorem ns_primrec {P : Type} [Primcodable P] : Primrec (ns (P := P)) :=
  Primrec.list_map (Primrec.list_range.comp Primrec.snd) (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (st_primrec (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂

theorem ns_sm (p : C.Pat × List ℕ) (i : ℕ) : sm (fun q : C.Pat × ℕ => C.low q.1 q.2) (ns (p, i)) = pt p (C.low p.1) i := by rw [ns, sm_map, pt, su_sm]

theorem ltL_iff {p p' : C.Pat × List ℕ} (G : GoodL C p) (G' : GoodL C p') {i j : ℕ} (hi : i < p.2.length) (hj : j < p'.2.length) :
    ltS C.lt (ns (p, i)) (ns (p', j)) = true ↔ pt p (C.low p.1) i < pt p' (C.low p'.1) j := by
  have ok {p : C.Pat × List ℕ} (G : GoodL C p) {i : ℕ} (hi : i < p.2.length) : ∀ a ∈ ns (p, i), a.2 < C.size a.1 := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    exact G.2.1 s (by have := List.mem_range.mp hs; simp only at this; omega)
  rw [ltS_iff C.lt_iff (ok G hi) (ok G' hj), ns_sm, ns_sm]

/-! ### Few patterns -/

variable {C}

theorem size_le {p : C.Pat × List ℕ} (G : GoodL C p) : C.size p.1 ≤ p.2.length - 1 := by
  have key : ∀ i < C.size p.1, ∀ s < p.2.length - 1, st p s = i → (∀ q < s, st p q < i) → i ≤ s := by
    intro i
    induction i with
    | zero => intro _ s _ _ _; exact Nat.zero_le _
    | succ i ih =>
      intro hi s hs e k
      obtain ⟨t, ht, e', k'⟩ := G.2.2 i (by omega)
      have a := ih (by omega) t ht e' k'
      have : t < s := by
        rcases lt_trichotomy t s with l | rfl | l
        · exact l
        · omega
        · have := k' s l; omega
      omega
  rcases Nat.eq_zero_or_pos (C.size p.1) with z | pos
  · omega
  · obtain ⟨s, hs, e, k⟩ := G.2.2 (C.size p.1 - 1) (by omega)
    have := key _ (by omega) s hs e k
    omega

theorem entry_le {p : C.Pat × List ℕ} (G : GoodL C p) : ∀ a ∈ p.2, a ≤ p.2.length := by
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
  rcases j with _ | s
  · have := G.1; rw [List.getD_eq_getElem _ _ hj] at this; omega
  · have h1 := G.2.1 s (by omega)
    rw [st, List.getD_eq_getElem _ _ hj] at h1
    have := size_le G; omega

variable (C)

theorem fewL (n : ℕ) : {p | GoodL C p ∧ p.2.length = n}.Finite := by
  have L : {l : List ℕ | l.length = n ∧ ∀ a ∈ l, a ≤ n}.Finite := by
    refine ((List.finite_length_eq (Fin (n+1)) n).image fun l => l.map Fin.val).subset ?_
    rintro l ⟨h, k⟩
    refine ⟨l.pmap (fun a h => ⟨a, Nat.lt_succ_of_le h⟩) k, by simpa using h, ?_⟩
    simp [List.map_pmap]
  have D : (⋃ k ∈ Set.Iic n, {D | C.size D = k}).Finite := (Set.finite_Iic n).biUnion fun k _ => C.few k
  refine (D.prod L).subset ?_
  rintro p ⟨G, e⟩
  refine ⟨Set.mem_biUnion (x := C.size p.1) ?_ rfl, e, fun a ha => e ▸ entry_le G a ha⟩
  have := size_le G
  exact show C.size p.1 ≤ n by omega

theorem uniqL {p p' : C.Pat × List ℕ} (G : GoodL C p) (G' : GoodL C p') (l : p.2.length = p'.2.length) (h : ∀ i < p.2.length, pt p (C.low p.1) i = pt p' (C.low p'.1) i) : p = p' := by
  have step : ∀ s < p.2.length - 1, C.low p.1 (st p s) = C.low p'.1 (st p' s) := fun s hs => by
    have a := h (s+1) (by omega)
    change pt p _ s + ω ^ _ = pt p' _ s + ω ^ _ at a
    rw [h s (by omega)] at a
    exact (opow_right_inj one_lt_omega0).mp (add_left_cancel a)
  have r : rng (C.size p.1) (C.low p.1) = rng (C.size p'.1) (C.low p'.1) := by
    ext ε
    rw [← pt_exp G (C.low_copy _), ← pt_exp G' (C.low_copy _), rng_congr h, l]
  obtain ⟨e, k⟩ := enum_uniq (C.mono (C.low_copy _)) (C.mono (C.low_copy _)) r
  have D : p.1 = p'.1 := C.uniq e k
  refine Prod.ext D (List.ext_getElem l fun i h1 h2 => ?_)
  rcases i with _ | s
  · have a := G.1; have b := G'.1
    rw [List.getD_eq_getElem _ _ h1] at a; rw [List.getD_eq_getElem _ _ h2] at b; rw [a, b]
  · have a := step s (by omega)
    rw [← D] at a
    have := copy_inj (C.low_copy _) (G.2.1 s (by omega)) (D ▸ G'.2.1 s (by omega)) a
    rw [st, st, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this; exact this

/-- **Finitely many names occur together.** -/
theorem jointL (F : Set Ordinal.{u}) (hF : F.Finite) (h : F ⊆ Iio (ω ^ γ)) : ∃ p, GoodL C p ∧ F ⊆ rng p.2.length (pt p (C.low p.1)) := by
  obtain ⟨S₁, s1, s2, s3, s4⟩ := hullA (hF.insert 0)
  obtain ⟨n, φ, eS⟩ := steps_of s1 s2 (s3 (Set.mem_insert _ _))
  have cl : ClA (Iio (ω ^ γ : Ordinal.{u})) := fun _ _ b hb l => (stp_le l).trans_lt hb
  have b := s4 _ cl (Set.insert_subset (pw_pos γ) h)
  obtain ⟨D, sub⟩ := C.joint (rng n φ) (rng_fin n φ) (by
    rintro _ ⟨s, hs, rfl⟩
    have : su φ (s+1) ∈ S₁ := eS ▸ ⟨s+1, hs, rfl⟩
    exact su_lt.mp (b this) s (Nat.lt_succ_self s))
  obtain ⟨S, t1, t2, t3, t4⟩ := hullA ((hF.insert 0).union ((rng_fin (C.size D) (C.low D)).image fun ε : Ordinal.{u} => ω ^ ε))
  have S1V : S₁ ⊆ VV (rng (C.size D) (C.low D)) := by
    rw [eS]; rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, φ, fun s hs => sub ⟨s, by omega, rfl⟩, rfl⟩
  have SV := t4 _ (vv_cl _) (Set.union_subset (s3.trans S1V) (by rintro _ ⟨ε, h, rfl⟩; exact vv_pw h))
  obtain ⟨W, G, eW⟩ := build (C.low_copy D) t1 t2 (t3 (.inl (Set.mem_insert _ _))) SV fun ε h => t3 (.inr ⟨ε, h, rfl⟩)
  exact ⟨(D, W), G, fun y hy => eW ▸ t3 (.inl (Set.mem_insert_of_mem _ hy))⟩

/-! ### The lifted calculus -/

open Classical in
/-- The codes of the patterns. -/
@[implicit_reducible] noncomputable def goodCodeL : Primcodable {p : C.Pat × List ℕ // GoodL C p} := Primcodable.subtype (goodL_primrec C)

open Classical in
theorem gvalL_primrec : letI := goodCodeL C; Primrec (Subtype.val : {p : C.Pat × List ℕ // GoodL C p} → C.Pat × List ℕ) := Primrec.subtype_val (hp := goodL_primrec C)

/-- **The general step**: from a calculus on the exponents with ceiling γ to one on the points with ceiling ω^γ. -/
noncomputable def lift : Cal.{u} (ω ^ γ) where
  Pat := {p : C.Pat × List ℕ // GoodL C p}
  code := goodCodeL C
  size p := p.1.2.length
  size_prim := letI := goodCodeL C; Primrec.list_length.comp (Primrec.snd.comp (gvalL_primrec C))
  few n := Set.Finite.of_finite_image ((fewL C n).subset (by rintro _ ⟨p, h, rfl⟩; exact ⟨p.2, h⟩)) Subtype.val_injective.injOn
  Copy p x := CopyL C p.1 x
  congr := fun ⟨e, h, k⟩ q => ⟨e, h, fun i hi => (q i hi).symm.trans (k i hi)⟩
  mono h _ _ l hj := monoL C h l hj
  low p := pt p.1 (C.low p.1.1)
  low_copy p := ⟨_, C.low_copy _, fun _ _ => rfl⟩
  low_le {p x} := fun ⟨e, h, k⟩ i hi => by
    rw [k i hi]; exact su_le fun s hs => C.low_le h _ (p.2.2.1 s (by omega))
  low_lt p i hi := su_lt.mpr fun s hs => C.low_lt _ _ (p.2.2.1 s (by omega))
  lt q q' := ltS C.lt (ns (q.1.1, q.2)) (ns (q'.1.1, q'.2))
  lt_prim := by
    letI := goodCodeL C
    have v {f : ({p : C.Pat × List ℕ // GoodL C p} × ℕ) × ({p : C.Pat × List ℕ // GoodL C p} × ℕ) → {p : C.Pat × List ℕ // GoodL C p} × ℕ} (hf : Primrec f) : Primrec fun a => ns ((f a).1.1, (f a).2) :=
      ns_primrec.comp (Primrec.pair ((gvalL_primrec C).comp (Primrec.fst.comp hf)) (Primrec.snd.comp hf))
    exact Primrec₂.mk ((ltS_primrec C.lt_prim).comp (v Primrec.fst) (v Primrec.snd))
  lt_iff q q' h h' := ltL_iff C q.1.2 q'.1.2 h h'
  hull F hF := by
    obtain ⟨p, G, x, h1, h2, h3, h4⟩ := hullL C F hF
    exact ⟨⟨p, G⟩, x, h1, h2, h3, fun D' c' h => h4 D'.1 c' D'.2 h⟩
  joint F hF h := by
    obtain ⟨p, G, k⟩ := jointL C F hF h; exact ⟨⟨p, G⟩, k⟩
  Emb := EmbL C
  emb_iff hA := (embL_iff hA).trans ⟨fun H D x => H D.1 x D.2, fun H p x G => H ⟨p, G⟩ x⟩
  embed {p _} h := embedL p.2 h
  uniq {p p'} l h := Subtype.ext (uniqL C p.2 p'.2 l h)

/-- **The closed sets of the lifted calculus.** -/
theorem lift_closed (S : Set Ordinal.{u}) : (lift C).Closed S ↔ S = ∅ ∨ (S.Finite ∧ 0 ∈ S ∧ ClA S ∧ (∀ x ∈ S, ∀ ε : Ordinal.{u}, x + ω ^ ε ∈ S → ω ^ ε ∈ S) ∧ C.Closed {ε | ω ^ ε ∈ S}) := by
  constructor
  · rintro ⟨⟨p, G⟩, x, ⟨e, he, k⟩, rfl⟩
    change rng p.2.length x = ∅ ∨ _
    change _ ∨ (rng p.2.length x).Finite ∧ 0 ∈ rng p.2.length x ∧ ClA (rng p.2.length x) ∧ (∀ y ∈ rng p.2.length x, ∀ ε : Ordinal.{u}, y + ω ^ ε ∈ rng p.2.length x → ω ^ ε ∈ rng p.2.length x) ∧
      C.Closed {ε | ω ^ ε ∈ rng p.2.length x}
    rw [rng_congr k]
    rcases Nat.eq_zero_or_pos p.2.length with z | pos
    · exact .inl (Set.eq_empty_of_forall_notMem fun y ⟨i, hi, _⟩ => by have hi : i < p.2.length := hi; omega)
    · refine .inr ⟨rng_fin _ _, ⟨0, pos, rfl⟩, pt_cl, fun y _ ε h => ?_, p.1, e, he, Set.ext fun ε => (pt_exp G he ε).symm⟩
      have := vv_log (pt_vv G h) (lt_add_pw y ε)
      rw [Ordinal.add_sub_cancel, log_opow one_lt_omega0] at this
      exact (pt_exp G he ε).mpr this
  · rintro (rfl | ⟨h1, h2, h3, h4, D, e, he, k⟩)
    · obtain ⟨D, e⟩ := exists_empty C
      exact ⟨⟨(D, []), rfl, fun s hs => absurd hs (Nat.not_lt_zero _), fun i hi => absurd hi (by change ¬ i < C.size D; omega)⟩, _, (lift C).low_copy _, Set.eq_empty_of_forall_notMem fun y ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩
    · obtain ⟨n, φ, eS⟩ := steps_of h1 h3 h2
      have sub : S ⊆ VV (rng (C.size D) e) := by
        rw [k]
        intro y hy
        obtain ⟨i, hi, rfl⟩ := eS.subset hy
        refine ⟨i, φ, fun s hs => h4 (su φ s) (eS.symm.subset ⟨s, by omega, rfl⟩) _ (eS.symm.subset ⟨s+1, by omega, rfl⟩), rfl⟩
      obtain ⟨W, G, eW⟩ := build he h1 h3 h2 sub fun ε h => (k.subset h : _)
      exact ⟨⟨(D, W), G⟩, _, ⟨e, he, fun _ _ => rfl⟩, eW⟩

#print axioms lift
#print axioms lift_closed

end LogicUnity.CrossRepo.MainBenchElf
