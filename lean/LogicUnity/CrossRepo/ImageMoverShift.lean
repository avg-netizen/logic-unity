import LogicUnity.CrossRepo.ImageMover
import LogicUnity.CrossRepo.JointPinsShift

/-! The shift map of the iterated ultrapower answers completion.

`up_moverI`: the shift map `up` of the finite-support iterated ultrapower of a normal measure
is a `MoverI` at the first seed, for the image system with completion.  So
(`seed_complete`) for every increasing list `A` of elements from the first seed up to below
the second, of length at least `3`, and every `c` at or above the third seed, the list
`A ++ up(A) ++ [c]` is a fact, and completion requests are answered by their images under `up`. -/

namespace LogicUnity.CrossRepo.ImageMover

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.CrossRepo.CompletionLos
open LogicUnity.CrossRepo.JointPins (up up_strict up_mover succ_strict orbit_up)

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

local notation "Fct" => SubtleOmega.Fact

/-- A sequence with a new first value. -/
def cons (x : Ω) (s : ℕ → Ω) : ℕ → Ω
  | 0 => x
  | i + 1 => s i

theorem cons_tail (x : Ω) (s : ℕ → Ω) : (cons x s ∘ fun i => i + 1) = s := rfl

/-- Fixing the first value of a measure-one set of sequences. -/
theorem slice {T : Set (ℕ → Ω)} (h : AE M T) : {x : Ω | AE M {s | cons x s ∈ T}} ∈ M.U := by
  obtain ⟨N, hN⟩ := h
  have h1 : {x : Ω | prodMem M N {xs | Fin.cons x xs ∈
      {ys : Fin (N + 1) → Ω | ∀ s : ℕ → Ω, (∀ i : Fin (N + 1), s i = ys i) → s ∈ T}}} ∈ M.U :=
    raise (Nat.le_succ N) hN
  refine Filter.mem_of_superset h1 fun x hx => ⟨N, prodMem_mono M ?_ hx⟩
  intro xs hxs s a
  refine hxs (cons x s) fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · rfl
  · have e : ((k.succ : Fin (N + 1)) : ℕ) = (k : ℕ) + 1 := Fin.val_succ k
    rw [e, Fin.cons_succ]
    exact a k

theorem countable_mem {ι : Type*} [Countable ι] (H : ι → Set Ω) (h : ∀ i, H i ∈ M.U) :
    (⋂ i, H i) ∈ M.U := by
  rcases isEmpty_or_nonempty ι with e | e
  · rw [Set.iInter_of_empty]
    exact Filter.univ_mem
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    have big := M.countable (fun n => H (f n)) fun n => h (f n)
    refine Filter.mem_of_superset big fun x hx => Set.mem_iInter.mpr fun i => ?_
    obtain ⟨n, rfl⟩ := hf i
    exact Set.mem_iInter.mp hx n

theorem lift_sub {α : Type*} {p : α → Prop} (L : List α) (h : ∀ x ∈ L, p x) :
    ∃ L' : List {x // p x}, L'.map Subtype.val = L := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons a L ih =>
    obtain ⟨L', e⟩ := ih fun x hx => h x (by simp [hx])
    exact ⟨⟨a, h a (by simp)⟩ :: L', by simp [e]⟩

theorem val_up (a : IterUlt M) : AE M {t | val (up M a) t = val a (t ∘ fun i => i + 1)} :=
  val_shift succ_strict a

/-- **Finite sets below `up c` pull back below `c`, keeping facts.** -/
theorem up_back (c : IterUlt M) (F : Finset (IterUlt M)) (low : ∀ p ∈ F, p < up M c) :
    ∃ h : IterUlt M → IterUlt M, (∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q) ∧
      (∀ a, up M a ∈ F → h (up M a) = a) ∧ (∀ p ∈ F, h p < c) ∧
      ∀ ys m, Fct ys m → (∀ y ∈ ys, y ∈ F) → Fct (ys.map h) m := by
  classical
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  let pre (b : IterUlt M) : IterUlt M := if h : ∃ a, up M a = b then h.choose else b
  have pre_spec (b : IterUlt M) (h : ∃ a, up M a = b) : up M (pre b) = b := by
    simp only [pre, dif_pos h]
    exact h.choose_spec
  let F' := {b : IterUlt M // b ∈ F}
  have K1 : {x : Ω | AE M {s | Keeps F.toList (val · (cons x s))}} ∈ M.U :=
    slice (mono_ae F.toList)
  have K2 : ∀ p : F', {x : Ω | AE M {s | val p.1 (cons x s) < val c s}} ∈ M.U := by
    intro p
    have h1 := ((lt_iff_ae _ _).mp (low p.1 p.2)).inter (val_up c)
    refine Filter.mem_of_superset (slice h1) fun x hx => hx.mono ?_
    rintro s ⟨l, e⟩
    have l' : val p.1 (cons x s) < val (up M c) (cons x s) := l
    have e' : val (up M c) (cons x s) = val c s := e
    change val p.1 (cons x s) < val c s
    rw [← e']
    exact l'
  have K4 : ∀ p : F', {x : Ω | AE M {s | val (up M (pre p.1)) (cons x s) = val (pre p.1) s}} ∈ M.U :=
    fun p => Filter.mem_of_superset (slice (val_up (pre p.1))) fun x hx => hx.mono fun s e => e
  have K3 : ∀ q : List F' × ℕ, {x : Ω | Fct (q.1.map Subtype.val) q.2 →
      AE M {s | Fct ((q.1.map Subtype.val).map (val · (cons x s))) q.2}} ∈ M.U := by
    intro q
    by_cases f : Fct (q.1.map Subtype.val) q.2
    · exact Filter.mem_of_superset (slice ((los' _ _).mp f)) fun x hx _ => hx
    · exact Filter.mem_of_superset Filter.univ_mem fun x _ k => absurd k f
  have all := M.U.inter_mem (M.U.inter_mem (M.U.inter_mem K1 (countable_mem _ K2))
    (countable_mem _ K4)) (countable_mem _ K3)
  obtain ⟨x₀, ⟨⟨k1, k2⟩, k4⟩, k3⟩ := M.U.nonempty_of_mem all
  have k2' := fun p : F' => Set.mem_iInter.mp k2 p
  have k4' := fun p : F' => Set.mem_iInter.mp k4 p
  have k3' := fun q : List F' × ℕ => Set.mem_iInter.mp k3 q
  let N := ar F.toList
  let h : IterUlt M → IterUlt M := fun b =>
    if b ∈ F then ofFn M N d (fun s => val b (cons x₀ s)) else b
  have ev : ∀ b ∈ F, AE M {s | val (h b) s = val b (cons x₀ s)} := by
    intro b hb
    have e : h b = ofFn M N d (fun s => val b (cons x₀ s)) := if_pos hb
    rw [e]
    refine val_ofFn d fun s s' a => val_congr b fun i hi => ?_
    cases i with
    | zero => rfl
    | succ k =>
      have : k < N := by
        have := le_ar (A := F.toList) (Finset.mem_toList.mpr hb)
        omega
      exact a k this
  refine ⟨h, fun p hp q hq pq => ?_, fun a ha => ?_, fun p hp => ?_, fun ys m f sub => ?_⟩
  · refine (lt_iff_ae _ _).mpr ((k1.inter ((ev p hp).inter (ev q hq))).mono ?_)
    rintro s ⟨kp, ep, eq⟩
    change val (h p) s < val (h q) s
    rw [show val (h p) s = val p (cons x₀ s) from ep, show val (h q) s = val q (cons x₀ s) from eq]
    exact (kp p (Finset.mem_toList.mpr hp) q (Finset.mem_toList.mpr hq)).mp pq
  · have ex : ∃ a', up M a' = up M a := ⟨a, rfl⟩
    have same : pre (up M a) = a := up_strict.injective (pre_spec _ ex)
    have k := k4' ⟨up M a, ha⟩
    change AE M {s | val (up M (pre (up M a))) (cons x₀ s) = val (pre (up M a)) s} at k
    rw [same] at k
    refine (eq_iff_ae _ _).mpr (((ev _ ha).inter k).mono ?_)
    rintro s ⟨e1, e2⟩
    change val (h (up M a)) s = val a s
    rw [show val (h (up M a)) s = val (up M a) (cons x₀ s) from e1]
    exact e2
  · refine (lt_iff_ae _ _).mpr (((ev p hp).inter (k2' ⟨p, hp⟩)).mono ?_)
    rintro s ⟨e1, e2⟩
    change val (h p) s < val c s
    rw [show val (h p) s = val p (cons x₀ s) from e1]
    exact e2
  · obtain ⟨ysF, eys⟩ := lift_sub ys sub
    have f' : Fct (ysF.map Subtype.val) m := by rw [eys]; exact f
    have k := k3' (ysF, m) f'
    change AE M {s | Fct ((ysF.map Subtype.val).map (val · (cons x₀ s))) m} at k
    rw [eys] at k
    refine (los' _ _).mpr ((k.inter (AE.list ys (fun b => {s | b ∈ F → val (h b) s = val b (cons x₀ s)})
      fun b hb => (ev b (sub b hb)).mono fun s e _ => e)).mono ?_)
    rintro s ⟨fs, es⟩
    have el : (ys.map h).map (val · s) = ys.map (val · (cons x₀ s)) := by
      rw [List.map_map]
      exact List.map_congr_left fun b hb => es b hb (sub b hb)
    change Fct ((ys.map h).map (val · s)) m
    rw [el]
    exact fs

/-- **The shift map is a `MoverI` at the first seed.** -/
theorem up_moverI (M : NormalMeasure Ω) : MoverI (up M) (seed (M := M) 0) where
  mono := up_strict
  fix := (up_mover M).fix
  moves := (up_mover M).moves
  back := up_back

/-- **In the iterated ultrapower the shift map answers completion.** -/
theorem seed_complete (M : NormalMeasure Ω) {c : IterUlt M} (hc : seed (M := M) 2 ≤ c)
    (A : List (IterUlt M)) (hd : A.head? = some (seed (M := M) 0)) (inc : A.Pairwise (· < ·))
    (lt : ∀ a ∈ A, a < seed (M := M) 1) (len : 3 ≤ A.length) :
    Fct (A ++ (A.map (up M) ++ [c])) A.length := by
  have e1 : up M (seed (M := M) 0) = seed (M := M) 1 := by
    have h0 := orbit_up M 0
    have h1 := orbit_up M 1
    rw [← h1, ← h0]
    rfl
  have e2 : up M (up M (seed (M := M) 0)) = seed (M := M) 2 := by
    have h0 := orbit_up M 0
    have h2 := orbit_up M 2
    rw [← h2, ← h0]
    rfl
  exact complete (up_moverI M) (by rw [e2]; exact hc) A hd inc (by rw [e1]; exact lt) len

end LogicUnity.CrossRepo.ImageMover

#print axioms LogicUnity.CrossRepo.ImageMover.up_back
#print axioms LogicUnity.CrossRepo.ImageMover.up_moverI
#print axioms LogicUnity.CrossRepo.ImageMover.seed_complete
