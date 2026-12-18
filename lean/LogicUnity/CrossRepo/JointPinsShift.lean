import LogicUnity.CrossRepo.JointPinsLos
import LogicUnity.CrossRepo.JointPinsOrbit

/-! The shift map of the iterated ultrapower is a `Mover`.

`up` renames seed `i` to seed `i+1`.  It keeps and reflects rows by Łoś's theorem.  A finite set
below `up c` comes back below `c` by fixing one value for the first seed: almost every value works
for the finitely many order facts and the countably many rows involved. -/
namespace LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.TriplesMeasureSeeds

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

theorem succ_strict : StrictMono fun i : ℕ => i + 1 := fun _ _ h => Nat.succ_lt_succ h

/-- The shift by one seed. -/
def up (M : NormalMeasure Ω) : IterUlt M → IterUlt M := shift M (fun i => i + 1) succ_strict

theorem up_cls {N : ℕ} (f : (Fin N → Ω) → Ω) :
    up M (cls M N f) = cls M (N + 1) fun xs => f (Fin.tail xs) := rfl

theorem prodMem_tail {N : ℕ} {S : Set (Fin N → Ω)} :
    prodMem M (N + 1) {xs | Fin.tail xs ∈ S} ↔ prodMem M N S :=
  prodMem_preimage_strictMono M (φ := Fin.succ) fun _ _ h => Fin.succ_lt_succ_iff.mpr h

theorem up_keep {n : ℕ} {x y : ℕ → IterUlt M} (h : E n x y) : E n (up M ∘ x) (up M ∘ y) := by
  obtain ⟨N, f, g, hx, hy, row⟩ := (los n x y).mp h
  exact (los _ _ _).mpr ⟨N + 1, fun i xs => f i (Fin.tail xs), fun i xs => g i (Fin.tail xs),
    fun i hi => by rw [Function.comp_apply, hx i hi, up_cls],
    fun i hi => by rw [Function.comp_apply, hy i hi, up_cls], prodMem_tail.mpr row⟩

theorem up_strict : StrictMono (up M) := fun _ _ h => (shift_lt_iff M _ succ_strict _ _).mpr h

/-- **Finite sets below `up c` come back below `c`.** -/
theorem up_back (c : IterUlt M) (F : Finset (IterUlt M)) (low : ∀ p ∈ F, p < up M c) :
    ∃ h : IterUlt M → IterUlt M, (∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q) ∧
      (∀ a, up M a ∈ F → h (up M a) = a) ∧ (∀ p ∈ F, h p < c) ∧
      ∀ m u v, E m u v → (∀ i ≤ m, u i ∈ F ∧ v i ∈ F) → E m (h ∘ u) (h ∘ v) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · exact ⟨id, by simp, by simp, by simp, fun m u v _ inF => by simpa using (inF 0 (Nat.zero_le _)).1⟩
  let pre (b : IterUlt M) : IterUlt M := if h : ∃ a, up M a = b then h.choose else b
  have pre_spec (b) (h : ∃ a, up M a = b) : up M (pre b) = b := by
    simp only [pre, dif_pos h]; exact h.choose_spec
  obtain ⟨N, -, R, hR⟩ := common (M := M) (F ∪ F.image pre ∪ {c}) 0
  have rF (b) (hb : b ∈ F) : b = cls M N (R b) :=
    hR b (Finset.mem_union_left _ (Finset.mem_union_left _ hb))
  have rP (b) (hb : b ∈ F) : pre b = cls M N (R (pre b)) :=
    hR _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem pre hb)))
  have rc : c = cls M N (R c) := hR c (Finset.mem_union_right _ (by simp))
  let L (b : IterUlt M) : (Fin (N + 1) → Ω) → Ω := liftFn (Nat.le_succ N) (R b)
  have lF (b) (hb : b ∈ F) : b = cls M (N + 1) (L b) := (rF b hb).trans (cls_lift _ _)
  have C1 : prodMem M (N + 1) {xs | ∀ b ∈ F, ∀ b' ∈ F, b < b' → L b xs < L b' xs} :=
    prodMem_biInter_finset M F fun b hb => prodMem_biInter_finset M F fun b' hb' => by
      by_cases l : b < b'
      · have := l
        rw [lF b hb, lF b' hb'] at this
        exact prodMem_mono M (fun _ hx _ => hx) (cls_lt.mp this)
      · exact prodMem_mono M (fun _ _ k => absurd k l) (prodMem_univ M _)
  have C2 : prodMem M (N + 1) {xs | ∀ b ∈ F, L b xs < R c (Fin.tail xs)} :=
    prodMem_biInter_finset M F fun b hb => by
      have := low b hb
      rw [lF b hb, rc, up_cls] at this
      exact cls_lt.mp this
  have C4 : prodMem M (N + 1) {xs | ∀ b ∈ F, (∃ a, up M a = b) → L b xs = R (pre b) (Fin.tail xs)} :=
    prodMem_biInter_finset M F fun b hb => by
      by_cases ex : ∃ a, up M a = b
      · have := pre_spec b ex
        rw [rP b hb, up_cls] at this
        have e : cls M (N + 1) (L b) = cls M (N + 1) fun xs => R (pre b) (Fin.tail xs) :=
          (lF b hb).symm.trans this.symm
        exact prodMem_mono M (fun _ hx _ => hx) (cls_eq.mp e)
      · exact prodMem_mono M (fun _ _ k => absurd k ex) (prodMem_univ M _)
  let F' := {a // a ∈ F}
  let d : F' := ⟨a₀, ha₀⟩
  let dec (us : List F') : ℕ → IterUlt M := fun i => (us.getD i d).1
  have decF (us : List F') (i : ℕ) : dec us i ∈ F := (us.getD i d).2
  have C3 : prodMem M (N + 1) {xs | ∀ q : ℕ × List F' × List F', E q.1 (dec q.2.1) (dec q.2.2) →
      E q.1 (fun i => L (dec q.2.1 i) xs) (fun i => L (dec q.2.2 i) xs)} := by
    refine prodMem_countable (ι := ℕ × List F' × List F')
      (fun q => {xs | E q.1 (dec q.2.1) (dec q.2.2) →
        E q.1 (fun i => L (dec q.2.1 i) xs) (fun i => L (dec q.2.2 i) xs)}) fun q => ?_
    by_cases e : E q.1 (dec q.2.1) (dec q.2.2)
    · exact prodMem_mono M (fun _ hx _ => hx)
        (((los _ _ _).mp e).at (fun i _ => lF _ (decF _ i)) fun i _ => lF _ (decF _ i))
    · exact prodMem_mono M (fun _ _ k => absurd k e) (prodMem_univ M _)
  let G : Set (Fin (N + 1) → Ω) := {xs | ∀ b ∈ F, ∀ b' ∈ F, b < b' → L b xs < L b' xs} ∩
    {xs | ∀ b ∈ F, L b xs < R c (Fin.tail xs)} ∩
    {xs | ∀ b ∈ F, (∃ a, up M a = b) → L b xs = R (pre b) (Fin.tail xs)} ∩
    {xs | ∀ q : ℕ × List F' × List F', E q.1 (dec q.2.1) (dec q.2.2) →
      E q.1 (fun i => L (dec q.2.1 i) xs) (fun i => L (dec q.2.2 i) xs)}
  have hG : prodMem M (N + 1) G := prodMem_inter M (prodMem_inter M (prodMem_inter M C1 C2) C4) C3
  have slice : {x : Ω | prodMem M N {ys | Fin.cons x ys ∈ G}} ∈ M.U := hG
  obtain ⟨x₀, hx₀⟩ := M.U.nonempty_of_mem slice
  change prodMem M N {ys | Fin.cons x₀ ys ∈ G} at hx₀
  let h : IterUlt M → IterUlt M := fun b => cls M N fun ys => L b (Fin.cons x₀ ys)
  refine ⟨h, fun b hb b' hb' l => ?_, fun a ha => ?_, fun b hb => ?_, fun m u v old inF => ?_⟩
  · exact cls_lt.mpr (prodMem_mono M (fun ys hys => hys.1.1.1 b hb b' hb' l) hx₀)
  · have ex : ∃ a', up M a' = up M a := ⟨a, rfl⟩
    have same : pre (up M a) = a := up_strict.injective (pre_spec _ ex)
    have e : h (up M a) = cls M N (R (pre (up M a))) :=
      cls_eq.mpr (prodMem_mono M (fun ys hys => by
        have := hys.1.2 _ ha ex
        simpa using this) hx₀)
    rw [e, ← rP _ ha, same]
  · rw [rc]
    exact cls_lt.mpr (prodMem_mono M (fun ys hys => by
      have := hys.1.1.2 b hb
      simpa using this) hx₀)
  · let us : List F' := (List.range (m + 1)).map fun i => if k : u i ∈ F then ⟨u i, k⟩ else d
    let vs : List F' := (List.range (m + 1)).map fun i => if k : v i ∈ F then ⟨v i, k⟩ else d
    have du (i) (hi : i ≤ m) : dec us i = u i := by
      simp only [dec, us]; rw [getD_range _ _ hi, dif_pos (inF i hi).1]
    have dv (i) (hi : i ≤ m) : dec vs i = v i := by
      simp only [dec, vs]; rw [getD_range _ _ hi, dif_pos (inF i hi).2]
    have old' : E m (dec us) (dec vs) :=
      old.congr (fun i hi => (du i hi).symm) fun i hi => (dv i hi).symm
    refine (los _ _ _).mpr ⟨N, fun i ys => L (u i) (Fin.cons x₀ ys),
      fun i ys => L (v i) (Fin.cons x₀ ys), fun _ _ => rfl, fun _ _ => rfl,
      prodMem_mono M (fun ys hys => ?_) hx₀⟩
    exact (hys.2 (m, us, vs) old').congr (fun i hi => by rw [du i hi]) fun i hi => by rw [dv i hi]

/-- **The shift map is a `Mover` at the first seed.** -/
theorem up_mover (M : NormalMeasure Ω) : Mover (up M) (seed (M := M) 0) where
  mono := up_strict
  fix := fun a h => shift_fix_lt_seed M _ succ_strict 0 (by omega) h
  moves := by
    have : up M (seed (M := M) 0) = seed (M := M) 1 := shift_seed M _ succ_strict 0
    rw [this]; exact seed_strictMono M (by omega)
  keep := fun _ _ _ h => up_keep h
  back := up_back

theorem orbit_up (M : NormalMeasure Ω) (i : ℕ) : orbit (up M) (seed (M := M) 0) i = seed (M := M) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [orbit_succ, ih]; exact shift_seed M _ succ_strict i

end LogicUnity.CrossRepo.JointPins

#print axioms LogicUnity.CrossRepo.JointPins.up_mover
#print axioms LogicUnity.CrossRepo.JointPins.orbit_up
