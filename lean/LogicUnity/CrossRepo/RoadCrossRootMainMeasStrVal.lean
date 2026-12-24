import LogicUnity.CrossRepo.RoadCrossRootMainMeasStrSeq
import LogicUnity.CrossRepo.RoadCrossRootMainMeasStrName

/-!
# The first elements of a well-order, as one sequence

`Rng f`: for each n the pair (n, 0), and the pair (n, s+1) if f s = n, in the lexicographic order. It is computable from f.

* `rng_wf`: it is a well-order. `rng_all`: if f is injective, a sequence of its first elements lists all elements.
* `rng_read`: **from a sequence of its first elements one reads off the range of f**: n is a value of f iff the element after (n, 0) also has the first part n.

* `least_first`: for each m there is a pattern, computed from m, whose least copy along any X shows the first m elements of X.

So the statement "every infinite well-order has a sequence of its first elements" gives the range of every injective f. The first m elements, for each m separately, do not give it.
-/

namespace LogicUnity.CrossRepo.MainMeasStr
open Set
open LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasFin LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainMeasClos
open LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasClax LogicUnity.CrossRepo.MainBench
open LogicUnity.CrossRepo.MainMeasOt (Nor)

set_option autoImplicit false

universe v

abbrev Rng (f : ℕ → ℕ) : Type := {p : ℕ ×ₗ ℕ // ∀ s, (ofLex p).2 = s + 1 → f s = (ofLex p).1}

theorem rng_wf (f : ℕ → ℕ) : WellFoundedLT (Rng f) := inferInstance

/-- The first element for n. -/
def Rng.b (f : ℕ → ℕ) (n : ℕ) : Rng f := ⟨toLex (n, 0), fun s e => absurd e (Nat.succ_ne_zero s).symm⟩

theorem rng_below {f : ℕ → ℕ} (hf : Function.Injective f) (p : Rng f) : {q | q < p}.Finite := by
  let g (q : Rng f) : ℕ × Bool := ((ofLex q.1).1, (ofLex q.1).2 = 0)
  have inj : Function.Injective g := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine Subtype.ext (ofLex.injective (Prod.ext e1 ?_))
    have e2 : (ofLex a).2 = 0 ↔ (ofLex b).2 = 0 := by simpa using e2
    rcases h1 : (ofLex a).2 with _ | s
    · exact (e2.mp h1).symm
    · rcases h2 : (ofLex b).2 with _ | t
      · rw [e2.mpr h2] at h1; exact absurd h1 (Nat.succ_ne_zero s).symm
      · rw [hf ((ha s h1).trans (e1.trans (hb t h2).symm))]
  refine Finite.of_finite_image (f := g) (((finite_Iic (ofLex p.1).1).prod (finite_univ (α := Bool))).subset ?_) inj.injOn
  rintro _ ⟨q, l, rfl⟩
  refine ⟨?_, trivial⟩
  rcases Prod.Lex.lt_iff.mp (show q.1 < p.1 from l) with k | k
  · exact k.le
  · exact k.1.le

theorem rng_all {f : ℕ → ℕ} (hf : Function.Injective f) {en : ℕ → Rng f} (H : Ini en) (p : Rng f) : ∃ k, en k = p := by
  by_contra c
  push Not at c
  have all (k : ℕ) : en k < p := by
    rcases lt_trichotomy (en k) p with l | l | l
    · exact l
    · exact absurd l (c k)
    · obtain ⟨i, e⟩ := H.2 p k l; exact absurd e (c i)
  exact infinite_of_injective_forall_mem (s := {q | q < p}) H.1.injective all (rng_below hf p)

/-- **The range is read off.** -/
theorem rng_read {f : ℕ → ℕ} {en : ℕ → Rng f} (H : Ini en) {n k : ℕ} (e : en k = Rng.b f n) : (∃ s, f s = n) ↔ (ofLex (en (k+1)).1).1 = n := by
  have l : (Rng.b f n).1 < (en (k+1)).1 := by rw [← e]; exact H.1 (Nat.lt_succ_self k)
  constructor
  · rintro ⟨s, hs⟩
    by_contra ne
    have lt : n < (ofLex (en (k+1)).1).1 := by
      rcases Prod.Lex.lt_iff.mp l with q | q
      · exact q
      · exact absurd q.1.symm ne
    let q : Rng f := ⟨toLex (n, s+1), fun t e => by rw [← Nat.succ_injective e]; exact hs⟩
    obtain ⟨i, ei⟩ := H.2 q (k+1) (Prod.Lex.lt_iff.mpr (.inl lt) : q.1 < (en (k+1)).1)
    have h1 : i < k+1 := H.1.lt_iff_lt.mp (by rw [ei]; exact (Prod.Lex.lt_iff.mpr (.inl lt) : q.1 < (en (k+1)).1))
    have h2 : k < i := H.1.lt_iff_lt.mp (by rw [ei, e]; exact (Prod.Lex.lt_iff.mpr (.inr ⟨rfl, Nat.succ_pos s⟩) : (Rng.b f n).1 < q.1))
    omega
  · intro q
    rcases Prod.Lex.lt_iff.mp l with r | r
    · exact absurd q r.ne'
    · rcases h : (ofLex (en (k+1)).1).2 with _ | s
      · rw [h] at r; exact absurd r.2 (lt_irrefl _)
      · exact ⟨s, ((en (k+1)).2 s h).trans q⟩

/-- **The least copies show the first elements**, for every m. -/
theorem least_first (m : ℕ) : ∃ (D : Dat) (s : Fin m → Fin D.1), Ax D ∧ ∀ (X : Type v) [LinearOrder X] (c : Fin D.1 → Nor X), LeaN D c →
    ∃ e : Fin m → X, StrictMono e ∧ (∀ f : Fin m → X, StrictMono f → e ≤ f) ∧ ∀ a, (c (s a)).1 = [(some (e a), [])] := by
  obtain ⟨D, y, s, Q, hy, e⟩ := seed_tup reg1 unc1 m
  refine ⟨D, s, Q, fun X _ c hc => ?_⟩
  obtain ⟨h1, h2⟩ := (lea_iff Q.1 c).mp hc
  obtain ⟨F, z, o, A⟩ := Q
  have ey := (copy_fs reg1 unc1 F.canon F hy).2
  have my := (copy_fs reg1 unc1 F.canon F hy).1
  obtain ⟨mc, ec⟩ := copy_fs reg1 unc1 F.canon F h1
  have G (P : Fs D.1 → Prop) : P (fsT reg1 unc1 y) ↔ P (fsD D) := iff_of_eq (congrArg P ey)
  have sd (a : Fin m) : Sd (fsD D) o (s a) := by
    refine ⟨(G fun R => R.C (s a)).mp ?_, (G fun R => R.I (s a)).mp ?_, fun e' => ?_⟩
    · change Closed reg1 unc1 (y (s a)); rw [e]; exact closed_base reg1 unc1 _
    · change Ind reg1 unc1 (y (s a)); rw [e]; exact ind_pt reg1 unc1 _
    · have : y (s a) = o1 reg1 unc1 := (G fun R => R.O (s a)).mpr ((A.one (s a)).mpr e')
      rw [e] at this; exact absurd this (MainMeasShe.one_seed reg1 unc1 a).ne'
  choose g hg using fun a => seeds_of reg1 unc1 A ec (sd a)
  have lt_of {i j : X} (k : pt reg1 unc1 [(some i, [])] < pt reg1 unc1 [(some j, [])]) : i < j := (MainMeasShe.seed_lt reg1 unc1).mp k
  refine ⟨g, fun a b l => lt_of ?_, fun f hf a => ?_, fun a => (eq_one reg1 unc1 (base_nrm _)).mpr (hg a)⟩
  · rw [← hg, ← hg]
    exact mc (my.lt_iff_lt.mp (by rw [e, e]; exact seed_lt' reg1 unc1 l))
  · have := h2 _ ((shf_copy reg1 unc1 reg1 unc1 hf D y).mpr hy) (s a)
    rw [hg, Function.comp, e, shf_pt reg1 unc1 reg1 unc1 hf] at this
    exact not_lt.mp fun k => absurd (seed_lt' reg1 unc1 k) (not_lt.mpr this)

end LogicUnity.CrossRepo.MainMeasStr
