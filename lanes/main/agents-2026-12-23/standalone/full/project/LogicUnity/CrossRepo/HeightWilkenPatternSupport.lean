-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenPatternSupport; 88 of 117 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenPatternPlay
import LogicUnity.CrossRepo.RnSigmaBackAndForth

/-! # HeightWilkenPatternSupport

6 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenPattern:
`Iso`, `Support`, `install_comp`, `Play.support`, `iso_inverse`, `enumerate_support`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenPattern

open Ordinal Wilken2021 ConeWilkenCompare

open DotBuchholzWilken (Principal sumL_lt_of head_le_sumL)

open scoped Ordinal

variable {F : Frame} {N i j k n m : ℕ} {x y b : O}

variable {t s r a z : Trace} {xs ys : List Letter}

open OriginalProblems.Patterns

open RnSigmaBackAndForth (FinIso)

variable {R : Rows} {A B : ℕ → O} {u v c d e : O}

abbrev Iso (R : Rows) := FinIso R (· ≤ 2) false

structure Support (R : Rows) (A : ℕ → O) (i : ℕ) (t : Trace) (u y : O)
    (S : Finset O) : Prop where
  small : S.card ≤ width t
  left : u ∈ S
  right : y ∈ S
  bound : ∀ x ∈ S, x ≤ y
  move : ∀ {X Y f}, Iso R X Y f → S ⊆ X → (∀ k < i, A k ∈ X) →
    Play R (f ∘ A) i t (f u) (f y)

theorem install_comp (A : ℕ → O) (j : ℕ) (c : O) (f : O → O) :
    f ∘ install A j c = install (f ∘ A) j (f c) := by
  funext k
  by_cases h : k = j <;> simp [install, h]

theorem Play.support (h : Play R A i t u y) : ∃ S, Support R A i t u y S := by
  classical
  induction h with
  | @nil A i u y l =>
    refine ⟨{u,y}, ?_, by simp, by simp, ?_, ?_⟩
    · exact (Finset.card_insert_le ..).trans (by simp [width])
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact l
      · exact (Finset.mem_singleton.mp hx).le
    · intro X Y f iso sub _
      exact .nil ((iso.le_iff u (sub (by simp)) y (sub (by simp))).mp l)
  | @cons A i j a r u c e d y ji q p v ed h w va vr =>
    obtain ⟨U, su⟩ := va
    obtain ⟨V, sv⟩ := vr
    let S := insert u (U ∪ V)
    have us : U ⊆ S := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
    have vs : V ⊆ S := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
    have start : u ∈ S := Finset.mem_insert_self ..
    refine ⟨S, ?_, start, vs sv.right, ?_, ?_⟩
    · exact (Finset.card_insert_le ..).trans (Nat.add_le_add
        ((Finset.card_union_le ..).trans (Nat.add_le_add su.small sv.small)) le_rfl)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact (q.le.trans v.le).trans (ed.le.trans w.le)
      rcases Finset.mem_union.mp hx with hu|hv
      · exact (su.bound _ hu).trans (ed.le.trans w.le)
      · exact sv.bound _ hv
    · intro X Y f iso sub anc
      have cu := sub (us su.left)
      have dv := sub (vs sv.left)
      have a' := su.move iso (us.trans sub) (by
        intro k kj
        rcases (Nat.le_of_lt_succ kj).eq_or_lt with rfl|kj
        · rw [install_same]
          exact cu
        · rw [install_before kj]
          exact anc _ (kj.trans_le ji))
      rw [install_comp] at a'
      refine .cons ji ((iso.lt_iff (sub start) cu).mp q) ?_ a'
        ((iso.lt_iff (sub (us su.right)) dv).mp ed)
        ((iso.row_iff 1 (by decide) c cu d dv).mp h)
        (sv.move iso (vs.trans sub) anc)
      intro k kj
      have fA := anc k (kj.trans_le ji)
      exact ⟨(iso.lt_iff fA cu).mp (p k kj).1, (iso.row_iff 2 le_rfl _ fA c cu).mp (p k kj).2⟩

theorem iso_inverse {X Y : Finset O} {f : O → O} (iso : Iso R X Y f) :
    ∃ g, Iso R Y X g ∧ ∀ x ∈ X, g (f x) = x := by
  classical
  choose! g mem eq using iso.surj
  have inv : ∀ x ∈ X, g (f x) = x :=
    fun x hx => iso.injOn (mem _ (iso.maps _ hx)) hx (eq _ (iso.maps _ hx))
  refine ⟨g, ⟨mem, fun x hx => ⟨_, iso.maps _ hx, inv x hx⟩, ?_, ?_, ?_⟩, inv⟩
  · intro x hx y hy
    simpa only [eq _ hx, eq _ hy] using (iso.le_iff _ (mem x hx) _ (mem y hy)).symm
  · intro h
    contradiction
  · intro k hk x hx y hy
    simpa only [eq _ hx, eq _ hy] using (iso.row_iff k hk _ (mem x hx) _ (mem y hy)).symm

theorem enumerate_support {S : Finset O} (p : S.Nonempty) (l : S.card ≤ n) :
    ∃ f : Fin n → O, (∀ i, f i ∈ S) ∧ S ⊆ Finset.image f Finset.univ := by
  classical
  obtain ⟨x, hx⟩ := p
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let f : Fin n → O := fun i => if h : i.val < S.card then (e.symm ⟨i.val, h⟩).1 else x
  refine ⟨f, ?_, ?_⟩
  · intro i
    unfold f
    split
    · exact Subtype.property _
    · exact hx
  · intro y hy
    let i := e ⟨y, hy⟩
    refine Finset.mem_image.mpr ⟨⟨i.val, i.isLt.trans_le l⟩, Finset.mem_univ _, ?_⟩
    simp [f, i.isLt, i]

end LogicUnity.CrossRepo.HeightWilkenPattern
