import LogicUnity.CrossRepo.RoadWeakBaseKruKt
import LogicUnity.CrossRepo.RoadWeakBaseFinSourceStd

/-!
# WEAK BASE: Kruskal's theorem with labels on the standard numbers

`ktl_nat`: in the model ℕ (all sets of numbers), KT_ℓ(n) holds for each n, for the printed embedding and for the one of the remark. So the hypothesis of `Kru.wo_of_ktl` is not empty, and the coded definitions are not
accidentally false. The proof is the usual one, by a minimal bad sequence and Higman's lemma (mathlib); it is not a proof in RCA₀ and says nothing about other models.
-/

namespace LogicUnity.CrossRepo.WeakBase.Kru
open LogicUnity.CrossRepo.WeakBase Set

set_option autoImplicit false

theorem good_std {T : Set ℕ} {E : ℕ → ℕ → Prop} : GoodPairs (𝔐 := standard) T E ↔ ∀ f : ℕ → ℕ, (∀ n, f n ∈ T) → ∃ i j : ℕ, i < j ∧ E (f i) (f j) := by
  constructor
  · intro h f hf
    let G : Set ℕ := relSet (𝔐 := standard) fun x y => y = f x
    have g : IsFun (𝔐 := standard) G := ⟨Set.mem_univ _, fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
    have v (x : ℕ) : g.val x = f x := (mem_relSet (𝔐 := standard) (R := fun x y => y = f x) (x := x) (y := g.val x)).mp (g.pair_val x)
    obtain ⟨i, j, l, e⟩ := h G g fun x => by rw [v]; exact hf x
    rw [v, v] at e
    exact ⟨i, j, l, e⟩
  · intro h G g t
    obtain ⟨i, j, l, e⟩ := h (fun x => g.val x) t
    exact ⟨i, j, l, e⟩

variable {Q : QO standard} {n : standard.N}

/-- The subtrees, as a list. -/
theorem kids_ex (x : ℕ) (h : Fo Q.D n (show standard.N from x)) : ∃ l : List {t : standard.N // Kt Q.D n t}, x = Std.cl (l.map Subtype.val) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases x0 : (show standard.N from x) = 0
    · exact ⟨[], x0⟩
    · obtain ⟨a, b, c, d, e⟩ := ((fo_iff' Q.memD).mp h).resolve_left x0
      obtain ⟨l, hl⟩ := ih _ (tl_lt x0) e
      refine ⟨⟨cons (hd (hd (show standard.N from x))) (tl (hd (show standard.N from x))), kt_cons.mpr ⟨b, c, d⟩⟩ :: l, ?_⟩
      rw [List.map_cons, Std.cl, ← hl]; exact a
theorem kid_le (l : List standard.N) {c : standard.N} (h : c ∈ l) : c ≤ Std.cl l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · have := hd_le (Std.cl (c :: l)); rwa [Std.cl, hd_cons] at this
    · have := tl_le (Std.cl (a :: l)); rw [Std.cl, tl_cons] at this; exact (ih h).trans this
theorem fe_of_list {e : standard.N} {l m : List {t : standard.N // Kt Q.D n t}} (h : List.SublistForall₂ (fun a b => Kem Q e a.1 b.1) l m) : Fe Q e (Std.cl (l.map Subtype.val)) (Std.cl (m.map Subtype.val)) := by
  induction h with
  | nil => exact fe_nil
  | cons a _ ih => exact fe_cons.mpr (.inr ⟨a, ih⟩)
  | cons_right _ ih => exact fe_skip ih

/-- **KT_ℓ(n) holds on ℕ.** -/
theorem ktl_nat (e n : standard.N) : KTl standard e n := by
  refine KTl.remark (fun Q w => good_std.mpr ?_) e
  let A := {t : standard.N // Kt Q.D n t}
  let r : A → A → Prop := fun a b => Kem Q 0 a.1 b.1
  haveI : IsPreorder A r := { refl := fun a => kem_refl a.2, trans := fun a b c h k => kem_trans a.2 b.2 c.2 h k }
  choose kids hk using fun a : A => kids_ex (Q := Q) (n := n) (tl a.1) a.2.2.2.2
  have small (a c : A) (h : c ∈ kids a) : (show ℕ from c.1) < (show ℕ from a.1) := by
    have h0 : a.1 ≠ 0 := by rw [a.2.1]; exact cons_ne _ _
    have k : c.1 ≤ tl a.1 := by rw [hk a]; exact kid_le ((kids a).map Subtype.val) (List.mem_map_of_mem (f := Subtype.val) h)
    have : c.1 < a.1 := k.trans_lt (tl_lt h0)
    exact this
  have dive (s a c : A) (h : c ∈ kids a) (k : r s c) : r s a := by
    refine .inl ?_
    rw [show tl a.1 = _ from hk a]
    revert h; generalize kids a = l; intro h
    induction l with
    | nil => cases h
    | cons b l ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact fe_cons.mpr (.inr ⟨k, fe_nil⟩)
      · exact fe_skip (ih h)
  suffices H : (univ : Set A).PartiallyWellOrderedOn r by
    intro f hf
    obtain ⟨i, j, l, h⟩ := H.exists_lt (f := fun x => ⟨f x, hf x⟩) fun _ => mem_univ _
    exact ⟨i, j, l, h⟩
  rw [PartiallyWellOrderedOn.iff_not_exists_isMinBadSeq (fun a : A => (show ℕ from a.1))]
  rintro ⟨f, bad, min⟩
  -- the subtrees of the members of the sequence
  let S : Set A := {c | ∃ i, c ∈ kids (f i)}
  have hS : S.PartiallyWellOrderedOn r := by
    rw [PartiallyWellOrderedOn.iff_forall_not_isBadSeq]
    rintro g ⟨gS, gb⟩
    choose p hp using gS
    obtain ⟨m, hm⟩ : ∃ m, ∀ k, p m ≤ p k := ⟨Function.argmin p, fun k => Function.argmin_le p k⟩
    refine min (p m) (fun k => if k < p m then f k else g (m + (k - p m))) (fun k hk => (if_pos hk).symm) ?_ ⟨fun _ => mem_univ _, fun a b ab h => ?_⟩
    · simp only [lt_irrefl, if_false, Nat.sub_self, Nat.add_zero]
      exact small _ _ (hp m)
    · beta_reduce at h
      by_cases hb : b < p m
      · rw [if_pos hb, if_pos (ab.trans hb)] at h; exact bad.2 a b ab h
      · rw [if_neg hb] at h
        by_cases ha : a < p m
        · rw [if_pos ha] at h
          exact bad.2 a _ (ha.trans_le (hm _)) (dive _ _ _ (hp _) h)
        · rw [if_neg ha] at h; exact gb _ _ (by omega) h
  have hL := PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ r hS
  obtain ⟨g, hg⟩ := hL.exists_monotone_subseq (f := fun i => kids (f i)) fun i c hc => ⟨i, hc⟩
  -- leaves and inner nodes
  obtain ⟨u, hu⟩ := (Finite.wellQuasiOrdered (@Eq Prop)).exists_monotone_subseq (fun i => tl (f (g i)).1 = 0)
  obtain ⟨i, j, ij, h⟩ := good_std.mp w (fun i => hd (f (g (u i))).1) fun i => (f (g (u i))).2.2.1
  refine bad.2 (g (u i)) (g (u j)) (g.strictMono (u.strictMono ij)) (.inr ⟨h, fun z => .inl ((hu i j ij.le).mp z), ?_⟩)
  have := fe_of_list (hg _ _ (u.monotone ij.le))
  rwa [← hk, ← hk] at this

end LogicUnity.CrossRepo.WeakBase.Kru
