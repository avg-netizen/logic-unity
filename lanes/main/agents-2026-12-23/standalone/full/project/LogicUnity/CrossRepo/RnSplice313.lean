-- Origin: logic-unity, module LogicUnity.CrossRepo.RnSplice313; 207 of 236 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import LogicUnity.CrossRepo.RnCoreConverse313

/-! # RnSplice313

13 of the 13 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnCoreConverse313:
`Block.lt`, `Block.one`, `Block.two`, `exact_return`.
-/

noncomputable section

namespace LogicUnity.CrossRepo.RnCoreConverse313

open Alexander313.Carlson

variable {a b : O} {U G : Finset O} {f : O → O}

theorem Block.lt (D : Block .two U a b f) {x y} (hx : x ∈ U) (lx : x < b)
    (hy : y ∈ U) (ly : y < b) : f x < f y ↔ x < y :=
  (D.exactOn x (Finset.mem_filter.mpr ⟨hx,lx⟩) y (Finset.mem_filter.mpr ⟨hy,ly⟩)).1

theorem Block.one (D : Block .two U a b f) {x y} (hx : x ∈ U) (lx : x < b)
    (hy : y ∈ U) (ly : y < b) : R1 (f x) (f y) ↔ R1 x y :=
  (D.exactOn x (Finset.mem_filter.mpr ⟨hx,lx⟩) y (Finset.mem_filter.mpr ⟨hy,ly⟩)).2.1

theorem Block.two (D : Block .two U a b f) {x y} (hx : x ∈ U) (lx : x < b)
    (hy : y ∈ U) (ly : y < b) : R2 (f x) (f y) ↔ R2 x y :=
  (D.exactOn x (Finset.mem_filter.mpr ⟨hx,lx⟩) y (Finset.mem_filter.mpr ⟨hy,ly⟩)).2.2

theorem Block.endLink (D : Block .two U a b f) (ab : a < b) {x} (hx : x ∈ U) (l : x < b)
    (r : R1 x b) : R1 (f x) a := by
  rcases lt_or_ge x a with e|e
  · rw [D.fixed _ hx e]
    exact R1_between r e.le ab.le
  · exact (D.link _ hx e l).mpr ⟨rfl,r⟩

private def across (U : Finset O) (f : O → O) (b : O) (R : O → O → Prop) (x y : O) :=
  ∃ p ∈ U, p < b ∧ R x (f p) ∧ R p y

private def joined (U : Finset O) (f : O → O) (b : O) (R : O → O → Prop) (x y : O) :=
  if x < b ∧ b ≤ y then across U f b R x y else R x y

private def splice (U G : Finset O) (f : O → O) (b : O) : Str O :=
  ⟨G ∪ U.filter (b ≤ ·),joined U f b R1,joined U f b R2⟩

private theorem jle {x y : O} (r : joined U f b R1 x y) : x ≤ y := by
  unfold joined at r
  split at r
  · rename_i h; exact h.1.le.trans h.2
  · exact R1_le r

private theorem jsub {x y : O} (r : joined U f b R2 x y) : joined U f b R1 x y := by
  unfold joined at *
  by_cases hx : x < b ∧ b ≤ y <;> simp only [hx, ↓reduceIte] at *
  · obtain ⟨p,h,l,s,t⟩ := r
    exact ⟨p,h,l,R2_R1 s,R2_R1 t⟩
  · exact R2_R1 r

private theorem jtrans {R : O → O → Prop} (tr : ∀ {x y z}, R x y → R y z → R x z)
    {x y z : O} (xy : x ≤ y) (yz : y ≤ z)
    (r : joined U f b R x y) (s : joined U f b R y z) : joined U f b R x z := by
  by_cases e : x < b ∧ b ≤ z
  · rw [joined,if_pos e]
    rcases lt_or_ge y b with l|l
    · rw [joined,if_neg (by simp [l.not_ge])] at r
      rw [joined,if_pos ⟨l,e.2⟩] at s
      obtain ⟨p,h,n,u,v⟩ := s
      exact ⟨p,h,n,tr r u,v⟩
    · rw [joined,if_pos ⟨e.1,l⟩] at r
      rw [joined,if_neg (by simp [l.not_gt])] at s
      obtain ⟨p,h,n,u,v⟩ := r
      exact ⟨p,h,n,u,tr v s⟩
  · rw [joined,if_neg e]
    rw [joined,if_neg (fun h => e ⟨h.1,h.2.trans yz⟩)] at r
    rw [joined,if_neg (fun h => e ⟨xy.trans_lt h.1,h.2⟩)] at s
    exact tr r s

private theorem splice_pattern (D : Block .two U a b f) (ab : a < b)
    (low : ∀ x ∈ G, x < a) : (splice U G f b).IsPattern := by
  have small (y) (hy : y ∈ (splice U G f b).U) (l : y < b) : y < a :=
    low y ((Finset.mem_union.mp hy).resolve_right fun h => l.not_ge (Finset.mem_filter.mp h).2)
  refine ⟨fun _ _ _ _ => jle,fun _ _ _ _ => jsub,?_,?_,?_,?_,?_,?_⟩
  · intro x _
    change joined U f b R1 x x
    rw [joined,if_neg (fun h => h.1.not_ge h.2)]
    exact R1_refl _
  · intro x _
    change joined U f b R2 x x
    rw [joined,if_neg (fun h => h.1.not_ge h.2)]
    exact R2_refl _
  · exact fun _ _ _ _ _ _ r s => jtrans (R := R1) R1_trans (jle r) (jle s) r s
  · exact fun _ _ _ _ _ _ r s => jtrans (R := R2) R2_trans (jle (jsub r)) (jle (jsub s)) r s
  · intro x hx y hy z hz xy yz r
    change joined U f b R1 x z at r
    change joined U f b R1 x y
    by_cases e : x < b ∧ b ≤ z
    · rw [joined,if_pos e] at r
      obtain ⟨p,h,l,u,v⟩ := r
      rcases lt_or_ge y b with m|m
      · rw [joined,if_neg (fun n => m.not_ge n.2)]
        exact R1_between (R1_trans u (D.endLink ab h l (R1_between v l.le e.2))) xy (small _ hy m).le
      · rw [joined,if_pos ⟨e.1,m⟩]
        exact ⟨p,h,l,u,R1_between v (l.le.trans m) yz⟩
    · rw [joined,if_neg e] at r
      rw [joined,if_neg (fun n => e ⟨n.1,n.2.trans yz⟩)]
      exact R1_between r xy yz
  · intro x hx y hy z hz xy yz r s
    change joined U f b R2 x z at r
    change joined U f b R1 y z at s
    change joined U f b R2 x y
    by_cases e : x < b ∧ b ≤ z
    · rw [joined,if_pos e] at r
      obtain ⟨p,h,l,u,v⟩ := r
      rcases lt_or_ge y b with m|m
      · rw [joined,if_neg (fun n => m.not_ge n.2)]
        rw [joined,if_pos ⟨m,e.2⟩] at s
        obtain ⟨q,k,n,w,t⟩ := s
        rcases le_total p q with pq|qp
        · exact R2_respects_R1 (R2_trans u ((D.two h l k n).mpr (R2_respects_R1 v pq t))) xy w
        · exact R2_respects_R1 u xy
            (R1_trans w ((D.one k n h l).mpr (R1_between t qp (l.le.trans e.2))))
      · rw [joined,if_neg (fun n => m.not_gt n.1)] at s
        rw [joined,if_pos ⟨e.1,m⟩]
        exact ⟨p,h,l,u,R2_respects_R1 v (l.le.trans m) s⟩
    · rw [joined,if_neg e] at r
      rw [joined,if_neg (fun n => e ⟨xy.trans_lt n.1,n.2⟩)] at s
      rw [joined,if_neg (fun n => e ⟨n.1,n.2.trans yz⟩)]
      exact R2_respects_R1 r xy s

private theorem realize {P : Str O} (pat : P.IsPattern) {g} (cov : P.CoveringR g) :
    ∃ u, P.IsIso (Str.ofOrdinals (P.U.image u)) u ∧ ∀ x ∈ P.U, u x ≤ g x := by
  let L := ordinalRationalRelabeling P.U
  have e := L.isIso (P := P) (Finset.Subset.refl _)
  have w := L.inverse_isIso (P := P) (Finset.Subset.refl _)
  let A := PatternRealization.ofPattern _ (e.isPattern pat)
  have h := A.seed_isIso.comp e
  have c : (P.map L.toFun).CoveringR (g ∘ L.invFun) :=
    ⟨fun x hx y hy l => cov.1 _ (w.mem hx) _ (w.mem hy) (w.2.1 _ hx _ hy l),
      fun x hx y hy r => cov.2.1 _ (w.mem hx) _ (w.mem hy) ((w.2.2 _ hx _ hy).1.mp r),
      fun x hx y hy r => cov.2.2 _ (w.mem hx) _ (w.mem hy) ((w.2.2 _ hx _ hy).2.mp r)⟩
  refine ⟨A.label ∘ L.toFun,⟨rfl,h.2⟩,fun x hx => ?_⟩
  exact (A.seed_minimal c (e.mem hx)).trans_eq (congrArg g (L.left_inv _ hx))

/-- The old isominimal carrier embeds in the splice. Comparing the
least realization to the proposed covering gives one inequality on the
old points, and isominimality gives the reverse inequality. -/
theorem exact_return (D : Block .two U a b f) (ab : a < b) (hu : IsominimalOrdinalSet U)
    (hb : b ∈ U) (low : ∀ x ∈ G, x < a) (mem : ∀ x ∈ U, x < b → f x ∈ G)
    {v : O → O} (cov : (Str.ofOrdinals G).CoveringR v) (below : ∀ x ∈ G, v x < b)
    (fix : ∀ x ∈ U, x < b → v (f x) = x) :
    ∃ u : O → O, (∀ x ∈ G, u x < b) ∧ (∀ x ∈ U, x < b → u (f x) = x) ∧ ExactOn G u := by
  let P := splice U G f b
  let t (x : O) := if x < b then v x else x
  have gl (x) (hx : x ∈ G) := (low x hx).trans ab
  have left (x) (hx : x ∈ P.U) (l : x < b) : x ∈ G :=
    (Finset.mem_union.mp hx).resolve_right fun n => l.not_ge (Finset.mem_filter.mp n).2
  have rel {R : O → O → Prop} (tr : ∀ {x y z}, R x y → R y z → R x z)
      (le : ∀ {x y}, R x y → x ≤ y)
      (c : ∀ x ∈ G, ∀ y ∈ G, R x y → R (v x) (v y))
      (x) (hx : x ∈ P.U) (y) (hy : y ∈ P.U) (r : joined U f b R x y) : R (t x) (t y) := by
    unfold t
    by_cases e : x < b ∧ b ≤ y
    · rw [joined,if_pos e] at r
      obtain ⟨p,hp,l,u,w⟩ := r
      rw [if_pos e.1,if_neg e.2.not_gt]
      exact tr (c _ (left x hx e.1) _ (mem p hp l) u) (by rwa [fix p hp l])
    rw [joined,if_neg e] at r
    by_cases m : y < b
    · have n := (le r).trans_lt m
      rw [if_pos n,if_pos m]; exact c _ (left x hx n) _ (left y hy m) r
    rw [if_neg m,if_neg (fun u => e ⟨u,not_lt.mp m⟩)]; exact r
  have cv : P.CoveringR t := by
    refine ⟨?_,rel (R := R1) R1_trans R1_le cov.2.1,rel (R := R2) R2_trans R2_le cov.2.2⟩
    intro x hx y hy l
    unfold t
    rcases lt_or_ge y b with m|m
    · rw [if_pos m,if_pos (l.trans m)]
      exact cov.1 x (left x hx (l.trans m)) y (left y hy m) l
    rw [if_neg m.not_gt]
    split
    · exact (below _ (left _ hx (by assumption))).trans_le m
    · exact l
  obtain ⟨u,e,w⟩ := realize (splice_pattern D ab low) cv
  let i (x : O) := if x < b then f x else x
  have im (x) (hx : x ∈ U) : i x ∈ P.U := by
    unfold i
    split
    · exact Finset.mem_union_left _ (mem x hx (by assumption))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,le_of_not_gt (by assumption)⟩)
  have lift {R : O → O → Prop} (re : ∀ x, R x x) (le : ∀ {x y}, R x y → x ≤ y)
      (fr : ∀ x ∈ U, x < b → ∀ y ∈ U, y < b → R x y → R (f x) (f y))
      (x) (hx : x ∈ U) (y) (hy : y ∈ U) (r : R x y) : joined U f b R (i x) (i y) := by
    unfold i joined
    rcases lt_or_ge y b with m|m
    · have n := (le r).trans_lt m
      rw [if_pos m,if_pos n,if_neg (fun u => (gl _ (mem y hy m)).not_ge u.2)]
      exact fr x hx n y hy m r
    rw [if_neg m.not_gt]
    rcases lt_or_ge x b with l|l
    · rw [if_pos l,if_pos ⟨gl _ (mem x hx l),m⟩]
      exact ⟨x,hx,l,re _,r⟩
    · rw [if_neg l.not_gt,if_neg (fun u => l.not_gt u.1)]; exact r
  have back : (Str.ofOrdinals U).CoveringR (u ∘ i) := by
    refine ⟨?_,fun x hx y hy r => (e.2.2 _ (im x hx) _ (im y hy)).1.mp
      (lift (R := R1) R1_refl R1_le (fun _ h l _ k n => (D.one h l k n).mpr) x hx y hy r),
      fun x hx y hy r => (e.2.2 _ (im x hx) _ (im y hy)).2.mp
      (lift (R := R2) R2_refl R2_le (fun _ h l _ k n => (D.two h l k n).mpr) x hx y hy r)⟩
    intro x hx y hy l
    apply e.2.1 _ (im x hx) _ (im y hy)
    unfold i
    rcases lt_or_ge y b with m|m
    · rw [if_pos m,if_pos (l.trans m)]
      exact (D.lt hx (l.trans m) hy m).mpr l
    rw [if_neg m.not_gt]
    split
    · exact (gl _ (mem x hx (by assumption))).trans_le m
    · exact l
  have fixed (x) (hx : x ∈ U) : u (i x) = x := by
    apply le_antisymm _ (hu.le_covering back hx)
    apply (w _ (im x hx)).trans_eq
    unfold i t
    rcases lt_or_ge x b with l|l
    · rw [if_pos l,if_pos (gl _ (mem x hx l)),fix x hx l]
    · rw [if_neg l.not_gt,if_neg l.not_gt]
  have hsub : G ⊆ P.U := Finset.subset_union_left
  refine ⟨u,?_,?_,?_⟩
  · intro x hx
    exact (e.2.1 _ (hsub hx) _ (im b hb) (by simp [i,gl x hx])).trans_eq (fixed _ hb)
  · intro x hx l; simpa [i,l] using fixed x hx
  · intro x hx y hy
    have r := e.2.2 _ (hsub hx) _ (hsub hy)
    refine ⟨e.lt_iff (hsub hx) (hsub hy),r.1.symm.trans ?_,r.2.symm.trans ?_⟩
    · change joined U f b R1 x y ↔ _
      rw [joined,if_neg (fun n => (gl _ hy).not_ge n.2)]
    · change joined U f b R2 x y ↔ _
      rw [joined,if_neg (fun n => (gl _ hy).not_ge n.2)]

end LogicUnity.CrossRepo.RnCoreConverse313

end
