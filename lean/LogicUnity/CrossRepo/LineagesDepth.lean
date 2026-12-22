import LogicUnity.CrossRepo.RnBoundedHeightInfEmbWQO
import LogicUnity.CrossRepo.RnOrderNPatternWQO

/-!
# II-4. Preserving every second-row predecessor in a labelled comparison
-/

namespace LogicUnity.CrossRepo.Lineages

open OriginalProblems.Patterns
open RnKruskalCover RnRespectingForestWQO RnPatternWQODichotomy
open RnBoundedHeightInfEmbWQO
open scoped Classical

noncomputable section

universe u
variable {Q : Type u} {R : Q → Q → Prop} {n m h c d : ℕ}

def Height (h c : ℕ) : Prop := ∀ y < size c, depth2 c y ≤ h

theorem restrict (P : pattern n c) (E : m ≤ n) : pattern m c :=
  ⟨P.1, fun k hk => P.2 k (hk.trans_le E)⟩

theorem lower (P : pattern n c) {s k : ℕ} (a : s ≤ k) (b : k ≤ n)
    {x y : Fin (size c)} (e : rel c k x y) : rel c s x y := by
  induction k, a using Nat.le_induction with
  | base => exact e
  | succ k _ ih =>
    exact ih (by omega) ((P.2 k b x x.isLt y y.isLt y y.isLt).2.1 e)

theorem ancestor_unique (P : pattern 2 c) {x y z : Fin (size c)}
    (hx : rel c 2 x z) (hy : rel c 2 y z)
    (E : depth2 c x = depth2 c y) : x = y := by
  have step : ∀ i j : Fin (size c), rel c 2 i z → rel c 2 j z → i < j →
      depth2 c i < depth2 c j := by
    intro i j u v l
    rcases (ofCode c P).le2_comparable (x := i) (y := j) (z := z) u v with a|a
    · exact depth2_lt_of_rel2 P l j.isLt a
    exact False.elim (not_le_of_gt l ((ofCode c P).le1_le ((ofCode c P).le2_sub_le1 a)))
  rcases lt_trichotomy x y with l|l|l
  · exact ((step _ _ hx hy l).ne E).elim
  · exact l
  · exact ((step _ _ hy hx l).ne E.symm).elim

theorem eq_wqo (A : Type u) [Finite A] : IsWQO (@Eq A) where
  refl := Eq.refl
  trans := Eq.trans
  pwo f := by
    by_contra! bad
    have I : Function.Injective f := by
      intro a b e
      rcases lt_trichotomy a b with l|l|l
      · exact (bad a b l e).elim
      · exact l
      · exact (bad b a l e.symm).elim
    haveI : Finite ℕ := Finite.of_injective f I
    exact not_finite ℕ

/-- The labels may range over any WQO. -/
def labelled (c : ℕ) (P : pattern 2 c) (q : Fin (size c) → Q) : LPat2 Q where
  size := size c
  le1 := (ofCode c P).le1
  le2 := (ofCode c P).le2
  lab := q
  le1_refl := (ofCode c P).le1_refl
  le1_le := (ofCode c P).le1_le
  le1_trans := (ofCode c P).le1_trans
  le1_respects := (ofCode c P).le1_respects
  le2_refl := (ofCode c P).le2_refl
  le2_sub_le1 := (ofCode c P).le2_sub_le1
  le2_trans := (ofCode c P).le2_trans
  le2_respects := (ofCode c P).le2_respects

structure Map2 (c d : ℕ) where
  f : Fin (size c) → Fin (size d)
  strict : StrictMono f
  first : ∀ x y : Fin (size c), rel c 1 x y ↔ rel d 1 (f x) (f y)
  second : ∀ x y : Fin (size c), rel c 2 x y ↔ rel d 2 (f x) (f y)
  depth : ∀ x : Fin (size c), depth2 c x = depth2 d (f x)

theorem compare_labels (W : IsWQO R) (s : ℕ → ℕ) (P : ∀ i, pattern 2 (s i))
    (B : ∀ i, Height h (s i)) (q : ∀ i, Fin (size (s i)) → Q) :
    ∃ i j, i < j ∧ ∃ e : Map2 (s i) (s j), ∀ x, R (q i x) (q j (e.f x)) := by
  let a (i : ℕ) (x : Fin (size (s i))) : Fin (h+1) × Q :=
    (⟨depth2 (s i) x, Nat.lt_succ_of_le (B i x x.isLt)⟩, q i x)
  let seq : ℕ → {p : LPat2 (Fin (h+1) × Q) // p.HeightLe h} :=
    fun i => ⟨labelled (s i) (P i) (a i), ofCode_heightLe (P i) (B i)⟩
  obtain ⟨i,j,l,⟨e⟩⟩ := (LPat2.lpat2_boundedHeight_wqo h
    (isWQO_prod (eq_wqo _) W)).pwo seq
  exact ⟨i,j,l,⟨e.toFun,e.strictMono,e.map_le1,e.map_le2,
    fun x => congrArg Fin.val (e.map_lab x).1⟩,fun x => (e.map_lab x).2⟩

#print axioms ancestor_unique
#print axioms compare_labels

end
end LogicUnity.CrossRepo.Lineages
