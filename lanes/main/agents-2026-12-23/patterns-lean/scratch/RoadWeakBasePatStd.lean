import LogicUnity.CrossRepo.RoadWeakBaseKtcSen

/-!
# Patterns of resemblance of order 2 and Kruskal's theorem, part 1: the map from terms to patterns, on ℕ

Definitions after T. J. Carlson, "Generalizing Kruskal's theorem to pairs of cohabitating trees", Arch. Math. Logic 55 (2016), p. 38.
* `Pat n`: a pure pattern of resemblance of order 2 on the points 0, …, n − 1: ≤₀ is the order of the numbers, ≤₁ and ≤₂ are partial orders, ≤₁ respects ≤₀ and ≤₂ respects ≤₁ (a subset, and x ≤ y ≤ z in the larger relation with x, z in the smaller gives x, y in the smaller).
* `Cov P Q`: a covering of P into Q exists: an injection that keeps ≤₀, ≤₁ and ≤₂. Nothing is reflected.
* `pat t`: the pattern of a term over c, g (one place), h (two places), f (three places). Each term is a block; its first point α is ≤₁ all points of the block.
  c: one point. f(p,q,s): α p β q β′ s with α <₂ β, β′. h(p,q): α p β q with α <₂ β, and β ≤₁ all of q. g(s): α β s β′ with α <₂ β, β′, and β ≤₁ all of s.
* **`le_iff_cov`**: s is embedded in t iff `pat s` is covered by `pat t`, for terms without the symbol k of `KTm`.
* `Small P`: the ≤₂-height is at most 1 and each point has at most two <₂-successors. **`pat_small`**.
A pattern is written as a word, one letter (l, b, b′) for each point i: i ≤₁ j iff i ≤ j < i + l; the <₂-successors of i are i + b and i + b′, where 0 stands for none.
-/

namespace LogicUnity.CrossRepo.WeakBase.PatR
open LogicUnity.CrossRepo.WeakBase.Uni

set_option autoImplicit false
set_option linter.unusedVariables false

/-- **A pure pattern of resemblance of order 2** on the points 0, …, n − 1. -/
structure Pat (n : ℕ) where
  r1 : Fin n → Fin n → Prop
  r2 : Fin n → Fin n → Prop
  po1 : IsPartialOrder (Fin n) r1
  po2 : IsPartialOrder (Fin n) r2
  sub1 : ∀ x y, r1 x y → x ≤ y
  resp1 : ∀ x y z, x ≤ y → y ≤ z → r1 x z → r1 x y
  sub2 : ∀ x y, r2 x y → r1 x y
  resp2 : ∀ x y z, r1 x y → r1 y z → r2 x z → r2 x y
/-- **P is covered by Q.** -/
def Cov {n m : ℕ} (P : Pat n) (Q : Pat m) : Prop := ∃ h : Fin n → Fin m, Function.Injective h ∧ (∀ x y, x ≤ y → h x ≤ h y) ∧ (∀ x y, P.r1 x y → Q.r1 (h x) (h y)) ∧ ∀ x y, P.r2 x y → Q.r2 (h x) (h y)
/-- The ≤₂-height is at most 1, and each point has at most two <₂-successors. -/
def Small {n : ℕ} (P : Pat n) : Prop := (∀ x y z, P.r2 x y → P.r2 y z → x = y ∨ y = z) ∧ ∀ x y₁ y₂ y₃, P.r2 x y₁ → P.r2 x y₂ → P.r2 x y₃ → x = y₁ ∨ x = y₂ ∨ x = y₃ ∨ y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃

/-! ### Words -/

abbrev L := ℕ × ℕ × ℕ
def ap (w : List L) (i : ℕ) : L := w.getD i (1, 0, 0)
theorem ap0 (a : L) (w : List L) : ap (a :: w) 0 = a := rfl
theorem ap1 (a : L) (w : List L) (i j : ℕ) (h : j = i + 1) : ap (a :: w) j = ap w i := by subst h; rfl
theorem apl (v w : List L) (i : ℕ) (h : i < v.length) : ap (v ++ w) i = ap v i := by unfold ap; rw [List.getD_append _ _ _ _ h]
theorem apr (v w : List L) (i j : ℕ) (h : j = v.length + i) : ap (v ++ w) j = ap w i := by subst h; unfold ap; rw [List.getD_append_right _ _ _ _ (by omega)]; congr 1; omega
def R1 (w : List L) (i j : ℕ) : Prop := i ≤ j ∧ j < i + (ap w i).1
def R2 (w : List L) (i j : ℕ) : Prop := j = i ∨ ((ap w i).2.1 ≠ 0 ∧ j = i + (ap w i).2.1) ∨ ((ap w i).2.2 ≠ 0 ∧ j = i + (ap w i).2.2)
/-- The conditions on a word. -/
structure Ok (w : List L) : Prop where
  pos : ∀ k < w.length, 0 < (ap w k).1
  top : ∀ k < w.length, k + (ap w k).1 ≤ w.length
  nest : ∀ k < w.length, ∀ j, j < (ap w k).1 → j + (ap w (k + j)).1 ≤ (ap w k).1
  in1 : ∀ k < w.length, (ap w k).2.1 < (ap w k).1 ∧ (ap w k).2.2 < (ap w k).1
  fl1 : ∀ k < w.length, (ap w k).2.1 ≠ 0 → (ap w (k + (ap w k).2.1)).2 = (0, 0)
  fl2 : ∀ k < w.length, (ap w k).2.2 ≠ 0 → (ap w (k + (ap w k).2.2)).2 = (0, 0)
  re1 : ∀ k < w.length, ∀ j, 0 < j → j < (ap w k).2.1 → j + (ap w (k + j)).1 ≤ (ap w k).2.1
  re2 : ∀ k < w.length, ∀ j, 0 < j → j < (ap w k).2.2 → j + (ap w (k + j)).1 ≤ (ap w k).2.2
/-- The pattern of a word. -/
def Ok.pat {w : List L} (o : Ok w) : Pat w.length where
  r1 x y := R1 w x y
  r2 x y := R2 w x y
  po1 := { refl := fun x => ⟨le_rfl, by have := o.pos x x.2; omega⟩
           trans := fun x y z h k => by
            obtain ⟨a, b⟩ := h; obtain ⟨c, d⟩ := k
            have := o.nest x x.2 (y - x) (by omega)
            rw [show (x : ℕ) + (y - x) = y by omega] at this
            exact ⟨by omega, by omega⟩
           antisymm := fun x y h k => Fin.ext (le_antisymm h.1 k.1) }
  po2 := { refl := fun x => .inl rfl
           trans := fun x y z h k => by
            rcases h with h | ⟨h0, h⟩ | ⟨h0, h⟩
            · rwa [Fin.ext h] at k
            · have e := o.fl1 x x.2 h0
              rw [← h] at e
              rcases k with k | ⟨k0, k⟩ | ⟨k0, k⟩
              · rw [Fin.ext k]; exact .inr (.inl ⟨h0, h⟩)
              · rw [e] at k0; exact absurd rfl k0
              · rw [e] at k0; exact absurd rfl k0
            · have e := o.fl2 x x.2 h0
              rw [← h] at e
              rcases k with k | ⟨k0, k⟩ | ⟨k0, k⟩
              · rw [Fin.ext k]; exact .inr (.inr ⟨h0, h⟩)
              · rw [e] at k0; exact absurd rfl k0
              · rw [e] at k0; exact absurd rfl k0
           antisymm := fun x y h k => Fin.ext (by unfold R2 at h k; omega) }
  sub1 x y h := h.1
  resp1 x y z a b h := ⟨a, lt_of_le_of_lt b h.2⟩
  sub2 x y h := by
    have a := o.pos x x.2; have b := o.in1 x x.2
    rcases h with h | ⟨-, h⟩ | ⟨-, h⟩ <;> exact ⟨by omega, by omega⟩
  resp2 x y z a b h := by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    by_cases e : (y : ℕ) = x
    · exact .inl e
    rcases h with h | ⟨h0, h⟩ | ⟨h0, h⟩
    · omega
    · by_cases e' : (y : ℕ) = z
      · exact .inr (.inl ⟨h0, by omega⟩)
      · have := o.re1 x x.2 (y - x) (by omega) (by omega)
        rw [show (x : ℕ) + (y - x) = y by omega] at this; omega
    · by_cases e' : (y : ℕ) = z
      · exact .inr (.inr ⟨h0, by omega⟩)
      · have := o.re2 x x.2 (y - x) (by omega) (by omega)
        rw [show (x : ℕ) + (y - x) = y by omega] at this; omega
theorem Ok.small {w : List L} (o : Ok w) : Small o.pat := by
  constructor
  · intro x y z h k
    rcases h with h | ⟨h0, h⟩ | ⟨h0, h⟩
    · exact .inl (Fin.ext h.symm)
    · have e := o.fl1 x x.2 h0; rw [← h] at e
      rcases k with k | ⟨k0, -⟩ | ⟨k0, -⟩
      · exact .inr (Fin.ext k.symm)
      · rw [e] at k0; exact absurd rfl k0
      · rw [e] at k0; exact absurd rfl k0
    · have e := o.fl2 x x.2 h0; rw [← h] at e
      rcases k with k | ⟨k0, -⟩ | ⟨k0, -⟩
      · exact .inr (Fin.ext k.symm)
      · rw [e] at k0; exact absurd rfl k0
      · rw [e] at k0; exact absurd rfl k0
  · intro x a b c h k l
    simp only [Fin.ext_iff]
    change R2 w x a at h; change R2 w x b at k; change R2 w x c at l
    unfold R2 at h k l; omega

/-! ### The words of the terms -/

/-- **The word of a term.** The clause for k is not used. -/
def wd : KTm → List L
  | .c => [(1, 0, 0)]
  | .g s => ((wd s).length + 3, 1, (wd s).length + 2) :: ((wd s).length + 1, 0, 0) :: (wd s ++ [(1, 0, 0)])
  | .h p q => ((wd p).length + (wd q).length + 2, (wd p).length + 1, 0) :: (wd p ++ ((wd q).length + 1, 0, 0) :: wd q)
  | .k _ _ => [(1, 0, 0)]
  | .f p q s => ((wd p).length + (wd q).length + (wd s).length + 3, (wd p).length + 1, (wd p).length + (wd q).length + 2) :: (wd p ++ (1, 0, 0) :: (wd q ++ (1, 0, 0) :: wd s))
def sz (t : KTm) : ℕ := (wd t).length
theorem sz_g (s : KTm) : sz (.g s) = sz s + 3 := by simp [sz, wd]
theorem sz_h (p q : KTm) : sz (.h p q) = sz p + sz q + 2 := by simp [sz, wd]; omega
theorem sz_f (p q s : KTm) : sz (.f p q s) = sz p + sz q + sz s + 3 := by simp [sz, wd]; omega
theorem sz_pos (t : KTm) : 0 < sz t := by cases t <;> simp [sz, wd]
/-- The letters of the term u stand in w from the place d on. -/
def Sits (u : KTm) (d : ℕ) (w : List L) : Prop := ∀ k < sz u, ap w (d + k) = ap (wd u) k
section
variable {p q s : KTm} {d : ℕ} {w : List L}
theorem sits_g (h : Sits (.g s) d w) : ap w d = (sz s + 3, 1, sz s + 2) ∧ ap w (d + 1) = (sz s + 1, 0, 0) ∧ Sits s (d + 2) w ∧ ap w (d + sz s + 2) = (1, 0, 0) := by
  have z := sz_g s
  refine ⟨h 0 (by omega), h 1 (by omega), fun k hk => ?_, ?_⟩
  · rw [add_assoc, h (2 + k) (by omega), wd, ap1 _ _ (k + 1) _ (by omega), ap1 _ _ k _ rfl, apl _ _ _ hk]
  · rw [add_assoc, h (sz s + 2) (by omega), wd, ap1 _ _ (sz s + 1) _ (by omega), ap1 _ _ (sz s) _ rfl, apr _ _ 0 (sz s) rfl]; rfl
theorem sits_h (h : Sits (.h p q) d w) : ap w d = (sz p + sz q + 2, sz p + 1, 0) ∧ Sits p (d + 1) w ∧ ap w (d + sz p + 1) = (sz q + 1, 0, 0) ∧ Sits q (d + sz p + 2) w := by
  have z := sz_h p q
  refine ⟨h 0 (by omega), fun k hk => ?_, ?_, fun k hk => ?_⟩
  · rw [add_assoc, h (1 + k) (by omega), wd, ap1 _ _ k _ (by omega), apl _ _ _ hk]
  · rw [add_assoc, h (sz p + 1) (by omega), wd, ap1 _ _ (sz p) _ rfl, apr _ _ 0 (sz p) rfl]; rfl
  · rw [show d + sz p + 2 + k = d + (sz p + 2 + k) by omega, h (sz p + 2 + k) (by omega), wd, ap1 _ _ (sz p + 1 + k) _ (by omega), apr _ _ (1 + k) _ (by unfold sz; omega), ap1 _ _ k _ (by omega)]
theorem sits_f (h : Sits (.f p q s) d w) : ap w d = (sz p + sz q + sz s + 3, sz p + 1, sz p + sz q + 2) ∧ Sits p (d + 1) w ∧ ap w (d + sz p + 1) = (1, 0, 0) ∧ Sits q (d + sz p + 2) w ∧
    ap w (d + sz p + sz q + 2) = (1, 0, 0) ∧ Sits s (d + sz p + sz q + 3) w := by
  have z := sz_f p q s
  refine ⟨h 0 (by omega), fun k hk => ?_, ?_, fun k hk => ?_, ?_, fun k hk => ?_⟩
  · rw [add_assoc, h (1 + k) (by omega), wd, ap1 _ _ k _ (by omega), apl _ _ _ hk]
  · rw [add_assoc, h (sz p + 1) (by omega), wd, ap1 _ _ (sz p) _ rfl, apr _ _ 0 (sz p) rfl]; rfl
  · rw [show d + sz p + 2 + k = d + (sz p + 2 + k) by omega, h (sz p + 2 + k) (by omega), wd, ap1 _ _ (sz p + 1 + k) _ (by omega), apr _ _ (1 + k) _ (by unfold sz; omega), ap1 _ _ k _ (by omega), apl _ _ _ hk]
  · rw [show d + sz p + sz q + 2 = d + (sz p + sz q + 2) by omega, h (sz p + sz q + 2) (by omega), wd, ap1 _ _ (sz p + sz q + 1) _ rfl, apr _ _ (sz q + 1) _ (by unfold sz; omega), ap1 _ _ (sz q) _ rfl, apr _ _ 0 (sz q) rfl]; rfl
  · rw [show d + sz p + sz q + 3 + k = d + (sz p + sz q + 3 + k) by omega, h (sz p + sz q + 3 + k) (by omega), wd, ap1 _ _ (sz p + sz q + 2 + k) _ (by omega), apr _ _ (sz q + 2 + k) _ (by unfold sz; omega),
      ap1 _ _ (sz q + 1 + k) _ (by omega), apr _ _ (1 + k) _ (by unfold sz; omega), ap1 _ _ k _ (by omega)]
theorem sits_self (t : KTm) : Sits t 0 (wd t) := fun k _ => by rw [Nat.zero_add]
end

/-! ### Each word of a term gives a pattern -/

/-- The conditions at one point, with a bound n for the end of its block. -/
structure Pt (w : List L) (k n : ℕ) : Prop where
  pos : 0 < (ap w k).1
  top : k + (ap w k).1 ≤ n
  nest : ∀ j, j < (ap w k).1 → j + (ap w (k + j)).1 ≤ (ap w k).1
  in1 : (ap w k).2.1 < (ap w k).1 ∧ (ap w k).2.2 < (ap w k).1
  fl1 : (ap w k).2.1 ≠ 0 → (ap w (k + (ap w k).2.1)).2 = (0, 0)
  fl2 : (ap w k).2.2 ≠ 0 → (ap w (k + (ap w k).2.2)).2 = (0, 0)
  re1 : ∀ j, 0 < j → j < (ap w k).2.1 → j + (ap w (k + j)).1 ≤ (ap w k).2.1
  re2 : ∀ j, 0 < j → j < (ap w k).2.2 → j + (ap w (k + j)).1 ≤ (ap w k).2.2
theorem Pt.move {u : KTm} {w : List L} {k d : ℕ} (o : Pt (wd u) k (sz u)) (h : Sits u d w) (hk : k < sz u) : Pt w (d + k) (d + sz u) := by
  have e := h k hk
  have t := o.top; have i := o.in1
  have E (j : ℕ) (l : j < (ap (wd u) k).1) : ap w (d + k + j) = ap (wd u) (k + j) := by rw [add_assoc]; exact h (k + j) (by omega)
  constructor
  · rw [e]; exact o.pos
  · rw [e]; omega
  · intro j l; rw [e] at l ⊢; rw [E j l]; exact o.nest j l
  · rw [e]; exact i
  · intro l; rw [e] at l ⊢; rw [E _ i.1]; exact o.fl1 l
  · intro l; rw [e] at l ⊢; rw [E _ i.2]; exact o.fl2 l
  · intro j l l'; rw [e] at l' ⊢; rw [E j (l'.trans i.1)]; exact o.re1 j l l'
  · intro j l l'; rw [e] at l' ⊢; rw [E j (l'.trans i.2)]; exact o.re2 j l l'
theorem Pt.mono {w : List L} {k n m : ℕ} (o : Pt w k n) (h : n ≤ m) : Pt w k m := { o with top := o.top.trans h }
/-- A point that stands alone, with a block of length l. -/
theorem pt_mark {w : List L} {k n l : ℕ} (e : ap w k = (l, 0, 0)) (l0 : 0 < l) (t : k + l ≤ n) (N : ∀ j, 0 < j → j < l → j + (ap w (k + j)).1 ≤ l) : Pt w k n := by
  constructor <;> simp only [e]
  · exact l0
  · exact t
  · intro j h; rcases Nat.eq_zero_or_pos j with rfl | j0
    · rw [Nat.add_zero, e]; simp
    · exact N j j0 h
  · exact ⟨l0, l0⟩
  · exact fun h => absurd rfl h
  · exact fun h => absurd rfl h
  · intro j _ h; omega
  · intro j _ h; omega
theorem pt_wd (t : KTm) : ∀ k < sz t, Pt (wd t) k (sz t) := by
  -- the ends of the blocks inside a part
  have seg {u : KTm} {d : ℕ} {w : List L} (o : ∀ k < sz u, Pt (wd u) k (sz u)) (h : Sits u d w) (j : ℕ) (a : d ≤ j) (b : j < d + sz u) : j + (ap w j).1 ≤ d + sz u := by
    have := ((o (j - d) (by omega)).move h (by omega)).top
    rwa [show d + (j - d) = j by omega] at this
  have one (w : List L) (e : ap w 0 = (1, 0, 0)) : Pt w 0 1 := pt_mark e one_pos le_rfl (by omega)
  induction t with
  | c => intro k hk; obtain rfl : k = 0 := by simp [sz, wd] at hk; exact hk
         exact one _ rfl
  | k p q _ _ => intro k hk; obtain rfl : k = 0 := by simp [sz, wd] at hk; exact hk
                 exact one _ rfl
  | g s a =>
    obtain ⟨e0, e1, hs, e2⟩ := sits_g (sits_self (.g s))
    rw [Nat.zero_add] at e1 hs e2
    have S := seg a hs
    rw [sz_g]
    intro k hk
    by_cases k0 : k = 0
    · subst k0
      constructor <;> simp only [e0, Nat.zero_add]
      · omega
      · omega
      · intro j hj
        by_cases j0 : j = 0
        · rw [j0, e0]; simp
        by_cases j1 : j = 1
        · rw [j1, e1]; simp only; omega
        by_cases j2 : j = sz s + 2
        · rw [j2, e2]; simp only; omega
        · have := S j (by omega) (by omega); omega
      · omega
      · intro _; rw [e1]
      · intro _; rw [e2]
      · intro j h h'; omega
      · intro j h h'
        by_cases j1 : j = 1
        · rw [j1, e1]; simp only; omega
        · have := S j (by omega) (by omega); omega
    by_cases k1 : k = 1
    · subst k1
      refine pt_mark e1 (by omega) (by omega) fun j h h' => ?_
      have := S (1 + j) (by omega) (by omega); omega
    by_cases k2 : k = sz s + 2
    · subst k2; exact pt_mark e2 one_pos (by omega) (by omega)
    · have := ((a (k - 2) (by omega)).move hs (by omega)).mono (m := sz s + 3) (by omega)
      rwa [show 2 + (k - 2) = k by omega] at this
  | h p q a b =>
    obtain ⟨e0, hp, e1, hq⟩ := sits_h (sits_self (.h p q))
    simp only [Nat.zero_add] at hp e1 hq
    have S := seg a hp; have S' := seg b hq
    rw [sz_h]
    intro k hk
    by_cases k0 : k = 0
    · subst k0
      constructor <;> simp only [e0, Nat.zero_add]
      · omega
      · omega
      · intro j hj
        by_cases j0 : j = 0
        · rw [j0, e0]; simp
        by_cases j1 : j = sz p + 1
        · rw [j1, e1]; simp only; omega
        by_cases j2 : j < sz p + 1
        · have := S j (by omega) (by omega); omega
        · have := S' j (by omega) (by omega); omega
      · omega
      · intro _; rw [e1]
      · exact fun h => absurd rfl h
      · intro j h h'; have := S j (by omega) (by omega); omega
      · intro j h h'; omega
    by_cases k1 : k = sz p + 1
    · subst k1
      refine pt_mark e1 (by omega) (by omega) fun j h h' => ?_
      have := S' (sz p + 1 + j) (by omega) (by omega); omega
    by_cases k2 : k < sz p + 1
    · have := ((a (k - 1) (by omega)).move hp (by omega)).mono (m := sz p + sz q + 2) (by omega)
      rwa [show 1 + (k - 1) = k by omega] at this
    · have := ((b (k - (sz p + 2)) (by omega)).move hq (by omega)).mono (m := sz p + sz q + 2) (by omega)
      rwa [show sz p + 2 + (k - (sz p + 2)) = k by omega] at this
  | f p q s a b c =>
    obtain ⟨e0, hp, e1, hq, e2, hs⟩ := sits_f (sits_self (.f p q s))
    simp only [Nat.zero_add] at hp e1 hq e2 hs
    have S := seg a hp; have S' := seg b hq; have S'' := seg c hs
    rw [sz_f]
    intro k hk
    by_cases k0 : k = 0
    · subst k0
      constructor <;> simp only [e0, Nat.zero_add]
      · omega
      · omega
      · intro j hj
        by_cases j0 : j = 0
        · rw [j0, e0]; simp
        by_cases j1 : j = sz p + 1
        · rw [j1, e1]; simp only; omega
        by_cases j2 : j = sz p + sz q + 2
        · rw [j2, e2]; simp only; omega
        by_cases j3 : j < sz p + 1
        · have := S j (by omega) (by omega); omega
        by_cases j4 : j < sz p + sz q + 2
        · have := S' j (by omega) (by omega); omega
        · have := S'' j (by omega) (by omega); omega
      · omega
      · intro _; rw [e1]
      · intro _; rw [e2]
      · intro j h h'; have := S j (by omega) (by omega); omega
      · intro j h h'
        by_cases j1 : j = sz p + 1
        · rw [j1, e1]; simp only; omega
        by_cases j3 : j < sz p + 1
        · have := S j (by omega) (by omega); omega
        · have := S' j (by omega) (by omega); omega
    by_cases k1 : k = sz p + 1
    · subst k1; exact pt_mark e1 one_pos (by omega) (by omega)
    by_cases k2 : k = sz p + sz q + 2
    · subst k2; exact pt_mark e2 one_pos (by omega) (by omega)
    by_cases k3 : k < sz p + 1
    · have := ((a (k - 1) (by omega)).move hp (by omega)).mono (m := sz p + sz q + sz s + 3) (by omega)
      rwa [show 1 + (k - 1) = k by omega] at this
    by_cases k4 : k < sz p + sz q + 2
    · have := ((b (k - (sz p + 2)) (by omega)).move hq (by omega)).mono (m := sz p + sz q + sz s + 3) (by omega)
      rwa [show sz p + 2 + (k - (sz p + 2)) = k by omega] at this
    · have := ((c (k - (sz p + sz q + 3)) (by omega)).move hs (by omega)).mono (m := sz p + sz q + sz s + 3) (by omega)
      rwa [show sz p + sz q + 3 + (k - (sz p + sz q + 3)) = k by omega] at this
theorem ok_wd (t : KTm) : Ok (wd t) := ⟨fun k h => (pt_wd t k h).pos, fun k h => (pt_wd t k h).top, fun k h => (pt_wd t k h).nest, fun k h => (pt_wd t k h).in1, fun k h => (pt_wd t k h).fl1, fun k h => (pt_wd t k h).fl2,
  fun k h => (pt_wd t k h).re1, fun k h => (pt_wd t k h).re2⟩
/-- **The pattern of a term.** -/
def pat (t : KTm) : Pat (wd t).length := (ok_wd t).pat
/-- Its ≤₂-height is at most 1, and each point has at most two <₂-successors. -/
theorem pat_small (t : KTm) : Small (pat t) := (ok_wd t).small
end LogicUnity.CrossRepo.WeakBase.PatR
