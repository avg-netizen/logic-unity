import LogicUnity.CrossRepo.DotBuchholzWilken

/-!
# Sums of principal ordinals and maps given on the principal ordinals

`pt x` is the list of the terms of the normal form of `x`. A map `f` of principal ordinals extends to all ordinals by
`hat f x`, the sum of the values at the terms. If `f` keeps the order and principal ordinals on `D` (`Gd D f`), then
`hat f` keeps the order (`hat_lt`) and sums (`hat_add`) of ordinals with terms in `D` (`Ls D`).
-/

namespace LogicUnity.CrossRepo.RoadCompensOne

open Ordinal
open DotBuchholzWilken (sumL Desc Principal Heads merge merge_desc merge_sum merge_mem parts_injective parts_ex
  head_le_sumL sumL_lt_of sumL_append)

abbrev O := Ordinal.{0}

/-- The terms of the normal form. -/
noncomputable def pt (a : O) : List O := (parts_ex a).choose

variable {a b c x y p q : O} {f g : O → O} {D : O → Prop} {l m : List O}

lemma pt_sum (a : O) : sumL (pt a) = a := (parts_ex a).choose_spec.1
lemma pt_desc (a : O) : Desc (pt a) := (parts_ex a).choose_spec.2.1
lemma pt_heads (a : O) : Heads (pt a) := (parts_ex a).choose_spec.2.2
lemma pt_uniq (h1 : Desc l) (h2 : Heads l) (h3 : sumL l = a) : pt a = l :=
  parts_injective (pt_desc a) h1 (pt_heads a) h2 ((pt_sum a).trans h3.symm)

lemma pt_le (h : p ∈ pt a) : p ≤ a := (head_le_sumL h).trans_eq (pt_sum a)

lemma pt_zero : pt 0 = [] := pt_uniq .nil (fun _ h => by simp at h) rfl

lemma pt_prin (h : Principal p) : pt p = [p] := pt_uniq (by simp) (fun z hz => by rwa [List.mem_singleton.1 hz]) (by simp [sumL])

lemma pt_ne (h : a ≠ 0) : pt a ≠ [] := fun e => h (by rw [← pt_sum a, e]; rfl)

lemma pt_add (x y : O) : pt (x + y) = merge (pt x) (pt y) :=
  pt_uniq (merge_desc (pt_desc x) (pt_desc y)) (fun _ h => (merge_mem h).elim (pt_heads x _) (pt_heads y _))
    (by rw [merge_sum (pt_desc x) (pt_heads y), pt_sum, pt_sum])

/-- Order and principal ordinals are kept on `D`. -/
structure Gd (D : O → Prop) (f : O → O) : Prop where
  pr : ∀ p, Principal p → D p → Principal (f p)
  lt : ∀ p q, Principal p → Principal q → D p → D q → p < q → f p < f q

/-- The terms are in `D`. -/
def Ls (D : O → Prop) (x : O) : Prop := ∀ p ∈ pt x, D p

/-- The extension by sums. -/
noncomputable def hat (f : O → O) (x : O) : O := sumL ((pt x).map f)

lemma Gd.le (h : Gd D f) (hp : Principal p) (hq : Principal q) (dp : D p) (dq : D q) (l : p ≤ q) : f p ≤ f q := by
  rcases l.eq_or_lt with rfl | l
  · exact le_rfl
  · exact (h.lt p q hp hq dp dq l).le

lemma Gd.lt_iff (h : Gd D f) (hp : Principal p) (hq : Principal q) (dp : D p) (dq : D q) : f p < f q ↔ p < q :=
  ⟨fun l => not_le.1 fun l' => (h.le hq hp dq dp l').not_gt l, h.lt p q hp hq dp dq⟩

lemma Gd.mono {D' : O → Prop} (h : Gd D f) (s : ∀ p, Principal p → D' p → D p) : Gd D' f :=
  ⟨fun p hp d => h.pr p hp (s p hp d), fun p q hp hq d d' => h.lt p q hp hq (s p hp d) (s q hq d')⟩

lemma Gd.congr (h : Gd D f) (e : ∀ p, Principal p → D p → g p = f p) : Gd D g :=
  ⟨fun p hp d => by rw [e p hp d]; exact h.pr p hp d,
    fun p q hp hq d d' l => by rw [e p hp d, e q hq d']; exact h.lt p q hp hq d d' l⟩

lemma Ls.mono {D' : O → Prop} (h : Ls D x) (s : ∀ p, Principal p → p ≤ x → D p → D' p) : Ls D' x :=
  fun p hp => s p (pt_heads x p hp) (pt_le hp) (h p hp)

lemma ls_of_le (h : ∀ p, Principal p → p ≤ x → D p) : Ls D x := fun p hp => h p (pt_heads x p hp) (pt_le hp)

lemma ls_zero : Ls D 0 := by simp [Ls, pt_zero]

lemma ls_prin (h : Principal p) : Ls D p ↔ D p := by simp [Ls, pt_prin h]

lemma Ls.add (hx : Ls D x) (hy : Ls D y) : Ls D (x + y) := fun p hp => by
  rw [pt_add] at hp; exact (merge_mem hp).elim (hx p) (hy p)

lemma mem_merge_right (h : p ∈ m) : p ∈ merge l m := by
  cases m with
  | nil => simp at h
  | cons y ys => exact List.mem_append_right _ h

lemma Ls.right (h : Ls D (x + y)) : Ls D y := fun p hp => h p (by rw [pt_add]; exact mem_merge_right hp)

lemma hat_congr (h : ∀ p ∈ pt x, f p = g p) : hat f x = hat g x := by
  unfold hat; rw [List.map_congr_left h]

lemma hat_zero (f : O → O) : hat f 0 = 0 := by simp [hat, pt_zero, sumL]

lemma hat_prin (h : Principal p) (f : O → O) : hat f p = f p := by simp [hat, pt_prin h, sumL]

lemma hat_le_hat (h : ∀ p ∈ pt x, f p ≤ g p) : hat f x ≤ hat g x := by
  unfold hat
  generalize pt x = l at h
  induction l with
  | nil => simp
  | cons s l ih => exact add_le_add (h s (by simp)) (ih fun t ht => h t (by simp [ht]))

lemma hat_pred {P : O → Prop} (h0 : P 0) (ha : ∀ u v, P u → P v → P (u + v)) (h : ∀ p ∈ pt x, P (f p)) : P (hat f x) := by
  unfold hat
  generalize pt x = l at h
  induction l with
  | nil => exact h0
  | cons s l ih => exact ha _ _ (h s (by simp)) (ih fun t ht => h t (by simp [ht]))

lemma le_hat (h : p ∈ pt x) : f p ≤ hat f x := head_le_sumL (List.mem_map_of_mem h)

lemma hat_lt_of (hc : Principal c) (h : ∀ p ∈ pt x, f p < c) : hat f x < c :=
  sumL_lt_of hc fun z hz => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz; exact h p hp

lemma heads_map (h : Gd D f) (hl : Heads l) (d : ∀ p ∈ l, D p) : Heads (l.map f) := fun z hz => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz; exact h.pr p (hl p hp) (d p hp)

lemma desc_map (h : Gd D f) (hl : Heads l) (d : ∀ p ∈ l, D p) (hd : Desc l) : Desc (l.map f) := by
  unfold Desc
  rw [List.pairwise_map]
  exact hd.imp_of_mem fun {a b} ha hb l => h.le (hl b hb) (hl a ha) (d b hb) (d a ha) l

lemma pt_hat (h : Gd D f) (hx : Ls D x) : pt (hat f x) = (pt x).map f :=
  pt_uniq (desc_map h (pt_heads x) hx (pt_desc x)) (heads_map h (pt_heads x) hx) rfl

lemma hat_hat (h : Gd D f) (hx : Ls D x) (g : O → O) : hat g (hat f x) = hat (g ∘ f) x := by
  unfold hat; rw [show sumL ((pt x).map f) = hat f x from rfl, pt_hat h hx, List.map_map]

lemma ls_hat {D' : O → Prop} (h : Gd D f) (hx : Ls D x) (h' : ∀ p ∈ pt x, D' (f p)) : Ls D' (hat f x) := fun z hz => by
  rw [pt_hat h hx] at hz; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz; exact h' p hp

lemma sum_lt (h : Gd D f) : ∀ {l m : List O}, Desc l → Desc m → Heads l → Heads m → (∀ p ∈ l, D p) → (∀ p ∈ m, D p) →
    sumL l < sumL m → sumL (l.map f) < sumL (m.map f)
  | _, [], _, _, _, _, _, _, l => absurd l not_lt_zero
  | [], q :: m, _, _, _, hm, _, dm, _ =>
    (h.pr q (hm q (by simp)) (dm q (by simp))).1.trans_le (head_le_sumL (by simp))
  | p :: l, q :: m, hd, he, hl, hm, dl, dm, lt => by
    have hp := hl p (by simp)
    have hq := hm q (by simp)
    rcases lt_trichotomy p q with pq | rfl | qp
    · refine (sumL_lt_of (h.pr q hq (dm q (by simp))) fun z hz => ?_).trans_le (head_le_sumL (by simp))
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hz
      refine h.lt r q (hl r hr) hq (dl r hr) (dm q (by simp)) (lt_of_le_of_lt ?_ pq)
      rcases List.mem_cons.1 hr with rfl | hr
      · exact le_rfl
      · exact (List.pairwise_cons.1 hd).1 r hr
    · have := sum_lt h (List.pairwise_cons.1 hd).2 (List.pairwise_cons.1 he).2 (fun z hz => hl z (by simp [hz]))
        (fun z hz => hm z (by simp [hz])) (fun z hz => dl z (by simp [hz])) (fun z hz => dm z (by simp [hz]))
        ((add_lt_add_iff_left p).1 lt)
      exact (add_lt_add_iff_left (f p)).2 this
    · refine absurd lt (not_lt.2 (le_of_lt ((sumL_lt_of hp fun r hr => ?_).trans_le (head_le_sumL (by simp)))))
      rcases List.mem_cons.1 hr with rfl | hr
      · exact qp
      · exact ((List.pairwise_cons.1 he).1 r hr).trans_lt qp

lemma hat_lt (h : Gd D f) (hx : Ls D x) (hy : Ls D y) (l : x < y) : hat f x < hat f y :=
  sum_lt h (pt_desc x) (pt_desc y) (pt_heads x) (pt_heads y) hx hy (by rwa [pt_sum, pt_sum])

lemma hat_mono (h : Gd D f) (hx : Ls D x) (hy : Ls D y) (l : x ≤ y) : hat f x ≤ hat f y := by
  rcases l.eq_or_lt with rfl | l
  · exact le_rfl
  · exact (hat_lt h hx hy l).le

lemma hat_lt_iff (h : Gd D f) (hx : Ls D x) (hy : Ls D y) : hat f x < hat f y ↔ x < y :=
  ⟨fun l => not_le.1 fun l' => (hat_mono h hy hx l').not_gt l, hat_lt h hx hy⟩

lemma hat_le_iff (h : Gd D f) (hx : Ls D x) (hy : Ls D y) : hat f x ≤ hat f y ↔ x ≤ y := by
  rw [← not_lt, ← not_lt, hat_lt_iff h hy hx]

lemma map_merge (h : Gd D f) (hl : Heads l) (hm : Heads m) (dl : ∀ p ∈ l, D p) (dm : ∀ p ∈ m, D p) :
    (merge l m).map f = merge (l.map f) (m.map f) := by
  cases m with
  | nil => rfl
  | cons y ys =>
    simp only [merge, List.map_cons, List.map_append]
    congr 1
    induction l with
    | nil => rfl
    | cons x l ih =>
      have e : (f y ≤ f x) ↔ (y ≤ x) := by
        rw [← not_lt, ← not_lt, h.lt_iff (hl x (by simp)) (hm y (by simp)) (dl x (by simp)) (dm y (by simp))]
      have := ih (fun z hz => hl z (by simp [hz])) fun z hz => dl z (by simp [hz])
      by_cases l' : y ≤ x
      · simp [l', e.2 l', this]
      · simp [l', mt e.1 l']

lemma hat_add (h : Gd D f) (hx : Ls D x) (hy : Ls D y) : hat f (x + y) = hat f x + hat f y := by
  unfold hat
  rw [pt_add, map_merge h (pt_heads x) (pt_heads y) hx hy,
    merge_sum (desc_map h (pt_heads x) hx (pt_desc x)) (heads_map h (pt_heads y) hy)]

/-- The terms of `x` stay if all terms of `y` are no greater. -/
lemma pt_append (h : ∀ p ∈ pt x, ∀ q ∈ pt y, q ≤ p) : pt (x + y) = pt x ++ pt y := by
  refine pt_uniq (List.pairwise_append.2 ⟨pt_desc x, pt_desc y, h⟩) (fun z hz => ?_) (by rw [sumL_append, pt_sum, pt_sum])
  exact (List.mem_append.1 hz).elim (pt_heads x z) (pt_heads y z)

lemma absorb (h : Principal c) (l : x < c) : x + c = c := h.2.add_eq_right l

#print axioms hat_add
#print axioms hat_lt

end LogicUnity.CrossRepo.RoadCompensOne
