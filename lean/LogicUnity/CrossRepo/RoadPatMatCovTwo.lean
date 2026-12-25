import LogicUnity.CrossRepo.RoadPatMatCov

/-!
# Patterns with two relations: words of types, and the gap lemma

For the finite proof that a standard matrix with two rows, covered by another one, is not larger. No ordinals.
* `Pt2 R S`: the laws used of i <₁ j (`R`) and i <₂ j (`S`): ancestors in the rows 0 and 1.
* `ty b q`: the type of q over the list b: the number of its <₁-ancestors in b and that of its <₂-ancestors. `wd b l`: the word of l over b, the types of the points of l, each over b and the points before it. `Wl`: words compared lexicographically, a beginning is smaller.
* `H b s`: the word of each part of s, over b, is not larger than that of s.
* **`chain_lemma`**, **`H.tree`**, **`gap`**, **`gap₂`**: Lemmas A, T, G, G₂ of the note `cover-order-matrices`.
-/

namespace LogicUnity.CrossRepo.PatMat.Two

set_option linter.unusedVariables false

/-! ### Words -/

/-- The first letter is smaller. -/
def Tl (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2
/-- Lexicographic order of words; a beginning is smaller. -/
def Wl : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: l, b :: m => Tl a b ∨ a = b ∧ Wl l m

theorem Tl.irrefl (a : ℕ × ℕ) : ¬ Tl a a := by unfold Tl; omega
theorem Tl.trans {a b c : ℕ × ℕ} (h : Tl a b) (h' : Tl b c) : Tl a c := by unfold Tl at *; omega
theorem Wl.refl : ∀ l, Wl l l
  | [] => trivial
  | _ :: l => .inr ⟨rfl, Wl.refl l⟩
theorem Wl.trans : ∀ {l m k}, Wl l m → Wl m k → Wl l k
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | a :: l, b :: m, c :: k, h, h' => by
    rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨rfl, h'⟩
    · exact .inl (h.trans h')
    · exact .inl h
    · exact .inl h'
    · exact .inr ⟨rfl, h.trans h'⟩
theorem wl_app (p : List (ℕ × ℕ)) {l m} : Wl (p ++ l) (p ++ m) ↔ Wl l m := by
  induction p with
  | nil => exact Iff.rfl
  | cons a p ih => exact ⟨fun h => ih.mp (h.resolve_left (Tl.irrefl a)).2, fun h => .inr ⟨rfl, ih.mpr h⟩⟩
theorem wl_nil_app (l k : List (ℕ × ℕ)) : Wl l (l ++ k) := by simpa using (wl_app l (l := []) (m := k)).mpr trivial
theorem Wl.of_pre {l m : List (ℕ × ℕ)} (h : l <+: m) : Wl l m := by obtain ⟨k, rfl⟩ := h; exact wl_nil_app l k
theorem Wl.cut : ∀ {l m k}, Wl l (m ++ k) → l.length ≤ m.length → Wl l m
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, _, h => absurd h (by simp)
  | a :: l, b :: m, k, h, c => h.imp id fun h => ⟨h.1, h.2.cut (by simpa using c)⟩
/-- A word between l g and l β … begins with l and then a letter between g and β. -/
theorem Wl.squeeze : ∀ {l : List (ℕ × ℕ)} {g β m w}, Wl (l ++ [g]) m → Wl m (l ++ β :: w) → ∃ β' w', m = l ++ β' :: w' ∧ ¬ Tl β' g ∧ ¬ Tl β β'
  | [], g, β, [], w, h, _ => h.elim
  | [], g, β, b :: m, w, h, h' => ⟨b, m, rfl, by rcases h with h | ⟨rfl, -⟩ <;> rcases h' with h' | ⟨rfl, -⟩ <;> unfold Tl at * <;> constructor <;> omega⟩
  | a :: l, g, β, [], w, h, _ => h.elim
  | a :: l, g, β, b :: m, w, h, h' => by
    rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨e, h'⟩
    · exact absurd (h.trans h') (Tl.irrefl a)
    · subst e; exact absurd h (Tl.irrefl _)
    · exact absurd h' (Tl.irrefl a)
    · obtain ⟨β', w', rfl, h1⟩ := h.squeeze h'
      exact ⟨β', w', rfl, h1⟩
/-- A word that is not larger and not longer is a beginning, or smaller at some place. -/
theorem Wl.pre_or : ∀ {l m}, Wl l m → l.length ≤ m.length → l <+: m ∨ ∀ x y, Wl (l ++ x) (m ++ y)
  | [], m, _, _ => .inl (List.nil_prefix)
  | _ :: _, [], h, _ => h.elim
  | a :: l, b :: m, h, c => by
    rcases h with h | ⟨rfl, h⟩
    · exact .inr fun x y => .inl h
    · exact (h.pre_or (by simpa using c)).imp (fun h => (List.prefix_cons_inj a).mpr h) fun h x y => .inr ⟨rfl, h x y⟩
/-- Raise all first numbers by d. -/
def up (d : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + d, p.2)
theorem wl_up (d : ℕ) : ∀ {l m}, Wl (l.map (up d)) (m.map (up d)) ↔ Wl l m
  | [], _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | a :: l, b :: m => by
    refine or_congr (by simp only [Tl, up]; omega) (and_congr ⟨fun h => ?_, fun h => h ▸ rfl⟩ (wl_up d))
    simp only [up, Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2
theorem up_zero (l : List (ℕ × ℕ)) : l.map (up 0) = l := by rw [show up 0 = id from rfl, List.map_id]

/-! ### Types -/

open Classical in
/-- The number of points of b in relation R to q. -/
noncomputable def cn (R : ℕ → ℕ → Prop) (b : List ℕ) (q : ℕ) : ℕ := b.countP fun i => decide (R i q)
section
variable {R S : ℕ → ℕ → Prop} {b c : List ℕ} {q x : ℕ}
theorem cn_nil : cn R [] q = 0 := rfl
theorem cn_app : cn R (b ++ c) q = cn R b q + cn R c q := List.countP_append
theorem cn_mono (h : ∀ i ∈ b, R i q → R i x) : cn R b q ≤ cn R b x := by
  classical exact List.countP_mono_left fun i hi h' => by simpa using h i hi (by simpa using h')
theorem cn_congr (h : ∀ i ∈ b, R i q ↔ S i x) : cn R b q = cn S b x := by
  classical exact List.countP_congr fun i hi => by simpa using h i hi
theorem cn_zero : cn R b q = 0 ↔ ∀ i ∈ b, ¬ R i q := by simp [cn, List.countP_eq_zero]
theorem cn_le : cn R b q ≤ b.length := List.countP_le_length
theorem cn_full (h : cn R b q = b.length) : ∀ i ∈ b, R i q := by simpa using List.countP_eq_length.mp h
theorem cn_one (h : R c' q) : cn R [c'] q = 1 := by simp [cn, h]
end

variable (R S : ℕ → ℕ → Prop)
/-- The type of q over b. -/
noncomputable def ty (b : List ℕ) (q : ℕ) : ℕ × ℕ := (cn R b q, cn S b q)
/-- The word of l over b. -/
noncomputable def wd : List ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | b, q :: l => ty R S b q :: wd (b ++ [q]) l
/-- The word of each part of s over b is not larger than that of s. -/
def H (b s : List ℕ) : Prop := ∀ Z, Z.Sublist s → Wl (wd R S b Z) (wd R S b s)

/-- The laws of the two relations. -/
structure Pt2 : Prop where
  lt : ∀ {i j}, R i j → i < j
  tr : ∀ {i j l}, R i j → R j l → R i l
  iv : ∀ {i j l}, R i l → i < j → j < l → R i j
  sb : ∀ {i j}, S i j → R i j
  ts : ∀ {i j l}, S i j → S j l → S i l
  pv : ∀ {i j l}, S i l → R j l → i < j → S i j

variable {R S} {b c s D Z Zu Zv : List ℕ} {q r u x y C : ℕ}

theorem wd_app : ∀ (l m b : List ℕ), wd R S b (l ++ m) = wd R S b l ++ wd R S (b ++ l) m
  | [], m, b => by simp [wd]
  | q :: l, m, b => by simp [wd, wd_app l m (b ++ [q])]
@[simp] theorem wd_length : ∀ (l b : List ℕ), (wd R S b l).length = l.length
  | [], _ => rfl
  | q :: l, b => by simp [wd, wd_length l]
theorem H.app (h : H R S b (c ++ s)) : H R S (b ++ c) s := fun Z hZ => by
  have := h (c ++ Z) (List.Sublist.append_left hZ c)
  rwa [wd_app, wd_app, wl_app] at this
theorem H.left (h : H R S b (c ++ s)) : H R S b c := fun Z hZ => by
  have := h Z (hZ.trans (List.sublist_append_left c s))
  rw [wd_app] at this; exact this.cut (by simpa using hZ.length_le)
/-- Points D between b and the rest that give a constant. -/
theorem wd_shift (d : ℕ) : ∀ (Z c : List ℕ), (∀ z ∈ Z, cn R D z = d ∧ cn S D z = 0) → wd R S (b ++ D ++ c) Z = (wd R S (b ++ c) Z).map (up d)
  | [], _, _ => rfl
  | z :: Z, c, h => by
    obtain ⟨h1, h2⟩ := h z (by simp)
    have := wd_shift d Z (c ++ [z]) fun z hz => h z (by simp [hz])
    rw [wd, wd, List.map_cons, List.append_assoc (b ++ D), this, List.append_assoc b c]
    congr 1
    simp only [ty, up, cn_app, h1, h2, Prod.mk.injEq]; omega
theorem wd_skip (hP : Pt2 R S) (h : ∀ z ∈ Z, ∀ d ∈ D, ¬ R d z) : wd R S (b ++ D) Z = wd R S b Z := by
  have := wd_shift (R := R) (S := S) (b := b) (D := D) 0 Z [] fun z hz => ⟨cn_zero.mpr (h z hz), cn_zero.mpr fun d hd h' => h z hz d hd (hP.sb h')⟩
  simpa [up_zero] using this

/-! ### Lemma A -/

/-- The type of x over b, q and n − 1 further points is at most that of q plus (n, n); if equal, q <₂ x. -/
theorem bound (hP : Pt2 R S) (hb : ∀ a ∈ b, a < q) (hx : q < x) (Z : List ℕ) :
    cn R (b ++ q :: Z) x ≤ cn R b q + (Z.length + 1) ∧ (cn R (b ++ q :: Z) x = cn R b q + (Z.length + 1) →
      cn S (b ++ q :: Z) x ≤ cn S b q + (Z.length + 1) ∧ (cn S (b ++ q :: Z) x = cn S b q + (Z.length + 1) → S q x)) := by
  have h1 : cn R b x ≤ cn R b q := cn_mono fun a ha h => hP.iv h (hb a ha) hx
  have h2 := cn_le (R := R) (b := q :: Z) (q := x)
  have h4 := cn_le (R := S) (b := q :: Z) (q := x)
  rw [List.length_cons] at h2 h4
  rw [cn_app, cn_app]
  refine ⟨by omega, fun e => ?_⟩
  have qx : R q x := cn_full (b := q :: Z) (by rw [List.length_cons]; omega) q (by simp)
  have h3 : cn S b x ≤ cn S b q := cn_mono fun a ha h => hP.pv h qx (hb a ha)
  exact ⟨by omega, fun e => cn_full (b := q :: Z) (by rw [List.length_cons]; omega) q (by simp)⟩

theorem chain_aux (hP : Pt2 R S) (hb : ∀ a ∈ b, a < q) (uq : S u q) {β : ℕ × ℕ} : ∀ (V Z : List ℕ), (∀ x ∈ V, q < x) →
    Wl ((cn R b q + (Z.length + 1), cn S b q + (Z.length + 1)) :: wd R S (b ++ u :: q :: Z) V) (wd R S (b ++ q :: Z) V ++ [β]) →
    (∀ h ∈ wd R S (b ++ q :: Z) V, h.1 < β.1) ∧ ¬ Tl β (cn R b q + (Z.length + 1 + V.length), cn S b q + (Z.length + 1 + V.length)) ∧ cn R b q < β.1
  | [], Z, _, h => by
    refine ⟨by simp [wd], ?_⟩
    rcases h with h | ⟨h, -⟩
    · unfold Tl at *; simp only [List.length_nil] at *; omega
    · subst h; unfold Tl; simp only [List.length_nil]; omega
  | x :: V, Z, hV, h => by
    obtain ⟨h1, h2⟩ := bound hP hb (hV x (by simp)) Z
    rw [wd, wd, List.cons_append] at h
    have key : cn R (b ++ q :: Z) x = cn R b q + (Z.length + 1) ∧ cn S (b ++ q :: Z) x = cn S b q + (Z.length + 1) ∧
        Wl (ty R S (b ++ u :: q :: Z) x :: wd R S (b ++ u :: q :: Z ++ [x]) V) (wd R S (b ++ q :: Z ++ [x]) V ++ [β]) := by
      rcases h with h | ⟨h, h'⟩
      · exfalso; simp only [Tl, ty] at h
        rcases h with h | ⟨h, h'⟩
        · omega
        · have := (h2 h.symm).1; omega
      · simp only [ty, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm, h'⟩
    obtain ⟨e1, e2, h⟩ := key
    have ux : S u x := hP.ts uq ((h2 e1).2 e2)
    have e3 : ty R S (b ++ u :: q :: Z) x = (cn R b q + ((Z ++ [x]).length + 1), cn S b q + ((Z ++ [x]).length + 1)) := by
      have a1 : cn R (b ++ u :: q :: Z) x = cn R (b ++ q :: Z) x + 1 := by
        rw [cn_app, cn_app, show u :: q :: Z = [u] ++ (q :: Z) from rfl, cn_app, cn_one (hP.sb ux)]; omega
      have a2 : cn S (b ++ u :: q :: Z) x = cn S (b ++ q :: Z) x + 1 := by
        rw [cn_app, cn_app, show u :: q :: Z = [u] ++ (q :: Z) from rfl, cn_app, cn_one ux]; omega
      simp only [ty, a1, a2, e1, e2, List.length_append, List.length_singleton, Prod.mk.injEq]; omega
    rw [e3] at h
    have ih := chain_aux hP hb uq V (Z ++ [x]) (fun y hy => hV y (by simp [hy])) (by simpa [List.append_assoc] using h)
    obtain ⟨i1, i2, i3⟩ := ih
    have e4 : b ++ q :: (Z ++ [x]) = b ++ q :: Z ++ [x] := by simp
    rw [e4] at i1
    have e5 : (Z ++ [x]).length + 1 + V.length = Z.length + 1 + (x :: V).length := by simp; omega
    rw [e5] at i2
    refine ⟨fun h hh => ?_, i2, i3⟩
    rw [wd] at hh
    rcases List.mem_cons.mp hh with rfl | hh
    · simp only [ty, e1]; simp only [Tl, List.length_cons] at i2; omega
    · exact i1 h hh

/-- A point u <₂ q after b has the type of q. -/
theorem ty_eq (hP : Pt2 R S) (hb : ∀ a ∈ b, a < u) (h : S u q) : ty R S b u = ty R S b q := by
  have uq := hP.sb h
  exact Prod.ext (cn_congr fun a ha => ⟨fun h' => hP.tr h' uq, fun h' => hP.iv h' (hb a ha) (hP.lt uq)⟩)
    (cn_congr fun a ha => ⟨fun h' => hP.ts h' h, fun h' => hP.pv h' uq (hb a ha)⟩)

/-- **Lemma A.** If u <₂ q can be put before q Z without making the word larger than that of q Z followed by β, then β has a larger first number than all letters of q Z, and is not smaller than the type of q plus (n, n), n the number of points. -/
theorem chain_lemma (hP : Pt2 R S) (hb : ∀ a ∈ b, a < u) (uq : S u q) {β : ℕ × ℕ} {V : List ℕ} (hV : ∀ x ∈ V, q < x)
    (h : Wl (wd R S b (u :: q :: V)) (wd R S b (q :: V) ++ [β])) :
    (∀ h ∈ wd R S b (q :: V), h.1 < β.1) ∧ ¬ Tl β (cn R b q + (V.length + 1), cn S b q + (V.length + 1)) := by
  have hq : ∀ a ∈ b, a < q := fun a ha => (hb a ha).trans (hP.lt (hP.sb uq))
  rw [wd, wd, wd, List.cons_append, ty_eq hP hb uq] at h
  replace h := (h.resolve_left (Tl.irrefl _)).2
  have e : ty R S (b ++ [u]) q = (cn R b q + (([] : List ℕ).length + 1), cn S b q + (([] : List ℕ).length + 1)) := by
    simp only [ty, cn_app, cn_one uq, cn_one (hP.sb uq), List.length_nil]
  rw [e] at h
  obtain ⟨h1, h2, h3⟩ := chain_aux hP hq uq V [] hV (by simpa using h)
  refine ⟨fun h hh => ?_, by simpa [Nat.add_comm] using h2⟩
  rw [wd] at hh
  rcases List.mem_cons.mp hh with rfl | hh
  · exact h3
  · exact h1 h (by simpa using hh)

/-! ### Lemma T -/

/-- **Lemma T.** -/
theorem H.tree (hP : Pt2 R S) {T : List ℕ} (h : H R S b (D ++ q :: T)) (hD : ∀ d ∈ D, d < q) (hT : ∀ t ∈ T, R q t) (n : ∀ d ∈ D, ¬ S d q) : H R S b (q :: T) := by
  have key : ∀ Z, Z.Sublist (q :: T) → wd R S (b ++ D) Z = (wd R S b Z).map (up (cn R D q)) := fun Z hZ => by
    have := wd_shift (R := R) (S := S) (b := b) (D := D) (cn R D q) Z [] fun z hz => ?_
    · simpa using this
    rcases List.mem_cons.mp (hZ.subset hz) with rfl | hz
    · exact ⟨rfl, cn_zero.mpr n⟩
    · have qz := hT z hz
      exact ⟨cn_congr fun d hd => ⟨fun h' => hP.iv h' (hD d hd) (hP.lt qz), fun h' => hP.tr h' qz⟩, cn_zero.mpr fun d hd h' => n d hd (hP.pv h' qz (hD d hd))⟩
  intro Z hZ
  have := h.app Z hZ
  rwa [key Z hZ, key _ (List.Sublist.refl _), wl_up] at this

/-! ### Lemma G -/

theorem split_first {p : ℕ → Prop} : ∀ {l : List ℕ}, (∃ z ∈ l, p z) → ∃ u q v, l = u ++ q :: v ∧ p q ∧ ∀ x ∈ u, ¬ p x
  | [], h => by simp at h
  | a :: l, h => by
    by_cases c : p a
    · exact ⟨[], a, l, rfl, c, by simp⟩
    · obtain ⟨z, hz, h⟩ := h
      obtain ⟨u, q, v, rfl, h1, h2⟩ := split_first (l := l) ⟨z, (List.mem_cons.mp hz).resolve_left (fun e => c (e ▸ h)), h⟩
      exact ⟨a :: u, q, v, rfl, h1, fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ c) (h2 x)⟩
theorem sub_left {A B : List ℕ} (h : Z.Sublist (A ++ B)) (n : ∀ z ∈ Z, z ∉ B) : Z.Sublist A := by
  obtain ⟨Z1, Z2, rfl, h1, h2⟩ := List.sublist_append_iff.mp h
  have : Z2 = [] := List.eq_nil_iff_forall_not_mem.mpr fun z hz => n z (by simp [hz]) (h2.subset hz)
  simpa [this] using h1
theorem sub_right {A B : List ℕ} (h : Z.Sublist (A ++ B)) (n : ∀ z ∈ Z, z ∉ A) : Z.Sublist B := by
  obtain ⟨Z1, Z2, rfl, h1, h2⟩ := List.sublist_append_iff.mp h
  have : Z1 = [] := List.eq_nil_iff_forall_not_mem.mpr fun z hz => n z (by simp [hz]) (h1.subset hz)
  simpa [this] using h2
theorem mem_wd : ∀ (A B b : List ℕ) (x : ℕ), ty R S (b ++ A) x ∈ wd R S b (A ++ x :: B) := fun A B b x => by
  rw [wd_app, wd]; simp
/-- After r, among points above r, all first numbers are larger than that of r. -/
theorem above (hP : Pt2 R S) : ∀ (V c : List ℕ), (∀ v ∈ V, R r v) → ∀ h ∈ wd R S (b ++ r :: c) V, cn R b r < h.1
  | [], _, _ => by simp [wd]
  | v :: V, c, hV => fun h hh => by
    rw [wd] at hh
    rcases List.mem_cons.mp hh with rfl | hh
    · have rv := hV v (by simp)
      have := cn_mono (R := R) (b := b) (q := r) (x := v) fun a _ h => hP.tr h rv
      simp only [ty]
      rw [cn_app, show r :: c = [r] ++ c from rfl, cn_app, cn_one rv]; omega
    · exact above hP V (c ++ [v]) (fun x hx => hV x (by simp [hx])) h (by simpa [List.append_assoc] using hh)

/-- **Lemma G (the gap).** s ++ [C] after b, Z a part of s, r <₁ C in s but not in Z, with points of Z after r and none of these <₁ C. Then the word of s ++ [C] is not that of Z followed by a letter whose first number is that of C over b and Z. -/
theorem gap_aux (hP : Pt2 R S) (n : ℕ) (b s Z : List ℕ) (r : ℕ) (hn : 2 * s.length + b.length = n) (so : (b ++ s ++ [C]).Pairwise (· < ·)) (h : H R S b (s ++ [C])) (hZ : Z.Sublist s) (rs : r ∈ s) (rZ : r ∉ Z)
    (rC : R r C) (ex : ∃ z ∈ Z, r < z) (no : ∀ z ∈ Z, r < z → ¬ R z C) {β : ℕ × ℕ} {w : List (ℕ × ℕ)} (pre : wd R S b (s ++ [C]) = wd R S b Z ++ β :: w)
    (hβ : β.1 = cn R (b ++ Z) C) : False := by
  obtain ⟨Zu, q, Zv, rfl, hq, hu⟩ := split_first (p := fun z => R z C ∨ r < z) (l := Z) (by obtain ⟨z, h1, h2⟩ := ex; exact ⟨z, h1, .inr h2⟩)
  simp only [not_or, not_lt] at hu
  have sC : ∀ x ∈ s, x < C := fun x hx => (List.pairwise_append.mp so).2.2 x (by simp [hx]) C (by simp)
  have so1 := (List.pairwise_append.mp so).1
  have bs : ∀ a ∈ b, ∀ x ∈ s, a < x := (List.pairwise_append.mp so1).2.2
  have ss := (List.pairwise_append.mp so1).2.1
  have ur : ∀ x ∈ Zu, x < r := fun x hx => lt_of_le_of_ne (hu x hx).2 fun e => rZ (by simp [← e, hx])
  have qs : q ∈ s := hZ.subset (by simp)
  have Zs := ss.sublist hZ
  have qv : ∀ x ∈ Zv, q < x := (List.pairwise_cons.mp (List.pairwise_append.mp Zs).2.1).1
  have uq : ∀ x ∈ Zu, x < q := fun x hx => (List.pairwise_append.mp Zs).2.2 x hx q (by simp)
  have vs : ∀ x ∈ Zv, x ∈ s := fun x hx => hZ.subset (by simp [hx])
  -- no point of Zu is an ancestor of q
  have uq' : ∀ x ∈ Zu, ¬ R x q := fun x hx h' => (hu x hx).1 (by
    rcases hq with hq | hq
    · exact hP.tr h' hq
    · exact hP.tr (hP.iv h' (ur x hx) hq) rC)
  -- cut s at the length of Zu
  obtain ⟨su, sv, rfl, lu⟩ : ∃ su sv, s = su ++ sv ∧ su.length = Zu.length :=
    ⟨s.take Zu.length, s.drop Zu.length, (List.take_append_drop _ _).symm, by
      have := hZ.length_le; simp only [List.length_append, List.length_take] at *; omega⟩
  have dr {X : List ℕ} (hX : (Zu ++ X).Sublist (su ++ sv)) : X.Sublist sv := by
    have := hX.drop Zu.length
    rwa [List.drop_left, ← lu, List.drop_left] at this
  have hZ' : (q :: Zv).Sublist sv := dr hZ
  have rv : r ∈ sv := by
    obtain ⟨s1, s2, e⟩ := List.append_of_mem rs
    have h1 : Zu.Sublist s1 := sub_left (B := r :: s2) (e ▸ (List.sublist_append_left _ _).trans hZ) fun z hz hz' => by
      have := ur z hz
      rw [e] at ss
      rcases List.mem_cons.mp hz' with rfl | hz'
      · omega
      · have := (List.pairwise_cons.mp (List.pairwise_append.mp ss).2.1).1 z hz'; omega
    have h2 : (Zu ++ [r]).Sublist (su ++ sv) := by rw [e]; exact h1.append (by simp)
    exact List.singleton_sublist.mp (dr h2)
  obtain ⟨y, s', rfl⟩ : ∃ y s', sv = y :: s' := by cases sv with | nil => simp at rv | cons y s' => exact ⟨y, s', rfl⟩
  have ys' : ∀ x ∈ s', y < x := (List.pairwise_cons.mp (List.pairwise_append.mp ss).2.1).1
  have uy : ∀ x ∈ su, ∀ z ∈ y :: s', x < z := (List.pairwise_append.mp ss).2.2
  have yq : y ≤ q := by
    rcases List.mem_cons.mp (hZ'.subset (List.mem_cons_self)) with e | e
    · exact e.ge
    · exact (ys' q e).le
  have pre' : wd R S b su ++ wd R S (b ++ su) (y :: s' ++ [C]) = wd R S b Zu ++ (wd R S (b ++ Zu) (q :: Zv) ++ β :: w) := by
    rw [← wd_app, ← List.append_assoc su, pre, wd_app Zu, List.append_assoc]
  obtain ⟨-, pre'⟩ := List.append_inj pre' (by simp [lu])
  -- the ancestors of y in su
  have hy : ty R S (b ++ su) y = ty R S (b ++ Zu) q := by
    rw [List.cons_append, wd, wd, List.cons_append] at pre'; exact (List.cons.inj pre').1
  have suy : ∀ x ∈ su, ¬ R x y := by
    have h1 := congrArg Prod.fst hy
    simp only [ty, cn_app] at h1
    rw [cn_zero.mpr uq'] at h1
    have h2 : cn R b q ≤ cn R b y := cn_mono fun a ha h' => by
      rcases yq.lt_or_eq with c | c
      · exact hP.iv h' (bs a ha y (by simp)) c
      · rw [c]; exact h'
    exact cn_zero.mp (by omega)
  have sut : ∀ t, y ≤ t → ∀ x ∈ su, ¬ R x t := fun t ht x hx h' => suy x hx (by
    rcases ht.lt_or_eq with c | c
    · exact hP.iv h' (uy x hx y (by simp)) c
    · rw [c]; exact h')
  have e1 : wd R S (b ++ Zu) (q :: Zv) = wd R S b (q :: Zv) := wd_skip hP fun z hz x hx h' => uq' x hx (by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h'
    · exact hP.iv h' (uq x hx) (qv z hz))
  have e2 : wd R S (b ++ su) (q :: Zv) = wd R S b (q :: Zv) := wd_skip hP fun z hz x hx => sut z (by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact yq
    · exact yq.trans (qv z hz).le) x hx
  rw [e1, ← e2] at pre'
  have hβ' : β.1 = cn R (b ++ su ++ q :: Zv) C := by
    rw [hβ]; simp only [cn_app]
    rw [cn_zero.mpr fun x hx => (hu x hx).1, cn_zero.mpr (sut C (sC y (by simp)).le)]; omega
  have h' : H R S (b ++ su) (y :: s' ++ [C]) := H.app (by simpa [List.append_assoc] using h)
  have so' : (b ++ su ++ y :: s' ++ [C]).Pairwise (· < ·) := by simpa [List.append_assoc] using so
  have rZ' : r ≠ q ∧ r ∉ Zv := ⟨fun e => rZ (by simp [e]), fun e => rZ (by simp [e])⟩
  have no' : ∀ z ∈ Zv, r < z → ¬ R z C := fun z hz => no z (by simp [hz])
  have ex' (c : ¬ r < q) : ∃ z ∈ Zv, r < z := by
    obtain ⟨z, hz, l⟩ := ex
    rcases List.mem_append.mp hz with hz | hz
    · exact absurd (ur z hz) (by omega)
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact absurd l c
      · exact ⟨z, hz, l⟩
  have bsy : ∀ a ∈ b ++ su, ∀ x ∈ y :: s', a < x := fun a ha x hx => (List.mem_append.mp ha).elim (fun ha => bs a ha x (List.mem_append_right _ hx)) fun ha => uy a ha x hx
  rcases yq.lt_or_eq with c | rfl
  swap
  · -- q is the first point: move it to b
    have r' : r ∈ s' := (List.mem_cons.mp rv).resolve_left rZ'.1
    have yr := ys' r r'
    rw [List.cons_append, wd, wd, List.cons_append] at pre'
    exact gap_aux hP _ (b ++ su ++ [y]) s' Zv r rfl (by simpa [List.append_assoc] using so') (H.app (c := [y]) (by simpa using h')) (List.cons_sublist_cons.mp hZ') r' rZ'.2 rC (ex' (by omega)) no'
      (List.cons.inj pre').2 (by rw [hβ']; simp)
  -- now y < q
  have qs' : q ∈ s' := (List.mem_cons.mp (hZ'.subset (List.mem_cons_self))).resolve_left (by omega)
  have ss' : (y :: s').Pairwise (· < ·) := (List.pairwise_append.mp ss).2.1
  -- the word of a subtree
  have sq {T : List ℕ} (hT : H R S (b ++ su) (T ++ [C])) (h1 : (q :: Zv).Sublist T) (h2 : T.Sublist (y :: s')) :
      ∃ β' w', wd R S (b ++ su) (T ++ [C]) = wd R S (b ++ su) (q :: Zv) ++ β' :: w' ∧ β'.1 = β.1 := by
    have a1 := hT _ (h1.append (List.Sublist.refl [C]))
    have a2 := h' _ (h2.append (List.Sublist.refl [C]))
    rw [wd_app (q :: Zv) [C]] at a1
    rw [pre'] at a2
    obtain ⟨β', w', a3, a4, a5⟩ := Wl.squeeze (g := ty R S (b ++ su ++ q :: Zv) C) a1 a2
    refine ⟨β', w', a3, ?_⟩
    simp only [Tl, ty] at a4 a5; omega
  by_cases qr : r < q
  swap
  · -- q <₁ C, before r
    have qC : R q C := hq.resolve_right qr
    have qr' : q < r := by have := rZ'.1; omega
    obtain ⟨D, m, rfl⟩ := List.append_of_mem qs'
    have hD : ∀ d ∈ y :: D, d < q := fun d hd => by
      have : ((y :: D) ++ q :: m).Pairwise (· < ·) := by simpa using ss'
      exact (List.pairwise_append.mp this).2.2 d hd q (by simp)
    have qm : ∀ x ∈ m, q < x := by
      have : ((y :: D) ++ q :: m).Pairwise (· < ·) := by simpa using ss'
      exact (List.pairwise_cons.mp (List.pairwise_append.mp this).2.1).1
    by_cases c2 : ∃ d ∈ y :: D, S d q
    · -- Lemma A
      obtain ⟨u, hu1, hu2⟩ := c2
      have a1 : (u :: q :: Zv).Sublist (y :: (D ++ q :: m) ++ [C]) := by
        have a2 : (q :: Zv).Sublist (q :: m) := sub_right (A := y :: D) (by simpa using hZ') fun z hz hz' => by
          have := hD z hz'
          rcases List.mem_cons.mp hz with rfl | hz
          · omega
          · have := qv z hz; omega
        have := ((List.singleton_sublist.mpr hu1).append a2).trans (List.sublist_append_left _ [C])
        simpa using this
      have a3 := h' _ a1
      rw [pre', show wd R S (b ++ su) (q :: Zv) ++ β :: w = (wd R S (b ++ su) (q :: Zv) ++ [β]) ++ w by simp] at a3
      have a4 := (chain_lemma hP (fun a ha => bsy a ha u (by rcases List.mem_cons.mp hu1 with e | e <;> simp [e])) hu2 qv (a3.cut (by simp))).1
      obtain ⟨Va, x, Vb, rfl, hx, hVa⟩ := split_first (p := fun z => r < z) (ex' qr)
      have a5 := a4 _ (mem_wd (q :: Va) Vb (b ++ su) x)
      have a6 : ∀ z ∈ x :: Vb, ¬ R z C := fun z hz => no' z (List.mem_append_right _ hz) (by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hx
        · have : (Va ++ x :: Vb).Pairwise (· < ·) := (List.pairwise_cons.mp (List.pairwise_append.mp Zs).2.1).2
          exact hx.trans ((List.pairwise_cons.mp (List.pairwise_append.mp this).2.1).1 z hz))
      have xC : x < C := sC x (vs x (by simp))
      have a7 : cn R (b ++ su ++ q :: Va) C = cn R (b ++ su ++ q :: Va) x := cn_congr fun a ha => by
        have ar : a < r := by
          rcases List.mem_append.mp ha with ha | ha
          · exact bsy a ha r rv
          · rcases List.mem_cons.mp ha with rfl | ha
            · exact qr'
            · exact lt_of_le_of_ne (not_lt.mp (hVa a ha)) fun e => rZ'.2 (by simp [← e, ha])
        have rx : R r x := hP.iv rC hx xC
        exact ⟨fun h1 => hP.iv h1 (ar.trans hx) xC, fun h1 => hP.tr (hP.iv h1 ar hx) rC⟩
      rw [show b ++ su ++ q :: (Va ++ x :: Vb) = b ++ su ++ q :: Va ++ x :: Vb by simp, cn_app, cn_zero.mpr a6, a7] at hβ'
      simp only [ty] at a5; omega
    · -- Lemma T
      push Not at c2
      have a2 : (q :: Zv).Sublist (q :: m) := sub_right (A := y :: D) (by simpa using hZ') fun z hz hz' => by
        have := hD z hz'
        rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · have := qv z hz; omega
      have hT : H R S (b ++ su) (q :: m ++ [C]) := by
        have := H.tree hP (b := b ++ su) (D := y :: D) (T := m ++ [C]) (by simpa using h') hD (fun t ht => by
          rcases List.mem_append.mp ht with ht | ht
          · exact hP.iv qC (qm t ht) (sC t (by simp [ht]))
          · rw [List.mem_singleton.mp ht]; exact qC) c2
        simpa using this
      obtain ⟨β', w', a3, a4⟩ := sq hT a2 (by simp)
      have r' : r ∈ q :: m := by
        have : r ∈ (y :: D) ++ q :: m := by simpa using rv
        exact (List.mem_append.mp this).resolve_left fun e => by have := hD r e; omega
      refine gap_aux hP _ (b ++ su) (q :: m) (q :: Zv) r rfl (so'.sublist ?_) hT a2 r' (by simp [rZ'.1, rZ'.2]) rC (by obtain ⟨z, h1, h2⟩ := ex' qr; exact ⟨z, by simp [h1], h2⟩)
        (fun z hz l => no z (List.mem_append_right _ hz) l) a3 (a4.trans hβ')
      exact ((List.Sublist.refl (b ++ su)).append (by simp)).append (List.Sublist.refl [C])
  · -- r before q: no point of Z is an ancestor of C
    have nZ : ∀ z ∈ q :: Zv, r < z ∧ ¬ R z C := fun z hz => by
      have l : r < z := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact qr
        · exact qr.trans (qv z hz)
      exact ⟨l, no z (List.mem_append_right _ hz) l⟩
    obtain ⟨D, m, e⟩ := List.append_of_mem rv
    have hp : (D ++ r :: m).Pairwise (· < ·) := e ▸ ss'
    have hD : ∀ d ∈ D, d < r := fun d hd => (List.pairwise_append.mp hp).2.2 d hd r (by simp)
    have rm : ∀ x ∈ m, r < x := (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1
    by_cases c2 : ∃ d ∈ D, S d r
    · -- take d for r
      obtain ⟨d, h1, h2⟩ := c2
      have dr := hD d h1
      have dC := hP.tr (hP.sb h2) rC
      have nn : ∀ z ∈ Zu ++ q :: Zv, ¬ R z C := fun z hz => (List.mem_append.mp hz).elim (fun hz => (hu z hz).1) fun hz => (nZ z hz).2
      exact gap_aux hP n b (su ++ y :: s') (Zu ++ q :: Zv) d hn so h hZ (List.mem_append_right _ (e ▸ List.mem_append_left _ h1)) (fun e => nn d e dC) dC ⟨q, by simp, dr.trans qr⟩ (fun z hz _ => nn z hz) pre hβ
    · push Not at c2
      have a2 : (q :: Zv).Sublist (r :: m) := sub_right (A := D) (e ▸ hZ') fun z hz hz' => by have := hD z hz'; have := (nZ z hz).1; omega
      have mC : ∀ t ∈ m ++ [C], R r t := fun t ht => by
        rcases List.mem_append.mp ht with ht | ht
        · exact hP.iv rC (rm t ht) (sC t (List.mem_append_right _ (e ▸ by simp [ht])))
        · rw [List.mem_singleton.mp ht]; exact rC
      have hT : H R S (b ++ su) (r :: m ++ [C]) := by
        have := H.tree hP (b := b ++ su) (D := D) (T := m ++ [C]) (by rw [e] at h'; simpa using h') hD mC c2
        simpa using this
      obtain ⟨β', w', a3, a4⟩ := sq hT a2 (e ▸ List.sublist_append_right D (r :: m))
      rw [List.cons_append, wd, wd, List.cons_append] at a3
      have a5 : β' ∈ wd R S (b ++ su ++ r :: []) (m ++ [C]) := by rw [(List.cons.inj a3).2]; simp
      have a6 := above hP (m ++ [C]) [] mC β' a5
      have a7 : cn R (b ++ su) C = cn R (b ++ su) r := cn_congr fun a ha => ⟨fun h1 => hP.iv h1 (bsy a ha r rv) (hP.lt rC), fun h1 => hP.tr h1 rC⟩
      rw [cn_app, cn_zero.mpr fun z hz => (nZ z hz).2, a7] at hβ'
      omega
termination_by (n, r)
decreasing_by
  all_goals first
    | exact Prod.Lex.right _ (by omega)
    | (refine Prod.Lex.left _ _ ?_; simp only [List.length_append, List.length_cons, List.length_nil] at *; omega)
/-- **Lemma G.** -/
theorem gap (hP : Pt2 R S) (b s Z : List ℕ) (r : ℕ) (so : (b ++ s ++ [C]).Pairwise (· < ·)) (h : H R S b (s ++ [C])) (hZ : Z.Sublist s) (rs : r ∈ s) (rZ : r ∉ Z)
    (rC : R r C) (ex : ∃ z ∈ Z, r < z) (no : ∀ z ∈ Z, r < z → ¬ R z C) {β : ℕ × ℕ} {w : List (ℕ × ℕ)} (pre : wd R S b (s ++ [C]) = wd R S b Z ++ β :: w)
    (hβ : β.1 = cn R (b ++ Z) C) : False := gap_aux hP _ b s Z r rfl so h hZ rs rZ rC ex no pre hβ

/-- **Lemma G₂.** The same if r <₂ C, no point of Z after r is <₂ C, and the letter after the word of Z is the type of C. -/
theorem gap₂ (hP : Pt2 R S) (b s Z : List ℕ) (r : ℕ) (so : (b ++ s ++ [C]).Pairwise (· < ·)) (h : H R S b (s ++ [C])) (hZ : Z.Sublist s) (rs : r ∈ s) (rZ : r ∉ Z)
    (rC : S r C) (ex : ∃ z ∈ Z, r < z) (no : ∀ z ∈ Z, r < z → ¬ S z C) {w : List (ℕ × ℕ)} (pre : wd R S b (s ++ [C]) = wd R S b Z ++ ty R S (b ++ Z) C :: w) : False := by
  by_cases c : ∃ z ∈ Z, r < z ∧ R z C
  swap
  · push Not at c
    exact gap hP b s Z r so h hZ rs rZ (hP.sb rC) ex c pre rfl
  obtain ⟨Zl, x, Zr, rfl, ⟨rx, xC⟩, hl⟩ := split_first c
  have ss := (List.pairwise_append.mp (List.pairwise_append.mp so).1)
  have Zs := ss.2.1.sublist hZ
  have lx : ∀ z ∈ Zl, z < x := fun z hz => (List.pairwise_append.mp Zs).2.2 z hz x (by simp)
  have xr : ∀ z ∈ Zr, x < z := (List.pairwise_cons.mp (List.pairwise_append.mp Zs).2.1).1
  have xs : x ∈ s := hZ.subset (by simp)
  have rx' : S r x := hP.pv rC xC rx
  by_cases c2 : ∃ z ∈ Zl, r < z
  · -- Lemma G with x for C
    obtain ⟨s1, s2, rfl⟩ := List.append_of_mem xs
    have p := ss.2.1
    have x2 : ∀ z ∈ s2, x < z := (List.pairwise_cons.mp (List.pairwise_append.mp p).2.1).1
    have e : s1 ++ x :: s2 ++ [C] = (s1 ++ [x]) ++ (s2 ++ [C]) := by simp
    have r1 : r ∈ s1 := (List.mem_append.mp rs).resolve_right fun h => by
      rcases List.mem_cons.mp h with e | e
      · omega
      · have := x2 r e; omega
    have hl' : Zl.Sublist s1 := sub_left ((List.sublist_append_left _ _).trans hZ) fun z hz hz' => by
      have := lx z hz
      rcases List.mem_cons.mp hz' with e | e
      · omega
      · have := x2 z e; omega
    have p1 : wd R S b (s1 ++ [x]) = wd R S b Zl ++ ty R S (b ++ Zl) x :: (wd R S (b ++ Zl ++ [x]) Zr ++ ty R S (b ++ (Zl ++ x :: Zr)) C :: w).take (s1.length - Zl.length) := by
      have a := pre
      rw [e, wd_app, wd_app (Zl), wd, List.append_assoc, List.cons_append] at a
      have b1 := congrArg (List.take (s1.length + 1)) a
      rw [List.take_left' (by simp), List.take_append] at b1
      have hl2 := hl'.length_le
      rw [b1, List.take_of_length_le (by simp; omega), wd_length, show s1.length + 1 - Zl.length = (s1.length - Zl.length) + 1 by omega, List.take_succ_cons]
    exact gap hP (C := x) b s1 Zl r (so.sublist (by simp))
      (H.left (e ▸ h)) hl' r1 (fun e => rZ (by simp [e])) (hP.sb rx') c2 (fun z hz l h' => hl z hz ⟨l, hP.tr h' xC⟩) p1 rfl
  · -- Lemma A with r, x
    push Not at c2
    have lr : ∀ z ∈ Zl, z < r := fun z hz => lt_of_le_of_ne (c2 z hz) fun e => rZ (by simp [← e, hz])
    have br : ∀ a ∈ b ++ Zl, a < r := fun a ha => (List.mem_append.mp ha).elim (fun ha => ss.2.2 a ha r rs) (lr a)
    have a1 : (Zl ++ r :: x :: Zr).Sublist (s ++ [C]) := by
      obtain ⟨s1, s2, rfl⟩ := List.append_of_mem rs
      have p := ss.2.1
      have h1 : ∀ z ∈ s1, z < r := fun z hz => (List.pairwise_append.mp p).2.2 z hz r (by simp)
      have h2 : ∀ z ∈ s2, r < z := (List.pairwise_cons.mp (List.pairwise_append.mp p).2.1).1
      have g1 : Zl.Sublist s1 := sub_left ((List.sublist_append_left _ _).trans hZ) fun z hz hz' => by
        have := lr z hz
        rcases List.mem_cons.mp hz' with e | e
        · omega
        · have := h2 z e; omega
      have g2 : (x :: Zr).Sublist s2 := by
        have : (x :: Zr).Sublist (s1 ++ [r] ++ s2) := by simpa using (List.sublist_append_right Zl _).trans hZ
        refine sub_right this fun z hz hz' => ?_
        have l : r < z := by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact rx
          · exact rx.trans (xr z hz)
        rcases List.mem_append.mp hz' with e | e
        · have := h1 z e; omega
        · have := List.mem_singleton.mp e; omega
      exact (g1.append (g2.cons_cons r)).trans (List.sublist_append_left _ _)
    have a2 := h _ a1
    rw [pre, wd_app, wd_app Zl, List.append_assoc, wl_app, show ∀ t, wd R S (b ++ Zl) (x :: Zr) ++ t :: w = (wd R S (b ++ Zl) (x :: Zr) ++ [t]) ++ w by simp] at a2
    have a3 := (chain_lemma hP br rx' xr (a2.cut (by simp))).2
    have xC' : x < C := hP.lt xC
    have a4 := bound (R := R) (S := S) hP (b := b ++ Zl) (fun a ha => (br a ha).trans rx) xC' Zr
    have a5 : cn S (b ++ Zl ++ x :: Zr) C = cn S b C + cn S Zl C := by
      rw [cn_app, cn_app, cn_zero.mpr fun z hz => no z (List.mem_append_right _ hz) (by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact rx
        · exact rx.trans (xr z hz))]; omega
    have a6 : cn S (b ++ Zl) C ≤ cn S (b ++ Zl) x := cn_mono fun a ha h' => hP.pv h' xC ((br a ha).trans rx)
    rw [cn_app] at a6
    simp only [Tl, ty, ← List.append_assoc] at a3; omega

end LogicUnity.CrossRepo.PatMat.Two
#print axioms LogicUnity.CrossRepo.PatMat.Two.gap₂
