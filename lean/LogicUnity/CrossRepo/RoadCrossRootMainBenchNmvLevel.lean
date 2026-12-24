import LogicUnity.CrossRepo.RoadCrossRootMainBenchNmvRed

/-!
# Levels with one named map for all worlds

`fam S`: S is a map of the ordinals; the world α has the points below α and S on them; a pattern is a finite structure with the laws, as in `mrp`, with a list of pairs (i, j) of places. In a copy the first
point is 0 and S takes the place i to the place j for each pair in the list.

* `fam_agree_iff`: **all worlds agree iff each pattern that occurs has a least copy**, for every S.
* `fam_recover`: the maps that keep copies are the embeddings of `mrp` that keep 0 and S.
* `fam_exact`: the copies are the finite closed sets that contain 0; `fam_full`: finitely many points lie in a copy that records all facts S x = y between its points; `fam_part`: also the images. `fam_few`, `fam_common`; `fam_not_types`, `fam_not_omit`.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainBench (Level computablePred_of)

set_option autoImplicit false

universe u

/-- Structures with a list of pairs. -/
abbrev Nam := Dat × List (ℕ × ℕ)

/-- **Patterns with a named map.** -/
def GoodN (P : Nam) : Prop := Good P.1 ∧ ∀ p ∈ P.2, p.1 < P.1.1 ∧ p.2 < P.1.1

theorem goodN_primrec : PrimrecPred GoodN := by
  refine (good_primrec.comp Primrec.fst).and ?_
  refine pr_all (P := fun (P : Nam) p => p.1 < P.1.1 ∧ p.2 < P.1.1) Primrec.snd ?_
  have n : Primrec fun x : Nam × (ℕ × ℕ) => x.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  exact (pr_lt (Primrec.fst.comp Primrec.snd) n).and (pr_lt (Primrec.snd.comp Primrec.snd) n)

open Classical in
/-- The codes of the patterns. -/
@[implicit_reducible] noncomputable def namCode : Primcodable {P : Nam // GoodN P} := Primcodable.subtype goodN_primrec

open Classical in
theorem nval_primrec : letI := namCode; Primrec (Subtype.val : {P : Nam // GoodN P} → Nam) :=
  letI := namCode
  Primrec.subtype_val (hp := goodN_primrec)

/-- x is a copy of P for the map S. -/
def CopyN (S : Ordinal.{u} → Ordinal.{u}) (P : Nam) {α : Ordinal.{u}} (x : Fin P.1.1 → Iio α) : Prop :=
  (Copy P.1 x ∧ ∀ i : Fin P.1.1, i.val = 0 → (x i : Ordinal.{u}) = 0) ∧ ∀ i j : Fin P.1.1, gr P.2 i j → S (x i) = x j

/-- **The level of the map S.** -/
noncomputable def fam (S : Ordinal.{u} → Ordinal.{u}) : Level.{u+1, u+1} where
  Pat := {P : Nam // GoodN P}
  code := namCode
  size P := P.1.1.1
  size_comp := letI := namCode; (Primrec.fst.comp (Primrec.fst.comp nval_primrec)).to_comp
  World := Ordinal.{u}
  Pt α := Iio α
  Copy P _ x := CopyN S P.1 x
  Emb α _ g := Scales g ∧ (∀ x : Iio α, (x : Ordinal.{u}) = 0 → (g x : Ordinal.{u}) = 0) ∧ ∀ x y : Iio α, S x = y → S (g x) = g y

variable (S : Ordinal.{u} → Ordinal.{u})

/-! ### Agreement -/

/-- A copy in α is a copy in every longer world, and the parts below α of copies are copies. -/
theorem copyN_up {α : Ordinal.{u}} {β : Ordinal.{u}} {P : Nam} (g : Good P.1) {x : Fin P.1.1 → Iio α} {y : Fin P.1.1 → Iio β} (e : ∀ i, (x i : Ordinal.{u}) = y i) (h : CopyN S P x) : CopyN S P y := by
  obtain ⟨V, hV, E⟩ := (copyz_iff g (rankOf_spec g) x).mp h.1
  exact ⟨(copyz_iff g (rankOf_spec g) y).mpr ⟨V, hV, fun i => by rw [← e, E]⟩, fun i j r => by rw [← e, ← e]; exact h.2 i j r⟩

/-- The least copy is the same in all worlds. -/
theorem least_up {α β : Ordinal.{u}} {P : (fam S).Pat} {c : Fin ((fam S).size P) → Iio α} {d : Fin ((fam S).size P) → Iio β}
    (hc : (fam S).LeastCopy P α c) (hd : (fam S).LeastCopy P β d) (i) : (c i : Ordinal.{u}) = d i := by
  have key {α β : Ordinal.{u}} {c : Fin ((fam S).size P) → Iio α} {d : Fin ((fam S).size P) → Iio β}
      (hc : (fam S).LeastCopy P α c) (hd : (fam S).LeastCopy P β d) (l : α ≤ β) (i) : (c i : Ordinal.{u}) = d i := by
    have a : CopyN S P.1 fun i => (⟨c i, lt_of_lt_of_le (show (c i : Ordinal.{u}) < α from (c i).2) l⟩ : Iio β) := copyN_up S (x := c) P.2.1 (fun _ => rfl) hc.1
    have b (i) : (d i : Ordinal.{u}) ≤ c i := hd.2 _ a i
    have : CopyN S P.1 fun i => (⟨d i, (b i).trans_lt (show (c i : Ordinal.{u}) < α from (c i).2)⟩ : Iio α) := copyN_up S (x := d) P.2.1 (fun _ => rfl) hd.1
    exact le_antisymm (hc.2 _ this i) (b i)
  rcases le_total α β with l | l
  exacts [key hc hd l i, (key hd hc l i).symm]

/-- **For one map on all ordinals the worlds agree iff there are least copies.** -/
theorem fam_agree_iff : (∀ α β, (fam S).Agree α β) ↔ ∀ α, (fam S).Least α := by
  constructor
  · intro H α; exact (Level.agree_self α).mp (H α α)
  · intro H (α : Ordinal.{u}) (β : Ordinal.{u}) P Q hP hP' hQ hQ'
    obtain ⟨c, hc⟩ := H α P hP
    obtain ⟨d, hd⟩ := H α Q hQ
    obtain ⟨c', hc'⟩ := H β P hP'
    obtain ⟨d', hd'⟩ := H β Q hQ'
    refine ⟨c, d, c', d', hc, hd, hc', hd', fun i j => ?_⟩
    have a := least_up S (α := α) (β := β) hc hc' i
    have b := least_up S (α := α) (β := β) hd hd' j
    have k (a b : Iio α) (a' b' : Iio β) (h : (a : Ordinal.{u}) = a') (h' : (b : Ordinal.{u}) = b') : a ≤ b ↔ a' ≤ b' := by
      rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe, h, h']
    exact k _ _ _ _ a b

/-! ### Finite sets and embeddings -/

variable {α β : Ordinal.{u}}

/-- **The copies are the finite closed sets that contain 0** (or are empty); one of the patterns records all facts of S between the points. -/
theorem fam_exact {A : Set (Iio α)} : (A.Finite ∧ Cl A ∧ ∀ x ∈ A, ∃ z ∈ A, (z : Ordinal.{u}) = 0) ↔ ∃ (P : (fam S).Pat) (c : Fin ((fam S).size P) → Iio α), (fam S).Copy P α c ∧
    Set.range c = A ∧ ∀ i j, S (c i) = c j → gr P.1.2 i j := by
  classical
  constructor
  · rintro ⟨hA, cA, h0⟩
    obtain ⟨n, x, hx, rfl⟩ := exists_tuple hA
    obtain ⟨G, C⟩ := diag_copy hx cA
    let l : List (ℕ × ℕ) := ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => S (x p.1) = x p.2).toList.map fun p => (p.1.val, p.2.val)
    have mem (p : ℕ × ℕ) : p ∈ l ↔ ∃ i j : Fin n, p = (i.val, j.val) ∧ S (x i) = x j := by
      simp only [l, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
      exact ⟨fun ⟨i, j, r, e⟩ => ⟨i, j, e.symm, r⟩, fun ⟨i, j, e, r⟩ => ⟨i, j, r, e.symm⟩⟩
    refine ⟨⟨(diag x, l), G, fun p hp => ?_⟩, x, ⟨⟨C, fun i hi => ?_⟩, fun i j r => ?_⟩, rfl, fun i j e => (mem _).mpr ⟨i, j, rfl, e⟩⟩
    · obtain ⟨i, j, rfl, -⟩ := (mem p).mp hp; exact ⟨i.2, j.2⟩
    · obtain ⟨_, ⟨k, rfl⟩, hk⟩ := h0 (x i) ⟨i, rfl⟩
      have : x i ≤ x k := hx.monotone (show i.val ≤ k.val by have : i.val = 0 := hi; omega)
      have : (x i : Ordinal.{u}) ≤ x k := this
      rw [hk] at this
      exact le_antisymm this zero_le
    · obtain ⟨i', j', e, r⟩ := (mem _).mp r
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rwa [Fin.ext e1, Fin.ext e2]
  · rintro ⟨P, c, hc, rfl, -⟩
    refine ⟨Set.finite_range c, copy_cl P.2.1 hc.1.1, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨⟨0, Nat.zero_lt_of_lt i.2⟩, rfl⟩, hc.1.2 _ rfl⟩

/-- **Finitely many points lie in a copy that records all facts of S between its points.** -/
theorem fam_full {F : Set (Iio α)} (hF : F.Finite) : ∃ (P : (fam S).Pat) (c : Fin ((fam S).size P) → Iio α), (fam S).Copy P α c ∧ F ⊆ Set.range c ∧
    ∀ i j, S (c i) = c j → gr P.1.2 i j := by
  obtain ⟨A, hA, cA, FA, -⟩ := exists_hull (F ∪ {x : Iio α | (x : Ordinal.{u}) = 0}) (hF.union (Set.Subsingleton.finite fun x hx y hy => Subtype.ext (hx.trans hy.symm)))
  obtain ⟨P, c, hc, rfl, H⟩ := (fam_exact S).mp ⟨hA, cA, fun x _ => by
    have a : (0 : Ordinal.{u}) < α := lt_of_le_of_lt zero_le (show (x : Ordinal.{u}) < α from x.2)
    exact ⟨⟨0, a⟩, FA (Or.inr rfl), rfl⟩⟩
  exact ⟨P, c, hc, subset_union_left.trans FA, H⟩

/-- **Closure under application in part**: finitely many points and their images lie in a copy in a longer world, and its pattern names S at these points. -/
theorem fam_part {F : Set (Iio α)} (hF : F.Finite) : ∃ (γ : Ordinal.{u}) (_ : α ≤ γ) (P : (fam S).Pat) (c : Fin ((fam S).size P) → Iio γ), (fam S).Copy P γ c ∧
    ∀ x ∈ F, ∃ i j, (c i : Ordinal.{u}) = x ∧ (c j : Ordinal.{u}) = S x ∧ gr P.1.2 i j := by
  obtain ⟨B, hB⟩ := Ordinal.bddAbove_of_small (s := Set.range fun x : Iio α => S x)
  let γ := max α (Order.succ B)
  let up (x : Iio α) : Iio γ := ⟨x, lt_of_lt_of_le (show (x : Ordinal.{u}) < α from x.2) (le_max_left α (Order.succ B))⟩
  let im (x : Iio α) : Iio γ := ⟨S x, (Order.lt_succ_of_le (hB ⟨x, rfl⟩)).trans_le (le_max_right _ _)⟩
  obtain ⟨P, c, hc, sub, full⟩ := fam_full S ((hF.image up).union (hF.image im))
  refine ⟨γ, le_max_left _ _, P, c, hc, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := sub (Or.inl ⟨x, hx, rfl⟩)
  obtain ⟨j, hj⟩ := sub (Or.inr ⟨x, hx, rfl⟩)
  exact ⟨i, j, congrArg Subtype.val hi, congrArg Subtype.val hj, full i j (by rw [hi, hj])⟩

theorem fam_recover (α β : Ordinal.{u}) : (fam S).Recover α β := by
  intro (g : Iio α → Iio β)
  constructor
  · intro H
    refine ⟨(scales_iff g).mpr fun D G c hc => ?_, fun x hx => ?_, fun x y e => ?_⟩
    · obtain ⟨P, d, hd, sub, -⟩ := fam_full S (α := α) (Set.finite_range c)
      choose s hs using fun i => sub ⟨i, rfl⟩
      obtain rfl : c = d ∘ s := funext fun i => (hs i).symm
      exact copy_same (D := P.1.1) hd.1.1 (H P d hd).1.1 s hc
    · obtain ⟨P, d, hd, sub, -⟩ := fam_full S (α := α) (Set.finite_singleton x)
      obtain ⟨i, rfl⟩ := sub rfl
      refine (H P d hd).1.2 i ?_
      by_contra q
      have := hd.1.1.1 (show (⟨0, Nat.zero_lt_of_lt i.2⟩ : Fin P.1.1.1) < i from Nat.pos_of_ne_zero q)
      have : ((d ⟨0, Nat.zero_lt_of_lt i.2⟩ : Iio α) : Ordinal.{u}) < (d i : Iio α) := this
      rw [hx] at this; exact not_lt_zero this
    · obtain ⟨P, d, hd, sub, full⟩ := fam_full S (α := α) (Set.toFinite {x, y})
      obtain ⟨i, rfl⟩ := sub (Or.inl rfl)
      obtain ⟨j, rfl⟩ := sub (Or.inr rfl)
      exact (H P d hd).2 i j (full i j e)
  · rintro ⟨h1, h2, h3⟩ P c hc
    exact ⟨⟨scales_copy h1 P.2.1 hc.1.1, fun i hi => h2 _ (hc.1.2 i hi)⟩, fun i j r => h3 _ _ (hc.2 i j r)⟩

theorem fam_common : (fam S).Common := by
  intro (w : Ordinal.{u}) (w' : Ordinal.{u})
  exact ⟨(max w w' : Ordinal.{u}), fun x : Iio w => (⟨x, x.2.trans_le (le_max_left w w')⟩ : Iio (max w w')), fun x : Iio w' => (⟨x, x.2.trans_le (le_max_right w w')⟩ : Iio (max w w')),
    ⟨scales_incl (le_max_left w w'), fun _ h => h, fun _ _ h => h⟩, ⟨scales_incl (le_max_right w w'), fun _ h => h, fun _ _ h => h⟩⟩

/-- **Finitely many kinds for each size.** -/
theorem fam_few : (fam S).Few := by
  classical
  intro n
  refine (((mrp_few.{u} n).prod (Set.finite_univ (α := Set (Fin n × Fin n)))).image fun q (α : Ordinal.{u}) =>
    {c : Fin n → Iio α | c ∈ q.1 α ∧ (∀ i : Fin n, i.val = 0 → (c i : Ordinal.{u}) = 0) ∧ ∀ p ∈ q.2, S (c p.1) = c p.2}).subset ?_
  rintro C ⟨P, e, rfl⟩
  refine ⟨(fun α : Ordinal.{u} => {c | mrp.Copy (⟨P.1.1, P.2.1⟩ : mrp.{u}.Pat) α (c ∘ Fin.cast e)}, {p | gr P.1.2 p.1 p.2}), ⟨⟨⟨P.1.1, P.2.1⟩, e, rfl⟩, trivial⟩, ?_⟩
  obtain ⟨⟨⟨m, d⟩, l⟩, hP⟩ := P
  obtain rfl : m = n := e
  funext α
  ext c
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun i j r => h.2.2 (i, j) r⟩, fun h => ⟨h.1.1, h.1.2, fun p r => h.2 p.1 p.2 r⟩⟩

/-- `Types` fails: a copy contains 0. -/
theorem fam_not_types : ¬ (fam S).Types := by
  intro h
  obtain ⟨P, e, hp, -⟩ := h (2 : Ordinal.{u}) 1 (fun _ => (⟨1, Set.mem_Iio.mpr one_lt_two⟩ : Iio (2 : Ordinal.{u}))) (by omega) (Subsingleton.strictMono _)
  exact one_ne_zero (hp.1.2 ⟨0, by have : P.1.1.1 = 1 := e; omega⟩ rfl)

/-- `Omit` fails for the same reason. -/
theorem fam_not_omit : ¬ (fam S).Omit := by
  intro h
  obtain ⟨P, c, hc, sub, -⟩ := fam_full S (α := (2 : Ordinal.{u})) (Set.finite_singleton ⟨1, Set.mem_Iio.mpr one_lt_two⟩)
  obtain ⟨i, hi⟩ := sub rfl
  obtain ⟨Q, e, H⟩ := h P 1 (fun _ => i) (by omega) (Subsingleton.strictMono _)
  have := (H _ c hc).1.2 ⟨0, by have : Q.1.1.1 = 1 := e; omega⟩ rfl
  have : (c i : Ordinal.{u}) = 0 := this
  rw [hi] at this
  exact one_ne_zero this

end LogicUnity.CrossRepo.MainBenchMrp
