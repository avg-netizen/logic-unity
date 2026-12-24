import LogicUnity.CrossRepo.RoadCrossRootMainBenchElfIter

/-!
# A calculus of closed sets with constants

Found in the second reading of the ladder `Cal`, `lift`, `tower`.

* `any_ceiling`: f enumerates the ordinals below ρ without repetition, and a program compares f k and f l. Then there is a `Cal (ω + ρ + ω)`: all points below ω + ρ are constants, above there is order alone.
  A set is closed if with a natural number it has all smaller ones, and with ω + f k all numbers ≤ k. So the interface, with its five parts, `Few`, and names for all points below the ceiling, does not
  bound the ceiling. The names are those of the given enumeration, so nothing is gained by such a calculus.
* `above_eps`: with ρ = ε₀ the ceiling is above ε₀, and `lift` goes on from there. The enumeration is a hypothesis here.
-/

namespace LogicUnity.CrossRepo.MainBenchElf
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (Right)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainBench (Level)

set_option autoImplicit false
universe u

namespace Cst

/-- m, a list of codes, and the number of points above. -/
abbrev Pk := ℕ × List ℕ × ℕ
def bot (p : Pk) : ℕ := p.1 + p.2.1.length
def sz (p : Pk) : ℕ := bot p + p.2.2
/-- The name of point i. -/
def nm (p : Pk) (i : ℕ) : ℕ × ℕ := if i < p.1 then (0, i) else if i < bot p then (1, p.2.1.getD (i - p.1) 0) else (2, i - bot p)

section
variable (R : ℕ → ℕ → Bool)
def Gd (p : Pk) : Prop := (∀ s < p.2.1.length, p.2.1.getD s 0 < p.1) ∧ ∀ s < p.2.1.length, ∀ t < p.2.1.length, ¬ s < t ∨ R (p.2.1.getD s 0) (p.2.1.getD t 0) = true
def ltN (a b : ℕ × ℕ) : Bool := if a.1 < b.1 then true else if a.1 = b.1 then (if a.1 = 1 then R a.2 b.2 else decide (a.2 < b.2)) else false

variable {R} (pR : Primrec₂ R)
theorem bot_primrec : Primrec bot := Primrec.nat_add.comp Primrec.fst (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
theorem sz_primrec : Primrec sz := Primrec.nat_add.comp bot_primrec (Primrec.snd.comp Primrec.snd)
theorem nm_primrec : Primrec₂ nm := by
  have a : Primrec fun x : Pk × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have l : Primrec fun x : Pk × ℕ => x.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have b : Primrec fun x : Pk × ℕ => bot x.1 := bot_primrec.comp Primrec.fst
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.snd a) (Primrec.pair (Primrec.const 0) Primrec.snd)
    (Primrec.ite (Primrec.nat_lt.comp Primrec.snd b) (Primrec.pair (Primrec.const 1) ((Primrec.list_getD 0).comp l (Primrec.nat_sub.comp Primrec.snd a))) (Primrec.pair (Primrec.const 2) (Primrec.nat_sub.comp Primrec.snd b)))
include pR
theorem ltN_primrec : Primrec₂ (ltN R) := by
  have a1 : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 := Primrec.fst.comp Primrec.fst
  have a2 : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.2 := Primrec.snd.comp Primrec.fst
  have b1 : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.1 := Primrec.fst.comp Primrec.snd
  have b2 : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.2 := Primrec.snd.comp Primrec.snd
  exact Primrec.ite (Primrec.nat_lt.comp a1 b1) (Primrec.const true) (Primrec.ite (Primrec.eq.comp a1 b1)
    (Primrec.ite (Primrec.eq.comp a1 (Primrec.const 1)) (pR.comp a2 b2) (Primrec.nat_lt.comp a2 b2).decide) (Primrec.const false))
theorem gd_primrec : PrimrecPred (Gd R) := by
  have L {A : Type _} [Primcodable A] {p : A → Pk} (hp : Primrec p) : Primrec fun a => (p a).2.1 := Primrec.fst.comp (Primrec.snd.comp hp)
  have ln {A : Type _} [Primcodable A] {p : A → Pk} (hp : Primrec p) : Primrec fun a => (p a).2.1.length := Primrec.list_length.comp (L hp)
  have P1 : Primrec fun x : Pk × ℕ => x.1 := Primrec.fst
  have P2 : Primrec fun x : (Pk × ℕ) × ℕ => x.1.1 := P1.comp Primrec.fst
  have S2 : Primrec fun x : (Pk × ℕ) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  refine PrimrecPred.and ?_ ?_
  · exact pr_all_lt (P := fun (p : Pk) s => p.2.1.getD s 0 < p.1) (ln Primrec.id) (Primrec.nat_lt.comp ((Primrec.list_getD 0).comp (L P1) Primrec.snd) (Primrec.fst.comp P1))
  · refine pr_all_lt (P := fun (p : Pk) s => ∀ t < p.2.1.length, ¬ s < t ∨ R (p.2.1.getD s 0) (p.2.1.getD t 0) = true) (ln Primrec.id) ?_
    exact pr_all_lt (P := fun (x : Pk × ℕ) t => ¬ x.2 < t ∨ R (x.1.2.1.getD x.2 0) (x.1.2.1.getD t 0) = true) (ln P1)
      ((Primrec.nat_lt.comp S2 Primrec.snd).not.or (Primrec.eq.comp (pR.comp ((Primrec.list_getD 0).comp (L P2) S2) ((Primrec.list_getD 0).comp (L P2) Primrec.snd)) (Primrec.const true)))
end

variable {ρ : Ordinal.{u}} {f : ℕ → Ordinal.{u}} {R : ℕ → ℕ → Bool}

/-- The value of a name. -/
noncomputable def nv (ρ : Ordinal.{u}) (f : ℕ → Ordinal.{u}) (a : ℕ × ℕ) : Ordinal.{u} := if a.1 = 0 then a.2 else if a.1 = 1 then ω + f a.2 else ω + ρ + a.2

noncomputable def lw (ρ : Ordinal.{u}) (f : ℕ → Ordinal.{u}) (p : Pk) (i : ℕ) : Ordinal.{u} := nv ρ f (nm p i)

theorem lw0 {p : Pk} {i : ℕ} (h : i < p.1) : lw ρ f p i = i := by simp [lw, nm, nv, h]
theorem lw1 {p : Pk} {i : ℕ} (h : ¬ i < p.1) (h' : i < bot p) : lw ρ f p i = ω + f (p.2.1.getD (i - p.1) 0) := by simp [lw, nm, nv, h, h']
theorem lw2 {p : Pk} {i : ℕ} (h : bot p ≤ i) : lw ρ f p i = ω + ρ + ((i - bot p : ℕ) : Ordinal.{u}) := by
  have a : ¬ i < p.1 := by unfold bot at h; omega
  simp [lw, nm, nv, a, not_lt.mpr h]

/-- Copies: the constants, then any increasing points from ω + ρ on. -/
def Cp (ρ : Ordinal.{u}) (f : ℕ → Ordinal.{u}) (p : Pk) (c : ℕ → Ordinal.{u}) : Prop := (∀ i < bot p, c i = lw ρ f p i) ∧ Inc (sz p) c ∧ ∀ i < sz p, bot p ≤ i → ω + ρ ≤ c i

section
variable (hr : Set.range f = Iio ρ) (hR : ∀ a b, R a b = true ↔ f a < f b)
include hr

theorem fl (k : ℕ) : f k < ρ := hr.subset ⟨k, rfl⟩
omit hr in
theorem nat_l (i : ℕ) (k : ℕ) : (i : Ordinal.{u}) < ω + f k := (natCast_lt_omega0 i).trans_le le_self_add
theorem cst_l (k : ℕ) : ω + f k < ω + ρ := (add_lt_add_iff_left _).mpr (fl hr k)

theorem lw_low {p : Pk} {i : ℕ} (h : i < bot p) : lw ρ f p i < ω + ρ := by
  by_cases a : i < p.1
  · rw [lw0 a]; exact (natCast_lt_omega0 i).trans_le le_self_add
  · rw [lw1 a h]; exact cst_l hr _

include hR
theorem ltN_iff {a b : ℕ × ℕ} (ha : a.1 ≤ 2) (hb : b.1 ≤ 2) : ltN R a b = true ↔ nv ρ f a < nv ρ f b := by
  obtain ⟨a, i⟩ := a; obtain ⟨b, j⟩ := b
  have n (i : ℕ) : (i : Ordinal.{u}) < ω := natCast_lt_omega0 i
  have x1 (i k : ℕ) := nat_l (f := f) i k
  have x2 (i k : ℕ) : ω + f k < ω + ρ + (i : Ordinal.{u}) := (cst_l hr k).trans_le le_self_add
  have x3 (i j : ℕ) : (i : Ordinal.{u}) < ω + ρ + (j : Ordinal.{u}) := ((n i).trans_le le_self_add).trans_le le_self_add
  dsimp only at ha hb
  interval_cases a <;> interval_cases b
  · simp [ltN, nv]
  · exact iff_of_true (by simp [ltN]) (by simpa [nv] using x1 i j)
  · exact iff_of_true (by simp [ltN]) (by simpa [nv] using x3 i j)
  · exact iff_of_false (by simp [ltN]) (by simpa [nv] using (x1 j i).le)
  · simp [ltN, nv, hR]
  · exact iff_of_true (by simp [ltN]) (by simpa [nv] using x2 j i)
  · exact iff_of_false (by simp [ltN]) (by simpa [nv] using (x3 j i).le)
  · exact iff_of_false (by simp [ltN]) (by simpa [nv] using (x2 i j).le)
  · simp [ltN, nv]

theorem lw_inc {p : Pk} (G : Gd R p) : Inc (sz p) (lw ρ f p) := by
  intro i j l hj
  have e : bot p = p.1 + p.2.1.length := rfl
  by_cases a : j < p.1
  · rw [lw0 a, lw0 (l.trans a)]; exact_mod_cast l
  by_cases b : j < bot p
  · rw [lw1 a b]
    by_cases c : i < p.1
    · rw [lw0 c]; exact nat_l _ _
    · rw [lw1 c (l.trans b)]
      exact (add_lt_add_iff_left _).mpr ((hR _ _).mp ((G.2 (i - p.1) (by omega) (j - p.1) (by omega)).resolve_left (by omega)))
  · by_cases c : i < bot p
    · rw [lw2 (not_lt.mp b)]; exact (lw_low hr c).trans_le le_self_add
    · rw [lw2 (not_lt.mp b), lw2 (not_lt.mp c)]; exact (add_lt_add_iff_left _).mpr (by exact_mod_cast (show i - bot p < j - bot p by omega))
end

theorem cp_le {p : Pk} {c : ℕ → Ordinal.{u}} (h : Cp ρ f p c) : ∀ i < sz p, lw ρ f p i ≤ c i := by
  have key : ∀ j, bot p + j < sz p → ω + ρ + (j : Ordinal.{u}) ≤ c (bot p + j) := by
    intro j
    induction j with
    | zero => intro hj; rw [Nat.cast_zero, add_zero]; exact h.2.2 _ hj (by omega)
    | succ j ih => intro hj; rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]; exact Order.succ_le_of_lt ((ih (by omega)).trans_lt (h.2.1 _ _ (by omega) hj))
  intro i hi
  by_cases a : i < bot p
  · exact (h.1 i a).ge
  · have := key (i - bot p) (by omega)
    rw [lw2 (not_lt.mp a)]; rwa [show bot p + (i - bot p) = i by omega] at this

/-! ### Closed sets -/

/-- With a number all smaller ones, with ω + f k all numbers ≤ k. -/
def Cs (f : ℕ → Ordinal.{u}) (S : Set Ordinal.{u}) : Prop := (∀ i : ℕ, (i : Ordinal.{u}) ∈ S → ∀ j ≤ i, (j : Ordinal.{u}) ∈ S) ∧ ∀ k, ω + f k ∈ S → ∀ j ≤ k, (j : Ordinal.{u}) ∈ S

section
variable (hr : Set.range f = Iio ρ) (hf : Function.Injective f) (hR : ∀ a b, R a b = true ↔ f a < f b)
include hr

omit hr in
theorem nat_i {p : Pk} {c : ℕ → Ordinal.{u}} (h : Cp ρ f p c) {i j : ℕ} (hi : i < sz p) (e : c i = j) : i = j ∧ i < p.1 := by
  have w : c i < ω := e ▸ natCast_lt_omega0 j
  have a : i < bot p := not_le.mp fun q => absurd w (not_lt.mpr (le_self_add.trans (h.2.2 i hi q)))
  have b : i < p.1 := by
    by_contra q
    rw [h.1 i a, lw1 q a] at w; exact absurd w (not_lt.mpr le_self_add)
  rw [h.1 i a, lw0 b] at e
  exact ⟨by exact_mod_cast e, b⟩

include hf in
theorem cst_i {p : Pk} {c : ℕ → Ordinal.{u}} (h : Cp ρ f p c) {i k : ℕ} (hi : i < sz p) (e : c i = ω + f k) : ¬ i < p.1 ∧ i < bot p ∧ p.2.1.getD (i - p.1) 0 = k := by
  have a : i < bot p := not_le.mp fun q => absurd (h.2.2 i hi q) (not_le.mpr (e ▸ cst_l hr k))
  have b : ¬ i < p.1 := fun q => by rw [h.1 i a, lw0 q] at e; exact (nat_l i k).ne e
  rw [h.1 i a, lw1 b a] at e
  exact ⟨b, a, hf (add_left_cancel e)⟩

include hf in
theorem cp_cs {p : Pk} (G : Gd R p) {c : ℕ → Ordinal.{u}} (h : Cp ρ f p c) : Cs f (rng (sz p) c) := by
  have low (j : ℕ) (hj : j < p.1) : (j : Ordinal.{u}) ∈ rng (sz p) c := ⟨j, by unfold sz bot; omega, by rw [h.1 j (by unfold bot; omega), lw0 hj]⟩
  constructor
  · rintro i ⟨m, hm, e⟩ j ji
    obtain ⟨rfl, b⟩ := nat_i h hm e
    exact low j (by omega)
  · rintro k ⟨m, hm, e⟩ j jk
    obtain ⟨a, b, rfl⟩ := cst_i hr hf h hm e
    exact low j (jk.trans_lt (G.1 _ (by unfold bot at b; omega)))

omit hr in
theorem nats {F : Set Ordinal.{u}} (hF : F.Finite) : ∃ m : ℕ, ∀ i : ℕ, (i : Ordinal.{u}) ∈ F → i < m := by
  obtain ⟨B, hB⟩ := (hF.preimage (f := fun i : ℕ => (i : Ordinal.{u})) (Nat.cast_injective.injOn)).bddAbove
  exact ⟨B+1, fun i hi => Nat.lt_succ_of_le (hB hi)⟩

include hR in
/-- **From closed sets to patterns.** -/
theorem build {S : Set Ordinal.{u}} (hS : S.Finite) (C : Cs f S) : ∃ p c, Gd R p ∧ Cp ρ f p c ∧ rng (sz p) c = S := by
  classical
  have ex : ∃ i : ℕ, (i : Ordinal.{u}) ∉ S := by obtain ⟨m, hm⟩ := nats hS; exact ⟨m, fun h => lt_irrefl _ (hm m h)⟩
  let m := Nat.find ex
  have hm (i : ℕ) : (i : Ordinal.{u}) ∈ S ↔ i < m :=
    ⟨fun h => not_le.mp fun q => Nat.find_spec ex (C.1 i h _ q), fun h => not_not.mp (Nat.find_min ex h)⟩
  obtain ⟨n1, c1, i1, e1⟩ := exists_enum (hS.subset (Set.sep_subset S fun x => ω ≤ x ∧ x < ω + ρ))
  obtain ⟨n2, c2, i2, e2⟩ := exists_enum (hS.subset (Set.sep_subset S fun x => ω + ρ ≤ x))
  have cd : ∀ s, ∃ k, s < n1 → ω + f k = c1 s := fun s => by
    by_cases hs : s < n1
    · obtain ⟨-, a, b⟩ := e1.subset ⟨s, hs, rfl⟩
      obtain ⟨r, q⟩ := exists_add_of_le a
      obtain ⟨k, hk⟩ := hr.symm.subset (show r ∈ Iio ρ from (add_lt_add_iff_left ω).mp (q ▸ b))
      exact ⟨k, fun _ => by rw [hk, q]⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose k hk using cd
  let p : Pk := (m, (List.range n1).map k, n2)
  have eb : bot p = m + n1 := by simp [bot, p]
  have es : sz p = m + n1 + n2 := by rw [sz, eb]
  have gv (s : ℕ) (hs : s < n1) : p.2.1.getD s 0 = k s := by simp [p, hs]
  have ln : p.2.1.length = n1 := by simp [p]
  let c (i : ℕ) : Ordinal.{u} := if i < m then i else if i < m + n1 then c1 (i - m) else c2 (i - m - n1)
  have k0 {i} (h : i < m) : c i = i := if_pos h
  have k1 {i} (h : ¬ i < m) (h' : i < m + n1) : c i = c1 (i - m) := by simp [c, h, h']
  have k2 {i} (h' : ¬ i < m + n1) : c i = c2 (i - m - n1) := by simp [c, h', show ¬ i < m by omega]
  have m1 {s} (hs : s < n1) := e1.subset ⟨s, hs, rfl⟩
  have m2 {s} (hs : s < n2) := e2.subset ⟨s, hs, rfl⟩
  refine ⟨p, c, ⟨fun s hs => ?_, fun s hs t ht => ?_⟩, ⟨fun i hi => ?_, fun i j l hj => ?_, fun i hi b => ?_⟩, ?_⟩
  · rw [ln] at hs; rw [gv s hs]
    exact (hm _).mp (C.2 (k s) (by rw [hk s hs]; exact (m1 hs).1) _ le_rfl)
  · rw [ln] at hs ht; rw [gv s hs, gv t ht, hR]
    by_cases l : s < t
    · right; have := i1 l ht; rw [← hk s hs, ← hk t ht] at this; exact (add_lt_add_iff_left ω).mp this
    · exact .inl l
  · rw [eb] at hi
    by_cases a : i < m
    · rw [k0 a, lw0 a]
    · rw [k1 a hi, lw1 a (by rw [eb]; exact hi), ← hk _ (by omega)]
      exact congrArg (fun x => ω + f x) (gv _ (by omega)).symm
  · rw [es] at hj
    by_cases a : j < m
    · rw [k0 a, k0 (l.trans a)]; exact_mod_cast l
    by_cases b : j < m + n1
    · rw [k1 a b]
      by_cases d : i < m
      · rw [k0 d]; exact (natCast_lt_omega0 i).trans_le (m1 (by omega)).2.1
      · rw [k1 d (by omega)]; exact i1 (by omega) (by omega)
    · rw [k2 b]
      have T := (m2 (s := j - m - n1) (by omega)).2
      by_cases d : i < m
      · rw [k0 d]; exact ((natCast_lt_omega0 i).trans_le le_self_add).trans_le T
      by_cases d' : i < m + n1
      · rw [k1 d d']; exact (m1 (by omega)).2.2.trans_le T
      · rw [k2 d']; exact i2 (by omega) (by omega)
  · rw [es] at hi; rw [eb] at b
    rw [k2 (by omega)]; exact (m2 (by omega)).2
  · rw [es]
    ext z; constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases a : i < m
      · rw [k0 a]; exact (hm i).mpr a
      by_cases b : i < m + n1
      · rw [k1 a b]; exact (m1 (by omega)).1
      · rw [k2 b]; exact (m2 (by omega)).1
    · intro hz
      rcases lt_or_ge z ω with a | a
      · obtain ⟨i, rfl⟩ := lt_omega0.mp a
        have := (hm i).mp hz
        exact ⟨i, by omega, k0 this⟩
      rcases lt_or_ge z (ω + ρ) with b | b
      · obtain ⟨i, hi, e⟩ := e1.symm.subset ⟨hz, a, b⟩
        exact ⟨m + i, by omega, by rw [k1 (by omega) (by omega), ← e]; congr 1; omega⟩
      · obtain ⟨i, hi, e⟩ := e2.symm.subset ⟨hz, b⟩
        exact ⟨m + n1 + i, by omega, by rw [k2 (by omega), ← e]; congr 1; omega⟩

include hf hR in
theorem hull (F : Set Ordinal.{u}) (hF : F.Finite) : ∃ p c, Gd R p ∧ Cp ρ f p c ∧ F ⊆ rng (sz p) c ∧ (∀ i < sz p, ∃ y ∈ F, c i ≤ y) ∧ ∀ p' c', Gd R p' → Cp ρ f p' c' → F ⊆ rng (sz p') c' → rng (sz p) c ⊆ rng (sz p') c' := by
  let T : Set ℕ := {i | (∃ j : ℕ, (j : Ordinal.{u}) ∈ F ∧ i ≤ j) ∨ ∃ k, ω + f k ∈ F ∧ i ≤ k}
  have fT : T.Finite := by
    have a := (hF.preimage (f := fun i : ℕ => (i : Ordinal.{u})) Nat.cast_injective.injOn).biUnion fun j _ => Set.finite_Iic j
    have b := (hF.preimage (f := fun k : ℕ => ω + f k) (fun x _ y _ h => hf (add_left_cancel h))).biUnion fun j _ => Set.finite_Iic j
    refine (a.union b).subset ?_
    rintro i (⟨j, h, l⟩ | ⟨j, h, l⟩)
    · exact .inl (Set.mem_iUnion₂.mpr ⟨j, h, l⟩)
    · exact .inr (Set.mem_iUnion₂.mpr ⟨j, h, l⟩)
  have cT : Cs f (F ∪ (fun i : ℕ => (i : Ordinal.{u})) '' T) := by
    constructor
    · rintro i (h | ⟨i', h, e⟩) j l
      · exact .inr ⟨j, .inl ⟨i, h, l⟩, rfl⟩
      · obtain rfl : i' = i := Nat.cast_injective (R := Ordinal.{u}) e
        exact .inr ⟨j, h.imp (fun ⟨a, b, c⟩ => ⟨a, b, l.trans c⟩) fun ⟨a, b, c⟩ => ⟨a, b, l.trans c⟩, rfl⟩
    · rintro k (h | ⟨i', -, e⟩) j l
      · exact .inr ⟨j, .inr ⟨k, h, l⟩, rfl⟩
      · exact absurd e (nat_l i' k).ne
  obtain ⟨p, c, G, h, e⟩ := build hr hR (hF.union (fT.image _)) cT
  refine ⟨p, c, G, h, e ▸ Set.subset_union_left, fun i hi => ?_, fun p' c' G' h' F' => ?_⟩
  · rcases e.subset ⟨i, hi, rfl⟩ with q | ⟨j, ⟨a, b, l⟩ | ⟨a, b, l⟩, q⟩
    · exact ⟨_, q, le_rfl⟩
    · exact ⟨_, b, by rw [← q]; exact Nat.cast_le.mpr l⟩
    · exact ⟨_, b, by rw [← q]; exact (nat_l _ _).le⟩
  · have C := cp_cs hr hf G' h'
    rw [e]; refine Set.union_subset F' ?_
    rintro _ ⟨i, ⟨a, b, l⟩ | ⟨a, b, l⟩, rfl⟩
    exacts [C.1 a (F' b) i l, C.2 a (F' b) i l]

include hf hR in
theorem joint (F : Set Ordinal.{u}) (hF : F.Finite) (hb : F ⊆ Iio (ω + ρ + ω)) : ∃ p, Gd R p ∧ F ⊆ rng (sz p) (lw ρ f p) := by
  obtain ⟨m1, h1⟩ := nats hF
  obtain ⟨m2, h2⟩ := (hF.preimage (f := fun k : ℕ => ω + f k) (fun x _ y _ h => hf (add_left_cancel h))).bddAbove
  obtain ⟨m3, h3⟩ := (hF.preimage (f := fun k : ℕ => ω + ρ + (k : Ordinal.{u})) (fun x _ y _ h => by exact_mod_cast add_left_cancel h)).bddAbove
  let S : Set Ordinal.{u} := F ∪ ((fun i : ℕ => (i : Ordinal.{u})) '' Iio (m1 + m2 + 1) ∪ (fun i : ℕ => ω + ρ + (i : Ordinal.{u})) '' Iic m3)
  have big (i j : ℕ) : (i : Ordinal.{u}) < ω + ρ + (j : Ordinal.{u}) := ((natCast_lt_omega0 i).trans_le le_self_add).trans_le le_self_add
  have C : Cs f S := by
    constructor
    · rintro i (h | ⟨i', h, e⟩ | ⟨i', h, e⟩) j l
      · exact .inr (.inl ⟨j, by have := h1 i h; simp only [Set.mem_Iio]; omega, rfl⟩)
      · obtain rfl : i' = i := Nat.cast_injective (R := Ordinal.{u}) e
        exact .inr (.inl ⟨j, lt_of_le_of_lt l h, rfl⟩)
      · exact absurd e (big i i').ne'
    · rintro k (h | ⟨i', h, e⟩ | ⟨i', h, e⟩) j l
      · exact .inr (.inl ⟨j, by have := h2 h; simp only [Set.mem_Iio]; omega, rfl⟩)
      · exact absurd e (nat_l i' k).ne
      · exact absurd e ((cst_l hr k).trans_le le_self_add).ne'
  have up (i : ℕ) (h : ω + ρ + (i : Ordinal.{u}) ∈ S) : i ≤ m3 := by
    rcases h with h | ⟨i', h, e⟩ | ⟨i', h, e⟩
    · exact h3 h
    · exact absurd e (big i' i).ne
    · obtain rfl : i' = i := by exact_mod_cast add_left_cancel e
      exact h
  obtain ⟨p, c, G, h, e⟩ := build hr hR (hF.union (((Set.finite_Iio _).image _).union ((Set.finite_Iic _).image _))) C
  -- the last points are ω + ρ, ω + ρ + 1, …
  have key : ∀ j, bot p + j < sz p → c (bot p + j) = ω + ρ + (j : Ordinal.{u}) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have g := h.2.2 _ hj (by omega)
      have sb : c (bot p + j) < ω + ρ + ω := by
        rcases e.subset ⟨_, hj, rfl⟩ with q | ⟨i', -, q⟩ | ⟨i', -, q⟩
        · exact hb q
        · rw [← q]; exact ((natCast_lt_omega0 i').trans_le le_self_add).trans_le le_self_add
        · rw [← q]; exact (add_lt_add_iff_left _).mpr (natCast_lt_omega0 i')
      obtain ⟨r, q⟩ := exists_add_of_le g
      obtain ⟨t, rfl⟩ := lt_omega0.mp ((add_lt_add_iff_left (ω + ρ)).mp (q ▸ sb))
      have low := cp_le h _ hj
      rw [lw2 (by omega), q, show bot p + j - bot p = j by omega] at low
      have jt : j ≤ t := by exact_mod_cast (add_le_add_iff_left _).mp low
      have tm := up t (by rw [← q]; exact e.subset ⟨_, hj, rfl⟩)
      obtain ⟨i, hi, ei⟩ := e.symm.subset (.inr (.inr ⟨j, jt.trans tm, rfl⟩) : ω + ρ + (j : Ordinal.{u}) ∈ S)
      have ib : bot p ≤ i := not_lt.mp fun l => by
        have := lw_low (ρ := ρ) hr l
        rw [← h.1 i l, ei] at this; exact absurd this (not_lt.mpr le_self_add)
      have ij : bot p + j ≤ i := not_lt.mp fun l => by
        have := ih (i - bot p) (by omega) (by omega)
        rw [show bot p + (i - bot p) = i by omega, ei] at this
        have : j = i - bot p := by exact_mod_cast add_left_cancel this
        omega
      rcases ij.eq_or_lt with rfl | l
      · exact ei
      · have := h.2.1 _ _ l hi
        rw [ei] at this
        exact absurd this (not_lt.mpr (by rw [q]; exact (add_le_add_iff_left _).mpr (by exact_mod_cast jt)))
  refine ⟨p, G, fun z hz => ?_⟩
  obtain ⟨i, hi, rfl⟩ := e.symm.subset (.inl hz : z ∈ S)
  refine ⟨i, hi, ?_⟩
  by_cases a : i < bot p
  · exact (h.1 i a).symm
  · have := key (i - bot p) (by omega)
    rw [show bot p + (i - bot p) = i by omega] at this
    rw [this, lw2 (not_lt.mp a)]

/-- Embeddings: the points below ω + ρ stay, the others stay above. -/
def Em (ρ : Ordinal.{u}) (A : Set Ordinal.{u}) (g : Ordinal.{u} → Ordinal.{u}) : Prop := StrictMonoOn g A ∧ (∀ x ∈ A, x < ω + ρ → g x = x) ∧ ∀ x ∈ A, ω + ρ ≤ x → ω + ρ ≤ g x

include hf hR in
theorem em_iff {A : Set Ordinal.{u}} {g : Ordinal.{u} → Ordinal.{u}} (hA : IsLowerSet A) : Em ρ A g ↔ ∀ p c, Gd R p → Cp ρ f p c → (∀ i < sz p, c i ∈ A) → Cp ρ f p (g ∘ c) := by
  constructor
  · rintro ⟨h1, h2, h3⟩ p c G h b
    have sb {i} (hi : i < bot p) : i < sz p := by unfold sz; omega
    refine ⟨fun i hi => ?_, fun i j l hj => h1 (b i (l.trans hj)) (b j hj) (h.2.1 i j l hj), fun i hi q => h3 _ (b i hi) (h.2.2 i hi q)⟩
    have e := h.1 i hi
    exact (h2 _ (b i (sb hi)) (by rw [e]; exact lw_low hr hi)).trans e
  · intro H
    have cover (F : Set Ordinal.{u}) (hF : F.Finite) (FA : F ⊆ A) : ∃ p c, Cp ρ f p c ∧ Cp ρ f p (g ∘ c) ∧ F ⊆ rng (sz p) c := by
      obtain ⟨p, c, G, hc, sub, bd, -⟩ := hull hr hf hR F hF
      exact ⟨p, c, hc, H p c G hc fun i hi => by obtain ⟨y, hy, l⟩ := bd i hi; exact hA l (FA hy), sub⟩
    refine ⟨fun a ha b hb l => ?_, fun x hx l => ?_, fun x hx l => ?_⟩
    · obtain ⟨p, c, hc, hc', sub⟩ := cover {a, b} (Set.toFinite _) (by rintro z (rfl | rfl) <;> assumption)
      obtain ⟨i, hi, rfl⟩ := sub (Or.inl rfl)
      obtain ⟨j, hj, rfl⟩ := sub (Or.inr rfl)
      refine hc'.2.1 i j ?_ hj
      by_contra q
      rcases (not_lt.mp q).eq_or_lt with rfl | q
      exacts [lt_irrefl _ l, lt_asymm l (hc.2.1 _ _ q hi)]
    · obtain ⟨p, c, hc, hc', sub⟩ := cover {x} (Set.finite_singleton _) (Set.singleton_subset_iff.mpr hx)
      obtain ⟨i, hi, rfl⟩ := sub rfl
      have a : i < bot p := not_le.mp fun q => absurd (hc.2.2 i hi q) (not_le.mpr l)
      exact (hc'.1 i a).trans (hc.1 i a).symm
    · obtain ⟨p, c, hc, hc', sub⟩ := cover {x} (Set.finite_singleton _) (Set.singleton_subset_iff.mpr hx)
      obtain ⟨i, hi, rfl⟩ := sub rfl
      refine hc'.2.2 i hi (not_lt.mp fun q => absurd l (not_le.mpr ?_))
      rw [hc.1 i q]; exact lw_low hr q

theorem embed {p : Pk} {c : ℕ → Ordinal.{u}} (h : Cp ρ f p c) : ∃ g, Em ρ (Iio (ω + ρ + ω)) g ∧ ∀ i < sz p, g (lw ρ f p i) = c i := by
  classical
  obtain ⟨B, hB⟩ := (rng_fin (sz p) c).bddAbove
  let B' := max B (ω + ρ)
  let g : Ordinal.{u} → Ordinal.{u} := fun z => if z < ω + ρ then z else if q : ∃ j, bot p + j < sz p ∧ ω + ρ + (j : Ordinal.{u}) = z then c (bot p + q.choose) else Order.succ B' + z
  have g0 {z} (hz : z < ω + ρ) : g z = z := if_pos hz
  have g1 {j : ℕ} (hj : bot p + j < sz p) : g (ω + ρ + (j : Ordinal.{u})) = c (bot p + j) := by
    have q : ∃ i : ℕ, bot p + i < sz p ∧ ω + ρ + (i : Ordinal.{u}) = ω + ρ + (j : Ordinal.{u}) := ⟨j, hj, rfl⟩
    have e : q.choose = j := by exact_mod_cast add_left_cancel q.choose_spec.2
    change (if _ then _ else dite _ _ _) = _
    rw [if_neg (not_lt.mpr le_self_add), dif_pos q, e]
  have g2 {j : ℕ} (hj : ¬ bot p + j < sz p) : g (ω + ρ + (j : Ordinal.{u})) = Order.succ B' + (ω + ρ + (j : Ordinal.{u})) := by
    change (if _ then _ else dite _ _ _) = _
    rw [if_neg (not_lt.mpr le_self_add), dif_neg]
    rintro ⟨i, hi, e⟩
    obtain rfl : i = j := by exact_mod_cast add_left_cancel e
    exact hj hi
  have nat {z} (hz : z ∈ Iio (ω + ρ + ω)) (l : ω + ρ ≤ z) : ∃ j : ℕ, z = ω + ρ + (j : Ordinal.{u}) := by
    obtain ⟨r, rfl⟩ := exists_add_of_le l
    obtain ⟨j, rfl⟩ := lt_omega0.mp ((add_lt_add_iff_left _).mp hz)
    exact ⟨j, rfl⟩
  have ge {z} (hz : z ∈ Iio (ω + ρ + ω)) (l : ω + ρ ≤ z) : ω + ρ ≤ g z := by
    obtain ⟨j, rfl⟩ := nat hz l
    by_cases hj : bot p + j < sz p
    · rw [g1 hj]; exact h.2.2 _ hj (by omega)
    · rw [g2 hj]; exact ((le_max_right B (ω + ρ)).trans (Order.le_succ _)).trans le_self_add
  refine ⟨g, ⟨fun a ha b hb l => ?_, fun x _ l => g0 l, fun x hx l => ge hx l⟩, fun i hi => ?_⟩
  · rcases lt_or_ge b (ω + ρ) with q | q
    · rw [g0 q, g0 (l.trans q)]; exact l
    rcases lt_or_ge a (ω + ρ) with r | r
    · rw [g0 r]; exact r.trans_le (ge hb q)
    obtain ⟨i, rfl⟩ := nat ha r
    obtain ⟨j, rfl⟩ := nat hb q
    have ij : i < j := by exact_mod_cast (add_lt_add_iff_left _).mp l
    by_cases hj : bot p + j < sz p
    · rw [g1 hj, g1 (by omega)]; exact h.2.1 _ _ (by omega) hj
    · rw [g2 hj]
      by_cases hi : bot p + i < sz p
      · rw [g1 hi]; exact (Order.lt_succ_of_le ((hB ⟨_, hi, rfl⟩).trans (le_max_left _ _))).trans_le le_self_add
      · rw [g2 hi]; exact (add_lt_add_iff_left _).mpr l
  · by_cases a : i < bot p
    · rw [g0 (lw_low hr a), h.1 i a]
    · rw [lw2 (not_lt.mp a), g1 (by omega)]; congr 1; omega

include hf in
theorem uniq {p p' : Pk} (l : sz p = sz p') (h : ∀ i < sz p, lw ρ f p i = lw ρ f p' i) : p = p' := by
  have key {p p' : Pk} (l : sz p = sz p') (h : ∀ i < sz p, lw ρ f p i = lw ρ f p' i) : p.1 ≤ p'.1 ∧ bot p ≤ bot p' := by
    constructor
    · by_contra q
      have a : p'.1 < p.1 := not_le.mp q
      have hs : p'.1 < sz p := by unfold sz bot; omega
      have e := h _ hs
      rw [lw0 a] at e
      by_cases b : p'.1 < bot p'
      · rw [lw1 (lt_irrefl _) b] at e; exact (nat_l _ _).ne e
      · rw [lw2 (not_lt.mp b)] at e; exact (((natCast_lt_omega0 _).trans_le le_self_add).trans_le le_self_add).ne e
    · by_contra q
      have a : bot p' < bot p := not_le.mp q
      have e := h (bot p') (by unfold sz; omega)
      rw [lw2 (p := p') le_rfl] at e
      have := lw_low (ρ := ρ) hr a
      rw [e] at this; exact absurd this (not_lt.mpr le_self_add)
  obtain ⟨a, b⟩ := key l h
  obtain ⟨a', b'⟩ := key l.symm fun i hi => (h i (l ▸ hi)).symm
  have e1 := le_antisymm a a'
  have e2 := le_antisymm b b'
  obtain ⟨m, L, n⟩ := p; obtain ⟨m', L', n'⟩ := p'
  obtain rfl : m = m' := e1
  have len : L.length = L'.length := by simp only [bot] at e2; omega
  obtain rfl : n = n' := by simp only [sz] at l; omega
  obtain rfl : L = L' := List.ext_getElem len fun i h1 h2 => by
    have hb : m + i < bot (m, L, n) := by simp only [bot]; omega
    have hb' : m + i < bot (m, L', n) := by simp only [bot]; omega
    have e := h (m + i) (by unfold sz; omega)
    rw [lw1 (by simp) hb, lw1 (by simp) hb'] at e
    have := hf (add_left_cancel e)
    simpa [h1, h2] using this
  rfl

omit hr in
theorem fews (n : ℕ) : {p : Pk | Gd R p ∧ sz p = n}.Finite := by
  have L : {l : List ℕ | l.length ≤ n ∧ ∀ a ∈ l, a ≤ n}.Finite := by
    refine ((List.finite_length_le (Fin (n+1)) n).image fun l => l.map Fin.val).subset ?_
    rintro l ⟨h, k⟩
    refine ⟨l.pmap (fun a h => ⟨a, Nat.lt_succ_of_le h⟩) k, by simpa using h, ?_⟩
    simp [List.map_pmap]
  refine ((Set.finite_Iic n).prod (L.prod (Set.finite_Iic n))).subset ?_
  rintro ⟨m, l, k⟩ ⟨G, e⟩
  simp only [sz, bot] at e
  refine ⟨show m ≤ n by omega, ⟨show l.length ≤ n by omega, fun a ha => ?_⟩, show k ≤ n by omega⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp ha
  have := G.1 s hs
  rw [List.getD_eq_getElem _ _ hs] at this
  have : l[s] < m := this
  omega
end

open Classical in
@[implicit_reducible] noncomputable def code (pR : Primrec₂ R) : Primcodable {p : Pk // Gd R p} := Primcodable.subtype (gd_primrec pR)
open Classical in
theorem val_primrec (pR : Primrec₂ R) : letI := code pR; Primrec (Subtype.val : {p : Pk // Gd R p} → Pk) := Primrec.subtype_val (hp := gd_primrec pR)

/-- **A calculus with constants.** -/
noncomputable def cal (pR : Primrec₂ R) (hr : Set.range f = Iio ρ) (hf : Function.Injective f) (hR : ∀ a b, R a b = true ↔ f a < f b) : Cal.{u} (ω + ρ + ω) where
  Pat := {p : Pk // Gd R p}
  code := code pR
  size p := sz p.1
  size_prim := letI := code pR; sz_primrec.comp (val_primrec pR)
  few n := Set.Finite.of_finite_image ((fews (R := R) n).subset (by rintro _ ⟨p, h, rfl⟩; exact ⟨p.2, h⟩)) Subtype.val_injective.injOn
  Copy p c := Cp ρ f p.1 c
  congr {p c c'} h e := by
    have sb {i} (hi : i < bot p.1) : i < sz p.1 := by unfold sz; omega
    exact ⟨fun i hi => (e i (sb hi)).symm.trans (h.1 i hi), fun i j l hj => by rw [← e i (l.trans hj), ← e j hj]; exact h.2.1 i j l hj, fun i hi q => by rw [← e i hi]; exact h.2.2 i hi q⟩
  mono h _ _ l hj := h.2.1 _ _ l hj
  low p := lw ρ f p.1
  low_copy p := ⟨fun _ _ => rfl, lw_inc hr hR p.2, fun i _ q => by rw [lw2 q]; exact le_self_add⟩
  low_le h := cp_le h
  low_lt p i _ := by
    by_cases a : i < bot p.1
    · exact (lw_low hr a).trans_le le_self_add
    · rw [lw2 (not_lt.mp a)]; exact (add_lt_add_iff_left _).mpr (natCast_lt_omega0 _)
  lt q q' := ltN R (nm q.1.1 q.2) (nm q'.1.1 q'.2)
  lt_prim := by
    letI := code pR
    exact Primrec₂.mk ((ltN_primrec pR).comp (nm_primrec.comp ((val_primrec pR).comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
      (nm_primrec.comp ((val_primrec pR).comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)))
  lt_iff q q' _ _ := by
    have b (p : Pk) (i : ℕ) : (nm p i).1 ≤ 2 := by unfold nm; split_ifs <;> simp
    exact ltN_iff hr hR (b _ _) (b _ _)
  hull F hF := by
    obtain ⟨p, c, G, h1, h2, h3, h4⟩ := hull hr hf hR F hF
    exact ⟨⟨p, G⟩, c, h1, h2, h3, fun D' c' h => h4 D'.1 c' D'.2 h⟩
  joint F hF h := by
    obtain ⟨p, G, k⟩ := joint hr hf hR F hF h; exact ⟨⟨p, G⟩, k⟩
  Emb := Em ρ
  emb_iff hA := (em_iff hr hf hR hA).trans ⟨fun H D c => H D.1 c D.2, fun H p c G => H ⟨p, G⟩ c⟩
  embed h := embed hr h
  uniq l h := Subtype.ext (uniq hr hf l h)

end Cst

/-- **The interface does not bound the ceiling.** Let a program compare f k and f l, where f enumerates the ordinals below ρ without repetition. Then some calculus of closed sets has the ceiling ω + ρ + ω: its
level passes the five parts, has `Few`, and exactly the ordinals below ω + ρ + ω have names. All of them below ω + ρ are fixed by all embeddings. -/
theorem any_ceiling {ρ : Ordinal.{u}} {f : ℕ → Ordinal.{u}} {R : ℕ → ℕ → Bool} (pR : Primrec₂ R) (hr : Set.range f = Iio ρ) (hf : Function.Injective f) (hR : ∀ a b, R a b = true ↔ f a < f b) :
    ∃ C : Cal.{u} (ω + ρ + ω), C.level.Passes ∧ C.level.Few ∧ (∀ z, (∃ D, z ∈ rng (C.size D) (C.low D)) ↔ z < ω + ρ + ω) ∧
      ∀ A g, IsLowerSet A → C.Emb A g → ∀ x ∈ A, x < ω + ρ → g x = x :=
  ⟨Cst.cal pR hr hf hR, Cal.passes _, Cal.few_level _, Cal.names _, fun _ _ _ h => h.2.1⟩

/-- So a calculus with a ceiling above ε₀ exists as soon as a program compares an enumeration of the ordinals below ε₀: then `lift` goes on above ε₀. -/
theorem above_eps {f : ℕ → Ordinal.{u}} {R : ℕ → ℕ → Bool} (pR : Primrec₂ R) (hr : Set.range f = Iio ε₀) (hf : Function.Injective f) (hR : ∀ a b, R a b = true ↔ f a < f b) :
    ∃ γ : Ordinal.{u}, ε₀ < γ ∧ Nonempty (Cal.{u} γ) ∧ Nonempty (Cal.{u} (ω ^ γ)) ∧ γ < ω ^ γ := by
  have l : ε₀ < ω + ε₀ + ω := lt_of_le_of_lt le_add_self (lt_add_of_pos_right _ omega0_pos)
  have C := Cst.cal pR hr hf hR
  refine ⟨_, l, ⟨C⟩, ⟨lift C⟩, ?_⟩
  have e : ω + ε₀ = (ε₀ : Ordinal.{u}) := by
    have : (ω : Ordinal.{u}) ^ (ε₀ : Ordinal.{u}) = ε₀ := omega0_opow_epsilon 0
    have h : ω * (ε₀ : Ordinal.{u}) = ε₀ := by
      conv_lhs => rw [← this, ← opow_one_add, one_add_of_omega0_le (omega0_lt_epsilon 0).le]
      exact this
    refine le_antisymm ?_ le_add_self
    calc ω + ε₀ ≤ ω + ω * ε₀ := by rw [h]
      _ = ω * (1 + ε₀) := by rw [mul_add, mul_one]
      _ = ε₀ := by rw [one_add_of_omega0_le (omega0_lt_epsilon 0).le, h]
  rw [e]
  have p : (ω : Ordinal.{u}) ^ (ε₀ : Ordinal.{u}) = ε₀ := omega0_opow_epsilon 0
  have h1 : ω ^ (ε₀ + 1 : Ordinal.{u}) ≤ ω ^ (ε₀ + ω : Ordinal.{u}) := opow_le_opow_right omega0_pos ((add_le_add_iff_left _).mpr one_lt_omega0.le)
  refine lt_of_lt_of_le ?_ h1
  refine isPrincipal_add_omega0_opow _ ?_ ?_
  · conv_lhs => rw [← p]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_of_pos_right _ one_pos)
  · exact ((omega0_lt_epsilon 0).trans_eq p.symm).trans ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_of_pos_right _ one_pos))

end LogicUnity.CrossRepo.MainBenchElf
