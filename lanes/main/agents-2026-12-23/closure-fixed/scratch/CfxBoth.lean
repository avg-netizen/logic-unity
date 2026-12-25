import CfxDef

/-!
# The level of the sets that are closed in both ways

`mrb`: the worlds are all ordinals. The patterns are the patterns of `mrp` with one mark. The copies are the copies of the pattern that begin with 0 or a limit; the mark says whether one of the
points is a successor, that is, whether the least steps are steps by 1. The embeddings are the embeddings of `mrp` that keep and reflect "0 or a limit" (`EmbB`).

* `mrb_passes`: **the five parts of the test, for all ordinals.** `mrb_few`: finitely many kinds for each size.
* `mrb_rep`: **the representation theorem.** The copies are exactly the finite sets that are closed under `Stop` and under `Fixed`; two of them are copies of one pattern iff they are isomorphic for
  `Easier`, `Tight` and `Fixed`; each pattern occurs in each α ≥ ω^ω.
-/

namespace LogicUnity.CrossRepo.MainBenchCfx
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (plc pl plc_succ pl_dl cast_strict leB leB_iff leB_primrec sm_app sm_val)
open LogicUnity.CrossRepo.MainBench (Level Lang computablePred_of)

set_option autoImplicit false

universe u v

variable {α β : Ordinal.{u}}

/-! ### Marks -/

/-- Pattern with a mark. -/
abbrev Dbt := Dat × Bool

/-- A mark needs a step. -/
def GoodB (D : Dbt) : Prop := Good D.1 ∧ (D.2 = true → 1 < D.1.1)

/-- **Copies**: copies of the pattern that begin with 0 or a limit; the mark says whether there is a successor. -/
def CopyB (D : Dbt) (x : Fin D.1.1 → Iio α) : Prop := Copy D.1 x ∧ (∀ h : 0 < D.1.1, Lz (x ⟨0, h⟩ : Ordinal.{u})) ∧ (D.2 = true ↔ ∃ i, ¬ Lz (x i : Ordinal.{u}))

theorem not_lz_succ (a : Ordinal.{u}) : ¬ Lz (a + ω ^ (0 : Ordinal.{u})) := fun h => absurd (h a 1 (by simp)) one_ne_zero

theorem lz_step_iff (a ε : Ordinal.{u}) : Lz (a + ω ^ ε) ↔ ε ≠ 0 := ⟨fun h e => not_lz_succ a (e ▸ h), lz_pow a⟩

/-- The mark in terms of the exponents. -/
theorem mark_iff {n : ℕ} {x : Fin n → Iio α} {ε : ℕ → Ordinal.{u}} (H : Steps x ε) (h0 : ∀ h : 0 < n, Lz (x ⟨0, h⟩ : Ordinal.{u})) :
    (∃ i, ¬ Lz (x i : Ordinal.{u})) ↔ ∃ s < n - 1, ε s = 0 := by
  constructor
  · rintro ⟨⟨_ | i, hi⟩, k⟩
    · exact absurd (h0 hi) k
    · rw [H i hi, lz_step_iff, not_not] at k; exact ⟨i, by omega, k⟩
  · rintro ⟨s, hs, k⟩
    exact ⟨⟨s+1, by omega⟩, by rw [H s (by omega), lz_step_iff, not_not]; exact k⟩

/-- The least exponents: numbered from 0 if there is a mark, from 1 if not. -/
noncomputable def expo (D : Dbt) : List ℕ := bif D.2 then rankOf D.1 else (rankOf D.1).map Nat.succ

theorem expo_length {D : Dbt} (g : GoodB D) : (expo D).length = D.1.1 - 1 := by
  have := (rankOf_spec g.1).1
  unfold expo; cases D.2 <;> simpa using this

theorem expo_get {D : Dbt} (g : GoodB D) {t : ℕ} (ht : t < D.1.1 - 1) : (expo D).getD t 0 = (rankOf D.1).getD t 0 + (bif D.2 then 0 else 1) := by
  have := (rankOf_spec g.1).1
  unfold expo
  cases D.2 with
  | true => rfl
  | false =>
    simp only [cond_false]
    rw [List.getD_eq_getElem _ _ (by simpa [this] using ht), List.getD_eq_getElem _ _ (by omega), List.getElem_map]

theorem rank_zero {D : Dat} {e : List ℕ} (r : Rank D e) (h : 1 < D.1) : ∃ s < D.1 - 1, e.getD s 0 = 0 := by
  have : ∀ m, ∀ t < D.1 - 1, e.getD t 0 = m → ∃ s < D.1 - 1, e.getD s 0 = 0 := by
    intro m
    induction m with
    | zero => exact fun t ht q => ⟨t, ht, q⟩
    | succ m ih =>
      intro t ht q
      rcases r.2.2 t ht with z | ⟨s, hs, k⟩
      exacts [⟨t, ht, z⟩, ih s hs (by omega)]
  exact this _ 0 (by omega) rfl

/-- **The copies by exponents.** -/
theorem copyB_iff {D : Dbt} (g : GoodB D) (x : Fin D.1.1 → Iio α) : CopyB D x ↔ (∀ h : 0 < D.1.1, Lz (x ⟨0, h⟩ : Ordinal.{u})) ∧
    ∃ ε : ℕ → Ordinal.{u}, Steps x ε ∧ (∀ s < D.1.1 - 1, ∀ t < D.1.1 - 1, (ε s ≤ ε t ↔ Stp D.1 s t)) ∧ (D.2 = true ↔ ∃ s < D.1.1 - 1, ε s = 0) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨ε, H, K⟩ := (copy_iff g.1 x).mp h1
    exact ⟨h2, ε, H, K, h3.trans (mark_iff H h2)⟩
  · rintro ⟨h2, ε, H, K, h3⟩
    exact ⟨(copy_iff g.1 x).mpr ⟨ε, H, K⟩, h2, h3.trans (mark_iff H h2).symm⟩

/-- The numbers are the least possible exponents. -/
theorem expo_le {D : Dbt} (g : GoodB D) {ε : ℕ → Ordinal.{u}} (K : ∀ s < D.1.1 - 1, ∀ t < D.1.1 - 1, (ε s ≤ ε t ↔ Stp D.1 s t))
    (M : D.2 = true ↔ ∃ s < D.1.1 - 1, ε s = 0) {t : ℕ} (ht : t < D.1.1 - 1) : ((expo D).getD t 0 : Ordinal.{u}) ≤ ε t := by
  rw [expo_get g ht]
  cases m : D.2 with
  | true => simpa using (rankOf_spec g.1).least K t ht
  | false =>
    have pos (s : ℕ) (hs : s < D.1.1 - 1) : 1 + (ε s - 1) = ε s := Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr fun q => by
      have := M.mpr ⟨s, hs, q⟩; rw [m] at this; exact absurd this (by decide))
    have := (rankOf_spec g.1).least (ε := fun s => ε s - 1) (fun s hs t ht => by
      rw [← K s hs t ht, ← add_le_add_iff_left (1 : Ordinal.{u}), pos s hs, pos t ht]) t ht
    rw [← pos t ht, cond_false, add_comm, Nat.cast_add, Nat.cast_one]
    exact add_le_add_right this _

/-- The least places are a copy where they have room. -/
theorem expo_copy {D : Dbt} (g : GoodB D) (b : ∀ i : Fin D.1.1, pl.{u} (expo D) i < α) : CopyB D fun i : Fin D.1.1 => (⟨pl (expo D) i, b i⟩ : Iio α) := by
  refine (copyB_iff g _).mpr ⟨fun h => ?_, fun s => ((expo D).getD s 0 : Ordinal.{u}), fun i hi => plc_succ _ _ (by rw [expo_length g]; omega), fun s hs t ht => ?_, ?_⟩
  · have : pl.{u} (expo D) 0 = 0 := rfl
    change Lz (pl.{u} (expo D) 0); rw [this]; exact lz_zero
  · rw [Nat.cast_le, expo_get g hs, expo_get g ht, Nat.add_le_add_iff_right]; exact (rankOf_spec g.1).2.1 s hs t ht
  · constructor
    · intro m
      obtain ⟨s, hs, k⟩ := rank_zero (rankOf_spec g.1) (g.2 m)
      exact ⟨s, hs, by change (((expo D).getD s 0 : ℕ) : Ordinal.{u}) = 0; rw [expo_get g hs, k, m]; simp⟩
    · rintro ⟨s, hs, k⟩
      have k : (((expo D).getD s 0 : ℕ) : Ordinal.{u}) = 0 := k
      rw [Nat.cast_eq_zero, expo_get g hs] at k
      by_contra m
      rw [Bool.not_eq_true] at m
      rw [m] at k; simp at k

/-- **The least copy.** -/
theorem copyB_least {D : Dbt} (g : GoodB D) {x : Fin D.1.1 → Iio α} (h : CopyB D x) :
    ∃ b : ∀ i : Fin D.1.1, pl (expo D) i < α, CopyB D (fun i : Fin D.1.1 => (⟨pl (expo D) i, b i⟩ : Iio α)) ∧ ∀ i : Fin D.1.1, (⟨pl (expo D) i, b i⟩ : Iio α) ≤ x i := by
  obtain ⟨-, ε, H, K, M⟩ := (copyB_iff g x).mp h
  have le : ∀ i (hi : i < D.1.1), pl.{u} (expo D) i ≤ x ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => intro _; exact zero_le
    | succ i ih =>
      intro hi
      rw [pl, plc_succ _ _ (by rw [expo_length g]; omega), H i hi]
      exact add_le_add (ih (by omega)) ((opow_le_opow_iff_right one_lt_omega0).mpr (expo_le g K M (by omega)))
  have b : ∀ i : Fin D.1.1, pl.{u} (expo D) i < α := fun i => (le i i.2).trans_lt (x i).2
  exact ⟨b, expo_copy g b, fun i => le i i.2⟩

theorem occursB_iff {D : Dbt} (g : GoodB D) : (∃ x : Fin D.1.1 → Iio α, CopyB D x) ↔ ∀ i < D.1.1, pl.{u} (expo D) i < α := by
  constructor
  · rintro ⟨x, h⟩ i hi
    obtain ⟨b, -⟩ := copyB_least g h; exact b ⟨i, hi⟩
  · exact fun b => ⟨_, expo_copy g fun i => b i i.2⟩

/-! ### Every finite closed set is a copy -/

open Classical in
/-- The facts of a tuple, as a pattern with a mark. -/
noncomputable def diagB {n : ℕ} (x : Fin n → Iio α) : Dbt := (diag x, decide (∃ i, ¬ Lz (x i : Ordinal.{u})))

open Classical in
theorem diagB_copy {n : ℕ} {x : Fin n → Iio α} (hx : StrictMono x) (c : ClB (Set.range x)) : GoodB (diagB x) ∧ CopyB (diagB x) x := by
  obtain ⟨g, h⟩ := diag_copy hx c.1
  have z := (clF_tuple hx c.1).mp c.2
  refine ⟨⟨g, fun m => ?_⟩, h, z, decide_eq_true_iff⟩
  obtain ⟨⟨i, hi⟩, k⟩ := decide_eq_true_iff.mp m
  change 1 < n
  rcases i with _ | i
  · exact absurd (z hi) k
  · omega

theorem copyB_cl {D : Dbt} (g : GoodB D) {x : Fin D.1.1 → Iio α} (h : CopyB D x) : ClB (Set.range x) :=
  ⟨copy_cl g.1 h.1, (clF_tuple h.1.1 (copy_cl g.1 h.1)).mpr h.2.1⟩

/-- Every finite set lies in a copy. -/
theorem exists_copyB {F : Set (Iio α)} (h : F.Finite) : ∃ (D : Dbt) (c : Fin D.1.1 → Iio α), GoodB D ∧ CopyB D c ∧ F ⊆ Set.range c := by
  obtain ⟨S, hS, cS, FS, -⟩ := clB_hull F h
  obtain ⟨n, x, hx, rfl⟩ := exists_tuple hS
  exact ⟨diagB x, x, (diagB_copy hx cS).1, (diagB_copy hx cS).2, FS⟩

/-! ### Embeddings -/

/-- **The embeddings**: those of `mrp` that keep and reflect "0 or a limit". -/
def EmbB (g : Iio α → Iio β) : Prop := Scales g ∧ ∀ x, Lz (g x : Ordinal.{u}) ↔ Lz (x : Ordinal.{u})

/-- Exponent 0 stays, the first point stays 0 or a limit: this is enough. -/
theorem embB_of {g : Iio α → Iio β} {h : Ordinal.{u} → Ordinal.{u}} (h1 : StrictMonoOn h {ε | ω ^ ε < α})
    (h2 : ∀ (x : Iio α) (ε : Ordinal.{u}) (H : (x : Ordinal.{u}) + ω ^ ε < α), (g ⟨x + ω ^ ε, H⟩ : Ordinal.{u}) = g x + ω ^ h ε)
    (z : ∀ a : 0 < α, Lz (g ⟨0, a⟩ : Ordinal.{u})) (h0 : 1 < α → h 0 = 0) : EmbB g := by
  refine ⟨⟨h, h1, h2⟩, fun x => ?_⟩
  obtain ⟨D, c, G, hc, sub⟩ := exists_copyB (Set.toFinite ({x, ⟨0, show (0 : Ordinal.{u}) < α from lt_of_le_of_lt zero_le x.2⟩} : Set (Iio α)))
  obtain ⟨⟨i, hi⟩, rfl⟩ := sub (Or.inl rfl)
  obtain ⟨⟨j, hj⟩, ej⟩ := sub (Or.inr rfl)
  obtain ⟨l0, ε, H, -, -⟩ := (copyB_iff G c).mp hc
  rcases i with _ | i
  · have : c ⟨0, hi⟩ = ⟨0, show (0 : Ordinal.{u}) < α from lt_of_le_of_lt zero_le (c ⟨0, hi⟩).2⟩ := le_antisymm (ej ▸ hc.1.1.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j))) (Subtype.mk_le_mk.mpr zero_le)
    exact iff_of_true (by rw [this]; exact z _) (l0 hi)
  · have q := H i hi
    have r : (c ⟨i, by omega⟩ : Ordinal.{u}) + ω ^ ε i < α := q ▸ (c _).2
    have e : c ⟨i+1, hi⟩ = ⟨c ⟨i, by omega⟩ + ω ^ ε i, r⟩ := Subtype.ext q
    have small := step_small r
    have one : (1 : Ordinal.{u}) < α ∨ ε i = 0 ∧ ¬ 1 < α := by
      by_cases a : (1 : Ordinal.{u}) < α
      · exact .inl a
      · exact absurd ((Order.one_le_iff_pos.mpr (pw_pos (ε i))).trans_lt small) a
    have one : (1 : Ordinal.{u}) < α := one.resolve_right fun k => k.2 ((Order.one_le_iff_pos.mpr (pw_pos (ε i))).trans_lt small)
    rw [e, h2, lz_step_iff, lz_step_iff]
    refine not_congr ⟨fun k => ?_, fun k => by rw [k]; exact h0 one⟩
    by_contra p
    have := h1 (show (0 : Ordinal.{u}) ∈ {ε | ω ^ ε < α} by simpa using one) small (pos_iff_ne_zero.mpr p)
    rw [k] at this
    exact absurd this (not_lt.mpr zero_le)

theorem embB_copy {g : Iio α → Iio β} (hg : EmbB g) {D : Dbt} (G : GoodB D) {c : Fin D.1.1 → Iio α} (hc : CopyB D c) : CopyB D (g ∘ c) :=
  ⟨scales_copy hg.1 G.1 hc.1, fun h => (hg.2 _).mpr (hc.2.1 h), hc.2.2.trans (exists_congr fun i => not_congr (hg.2 (c i)).symm)⟩

/-- **Recovery**: the maps that take copies to copies are the embeddings. -/
theorem embB_iff (g : Iio α → Iio β) : EmbB g ↔ ∀ D, GoodB D → ∀ c : Fin D.1.1 → Iio α, CopyB D c → CopyB D (g ∘ c) := by
  refine ⟨fun hg D G c hc => embB_copy hg G hc, fun H => ?_⟩
  have S : Scales g := (scales_iff g).mpr fun D G c hc => by
    obtain ⟨E, y, hE, hy, sub⟩ := exists_copyB (Set.finite_range c)
    choose s hs using fun i => sub ⟨i, rfl⟩
    have e : c = y ∘ s := funext fun i => (hs i).symm
    have := copy_same hy.1 (H E hE y hy).1 s (e ▸ hc)
    rw [e]; exact this
  obtain ⟨h, h1, h2⟩ := S
  refine embB_of h1 h2 (fun a => ?_) fun a => ?_
  · obtain ⟨E, y, hE, hy, sub⟩ := exists_copyB (Set.toFinite ({⟨0, a⟩} : Set (Iio α)))
    obtain ⟨⟨j, hj⟩, ej⟩ := sub rfl
    have : y ⟨0, by omega⟩ = ⟨0, a⟩ := le_antisymm (ej ▸ hy.1.1.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j))) (Subtype.mk_le_mk.mpr zero_le)
    have k := (H E hE y hy).2.1 (by omega)
    rwa [Function.comp, this] at k
  · obtain ⟨E, y, hE, hy, sub⟩ := exists_copyB (Set.toFinite ({⟨1, a⟩} : Set (Iio α)))
    obtain ⟨j, ej⟩ := sub rfl
    have m : ∃ i, ¬ Lz (y i : Ordinal.{u}) := ⟨j, by rw [ej]; simpa using not_lz_succ.{u} 0⟩
    obtain ⟨i, k⟩ := (H E hE y hy).2.2.mp (hy.2.2.mpr m)
    obtain ⟨l0, ε, hs, -, -⟩ := (copyB_iff hE y).mp hy
    rcases i with ⟨_ | i, hi⟩
    · exact absurd ((H E hE y hy).2.1 hi) k
    · have q := hs i hi
      have r : (y ⟨i, by omega⟩ : Ordinal.{u}) + ω ^ ε i < α := q ▸ (y _).2
      have e : y ⟨i+1, hi⟩ = ⟨y ⟨i, by omega⟩ + ω ^ ε i, r⟩ := Subtype.ext q
      rw [Function.comp, e, h2, lz_step_iff, not_not] at k
      by_contra p
      have ne : ε i ≠ 0 := fun z => p (by rwa [z] at k)
      have := h1 (show (0 : Ordinal.{u}) ∈ {ε | ω ^ ε < α} by simpa using a) (step_small r) (pos_iff_ne_zero.mpr ne)
      rw [k] at this
      exact absurd this (not_lt.mpr zero_le)

/-! ### The level -/

theorem goodB_primrec : PrimrecPred GoodB :=
  (good_primrec.comp Primrec.fst).and (pr_imp (Primrec.eq.comp Primrec.snd (Primrec.const true)) (pr_lt (Primrec.const 1) (Primrec.fst.comp Primrec.fst)))

theorem expo_primrec : Primrec expo :=
  Primrec.cond Primrec.snd (rankOf_primrec.comp Primrec.fst) (Primrec.list_map (rankOf_primrec.comp Primrec.fst) (Primrec.succ.comp Primrec.snd).to₂)

open Classical in
/-- The codes of the patterns. -/
@[implicit_reducible] noncomputable def goodCodeB : Primcodable {D : Dbt // GoodB D} := Primcodable.subtype goodB_primrec

open Classical in
theorem gvalB_primrec : letI := goodCodeB; Primrec (Subtype.val : {D : Dbt // GoodB D} → Dbt) := Primrec.subtype_val (hp := goodB_primrec)

/-- **The calculus of the finite sets that are closed in both ways.** -/
noncomputable def mrb : Level.{u+1, u+1} where
  Pat := {D : Dbt // GoodB D}
  code := goodCodeB
  size D := D.1.1.1
  size_comp := letI := goodCodeB; (Primrec.fst.comp (Primrec.fst.comp gvalB_primrec)).to_comp
  World := Ordinal.{u}
  Pt α := Iio α
  Copy D _ x := CopyB D.1 x
  Emb _ _ g := EmbB g

theorem mrb_least (D : mrb.{u}.Pat) (α : Ordinal.{u}) (o : mrb.Occurs D α) : ∃ c, mrb.LeastCopy D α c ∧ ∀ i, (c i).1 = pl (expo D.1) i.val := by
  obtain ⟨x, h⟩ := o
  obtain ⟨b, h1, -⟩ := copyB_least D.2 h
  refine ⟨fun i => ⟨pl (expo D.1) i.val, b i⟩, ⟨h1, fun d hd i => ?_⟩, fun _ => rfl⟩
  obtain ⟨_, _, h3⟩ := copyB_least D.2 hd
  exact h3 i

theorem mrb_uniform : mrb.{u}.Uniform := by
  letI := goodCodeB
  refine ⟨fun p => leB ((expo p.1.1.1).take p.1.2) ((expo p.2.1.1).take p.2.2), ?_, fun w D D' o o' => ?_⟩
  · have v {f : (mrb.{u}.Pat × ℕ) × (mrb.{u}.Pat × ℕ) → mrb.{u}.Pat × ℕ} (hf : Primrec f) : Primrec fun p => (expo (f p).1.1).take (f p).2 :=
      Primrec.list_take.comp (Primrec.snd.comp hf) (expo_primrec.comp (gvalB_primrec.comp (Primrec.fst.comp hf)))
    exact (leB_primrec.comp (v Primrec.fst) (v Primrec.snd)).to_comp
  · obtain ⟨c, hc, ec⟩ := mrb_least D w o
    obtain ⟨d, hd, ed⟩ := mrb_least D' w o'
    refine ⟨c, d, hc, hd, fun i j => ?_⟩
    change _ ↔ (c i).1 ≤ (d j).1
    rw [ec, ed]
    exact leB_iff cast_strict _ _

/-- Every pattern occurs in every world α ≥ ω^ω. -/
theorem mrb_large (α : Ordinal.{u}) (D : mrb.{u}.Pat) (h : ω ^ (ω : Ordinal.{u}) ≤ α) : mrb.Occurs D α :=
  (occursB_iff D.2).mpr fun i _ => (pl_dl _ i).trans_le h

/-- In every world it is decidable which patterns occur. -/
theorem mrb_occ (α : Ordinal.{u}) : mrb.{u}.Occ α := by
  classical
  letI := goodCodeB
  by_cases h : ω ^ (ω : Ordinal.{u}) ≤ α
  · exact computablePred_of (Computable.const true) fun D => iff_of_true rfl (mrb_large α D h)
  · obtain ⟨A, hA⟩ := MainMeasCalc.exists_val α (not_le.mp h)
    rw [← sm_val] at hA
    have R : PrimrecPred fun D : Dbt => ∀ i < D.1.1, leB ((expo D).take i ++ [0]) A = true :=
      pr_all_lt (P := fun (D : Dbt) i => leB ((expo D).take i ++ [0]) A = true) (Primrec.fst.comp Primrec.fst) (Primrec.eq.comp (leB_primrec.comp (Primrec.list_append.comp
        (Primrec.list_take.comp Primrec.snd (expo_primrec.comp Primrec.fst)) (Primrec.const [0])) (Primrec.const A)) (Primrec.const true))
    obtain ⟨_, k⟩ := R
    refine computablePred_of (k.comp gvalB_primrec).to_comp fun D => decide_eq_true_iff.trans (Iff.trans ?_ (occursB_iff D.2).symm)
    refine forall₂_congr fun i _ => ?_
    rw [leB_iff cast_strict.{u}, sm_app, hA]
    simp [sm, plc, ← Order.succ_eq_add_one]

/-- **The level of the sets closed in both ways passes the five parts of the test, for all ordinals.** -/
theorem mrb_passes : mrb.{u}.Passes :=
  Level.passes_of mrb_occ mrb_uniform fun _ _ g =>
    ⟨fun H => (embB_iff g).mpr fun D G c hc => H ⟨D, G⟩ c hc, fun H D _ hc => embB_copy H D.2 hc⟩

/-- The mark in terms of `Fixed`. -/
theorem mark_fixed {n : ℕ} {x : Fin n → Iio α} (hx : StrictMono x) (c : ClB (Set.range x)) :
    (∃ i, ¬ Lz (x i : Ordinal.{u})) ↔ ∃ i j, j < i ∧ Fixed (x i) (x j) := by
  constructor
  · rintro ⟨i, k⟩
    unfold Lz at k; push Not at k
    obtain ⟨z, m, e, hm⟩ := k
    have hz : z < α := (e ▸ le_self_add : z ≤ x i).trans_lt (x i).2
    obtain ⟨j, hj⟩ := c.2 _ ⟨i, rfl⟩ ⟨z, hz⟩ (fixed_iff.mpr ⟨m, e⟩)
    refine ⟨i, j, hx.lt_iff_lt.mp ?_, hj ▸ fixed_iff.mpr ⟨m, e⟩⟩
    rw [hj]
    refine Subtype.mk_lt_mk.mpr ?_
    rw [← e]; exact lt_add_of_pos_right _ (by exact_mod_cast Nat.pos_of_ne_zero hm)
  · rintro ⟨i, j, l, f⟩
    refine ⟨i, fun k => ?_⟩
    obtain ⟨m, e⟩ := fixed_iff.mp f
    have := k _ m e; subst this
    exact (hx l).ne (Subtype.ext (by simpa using e))

/-- Finitely many kinds for each size: a finite language, order, `Easier`, `Tight` and `Fixed`. -/
theorem mrb_few : mrb.{u}.Few := by
  intro n
  refine ((mrp_few.{u} n).image2 (fun C (b : Bool) => fun w : Ordinal.{u} => {c : Fin n → Iio w | c ∈ C w ∧ (∀ h : 0 < n, Lz (c ⟨0, h⟩ : Ordinal.{u})) ∧
    (b = true ↔ ∃ i, ¬ Lz (c i : Ordinal.{u}))}) (Set.finite_univ (α := Bool))).subset ?_
  rintro C ⟨p, e, rfl⟩
  subst e
  exact ⟨_, ⟨⟨p.1.1, p.2.1⟩, rfl, rfl⟩, p.1.2, trivial, rfl⟩

/-- Two sets are isomorphic: `Easier`, `Tight` and `Fixed`. -/
def IsoB (S : Set (Iio α)) (S' : Set (Iio β)) : Prop := ∃ f : S ≃o S',
  (∀ x x' y y' : S, x ≤ x' → y ≤ y' → (Easier x.1 x'.1 y.1 y'.1 ↔ Easier (f x).1 (f x').1 (f y).1 (f y').1)) ∧ (∀ x y : S, x < y → (Tight x.1 y.1 ↔ Tight (f x).1 (f y).1)) ∧
  ∀ x y : S, Fixed y.1 x.1 ↔ Fixed (f y).1 (f x).1

/-- In a copy, `Fixed` is seen from the exponents between. -/
theorem fixed_copy {D : Dbt} (G : GoodB D) {x : Fin D.1.1 → Iio α} {y : Fin D.1.1 → Iio β} (hx : CopyB D x) (hy : CopyB D y) (i j : Fin D.1.1) :
    Fixed (x i) (x j) → Fixed (y i) (y j) := by
  obtain ⟨lx, ε, H, K, M⟩ := (copyB_iff G x).mp hx
  obtain ⟨ly, δ, H', K', M'⟩ := (copyB_iff G y).mp hy
  -- steps with exponent 0 are the same
  have zero (s : ℕ) (hs : s < D.1.1 - 1) (e : ε s = 0) : δ s = 0 := by
    obtain ⟨t, ht, k⟩ := M'.mp (M.mpr ⟨s, hs, e⟩)
    have : δ s ≤ δ t := (K' s hs t ht).mpr ((K s hs t ht).mp (by rw [e]; exact zero_le))
    rw [k] at this; exact nonpos_iff_eq_zero.mp this
  intro f
  have ij : j ≤ i := hx.1.1.le_iff_le.mp f.1
  obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j
  replace ij : j ≤ i := ij
  induction i, ij using Nat.le_induction with
  | base => exact fixed_iff.mpr ⟨0, by simp⟩
  | succ i ij ih =>
    have f1 := f.mid (w := x ⟨i, by omega⟩) (hx.1.1.monotone (Fin.mk_le_mk.mpr ij)) (hx.1.1.monotone (Fin.mk_le_mk.mpr (Nat.le_succ i)))
    obtain ⟨m, hm⟩ := fixed_iff.mp f1
    have e0 : ε i = 0 := by
      by_contra p
      have := (lz_step_iff (x ⟨i, by omega⟩ : Ordinal.{u}) (ε i)).mpr p _ m (by rw [← H i hi]; exact hm)
      subst this
      exact (hx.1.1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i) : (⟨i, by omega⟩ : Fin D.1.1) < ⟨i+1, hi⟩)).ne (Subtype.ext (by simpa using hm))
    -- x_j is fixed with x_i
    obtain ⟨k, hk⟩ := fixed_iff.mp f
    have : ∃ k, (x ⟨j, hj⟩ : Ordinal.{u}) + k = x ⟨i, by omega⟩ ∧ k < ω := by
      refine ⟨(x ⟨i, by omega⟩ : Ordinal.{u}) - x ⟨j, hj⟩, Ordinal.add_sub_cancel_of_le (hx.1.1.monotone (Fin.mk_le_mk.mpr ij)), ?_⟩
      refine lt_of_le_of_lt (Ordinal.sub_le.mpr ?_) (natCast_lt_omega0 k)
      rw [hk]; exact hx.1.1.monotone (Fin.mk_le_mk.mpr (Nat.le_succ i))
    obtain ⟨k', e', l⟩ := this
    obtain ⟨k', rfl⟩ := lt_omega0.mp l
    obtain ⟨r, hr⟩ := fixed_iff.mp (ih (by omega) (fixed_iff.mpr ⟨k', e'⟩))
    exact fixed_iff.mpr ⟨r + 1, by rw [H' i hi, zero i (by omega) e0, opow_zero, ← hr, add_assoc, Nat.cast_add, Nat.cast_one]⟩

theorem isoB_iff {S : Set (Iio α)} {S' : Set (Iio β)} (hS : S.Finite) (cS : ClB S) (cS' : ClB S') :
    (∃ (D : Dbt) (c : Fin D.1.1 → Iio α) (c' : Fin D.1.1 → Iio β), GoodB D ∧ CopyB D c ∧ CopyB D c' ∧ Set.range c = S ∧ Set.range c' = S') ↔ IsoB S S' := by
  constructor
  · rintro ⟨D, c, c', G, h, h', rfl, rfl⟩
    let a := (h.1.1.orderIso c)
    let b := (h'.1.1.orderIso c')
    have ha (i) : (a i).1 = c i := rfl
    have hb (i) : (b i).1 = c' i := rfl
    refine ⟨a.symm.trans b, fun x x' y y' l l' => ?_, fun x y l => ?_, fun x y => ?_⟩
    · obtain ⟨i, rfl⟩ := a.surjective x; obtain ⟨i', rfl⟩ := a.surjective x'
      obtain ⟨j, rfl⟩ := a.surjective y; obtain ⟨j', rfl⟩ := a.surjective y'
      simp only [OrderIso.trans_apply, OrderIso.symm_apply_apply]
      exact (h.1.2.1 i i' j j' (a.le_iff_le.mp l) (a.le_iff_le.mp l')).symm.trans (h'.1.2.1 i i' j j' (a.le_iff_le.mp l) (a.le_iff_le.mp l'))
    · obtain ⟨i, rfl⟩ := a.surjective x; obtain ⟨j, rfl⟩ := a.surjective y
      simp only [OrderIso.trans_apply, OrderIso.symm_apply_apply]
      exact (h.1.2.2 i j (a.lt_iff_lt.mp l)).symm.trans (h'.1.2.2 i j (a.lt_iff_lt.mp l))
    · obtain ⟨i, rfl⟩ := a.surjective x; obtain ⟨j, rfl⟩ := a.surjective y
      simp only [OrderIso.trans_apply, OrderIso.symm_apply_apply]
      exact ⟨fixed_copy G h h' j i, fixed_copy G h' h j i⟩
  · rintro ⟨f, f1, f2, f3⟩
    obtain ⟨n, x, hx, rfl⟩ := exists_tuple hS
    obtain ⟨G, hc⟩ := diagB_copy hx cS
    let y : Fin n → Iio β := fun i => (f ⟨x i, ⟨i, rfl⟩⟩).1
    have hy : StrictMono y := fun i j l => f.strictMono (Subtype.mk_lt_mk.mpr (hx l))
    have ry : Set.range y = S' := by
      ext z; constructor
      · rintro ⟨i, rfl⟩; exact (f _).2
      · intro hz
        obtain ⟨⟨_, ⟨i, rfl⟩⟩, e⟩ := f.surjective ⟨z, hz⟩
        exact ⟨i, congrArg Subtype.val e⟩
    have cy : ClB (Set.range y) := ry ▸ cS'
    refine ⟨diagB x, x, y, G, hc, ⟨⟨hy, fun i j k l a b => ?_, fun i j a => ?_⟩, (clF_tuple hy cy.1).mp cy.2, ?_⟩, rfl, ry⟩
    · exact (hc.1.2.1 i j k l a b).trans (f1 ⟨x i, ⟨i, rfl⟩⟩ ⟨x j, ⟨j, rfl⟩⟩ ⟨x k, ⟨k, rfl⟩⟩ ⟨x l, ⟨l, rfl⟩⟩ (hx.monotone a) (hx.monotone b))
    · exact (hc.1.2.2 i j a).trans (f2 ⟨x i, ⟨i, rfl⟩⟩ ⟨x j, ⟨j, rfl⟩⟩ (hx a))
    · refine hc.2.2.trans ((mark_fixed hx cS).trans (Iff.trans ?_ (mark_fixed hy cy).symm))
      exact exists₂_congr fun i j => and_congr_right fun _ => f3 ⟨x j, ⟨j, rfl⟩⟩ ⟨x i, ⟨i, rfl⟩⟩

/-- **The representation theorem.** (1) The copies of the patterns are exactly the finite sets of points that are closed in both ways. (2) Two such sets, in any two worlds, are copies of one pattern
iff they are isomorphic for `Easier`, `Tight` and `Fixed`. (3) A set is a copy of a pattern in one way. (4) Every pattern has a copy in every world α ≥ ω^ω. -/
theorem mrb_rep :
    (∀ (α : Ordinal.{u}) (S : Set (Iio α)), (∃ (D : mrb.{u}.Pat) (c : Fin (mrb.size D) → Iio α), mrb.Copy D α c ∧ Set.range c = S) ↔ S.Finite ∧ ClB S) ∧
    (∀ (α β : Ordinal.{u}) (S : Set (Iio α)) (S' : Set (Iio β)), S.Finite → ClB S → ClB S' → ((∃ (D : mrb.{u}.Pat) (c : Fin (mrb.size D) → Iio α) (c' : Fin (mrb.size D) → Iio β),
      mrb.Copy D α c ∧ mrb.Copy D β c' ∧ Set.range c = S ∧ Set.range c' = S') ↔ IsoB S S')) ∧
    (∀ (α : Ordinal.{u}) (D : mrb.{u}.Pat) (c c' : Fin (mrb.size D) → Iio α), mrb.Copy D α c → mrb.Copy D α c' → Set.range c = Set.range c' → c = c') ∧
    ∀ (α : Ordinal.{u}) (D : mrb.{u}.Pat), ω ^ (ω : Ordinal.{u}) ≤ α → mrb.Occurs D α := by
  refine ⟨fun α S => ⟨?_, ?_⟩, fun α β S S' hS cS cS' => ?_, fun α D c c' h h' e => ?_, mrb_large⟩
  · rintro ⟨D, c, h, rfl⟩; exact ⟨Set.finite_range c, copyB_cl D.2 h⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨n, x, hx, rfl⟩ := exists_tuple h1
    exact ⟨⟨diagB x, (diagB_copy hx h2).1⟩, x, (diagB_copy hx h2).2, rfl⟩
  · rw [← isoB_iff hS cS cS']
    exact ⟨fun ⟨D, c, c', h⟩ => ⟨D.1, c, c', D.2, h⟩, fun ⟨D, c, c', G, h⟩ => ⟨⟨D, G⟩, c, c', h⟩⟩
  · exact (h.1.1.range_inj h'.1.1).mp e

#print axioms mrb_passes
#print axioms mrb_rep
#print axioms mrb_few

end LogicUnity.CrossRepo.MainBenchCfx
