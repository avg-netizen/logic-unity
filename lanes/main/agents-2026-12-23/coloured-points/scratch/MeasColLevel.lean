import MeasColIter

/-!
# The level of the iterates with order, limits and points

`limLevel hE H`: patterns are words over the colours (limit?, point?); the worlds are all linear orders I (of the universe); the points of
the world I are the elements of the image of κ in M_I; a copy of a word is an increasing tuple with these colours; **the embeddings are
the maps of the iterates that come from increasing maps of the index orders** (`kmap`).

1. `lim_occ`, `lim_occ_prog`: for every I, w occurs iff the colour "no limit, a point" does not occur in w and I has as many elements
   as w has points. One program decides this from w and the number of elements of I (or "infinite").
2. `lim_least`: all patterns that occur have least copies iff I is `Good` (finite, or beginning with a copy of ω).
3. `lim_tests`, `lim_compare`: one program compares names for all good I. If I is not good, part 3 fails.
4. `lim_agree`: all good I agree. `lim_agree_self`: if I is not good, it does not even agree with itself in the sense of `Agree`.
5. `lim_recover`: recovery holds between I and J **only if there is no embedding at all**. So part 5 fails whenever it says something.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal
open Rel MainBench

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

section Iterates
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-! ### The maps -/

section Maps
variable {I J K : Type u} [LinearOrder I] [LinearOrder J] [LinearOrder K] {σ : I → J} (hσ : StrictMono σ)

/-- The map of the images of κ that comes from a map of the index orders. -/
def kmap (x : KI hE H I) : KI hE H J := ⟨SIter.map hE H hσ x.1, (map_mem hE H hσ x.1 (SIter.kap hE H I)).mpr x.2⟩

theorem kmap_lt {x y : KI hE H I} : kmap hE H hσ x < kmap hE H hσ y ↔ x < y := map_mem hE H hσ _ _
theorem kmap_mono : StrictMono (kmap hE H hσ) := fun _ _ h => (kmap_lt hE H hσ).mpr h
theorem kmap_pt (i : I) : kmap hE H hσ (kpt hE H i) = kpt hE H (σ i) := rfl

theorem kmap_der (k : ℕ) (x : KI hE H I) : Der k (kmap hE H hσ x) ↔ Der k x := by
  rw [← dr_ki, ← dr_ki]
  exact map_bd hE H hσ (bd_dr k (n := 1) ⟨0, fun _ _ => rfl⟩) fun _ => x.1

/-- A point κ_j is a value of the map only if j is a value of σ. -/
theorem pt_range {x : SIter hE H I} {j : J} (h : SIter.map hE H hσ x = SIter.pt hE H j) : ∃ i, σ i = j ∧ x = SIter.pt hE H i := by
  obtain ⟨i, e⟩ : ∃ i, σ i = j := by
    by_contra k; push Not at k
    -- two maps that agree on the values of σ and differ at j
    let t1 : J → J ×ₗ ULift.{u} Bool := fun k => toLex (k, ⟨false⟩)
    let t2 : J → J ×ₗ ULift.{u} Bool := fun k => toLex (k, ⟨decide (k = j)⟩)
    have h1 : StrictMono t1 := fun a b l => Prod.Lex.toLex_lt_toLex.mpr (.inl l)
    have h2 : StrictMono t2 := fun a b l => Prod.Lex.toLex_lt_toLex.mpr (.inl l)
    have e : SIter.map hE H h1 (SIter.map hE H hσ x) = SIter.map hE H h2 (SIter.map hE H hσ x) := by
      rw [map_comp, map_comp]
      have : t1 ∘ σ = t2 ∘ σ := funext fun i => by simp [t1, t2, k i]
      congr 1
    rw [h, map_pt, map_pt] at e
    have ne : t1 j < t2 j := Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, show (false : Bool) < decide (j = j) by rw [decide_eq_true rfl]; decide⟩)
    have l : kpt hE H (t1 j) < kpt hE H (t2 j) := kpt_mono hE H ne
    exact l.ne (Subtype.ext e)
  subst e
  exact ⟨i, rfl, map_inj hE H hσ (h.trans (map_pt hE H hσ i).symm)⟩

theorem kmap_point (x : KI hE H I) : (∃ j, kmap hE H hσ x = kpt hE H j) ↔ ∃ i, x = kpt hE H i := by
  constructor
  · rintro ⟨j, h⟩
    obtain ⟨i, -, e⟩ := pt_range hE H hσ (congrArg Subtype.val h)
    exact ⟨i, Subtype.ext e⟩
  · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
end Maps

/-! ### The level -/

/-- A linear order. -/
structure Ix : Type (u+1) where
  I : Type u
  [ord : LinearOrder I]
attribute [instance] Ix.ord

open Classical in
/-- The coloured order of M_I. -/
noncomputable def limW (I : Type u) [LinearOrder I] : CW.{u+1} (Bool × Bool) :=
  { O := KI hE H I, col := fun x => (decide (Der 1 x), decide (∃ i, x = kpt hE H i)) }

/-- **The level**: order, limits, points. -/
noncomputable def limLevel : Level.{u+1, u+1} where
  Pat := List (Bool × Bool)
  size := List.length
  size_comp := Computable.list_length
  World := Ix.{u}
  Pt w := KI hE H w.I
  Copy p w x := (words (Bool × Bool)).Copy p (limW hE H w.I) x
  Emb w w' g := ∃ (σ : w.I → w'.I) (h : StrictMono σ), g = kmap hE H h

theorem lim_greedy {I : Type u} [LinearOrder I] (g : MainBench.Good I) :
    Greedy (limW hE H I).col stepT (fun s => Has I s.1) (valT (ksc hE H) (knl hE H) (kpt hE H (I := I))) :=
  grid_greedy (ki_grid hE H) (kpt_mono hE H) (fun _ => Iff.rfl) g

theorem kmap_col {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ) (x : KI hE H I) :
    (limW hE H J).col (kmap hE H hσ x) = (limW hE H I).col x :=
  Prod.ext (decide_eq_decide.mpr (kmap_der hE H hσ 1 x)) (decide_eq_decide.mpr (kmap_point hE H hσ x))

open Classical in
theorem col_pt {I : Type u} [LinearOrder I] (i : I) : (limW hE H I).col (kpt hE H i) = (true, true) :=
  Prod.ext (decide_eq_true (pt_der hE H i)) (decide_eq_true ⟨i, rfl⟩)

open Classical in
theorem pt_col {I : Type u} [LinearOrder I] {x : KI hE H I} {b : Bool} (h : (limW hE H I).col x = (b, true)) : ∃ i, x = kpt hE H i :=
  of_decide_eq_true (congrArg Prod.snd h)

/-! ### Occurrence -/

theorem occ_good {I : Type u} [LinearOrder I] (g : MainBench.Good I) (p : List (Bool × Bool)) :
    (words (Bool × Bool)).Occurs p (limW hE H I) ↔ Clean p ∧ Has I (p.countP fun c => c.2) := by
  rw [greedy_occ (lim_greedy hE H g) (s := (0, 0, 0)) has_zero rfl, (run_some p _).1]
  refine and_congr_right fun cl => ⟨fun h => ?_, fun h n s' hs => ?_⟩
  · obtain ⟨s', hs⟩ := Option.isSome_iff_exists.mp ((run_some p (0, 0, 0)).1.mpr cl)
    have := h p.length s' (by rwa [List.take_length])
    rwa [(run_some p _).2 s' hs, Nat.zero_add] at this
  · rw [(run_some _ _).2 s' hs, Nat.zero_add]
    exact h.mono ((List.take_sublist n p).countP_le)

/-- **Part 1**: which words occur along I, for every linear order I. -/
theorem lim_occ (I : Ix.{u}) (p : List (Bool × Bool)) : (limLevel hE H).Occurs p I ↔ Clean p ∧ Has I.I (p.countP fun c => c.2) := by
  constructor
  · intro h
    have h : (words (Bool × Bool)).Occurs p (limW hE H I.I) := h
    constructor
    · rintro x hx rfl
      obtain ⟨d, -, hd⟩ := h
      obtain ⟨k, hk⟩ := List.get_of_mem hx
      have e := (hd k).trans hk
      obtain ⟨i, hi⟩ := pt_col hE H e
      rw [hi, col_pt] at e; simp at e
    · -- the points of the copy
      obtain ⟨d, h1, h2⟩ := occ_sub (List.filter_sublist (p := fun c : Bool × Bool => c.2) (l := p)) h
      rw [List.countP_eq_length_filter]
      let q : List (Bool × Bool) := p.filter fun c => c.2
      have m (k : Fin q.length) : (q.get k).2 = true := (List.mem_filter.mp (List.get_mem q k)).2
      have pt (k : Fin ((words.{u+1} (Bool × Bool)).size q)) : ∃ i, d k = kpt hE H i :=
        pt_col hE H (b := (q.get k).1) ((h2 k).trans (Prod.ext rfl (m k)))
      choose f hf using pt
      refine ⟨f, fun a b l => ?_⟩
      have := h1 l
      rw [hf a, hf b] at this
      exact (kpt_mono hE H).lt_iff_lt.mp this
  · rintro ⟨cl, f, hf⟩
    let F := ULift.{u} (Fin (p.countP fun c => c.2))
    have g : MainBench.Good F := good_wo
    have h1 : Has F (p.countP fun c => c.2) := ⟨ULift.up, fun a b l => l⟩
    obtain ⟨d, h2, h3⟩ := (occ_good hE H g p).mpr ⟨cl, h1⟩
    have hs : StrictMono fun x : F => f x.down := fun a b l => hf l
    exact ⟨kmap hE H hs ∘ d, (kmap_mono hE H hs).comp h2, fun i => (kmap_col hE H hs _).trans (h3 i)⟩

open Classical in
/-- The number of elements, `none` for infinitely many. -/
noncomputable def numIx (I : Type u) : Option ℕ := if Finite I then some (Nat.card I) else none

theorem has_num (I : Type u) [LinearOrder I] (m : ℕ) : Has I m ↔ (numIx I).elim true (fun N => decide (m ≤ N)) = true := by
  rw [has_iff, numIx]
  split_ifs with h
  · have := Fintype.ofFinite I
    simp only [Option.elim_some, decide_eq_true_iff]
    refine ⟨fun ⟨f, hf⟩ => ?_, fun l => ?_⟩
    · have := Nat.card_le_card_of_injective f hf; rwa [Nat.card_fin] at this
    · have e : Nat.card I = Fintype.card I := Nat.card_eq_fintype_card
      exact ⟨(Fintype.equivFin I).symm ∘ Fin.castLE (e ▸ l), (Fintype.equivFin I).symm.injective.comp (Fin.castLE_injective _)⟩
  · have := not_finite_iff_infinite.mp h
    simp only [Option.elim_none, iff_true]
    exact ⟨fun k => Infinite.natEmbedding I k.1, fun a b e => Fin.ext ((Infinite.natEmbedding I).injective e)⟩

/-- **One program for occurrence**: its input is the word and the number of elements of I. -/
theorem lim_occ_prog : Computable occT ∧ ∀ (I : Ix.{u}) (p : List (Bool × Bool)), occT (numIx I.I, p) = true ↔ (limLevel hE H).Occurs p I := by
  refine ⟨occT_comp, fun I p => ?_⟩
  rw [lim_occ, has_num, occT, Bool.and_eq_true, (run_some p _).1]

theorem lim_occ' (I : Ix.{u}) : (limLevel hE H).Occ I :=
  computablePred_of ((lim_occ_prog hE H).1.comp ((Computable.const (numIx I.I)).pair .id)) fun p => (lim_occ_prog hE H).2 I p

/-! ### Least copies, comparison, agreement -/

/-- The program that compares names. -/
def limT : (List (Bool × Bool) × ℕ) × (List (Bool × Bool) × ℕ) → Bool := cmp stepT (0, 0, 0) leT
theorem limT_comp : Computable limT := cmp_comp stepT_comp _ leT_comp

/-- **Part 3**: one program for all good I. -/
theorem lim_tests (I : Ix.{u}) (g : MainBench.Good I.I) : (limLevel hE H).Tests limT I :=
  greedy_tests (lim_greedy hE H g) (s := (0, 0, 0)) has_zero rfl fun a b ha hb => grid_le (ki_grid hE H) (kpt_mono hE H) (fun _ => Iff.rfl) g a b ha hb

/-- **The points of a least copy in closed form**: point number i is the value of (j, a, b), where j is the number of points among the first
i + 1 letters, a the number of limits after the last of these points, b the number of other letters after the last limit or point. -/
theorem lim_value (I : Ix.{u}) (g : MainBench.Good I.I) (p : List (Bool × Bool)) (h : (limLevel hE H).Occurs p I) : ∃ e : Fin p.length → KI hE H I.I,
    (limLevel hE H).LeastCopy p I e ∧ ∀ i : Fin p.length, ∃ s, run stepT (0, 0, 0) (p.take (i.val+1)) = some s ∧ Has I.I s.1 ∧
      valT (ksc hE H) (knl hE H) (kpt hE H (I := I.I)) s = e i :=
  greedy_least (lim_greedy hE H g) (s := (0, 0, 0)) has_zero rfl h

/-- **Part 2**: exactly the good I. -/
theorem lim_least (I : Ix.{u}) : (limLevel hE H).Least I ↔ MainBench.Good I.I := by
  constructor
  · intro h j hj
    let p : List (Bool × Bool) := List.replicate (j+1) (true, true)
    have len : p.length = j + 1 := List.length_replicate ..
    have pg (i : Fin p.length) : p.get i = (true, true) := by simp [p]
    obtain ⟨f, hf⟩ := hj
    have o : (limLevel hE H).Occurs p I := ⟨fun i => kpt hE H (f (i.cast len)), fun a b l => kpt_mono hE H (hf l), fun i => (col_pt hE H _).trans (pg i).symm⟩
    obtain ⟨d, hd⟩ := h p o
    have pt (k : Fin p.length) : ∃ i, d k = kpt hE H i := pt_col hE H (b := true) ((hd.1.2 k).trans (pg k))
    choose e he using pt
    have em : StrictMono e := fun a b l => by
      have := hd.1.1 l; rw [he a, he b] at this; exact (kpt_mono hE H).lt_iff_lt.mp this
    have hj' : j < p.length := by omega
    -- below the last point there are only the others
    have low (x : I.I) (hx : x < e ⟨j, hj'⟩) : ∃ k, k < (⟨j, hj'⟩ : Fin p.length) ∧ e k = x := by
      by_contra q; push Not at q
      have key (n : ℕ) : ∀ hn : n < p.length, e ⟨n, hn⟩ < x := by
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro hn
          rcases lt_trichotomy (e ⟨n, hn⟩) x with l | l | l
          · exact l
          · by_cases hnj : n = j
            · subst hnj; exact absurd l hx.ne'
            · exact (q ⟨n, hn⟩ (show n < j by omega) l).elim
          · refine (least_gap (w := limW hE H I.I) hd ⟨n, hn⟩ (x := kpt hE H x) ?_ (fun k lk => ?_) ((col_pt hE H x).trans (pg _).symm)).elim
            · rw [he]; exact kpt_mono hE H l
            · rw [he]; exact kpt_mono hE H (ih k.1 lk k.2)
      exact lt_asymm (key j hj') hx
    have im : Iio (e ⟨j, hj'⟩) = e '' Iio (⟨j, hj'⟩ : Fin p.length) := by
      ext x
      exact ⟨fun hx => (low x hx).imp fun k h => ⟨h.1, h.2⟩, by rintro ⟨k, hk, rfl⟩; exact em hk⟩
    refine ⟨e ⟨j, hj'⟩, by rw [im]; exact (Set.toFinite _).image _, ?_⟩
    rw [im, Set.ncard_image_of_injective _ em.injective, ← Finset.coe_Iio, Set.ncard_coe_finset, Fin.card_Iio]
  · intro g p h
    obtain ⟨e, he, -⟩ := lim_value hE H I g p h
    exact ⟨e, he⟩

theorem lim_compare (I : Ix.{u}) : (limLevel hE H).Compare I ↔ MainBench.Good I.I := by
  constructor
  · rintro ⟨t, -, h⟩
    refine (lim_least hE H I).mp fun p hp => ?_
    obtain ⟨c, -, hc, -⟩ := h p p hp hp
    exact ⟨c, hc⟩
  · exact fun g => ⟨limT, limT_comp, lim_tests hE H I g⟩

/-- **Part 4**: all good I and J agree. -/
theorem lim_agree (I J : Ix.{u}) (g : MainBench.Good I.I) (g' : MainBench.Good J.I) : (limLevel hE H).Agree I J :=
  agree_of_tests (lim_tests hE H I g) (lim_tests hE H J g')

theorem lim_agree_self (I : Ix.{u}) : (limLevel hE H).Agree I I ↔ MainBench.Good I.I := by
  refine ⟨fun h => (lim_least hE H I).mp fun p hp => ?_, fun g => lim_agree hE H I I g g⟩
  obtain ⟨c, -, -, -, hc, -⟩ := h p p hp hp hp hp
  exact ⟨c, hc⟩

/-! ### Recovery -/

/-- The maps that carry copies are the increasing maps that keep limits and points, both ways. -/
theorem lim_carries (I J : Ix.{u}) (g : KI hE H I.I → KI hE H J.I) : (limLevel hE H).Carries I J g ↔
    StrictMono g ∧ ∀ x, (Der 1 (g x) ↔ Der 1 x) ∧ ((∃ j, g x = kpt hE H j) ↔ ∃ i, x = kpt hE H i) := by
  refine (words_recover (limW hE H I.I) (limW hE H J.I) g).trans (and_congr_right fun _ => forall_congr' fun x => ?_)
  exact Prod.ext_iff.trans (and_congr decide_eq_decide decide_eq_decide)

/-- Embeddings carry copies. -/
theorem lim_emb (I J : Ix.{u}) {g} (h : (limLevel hE H).Emb I J g) : (limLevel hE H).Carries I J g := by
  obtain ⟨σ, hσ, rfl⟩ := h
  exact (lim_carries hE H I J _).mpr ⟨kmap_mono hE H hσ, fun x => ⟨kmap_der hE H hσ 1 x, kmap_point hE H hσ x⟩⟩

/-- A map that carries copies gives a map of the index orders, by its values at the points. -/
theorem carries_index (I J : Ix.{u}) {g} (h : (limLevel hE H).Carries I J g) : ∃ σ : I.I → J.I, StrictMono σ ∧ ∀ i, g (kpt hE H i) = kpt hE H (σ i) := by
  obtain ⟨h1, h2⟩ := (lim_carries hE H I J g).mp h
  choose σ hs using fun i => (h2 (kpt hE H i)).2.mpr ⟨i, rfl⟩
  refine ⟨σ, fun a b l => ?_, hs⟩
  have := h1 (kpt_mono hE H l)
  rw [hs, hs] at this
  exact (kpt_mono hE H).lt_iff_lt.mp this

/-- **Part 5 fails whenever it says something**: recovery between I and J holds iff there is no increasing map from I to J. The map that
is wrong moves each n < ω to n + 1. -/
theorem lim_recover (I J : Ix.{u}) : (limLevel hE H).Recover I J ↔ ¬ ∃ σ : I.I → J.I, StrictMono σ := by
  classical
  constructor
  · rintro h ⟨σ, hσ⟩
    have G := ki_grid hE H (I := I.I)
    let w : KI hE H I.I := knl hE H ⊥
    let s : KI hE H I.I → KI hE H I.I := fun x => if x < w then ksc hE H x else x
    have below (x) (l : x < w) : ¬ Der 1 x := fun d => absurd (G.nl2 ⊥ x (WithBot.bot_lt_coe x) d) (not_le.mpr l)
    have np (x) (d : ¬ Der 1 x) : ¬ ∃ i, x = kpt hE H i := fun k => d (G.pL x k)
    have s1 : StrictMono s := fun x y l => by
      simp only [s]
      split_ifs with a b b
      · exact (G.sc2 x y (WithBot.coe_lt_coe.mpr l)).trans_lt (WithBot.coe_lt_coe.mp (G.sc1 y))
      · exact (G.sc_lt (G.nl3 ⊥) (WithBot.coe_lt_coe.mpr a)).trans_le (not_lt.mp b)
      · exact absurd (l.trans b) a
      · exact l
    have k : (limLevel hE H).Carries I J (kmap hE H hσ ∘ s) := by
      refine (lim_carries hE H I J _).mpr ⟨(kmap_mono hE H hσ).comp s1, fun x => ?_⟩
      simp only [Function.comp_apply]
      rw [kmap_der, kmap_point]
      simp only [s]
      split_ifs with a
      · exact ⟨iff_of_false (G.sc3 _) (below x a), iff_of_false (np _ (G.sc3 _)) (np _ (below x a))⟩
      · exact ⟨Iff.rfl, Iff.rfl⟩
    obtain ⟨τ, hτ, e⟩ := (h _).mp k
    -- the least element goes to the least element under an embedding
    let o : KI hE H I.I := ksc hE H ⊥
    have ow : o < w := G.sc_lt (G.nl3 ⊥) (G.nl1 ⊥)
    have e1 : kmap hE H hσ (ksc hE H o) = kmap hE H hτ o := by
      have := congrFun e o
      simp only [Function.comp_apply, s, if_pos ow] at this
      exact this
    have b : Bd.{u+1} 1 fun S x => S.Emp (x 0) := bd_emp ⟨0, fun _ _ => rfl⟩
    have e2 : (siterS hE H I.I).Emp o.1 := fun z hz => by
      have : KI.mk' hE H hz < o := hz
      exact absurd (G.sc2 ⊥ _ (WithBot.bot_lt_coe _)) (not_le.mpr this)
    have e3 : (siterS hE H J.I).Emp (kmap hE H hτ o).1 := (map_bd hE H hτ b fun _ => o.1).mpr e2
    have : kmap hE H hσ o < kmap hE H hτ o := by
      rw [← e1]; exact kmap_mono hE H hσ (WithBot.coe_lt_coe.mp (G.sc1 o))
    exact e3 _ this
  · intro h g
    exact ⟨fun k => (h ((carries_index hE H I J k).imp fun _ h => h.1)).elim, lim_emb hE H I J⟩

end Iterates
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.lim_occ_prog
#print axioms LogicUnity.CrossRepo.MainCoitPart.lim_least
#print axioms LogicUnity.CrossRepo.MainCoitPart.lim_compare
#print axioms LogicUnity.CrossRepo.MainCoitPart.lim_agree
#print axioms LogicUnity.CrossRepo.MainCoitPart.lim_recover
