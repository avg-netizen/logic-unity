import LogicUnity.CrossRepo.RoadFoothillBaseLoss

/-!
# When is a well-order at most as long as a collapse?

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

* `Naming D X O S`: `S` gives each point `o` of `O` a point of X or a term of D whose arguments are points of `O` below `o`. Points of X come
  first, in their order. If `o < o'` have the terms `p`, `p'`, then `p < p'`, or `o ≤` some argument of `p'`.
* `type_le_iff`: **`O` is at most as long as the collapse of D over X iff it has a naming.** So the collapse is the longest well-order whose
  points have names.
* `place_eq_iff`: the place of the base with marks is the rank of the word 0 3 iff its blocks have a naming by F nested once more.
* `place_eq_iff_chain`: and iff beyond each `p` below that rank `κ` there are chains of every finite length below `κ`.
-/

namespace LogicUnity.FoothillSystems
open Set

variable {T : Type} {ar : T → ℕ} {D : Sys ar} {X O E : Type} [LinearOrder X] [LinearOrder O] [LinearOrder E]

structure Naming (D : Sys ar) (X O : Type) [LinearOrder X] [LinearOrder O] (S : O → X ⊕ Tm ar O) : Prop where
  base : ∀ o o' x x', S o = .inl x → S o' = .inl x' → o < o' → x < x'
  first : ∀ o o' x p, S o = .inl x → S o' = .inr p → o < o'
  arg : ∀ o p, S o = .inr p → ∀ i, p.v i < o
  lt : ∀ o o' p p', S o = .inr p → S o' = .inr p' → o < o' → D.lt O p p' ∨ ∃ i, o ≤ p'.v i

open Classical in
/-- The value of a name in the collapse. -/
noncomputable def nval [WellFoundedLT O] (C : Col D X E) (S : O → X ⊕ Tm ar O) (e₀ : E) : O → E :=
  (wellFounded_lt (α := O)).fix fun o ih =>
    match S o with
    | .inl x => C.at' x
    | .inr p => if h : ∃ l : ∀ i, p.v i < o, StrictMono fun i => ih (p.v i) (l i) then C.th ⟨p.t, _, h.choose_spec⟩ else e₀

theorem nval_inl [WellFoundedLT O] (C : Col D X E) {S : O → X ⊕ Tm ar O} (e₀ : E) {o : O} {x : X} (h : S o = .inl x) : nval C S e₀ o = C.at' x := by
  unfold nval; rw [WellFounded.fix_eq]; simp [h]

theorem nval_inr [WellFoundedLT O] (C : Col D X E) {S : O → X ⊕ Tm ar O} (e₀ : E) {o : O} {p : Tm ar O} (h : S o = .inr p) (l : ∀ i, p.v i < o)
    (m : StrictMono fun i => nval C S e₀ (p.v i)) : nval C S e₀ o = C.th ⟨p.t, _, m⟩ := by
  conv_lhs => unfold nval; rw [WellFounded.fix_eq]
  simp only [h]
  exact dif_pos (⟨l, m⟩ : ∃ l : ∀ i, p.v i < o, StrictMono fun i => nval C S e₀ (p.v i))

/-- **Names have increasing values.** -/
theorem Naming.mono [WellFoundedLT O] (C : Col D X E) {S : O → X ⊕ Tm ar O} (N : Naming D X O S) (e₀ : E) : StrictMono (nval C S e₀) := by
  suffices H : ∀ b a, a < b → nval C S e₀ a < nval C S e₀ b from fun a b l => H b a l
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ihb =>
  intro a
  induction a using WellFoundedLT.induction with
  | ind a iha =>
  intro ab
  have sm : ∀ (p : Tm ar O), (∀ i, p.v i < b) → StrictMono fun i => nval C S e₀ (p.v i) := fun p l i j ij => ihb _ (l j) _ (p.sm ij)
  rcases ea : S a with x | p <;> rcases eb : S b with y | q
  · rw [nval_inl C e₀ ea, nval_inl C e₀ eb]; exact C.at_lt (N.base _ _ _ _ ea eb ab)
  · rw [nval_inl C e₀ ea, nval_inr C e₀ eb (N.arg _ _ eb) (sm q (N.arg _ _ eb))]; exact C.at_th _ _
  · exact absurd (N.first _ _ _ _ eb ea) ab.not_gt
  · have la := N.arg _ _ ea
    have lb := N.arg _ _ eb
    have la' : ∀ i, p.v i < b := fun i => (la i).trans ab
    have E2 := nval_inr C e₀ eb lb (sm q lb)
    rcases N.lt _ _ _ _ ea eb ab with l | ⟨i, hi⟩
    · rw [nval_inr C e₀ ea la (sm p la'), E2]
      refine C.th_lt _ _ ?_ fun i => ?_
      · let p' : Tm ar (Iio b) := ⟨p.t, fun i => ⟨p.v i, la' i⟩, fun _ _ h => p.sm h⟩
        let q' : Tm ar (Iio b) := ⟨q.t, fun i => ⟨q.v i, lb i⟩, fun _ _ h => q.sm h⟩
        have h1 := (D.nat (Iio b) O Subtype.val (fun _ _ h => h) p' q').2 l
        exact (D.nat (Iio b) E (fun y => nval C S e₀ y.1) (fun x y h => ihb _ y.2 _ h) p' q').1 h1
      · rw [← E2]; exact iha _ (la i) (la' i)
    · rw [E2]
      have h1 : nval C S e₀ (q.v i) < _ := C.arg ⟨q.t, _, sm q lb⟩ i
      rcases hi.eq_or_lt with rfl | hi
      · exact h1
      · exact (ihb _ (lb i) _ hi).trans h1

/-- **A well-order is at most as long as the collapse iff its points have names.** -/
theorem type_le_iff [WellFoundedLT O] [WellFoundedLT E] (C : Col D X E) :
    Ordinal.type (α := O) (· < ·) ≤ Ordinal.type (α := E) (· < ·) ↔ ∃ S, Naming D X O S := by
  classical
  constructor
  · intro h
    obtain ⟨f⟩ := Ordinal.type_le_iff.1 h
    have fm : ∀ {a b}, f a < f b ↔ a < b := fun {a b} => f.map_rel_iff
    have key : ∀ o, ∃ s : X ⊕ Tm ar O, (∀ x, s = .inl x → f o = C.at' x) ∧ ∀ p, s = .inr p → f o = C.th (p.map f fun _ _ l => fm.2 l) := by
      intro o
      rcases C.cases (f o) with ⟨x, hx⟩ | ⟨p, hp⟩
      · exact ⟨.inl x, fun y e => by cases e; exact hx, fun _ e => by cases e⟩
      · have : ∀ i, ∃ a, f a = p.v i := fun i => f.mem_range_of_rel (a := o) (by rw [hp]; exact C.arg p i)
        choose a ha using this
        refine ⟨.inr ⟨p.t, a, fun i j l => fm.1 (by rw [ha, ha]; exact p.sm l)⟩, fun _ e => (by cases e), fun q e => ?_⟩
        cases e
        rw [hp]; congr 1
        obtain ⟨t, v, sm⟩ := p
        simp only [Tm.map, Tm.mk.injEq, heq_eq_eq, true_and]
        exact funext fun i => (ha i).symm
    choose S s1 s2 using key
    refine ⟨S, fun o o' x x' e e' l => ?_, fun o o' x p e e' => ?_, fun o p e i => ?_, fun o o' p p' e e' l => ?_⟩
    · have := fm.2 l; rw [s1 _ _ e, s1 _ _ e'] at this; exact C.at_lt.lt_iff_lt.1 this
    · refine fm.1 ?_; rw [s1 _ _ e, s2 _ _ e']; exact C.at_th _ _
    · refine fm.1 ?_; rw [s2 _ _ e]; exact C.arg (p.map f fun _ _ l => fm.2 l) i
    · have := fm.2 l; rw [s2 _ _ e, s2 _ _ e'] at this
      rcases C.lt_iff.1 this with ⟨h1, -⟩ | ⟨i, hi⟩
      · exact .inl ((D.nat O E f (fun _ _ l => fm.2 l) p p').2 h1)
      · rw [← s2 _ _ e] at hi
        exact .inr ⟨i, not_lt.1 fun q => hi.not_gt (fm.2 q)⟩
  · rintro ⟨S, N⟩
    rcases isEmpty_or_nonempty O with hO | ⟨⟨o⟩⟩
    · rw [Ordinal.type_eq_zero_of_empty]; exact zero_le
    · obtain ⟨m, -, hm⟩ := (wellFounded_lt (α := O)).has_min univ ⟨o, trivial⟩
      have e₀ : E := by
        rcases e : S m with x | p
        · exact C.at' x
        · exact C.th ⟨p.t, fun i => absurd (N.arg _ _ e i) (hm _ trivial), fun i => absurd (N.arg _ _ e i) (hm _ trivial)⟩
      exact Ordinal.type_le_iff'.2 ⟨(OrderEmbedding.ofStrictMono _ (N.mono C e₀)).ltEmbedding⟩

end LogicUnity.FoothillSystems

namespace LogicUnity.CrossRepo.RoadFoothillBase.Lower

open Jump (ResP Cp)
open FoothillSystems
open Pt

variable {G : Type 1} [LinearOrder G] [OrderBot G] {R : Mm G → Mm G → Prop} {S : G → G → Prop}

/-- **The bridge is an equality iff the blocks below the place have names** in F nested once more, over two points. -/
theorem place_eq_iff [WellFoundedLT G] [Small.{0} G] (hS : Gap S) (h : ResP PM R) {ζ : Ordinal.{0}} (ζ0 : 0 < ζ)
    (hζ : ∀ y, ok y → v ζ 0 ≤ y → Q R (v ζ 0) y) :
    ζ = (RoadFootReachEnds.ends (RoadFootTwoAll.start 1)).rank ↔ ∃ N, Naming (Fn 1).D (Fin 2) ζ.ToType N := by
  obtain ⟨E, _, _, ⟨K⟩⟩ := ex_fn 1 (Fin 2)
  have e := RoadFootRankAll.start_eq 1 K
  have l := marked_place hS h ζ0 hζ K
  rw [← type_le_iff K, Ordinal.type_toType, e]
  exact ⟨fun q => q.le, fun q => le_antisymm q l⟩

/-- **The same with chains**: only the one ordinal `κ`, the rank of the word 0 3, has to be a limit of long chains. -/
theorem place_eq_iff_chain [WellFoundedLT G] [Small.{0} G] (hS : Gap S) (h : ResP PM R) {ζ κ : Ordinal.{0}}
    (hκ : κ = (RoadFootReachEnds.ends (RoadFootTwoAll.start 1)).rank) (ζ0 : 0 < ζ) (hζ : ∀ y, ok y → v ζ 0 ≤ y → Q R (v ζ 0) y)
    (least : ∀ ξ < ζ, 0 < ξ → ∃ y, ok y ∧ v ξ 0 ≤ y ∧ ¬ Q R (v ξ 0) y) :
    ζ = κ ↔ ∀ p < κ, ∀ k, Chain R p κ k := by
  obtain ⟨E, _, _, ⟨K⟩⟩ := ex_fn 1 (Fin 2)
  have e := RoadFootRankAll.start_eq 1 K
  have κ0 : 0 < κ := by
    rw [hκ, e, pos_iff_ne_zero, Ordinal.type_ne_zero_iff_nonempty]; exact ⟨K.at' 0⟩
  constructor
  · rintro rfl; exact (full_iff hS h ζ0).1 hζ
  · intro c
    have f := (full_iff hS h κ0).2 c
    refine le_antisymm (not_lt.1 fun l => ?_) (hκ ▸ marked_rank hS h ζ0 hζ)
    obtain ⟨y, h1, h2, h3⟩ := least κ l κ0
    exact h3 (f y h1 h2)

end LogicUnity.CrossRepo.RoadFoothillBase.Lower
