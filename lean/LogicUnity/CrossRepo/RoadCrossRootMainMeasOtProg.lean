import LogicUnity.CrossRepo.RoadCrossRootMainMeasOtName

/-!
# Embeddings between N(X) and powers of ω over X, by programs on lists

All maps are functions on finite lists that do not look at the order of X. They are defined for every X and keep the order for every linear order X; the proofs are inductions on lists and use neither
ordinals nor that X is a well-order.

* `down`: ω^X → N(X); the list i₁ ≥ … ≥ iₙ goes to the sum of these seeds.
* `up`: N(X) → ω^(ω^(ℕ + X)); the term with seed i and exponents k₁ ≥ … ≥ kₘ goes to the list i, k₁, …, kₘ, where i lies above all numbers.
* `downC_primrec`, `upC_primrec`: they are primitive recursive on codes, without a hypothesis on the order. `norm_primrec`, `lt_primrec`: N(X) and its order are primitive recursive if the order of X is.
* `principle_iff`: let W be any property of linear orders that passes to suborders and from X to ℕ + X. **Then W passes from X to N(X) for all X iff it passes from X to ω^X for all X.**
* `one_iff`: for the names of the calculus with order alone, and W that also passes to products: W passes from X to them for all X iff ω^ℕ has W.
-/

namespace LogicUnity.CrossRepo.MainMeasOt
open Set
open LogicUnity.CrossRepo.MainMeasCalc (Nm Dec nlt nlt_primrec)
open LogicUnity.CrossRepo.MainMeasSum (Tm Down ltG ltG_primrec nrm nrm_primrec)

set_option autoImplicit false

universe u v

section
variable {X : Type v}

/-! ### On codes -/

/-- A list of seeds as a name. -/
def downC (L : List X) : Tm X := L.map fun i => (some i, [])

/-- An exponent as a list over ℕ + X. -/
def upT (t : Nm X) : List (ℕ ⊕ X) := (t.1.elim [] fun i => [Sum.inr i]) ++ t.2.map Sum.inl

/-- A name as a list of lists over ℕ + X. -/
def upC (L : Tm X) : List (List (ℕ ⊕ X)) := L.map upT

theorem downC_primrec [Primcodable X] : Primrec (downC : List X → Tm X) :=
  Primrec.list_map Primrec.id ((Primrec.option_some.comp Primrec.snd).pair (Primrec.const []))

theorem upT_primrec [Primcodable X] : Primrec (upT : Nm X → List (ℕ ⊕ X)) := by
  refine Primrec.list_append.comp ?_ (Primrec.list_map Primrec.snd (Primrec.sumInl.comp Primrec.snd))
  refine (Primrec.option_casesOn (o := fun t : Nm X => t.1) (f := fun _ => ([] : List (ℕ ⊕ X))) (g := fun _ i => [Sum.inr i]) Primrec.fst (Primrec.const _)
    (Primrec.list_cons.comp (Primrec.sumInr.comp Primrec.snd) (Primrec.const []))).of_eq fun t => ?_
  rcases t with ⟨_ | i, l⟩ <;> rfl

theorem upC_primrec [Primcodable X] : Primrec (upC : Tm X → List (List (ℕ ⊕ X))) := Primrec.list_map Primrec.id (upT_primrec.comp Primrec.snd)
end

section
variable {X : Type v} [LinearOrder X]

section
variable [Primcodable X] (hX : PrimrecRel fun i j : X => i < j)
include hX

/-- Whether a list is a normal name is primitive recursive in the order. -/
theorem norm_primrec : PrimrecPred (Norm : Tm X → Prop) := (Primrec.eq.comp (nrm_primrec hX) Primrec.id).of_eq fun L => (nor_iff L).symm

/-- So is the order of N(X), on codes. -/
theorem lt_primrec : Primrec₂ (ltG (nlt (I := X))) := ltG_primrec (nlt_primrec hX)
end

/-! ### ω^X into N(X) -/

theorem down_mono : StrictMono fun i : X => brk ((some i, []) : Nm X) := fun _ _ l => Prod.Lex.toLex_lt_toLex.mpr (.inl (WithBot.coe_lt_coe.mpr l))

/-- **ω^X embeds into N(X)**, for every linear order X. -/
def down : Pw X ↪o Nor X := OrderEmbedding.ofStrictMono
  (fun L => ⟨downC L.1, fun t ht => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht; exact List.Pairwise.nil,
    List.pairwise_map.mpr (L.2.imp fun {i j} l => by rw [← Bool.not_eq_true, nlt_brk List.Pairwise.nil List.Pairwise.nil, down_mono.lt_iff_lt]; exact not_lt.mpr l)⟩)
  fun L L' l => by
    change (downC L.1).map brk < (downC L'.1).map brk
    rw [downC, downC, List.map_map, List.map_map]
    exact (map_lt down_mono).mpr l

theorem down_val (L : Pw X) : (down L).1 = downC L.1 := rfl

/-! ### N(X) into ω^(ω^(ℕ + X)) -/

/-- The list i, k₁, …, kₘ over ℕ + X. -/
def upL (t : Nm X) : List (ℕ ⊕ₗ X) := upT t

theorem inl_mono : StrictMono (Sum.inlₗ : ℕ → ℕ ⊕ₗ X) := fun _ _ l => Sum.Lex.inl_lt_inl_iff.mpr l

omit [LinearOrder X] in
theorem upL_none (l : List ℕ) : upL ((none, l) : Nm X) = l.map Sum.inlₗ := rfl
omit [LinearOrder X] in
theorem upL_some (i : X) (l : List ℕ) : upL ((some i, l) : Nm X) = Sum.inrₗ i :: l.map Sum.inlₗ := rfl

theorem upL_down {t : Nm X} (h : Dec t.2) : (upL t).Pairwise (· ≥ ·) := by
  have low : (t.2.map (Sum.inlₗ : ℕ → ℕ ⊕ₗ X)).Pairwise (· ≥ ·) := List.pairwise_map.mpr (h.imp fun l => inl_mono.monotone l)
  obtain ⟨_ | i, l⟩ := t
  · exact low
  · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, low⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
    exact (Sum.Lex.inl_lt_inr k i).le

theorem upL_mono : ∀ {t t' : Nm X}, brk t < brk t' → upL t < upL t'
  | (none, l), (none, l'), h => by
    rcases Prod.Lex.toLex_lt_toLex.mp h with k | k
    · exact absurd k (lt_irrefl (⊥ : WithBot X))
    · exact (map_lt inl_mono).mpr k.2
  | (none, []), (some j, l'), _ => by
    change ([] : List (ℕ ⊕ₗ X)) < Sum.inrₗ j :: l'.map Sum.inlₗ
    exact List.nil_lt_cons _ _
  | (none, k :: l), (some j, l'), _ => by
    change (Sum.inlₗ k :: l.map Sum.inlₗ : List (ℕ ⊕ₗ X)) < Sum.inrₗ j :: l'.map Sum.inlₗ
    exact lex_cons.mpr (.inl (Sum.Lex.inl_lt_inr k j))
  | (some i, l), (none, l'), h => by
    rcases Prod.Lex.toLex_lt_toLex.mp h with k | k
    · exact absurd k (not_lt_bot (a := (i : WithBot X)))
    · exact absurd k.1 (Option.some_ne_none i)
  | (some i, l), (some j, l'), h => by
    change (Sum.inrₗ i :: l.map Sum.inlₗ : List (ℕ ⊕ₗ X)) < Sum.inrₗ j :: l'.map Sum.inlₗ
    rcases Prod.Lex.toLex_lt_toLex.mp h with k | k
    · exact lex_cons.mpr (.inl (Sum.Lex.inr_lt_inr_iff.mpr (WithBot.coe_lt_coe.mp k)))
    · exact lex_cons.mpr (.inr ⟨congrArg (Sum.inrₗ : X → ℕ ⊕ₗ X) (Option.some.inj k.1), (map_lt inl_mono).mpr k.2⟩)

/-- An exponent of N(X) as an element of ω^(ℕ + X). -/
def upE (p : Exp X) : Pw (ℕ ⊕ₗ X) := ⟨upL (trm p), upL_down (ofLex p).2.2⟩

theorem upE_mono : StrictMono (upE : Exp X → Pw (ℕ ⊕ₗ X)) := fun _ _ l => upL_mono (brk_trm.mpr l)

/-- **N(X) embeds into ω^(ω^(ℕ + X))**, for every linear order X. -/
noncomputable def up : Nor X ↪o Pw (Pw (ℕ ⊕ₗ X)) := Nor.iso.symm.toOrderEmbedding.trans (Pw.map upE_mono)

/-- On codes this is the program `upC`. -/
theorem up_val (L : Nor X) : (up L).1.map Subtype.val = upC L.1 := by
  obtain ⟨M, rfl⟩ := Nor.iso.surjective L
  have e : (up (Nor.iso M)).1 = M.1.map upE := by
    change (Pw.map upE_mono (Nor.iso.symm (Nor.iso M))).1 = _
    rw [OrderIso.symm_apply_apply]; rfl
  rw [e, List.map_map]
  change _ = (M.1.map trm).map upT
  rw [List.map_map]; rfl

/-- ω^ℕ embeds into N(X), by the constants: the names without seeds of one term. -/
def cons : Pw ℕ ↪o One X := OrderEmbedding.ofStrictMono (fun l => toLex (⊥, l)) fun _ _ h => Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, h⟩)
end

/-! ### Principles -/

/-- **N(X) and ω^X preserve the same properties.** W is any property of linear orders that passes to suborders and from X to ℕ + X. -/
theorem principle_iff (W : ∀ (X : Type u) [LinearOrder X], Prop) (emb : ∀ (A B : Type u) [LinearOrder A] [LinearOrder B], (A ↪o B) → W B → W A)
    (sum : ∀ (X : Type u) [LinearOrder X], W X → W (ℕ ⊕ₗ X)) :
    (∀ (X : Type u) [LinearOrder X], W X → W (Nor X)) ↔ ∀ (X : Type u) [LinearOrder X], W X → W (Pw X) :=
  ⟨fun H X _ h => emb _ _ down (H X h), fun H X _ h => emb _ _ up (H _ (H _ (sum X h)))⟩

/-- A new least element is no more than ℕ in front. -/
def botSum {X : Type v} [LinearOrder X] : WithBot X ↪o ℕ ⊕ₗ X := OrderEmbedding.ofStrictMono (fun a : Option X => a.elim (Sum.inlₗ 0) Sum.inrₗ) fun
  | none, none, h => absurd h (lt_irrefl (⊥ : WithBot X))
  | none, some j, _ => Sum.Lex.inl_lt_inr 0 j
  | some i, none, h => absurd h (not_lt_bot (a := (i : WithBot X)))
  | some _, some _, h => Sum.Lex.inr_lt_inr_iff.mpr (WithBot.coe_lt_coe.mp h)

/-- **Order alone**: the principle is one statement, about ω^ℕ. -/
theorem one_iff (W : ∀ (X : Type) [LinearOrder X], Prop) (emb : ∀ (A B : Type) [LinearOrder A] [LinearOrder B], (A ↪o B) → W B → W A)
    (sum : ∀ (X : Type) [LinearOrder X], W X → W (ℕ ⊕ₗ X)) (prod : ∀ (A B : Type) [LinearOrder A] [LinearOrder B], W A → W B → W (A ×ₗ B)) (nat : W ℕ) :
    (∀ (X : Type) [LinearOrder X], W X → W (One X)) ↔ W (Pw ℕ) :=
  ⟨fun H => emb _ _ cons (H ℕ nat), fun H X _ h => prod _ _ (emb _ _ botSum (sum X h)) H⟩

/-- Being a well-order is such a property; so both sides of `principle_iff` hold for it. -/
theorem wo_example : (∀ (X : Type u) [LinearOrder X], WellFoundedLT X → WellFoundedLT (Nor X)) ∧ ∀ (X : Type u) [LinearOrder X], WellFoundedLT X → WellFoundedLT (Pw X) :=
  ⟨fun _ _ _ => inferInstance, fun _ _ _ => inferInstance⟩

end LogicUnity.CrossRepo.MainMeasOt
