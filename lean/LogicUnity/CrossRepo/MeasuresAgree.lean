import LogicUnity.CrossRepo.MixedIterUlt
import LogicUnity.CrossRepo.ImageInvarianceInitial

/-! All normal measures agree on first-order properties of order and facts.

`AEL As R`: for `A₀`-almost every `x₀`, …, for `Aₙ₋₁`-almost every `xₙ₋₁`, `R [x₀, …, xₙ₋₁]`.

`measures_agree`: for lists of normal measures `As`, `Bs` of the same length on one well-order,
every first-order formula over order and the facts of the image system with completion, with
parameters, holds `As`-almost everywhere exactly when it holds `Bs`-almost everywhere.  In
particular two normal measures contain the same definable sets (`definable_mem`), and
increasing tuples of seeds of any two iterations satisfy the same formulas (`seeds_type`).

Proof.  Iterate along the index set `ℕ ×ₗ ℕ`, with the measures `A r, B r, A r, B r, …` in
block `r`, and again with `B r, A r, B r, A r, …`.  Moving every index one step up inside its
block embeds each ultrapower into the other, so the two are isomorphic well-orders.  Elements
below the first seed of block `r` have support in earlier blocks, so the embeddings send the
part below that seed into the part below the corresponding seed; an isomorphism of well-orders
then sends the first seed of each block to the first seed of the same block, and constants to
constants (`seeds_match`).  Facts depend only on the order, so the isomorphism preserves all
formulas (`sat_iso`), and Łoś's theorem on both sides gives the statement. -/

namespace LogicUnity.CrossRepo.MeasuresAgree

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.MixedIter
open LogicUnity.CrossRepo.FactLogic (Fm Sat bd sat_congr push)
open LogicUnity.CrossRepo.ImageInvariance (fact_initial)
open LogicUnity.CrossRepo.CompletionLos (range_getD)

set_option linter.unusedSectionVars false

universe u v

local notation "Fct" => SubtleOmega.Fact

/-! ### Seeds and the iterated quantifier -/

section General

variable {Ω : Type u} [LinearOrder Ω]

/-- The iterated measure quantifier along a list of measures. -/
def AEL : List (NormalMeasure Ω) → (List Ω → Prop) → Prop
  | [], R => R []
  | A :: As, R => {x | AEL As (fun xs => R (x :: xs))} ∈ A.U

variable {I : Type v} [LinearOrder I] [WellFoundedLT I] (S : I → NormalMeasure Ω)

theorem Q_ael : ∀ (L : List I), L.Nodup → ∀ (R : List Ω → Prop) (b : I → Ω),
    Q S L {s | R (L.map s)} b ↔ AEL (L.map S) R
  | [], _, _, _ => Iff.rfl
  | i :: L, nd, R, b => by
    obtain ⟨hi, nd'⟩ := List.nodup_cons.mp nd
    have es : {x | Q S L {s | R ((i :: L).map s)} (Function.update b i x)} =
        {x | AEL (L.map S) (fun xs => R (x :: xs))} := by
      ext x
      change Q S L {s | R (s i :: L.map s)} (Function.update b i x) ↔
        AEL (L.map S) (fun xs => R (x :: xs))
      rw [← Q_ael L nd' (fun xs => R (x :: xs)) (Function.update b i x)]
      constructor
      · intro h
        refine Q_mono S L ?_ _ (Q_fix S L _ _ h)
        rintro s ⟨r, fx⟩
        have e : s i = x := by rw [fx i hi, Function.update_self]
        change R (x :: L.map s)
        rw [← e]
        exact r
      · intro h
        refine Q_mono S L ?_ _ (Q_fix S L _ _ h)
        rintro s ⟨r, fx⟩
        have e : s i = x := by rw [fx i hi, Function.update_self]
        change R (s i :: L.map s)
        rw [e]
        exact r
    change {x | Q S L {s | R ((i :: L).map s)} (Function.update b i x)} ∈ (S i).U ↔
      {x | AEL (L.map S) (fun xs => R (x :: xs))} ∈ (S i).U
    rw [es]

theorem ae_env (v : ℕ → Ω) : ∀ (L : List I) (k : ℕ),
    AE S {s | val S (((L.map (seed S)).foldr push (fun k => konst S (v k))) k) s =
      ((L.map s).foldr push v) k}
  | [], k => val_konst S (v k)
  | i :: _, 0 => val_seed S i
  | _ :: L, k + 1 => ae_env v L k

variable [WellFoundedLT Ω] [Nonempty I]

/-- **Truth at seeds and constants is truth almost everywhere.** -/
theorem seeds_sat (L : List I) (pw : L.Pairwise (· < ·)) (φ : Fm) (v : ℕ → Ω) :
    Sat φ ((L.map (seed S)).foldr push (fun k => konst S (v k))) ↔
      AEL (L.map S) (fun xs => Sat φ (xs.foldr push v)) := by
  classical
  let w : ℕ → Ult S := (L.map (seed S)).foldr push (fun k => konst S (v k))
  have e : AE S {s | ∀ k ∈ List.range (bd φ), val S (w k) s = ((L.map s).foldr push v) k} :=
    (pres S).ae_list (List.range (bd φ))
      (fun k => {s | val S (w k) s = ((L.map s).foldr push v) k}) fun k _ => ae_env S v L k
  have key : ∀ s, (∀ k ∈ List.range (bd φ), val S (w k) s = ((L.map s).foldr push v) k) →
      (Sat φ (GenLos.vals (pres S) w s) ↔ Sat φ ((L.map s).foldr push v)) := fun s es =>
    sat_congr φ fun k hk => es k (List.mem_range.mpr hk)
  have T1s : Sup L.toFinset {s : I → Ω | Sat φ ((L.map s).foldr push v)} := by
    intro s s' a hs
    have em : L.map s = L.map s' :=
      List.map_congr_left fun i hi => a i (List.mem_toFinset.mpr hi)
    change Sat φ ((L.map s').foldr push v)
    rw [← em]
    exact hs
  have el : srt L.toFinset = L := (srt_unique pw fun i => List.mem_toFinset.symm).symm
  have step1 : Sat φ w ↔ AE S {s | Sat φ ((L.map s).foldr push v)} := by
    rw [GenLos.los_fm (pres S) φ w]
    change AE S {s | Sat φ (GenLos.vals (pres S) w s)} ↔ _
    constructor
    · intro h
      exact (h.inter e).mono fun s hs => (key s hs.2).mp hs.1
    · intro h
      exact (h.inter e).mono fun s hs => (key s hs.2).mpr hs.1
  refine step1.trans ?_
  have nd : L.Nodup := pw.imp ne_of_lt
  constructor
  · intro h
    have q := h.at T1s (dflt S)
    rw [el] at q
    exact (Q_ael S L nd _ _).mp q
  · intro h
    refine ae_of_sup T1s fun b => ?_
    rw [el]
    exact (Q_ael S L nd _ _).mpr h

end General

/-! ### Isomorphic well-orders -/

section Iso

theorem iso_point {X Y : Type*} [LinearOrder X] [WellFoundedLT X] [LinearOrder Y]
    [WellFoundedLT Y] (h : X ≃o Y) {f : X → Y} {g : Y → X} (hf : StrictMono f)
    (hg : StrictMono g) {a : X} {a' : Y} (fa : ∀ x < a, f x < a') (ga : ∀ y < a', g y < a) :
    h a = a' := by
  rcases lt_trichotomy (h a) a' with l | e | l
  · have c : (g ∘ h) a < a := ga _ l
    exact absurd (hg.comp h.strictMono).le_apply (not_le.mpr c)
  · exact e
  · have l' : h.symm a' < a := by
      have := h.symm.strictMono l
      rwa [h.symm_apply_apply] at this
    have c : (f ∘ h.symm) a' < a' := fa _ l'
    exact absurd (hf.comp h.symm.strictMono).le_apply (not_le.mpr c)

/-- Well-orders that embed into each other are isomorphic. -/
theorem exists_iso {X Y : Type u} [LinearOrder X] [WellFoundedLT X] [LinearOrder Y]
    [WellFoundedLT Y] {f : X → Y} {g : Y → X} (hf : StrictMono f) (hg : StrictMono g) :
    Nonempty (X ≃o Y) := by
  have e : Ordinal.type (α := X) (· < ·) = Ordinal.type (α := Y) (· < ·) :=
    le_antisymm (RelEmbedding.ordinal_type_le (OrderEmbedding.ofStrictMono f hf).ltEmbedding)
      (RelEmbedding.ordinal_type_le (OrderEmbedding.ofStrictMono g hg).ltEmbedding)
  obtain ⟨r⟩ := Ordinal.type_eq.mp e
  exact ⟨OrderIso.ofRelIsoLT r⟩

theorem push_map {X Y : Type*} (h : X → Y) (x : X) (v : ℕ → X) :
    (fun k => h (push x v k)) = push (h x) (fun k => h (v k)) := by
  funext k
  cases k <;> rfl

theorem foldr_push_map {X Y : Type*} (h : X → Y) (c : ℕ → X) : ∀ ps : List X,
    (fun k => h ((ps.foldr push c) k)) = (ps.map h).foldr push (fun k => h (c k))
  | [] => rfl
  | p :: ps => by
    change (fun k => h (push p (ps.foldr push c) k)) =
      push (h p) ((ps.map h).foldr push fun k => h (c k))
    rw [push_map, foldr_push_map h c ps]

/-- **An isomorphism of well-orders preserves all formulas.** -/
theorem sat_iso {X Y : Type u} [LinearOrder X] [WellFoundedLT X] [LinearOrder Y]
    [WellFoundedLT Y] (h : X ≃o Y) (nomax : ∀ a : X, ∃ b, a < b) :
    ∀ (φ : Fm) (v : ℕ → X), Sat φ v ↔ Sat φ (fun k => h (v k))
  | .lt _ _, _ => h.lt_iff_lt.symm
  | .eq _ _, _ => h.injective.eq_iff.symm
  | .fact I l, v => by
    have e : I.map (fun k => h (v k)) = (I.map v).map h := by
      rw [List.map_map]
      rfl
    change Fct (I.map v) l ↔ Fct (I.map (fun k => h (v k))) l
    rw [e]
    exact fact_initial h.strictMono (fun a p _ => ⟨h.symm p, h.apply_symm_apply p⟩) nomax
      (I.map v) l
  | .neg φ, v => not_congr (sat_iso h nomax φ v)
  | .and φ ψ, v => and_congr (sat_iso h nomax φ v) (sat_iso h nomax ψ v)
  | .ex φ, v => by
    change (∃ x, Sat φ (push x v)) ↔ ∃ y, Sat φ (push y (fun k => h (v k)))
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨h x, ?_⟩
      rw [← push_map]
      exact (sat_iso h nomax φ _).mp hx
    · rintro ⟨y, hy⟩
      refine ⟨h.symm y, (sat_iso h nomax φ _).mpr ?_⟩
      rw [push_map, h.apply_symm_apply]
      exact hy

end Iso

/-! ### Two alternating iterations -/

section Blocks

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- The index set: blocks of length `ω`. -/
abbrev Idx : Type := ℕ ×ₗ ℕ

/-- The first index of block `r`. -/
def blk (r : ℕ) : Idx := toLex (r, 0)

/-- One step up inside the block. -/
def sig (i : Idx) : Idx := toLex ((ofLex i).1, (ofLex i).2 + 1)

theorem idx_lt {i j : Idx} : i < j ↔
    (ofLex i).1 < (ofLex j).1 ∨ (ofLex i).1 = (ofLex j).1 ∧ (ofLex i).2 < (ofLex j).2 :=
  Prod.Lex.toLex_lt_toLex (x := ofLex i) (y := ofLex j)

theorem sig_mono : StrictMono sig := by
  intro i j h
  rcases idx_lt.mp h with h | ⟨e, h⟩
  · exact idx_lt.mpr (Or.inl h)
  · exact idx_lt.mpr (Or.inr ⟨e, Nat.succ_lt_succ h⟩)

theorem blk_mono : StrictMono blk := fun _ _ h => idx_lt.mpr (Or.inl h)

theorem sig_lt_blk {j : Idx} {r : ℕ} (h : j < blk r) : sig j < blk r := by
  rcases idx_lt.mp h with h | ⟨-, h⟩
  · exact idx_lt.mpr (Or.inl h)
  · exact absurd h (Nat.not_lt_zero _)

/-- In block `r`: `A r` at even places, `B r` at odd places. -/
def alt (A B : ℕ → NormalMeasure Ω) (i : Idx) : NormalMeasure Ω :=
  if (ofLex i).2 % 2 = 0 then A (ofLex i).1 else B (ofLex i).1

theorem alt_sig (A B : ℕ → NormalMeasure Ω) (i : Idx) : alt B A (sig i) = alt A B i := by
  have e1 : (ofLex (sig i)).1 = (ofLex i).1 := rfl
  have e2 : (ofLex (sig i)).2 = (ofLex i).2 + 1 := rfl
  unfold alt
  rw [e1, e2]
  by_cases h : (ofLex i).2 % 2 = 0
  · have h' : ¬ ((ofLex i).2 + 1) % 2 = 0 := by omega
    rw [if_neg h', if_pos h]
  · have h' : ((ofLex i).2 + 1) % 2 = 0 := by omega
    rw [if_pos h', if_neg h]

theorem alt_blk (A B : ℕ → NormalMeasure Ω) (r : ℕ) : alt A B (blk r) = A r := rfl

theorem nomax (S : Idx → NormalMeasure Ω) (a : Ult S) : ∃ b, a < b := by
  obtain ⟨g, rfl⟩ : ∃ g, a = mk S g := ⟨out S a, (mk_out S a).symm⟩
  refine ⟨seed S (blk (g.F.sup (fun j => (ofLex j).1) + 1)), lt_seed_of_sup S fun j hj => ?_⟩
  exact idx_lt.mpr (Or.inl (Nat.lt_succ_of_le
    (Finset.le_sup (f := fun j : Idx => (ofLex j).1) hj)))

/-- Below a constant there are only constants. -/
theorem const_of_lt_konst (S : Idx → NormalMeasure Ω) {x : Ult S} {c : Ω}
    (h : x < konst S c) : ∃ c', x = konst S c' := by
  obtain ⟨g, rfl, lo⟩ := below_seed S (h.trans (konst_lt_seed S c (blk 0)))
  have e : g.F = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
    rcases idx_lt.mp (lo j hj) with l | ⟨-, l⟩
    · exact Nat.not_lt_zero _ l
    · exact Nat.not_lt_zero _ l
  exact ⟨_, mk_empty S e⟩

/-- **The two alternating iterations are isomorphic, by a map that sends the first seed of
each block to the first seed of the same block and constants to constants.** -/
theorem seeds_match (A B : ℕ → NormalMeasure Ω) :
    ∃ h : Ult (alt A B) ≃o Ult (alt B A),
      (∀ r, h (seed (alt A B) (blk r)) = seed (alt B A) (blk r)) ∧
      ∀ c, h (konst (alt A B) c) = konst (alt B A) c := by
  have m1 : ∀ i, alt B A (sig i) = alt A B i := alt_sig A B
  have m2 : ∀ i, alt A B (sig i) = alt B A i := alt_sig B A
  have hf := emb_strictMono (alt A B) (alt B A) sig_mono m1
  have hg := emb_strictMono (alt B A) (alt A B) sig_mono m2
  obtain ⟨h⟩ := exists_iso hf hg
  refine ⟨h, fun r => ?_, fun c => ?_⟩
  · refine iso_point h hf hg ?_ ?_
    · intro x hx
      obtain ⟨g0, rfl, lo⟩ := below_seed (alt A B) hx
      rw [emb_mk]
      refine lt_seed_of_sup (alt B A) fun j hj => ?_
      obtain ⟨j0, hj0, rfl⟩ := Finset.mem_image.mp hj
      exact sig_lt_blk (lo j0 hj0)
    · intro x hx
      obtain ⟨g0, rfl, lo⟩ := below_seed (alt B A) hx
      rw [emb_mk]
      refine lt_seed_of_sup (alt A B) fun j hj => ?_
      obtain ⟨j0, hj0, rfl⟩ := Finset.mem_image.mp hj
      exact sig_lt_blk (lo j0 hj0)
  · refine iso_point h hf hg ?_ ?_
    · intro x hx
      obtain ⟨c', rfl⟩ := const_of_lt_konst (alt A B) hx
      rw [emb_konst]
      exact (konst_lt (alt B A)).mpr ((konst_lt (alt A B)).mp hx)
    · intro x hx
      obtain ⟨c', rfl⟩ := const_of_lt_konst (alt B A) hx
      rw [emb_konst]
      exact (konst_lt (alt A B)).mpr ((konst_lt (alt B A)).mp hx)

theorem agree_fun (A B : ℕ → NormalMeasure Ω) (n : ℕ) (φ : Fm) (v : ℕ → Ω) :
    AEL ((List.range n).map A) (fun xs => Sat φ (xs.foldr push v)) ↔
      AEL ((List.range n).map B) (fun xs => Sat φ (xs.foldr push v)) := by
  obtain ⟨h, hs, hk⟩ := seeds_match A B
  let L : List Idx := (List.range n).map blk
  have pw : L.Pairwise (· < ·) :=
    List.pairwise_map.mpr (List.pairwise_lt_range.imp fun l => blk_mono l)
  have eA : L.map (alt A B) = (List.range n).map A := by
    rw [List.map_map]
    rfl
  have eB : L.map (alt B A) = (List.range n).map B := by
    rw [List.map_map]
    rfl
  have e1 : (L.map (seed (alt A B))).map h = L.map (seed (alt B A)) := by
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hi
    exact hs r
  have e2 : (fun k => h (konst (alt A B) (v k))) = fun k => konst (alt B A) (v k) :=
    funext fun k => hk _
  rw [← eA, ← eB, ← seeds_sat (alt A B) L pw φ v, ← seeds_sat (alt B A) L pw φ v,
    sat_iso h (nomax _) φ, foldr_push_map, e1, e2]

/-- **All normal measures agree on first-order properties of order and facts.**  For lists
`As`, `Bs` of normal measures of the same length, a formula with parameters `v` holds for
`As`-almost every tuple exactly when it holds for `Bs`-almost every tuple. -/
theorem measures_agree (As Bs : List (NormalMeasure Ω)) (len : As.length = Bs.length)
    (φ : Fm) (v : ℕ → Ω) :
    AEL As (fun xs => Sat φ (xs.foldr push v)) ↔ AEL Bs (fun xs => Sat φ (xs.foldr push v)) := by
  cases As with
  | nil =>
    have e : Bs = [] := List.length_eq_zero_iff.mp len.symm
    subst e
    exact Iff.rfl
  | cons A0 As' =>
    cases Bs with
    | nil => simp at len
    | cons B0 Bs' =>
      have key := agree_fun (fun j => (A0 :: As').getD j A0) (fun j => (B0 :: Bs').getD j B0)
        (A0 :: As').length φ v
      rw [range_getD (A0 :: As') A0, len, range_getD (B0 :: Bs') B0] at key
      exact key

/-- **Two normal measures contain the same definable sets**, parameters allowed. -/
theorem definable_mem (A B : NormalMeasure Ω) (φ : Fm) (v : ℕ → Ω) :
    {x | Sat φ (push x v)} ∈ A.U ↔ {x | Sat φ (push x v)} ∈ B.U :=
  measures_agree [A] [B] rfl φ v

/-- **Increasing tuples of seeds of any two iterations satisfy the same formulas**, with
constants as parameters. -/
theorem seeds_type {I J : Type v} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (S : I → NormalMeasure Ω)
    (S' : J → NormalMeasure Ω) {L : List I} {L' : List J} (pw : L.Pairwise (· < ·))
    (pw' : L'.Pairwise (· < ·)) (len : L.length = L'.length) (φ : Fm) (v : ℕ → Ω) :
    Sat φ ((L.map (seed S)).foldr push (fun k => konst S (v k))) ↔
      Sat φ ((L'.map (seed S')).foldr push (fun k => konst S' (v k))) := by
  rw [seeds_sat S L pw φ v, seeds_sat S' L' pw' φ v]
  exact measures_agree _ _ (by simp [len]) φ v

end Blocks

end LogicUnity.CrossRepo.MeasuresAgree

#print axioms LogicUnity.CrossRepo.MeasuresAgree.seeds_sat
#print axioms LogicUnity.CrossRepo.MeasuresAgree.seeds_match
#print axioms LogicUnity.CrossRepo.MeasuresAgree.measures_agree
#print axioms LogicUnity.CrossRepo.MeasuresAgree.definable_mem
#print axioms LogicUnity.CrossRepo.MeasuresAgree.seeds_type
