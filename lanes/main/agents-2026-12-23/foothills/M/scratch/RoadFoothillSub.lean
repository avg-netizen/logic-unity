import RoadFoothillTwo

/-!
# A smaller system has a smaller collapse

If the terms of a system D' can be read as terms of D, with the order kept and with the same arguments up to points, then every collapse of D contains a collapse of D' (`Col.sub`). The systems may have
infinitely many constructors, so this applies to nested collapses, too. Example: every system in which one constructor, with some arguments fixed at points, compares its two free arguments with the
smaller one first has a collapse of type at least ε₀ (`eps_le_of_sub`).
-/

namespace LogicUnity.FoothillSystems
open Ordinal Set

variable {T T' : Type} {ar : T → ℕ} {ar' : T' → ℕ} {D : Sys ar} {D' : Sys ar'} {X X' E : Type} [LinearOrder X] [LinearOrder X'] [LinearOrder E]

/-- **Collapses are monotone in the system.** P is the part of E in which the reading F of D'-terms is defined. -/
theorem Col.sub (C : Col D X E) (P : Set E) (a : X' → E) (ha : StrictMono a) (aP : ∀ x, a x ∈ P) (F : ∀ p : Tm ar' E, (∀ i, p.v i ∈ P) → Tm ar E)
    (FP : ∀ p hp, C.th (F p hp) ∈ P) (low : ∀ x p hp, a x < C.th (F p hp)) (up : ∀ p hp i, ∃ j, p.v i ≤ (F p hp).v j)
    (dn : ∀ p hp j, (∃ i, (F p hp).v j ≤ p.v i) ∨ ∃ x, (F p hp).v j = C.at' x) (ord : ∀ p hp q hq, D'.lt E p q → D.lt E (F p hp) (F q hq)) :
    ∃ G : Set E, G ⊆ P ∧ ∃ C' : Col D' X' G, ∀ x, (C'.at' x).1 = a x := by
  let G : Set E := ⋂₀ {S | (∀ x, a x ∈ S) ∧ ∀ p hp, (∀ i, p.v i ∈ S) → C.th (F p hp) ∈ S}
  have GP : G ⊆ P := fun e he => he P ⟨aP, fun p hp _ => FP p hp⟩
  have Gth : ∀ p hp, (∀ i, p.v i ∈ G) → C.th (F p hp) ∈ G := fun p hp h S hS => hS.2 p hp fun i => h i S hS
  let L : Tm ar' G → Tm ar' E := fun p => p.map Subtype.val fun _ _ h => h
  have LP : ∀ p i, (L p).v i ∈ P := fun p i => GP (p.v i).2
  refine ⟨G, GP, ⟨{
    at' := fun x => ⟨a x, fun S hS => hS.1 x⟩
    th := fun p => ⟨C.th (F (L p) (LP p)), Gth _ _ fun i => (p.v i).2⟩
    at_lt := fun x y h => ha h
    at_th := fun x p => low x _ _
    arg := fun p i => ?_
    th_lt := fun p q l hp => ?_
    gen := fun S h1 h2 e => ?_ }, fun _ => rfl⟩⟩
  · obtain ⟨j, hj⟩ := up (L p) (LP p) i
    exact (show (p.v i).1 ≤ (F (L p) (LP p)).v j from hj).trans_lt (C.arg _ j)
  · refine C.th_lt _ _ (ord _ _ _ _ ((D'.nat G E Subtype.val (fun _ _ h => h) p q).1 l)) fun j => ?_
    rcases dn (L p) (LP p) j with ⟨i, hi⟩ | ⟨x, hx⟩
    · exact hi.trans_lt (hp i)
    · rw [hx]; exact C.at_th _ _
  · have := e.2 {y | ∃ h : y ∈ G, (⟨y, h⟩ : G) ∈ S} ⟨fun x => ⟨_, h1 x⟩, fun p hp h => ?_⟩
    · exact this.2
    · let p' : Tm ar' G := ⟨p.t, fun i => ⟨p.v i, (h i).1⟩, fun i j l => p.sm l⟩
      exact ⟨Gth p hp fun i => (h i).1, h2 p' fun i => (h i).2⟩

theorem type_sub_le [WellFoundedLT E] (G : Set E) : typeLT G ≤ typeLT E :=
  type_le_iff'.2 ⟨⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩⟩

open scoped Ordinal in
/-- If D contains, over the points above two given ones, a constructor of two arguments with the smaller one first, then its collapse has type at least ε₀. -/
theorem eps_le_of_sub [WellFoundedLT E] (C : Col D X E) (P : Set E) (a : Fin 2 → E) (ha : StrictMono a) (aP : ∀ x, a x ∈ P) (F : ∀ p : Tm First.ar E, (∀ i, p.v i ∈ P) → Tm ar E)
    (FP : ∀ p hp, C.th (F p hp) ∈ P) (low : ∀ x p hp, a x < C.th (F p hp)) (up : ∀ p hp i, ∃ j, p.v i ≤ (F p hp).v j)
    (dn : ∀ p hp j, (∃ i, (F p hp).v j ≤ p.v i) ∨ ∃ x, (F p hp).v j = C.at' x) (ord : ∀ p hp q hq, First.D.lt E p q → D.lt E (F p hp) (F q hq)) : ε₀ ≤ typeLT E := by
  obtain ⟨G, -, C', -⟩ := C.sub P a ha aP F FP low up dn ord
  rw [← First.type_eq C']
  exact type_sub_le G

section unique
variable {E' : Type} [LinearOrder E']
/-- The same term in two collapses. -/
inductive Col.Same (C : Col D X E) (C' : Col D X E') : E → E' → Prop
  | pt (x : X) : Same C C' (C.at' x) (C'.at' x)
  | th (s : T) (v : Fin (ar s) → E) (hv : StrictMono v) (w : Fin (ar s) → E') (hw : StrictMono w) (h : ∀ i, Same C C' (v i) (w i)) : Same C C' (C.th ⟨s, v, hv⟩) (C'.th ⟨s, w, hw⟩)

theorem Col.same_lt [WellFoundedLT E] (C : Col D X E) (C' : Col D X E') : ∀ a b : E, ∀ a' b' : E', Col.Same C C' a a' → Col.Same C C' b b' → (a < b ↔ a' < b') ∧ (b < a ↔ b' < a') := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a iha =>
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ihb =>
  intro a' b' ha hb
  cases ha with
  | pt x =>
    cases hb with
    | pt y => exact ⟨C.at_lt.lt_iff_lt.trans C'.at_lt.lt_iff_lt.symm, C.at_lt.lt_iff_lt.trans C'.at_lt.lt_iff_lt.symm⟩
    | th s v hv w hw h => exact ⟨iff_of_true (C.at_th _ _) (C'.at_th _ _), iff_of_false (C.at_th _ _).asymm (C'.at_th _ _).asymm⟩
  | th s v hv w hw h =>
    cases hb with
    | pt y => exact ⟨iff_of_false (C.at_th _ _).asymm (C'.at_th _ _).asymm, iff_of_true (C.at_th _ _) (C'.at_th _ _)⟩
    | th s1 v1 hv1 w1 hw1 h1 =>
      have pp : ∀ i j, (v i < v1 j ↔ w i < w1 j) ∧ (v1 j < v i ↔ w1 j < w i) := fun i j => iha _ (C.arg ⟨s, v, hv⟩ i) _ _ _ (h i) (h1 j)
      have p1 : ∀ i, (v i < C.th ⟨s1, v1, hv1⟩ ↔ w i < C'.th ⟨s1, w1, hw1⟩) ∧ (C.th ⟨s1, v1, hv1⟩ < v i ↔ C'.th ⟨s1, w1, hw1⟩ < w i) := fun i =>
        iha _ (C.arg ⟨s, v, hv⟩ i) _ _ _ (h i) (.th s1 v1 hv1 w1 hw1 h1)
      have p2 : ∀ j, (C.th ⟨s, v, hv⟩ < v1 j ↔ C'.th ⟨s, w, hw⟩ < w1 j) ∧ (v1 j < C.th ⟨s, v, hv⟩ ↔ w1 j < C'.th ⟨s, w, hw⟩) := fun j =>
        ihb _ (C.arg ⟨s1, v1, hv1⟩ j) _ _ (.th s v hv w hw h) (h1 j)
      constructor
      · rw [C.lt_iff, C'.lt_iff]
        refine or_congr (and_congr (D.pattern hv hv1 hw hw1 (fun i j => (pp i j).1) fun i j => (pp i j).2) (forall_congr' fun i => (p1 i).1)) (exists_congr fun j => ?_)
        rw [← not_lt, ← not_lt]; exact not_congr (p2 j).2
      · rw [C.lt_iff, C'.lt_iff]
        refine or_congr (and_congr (D.pattern hv1 hv hw1 hw (fun j i => (pp i j).2) fun j i => (pp i j).1) (forall_congr' fun j => (p2 j).2)) (exists_congr fun i => ?_)
        rw [← not_lt, ← not_lt]; exact not_congr (p1 i).1

theorem Col.type_le_of [WellFoundedLT E] [WellFoundedLT E'] (C : Col D X E) (C' : Col D X E') : typeLT E ≤ typeLT E' := by
  have tot : ∀ e, ∃ e', Col.Same C C' e e' := C.gen {e | ∃ e', Col.Same C C' e e'} (fun x => ⟨_, .pt x⟩) fun p hp => by
    choose w hw using hp
    exact ⟨_, .th p.t p.v p.sm w (fun i j l => ((C.same_lt C' _ _ _ _ (hw i) (hw j)).1).1 (p.sm l)) hw⟩
  choose f hf using tot
  have mono : StrictMono f := fun a b l => ((C.same_lt C' _ _ _ _ (hf a) (hf b)).1).1 l
  exact type_le_iff'.2 ⟨⟨⟨f, mono.injective⟩, mono.lt_iff_lt⟩⟩

/-- **The size of the collapse depends only on the system and the points.** -/
theorem Col.type_unique [WellFoundedLT E] [WellFoundedLT E'] (C : Col D X E) (C' : Col D X E') : typeLT E = typeLT E' := le_antisymm (C.type_le_of C') (C'.type_le_of C)
end unique
/-- **If D' can be read in D, every collapse of D' is at most as large as every collapse of D.** -/
theorem Col.type_mono {E' : Type} [LinearOrder E'] [WellFoundedLT E] [WellFoundedLT E'] (C : Col D X E) (C' : Col D' X' E') (P : Set E) (a : X' → E) (ha : StrictMono a) (aP : ∀ x, a x ∈ P)
    (F : ∀ p : Tm ar' E, (∀ i, p.v i ∈ P) → Tm ar E) (FP : ∀ p hp, C.th (F p hp) ∈ P) (low : ∀ x p hp, a x < C.th (F p hp)) (up : ∀ p hp i, ∃ j, p.v i ≤ (F p hp).v j)
    (dn : ∀ p hp j, (∃ i, (F p hp).v j ≤ p.v i) ∨ ∃ x, (F p hp).v j = C.at' x) (ord : ∀ p hp q hq, D'.lt E p q → D.lt E (F p hp) (F q hq)) : typeLT E' ≤ typeLT E := by
  obtain ⟨G, -, C1, -⟩ := C.sub P a ha aP F FP low up dn ord
  exact (C'.type_le_of C1).trans (type_sub_le G)

end LogicUnity.FoothillSystems
#print axioms LogicUnity.FoothillSystems.eps_le_of_sub
#print axioms LogicUnity.FoothillSystems.Col.type_unique
#print axioms LogicUnity.FoothillSystems.Col.sub
#print axioms LogicUnity.FoothillSystems.Col.type_mono
