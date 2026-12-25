import LogicUnity.CrossRepo.RoadCrossRootMainBenchDef
import LogicUnity.CrossRepo.RoadCrossRootMainCompCore
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.List

/-!
# Forgetting names: a level with names over a raw level

N is a level with names, R a raw level. A *reference* for a raw pattern p is a pattern q of N with a list l of places of q, one place for each point of p. A copy c
of q is projected to the tuple c ∘ l (`Proj`), after a map φ of the points that keeps and reflects the order.

`Refines F w w' φ`: F gives for each raw pattern a finite list of references, and (1) places fit, (2) *sound*: projections of copies are copies, (3) *exhaust*: **above
each projection there may be other raw copies, but every raw copy lies above a projection**. The raw copy need not itself be a projection.
F depends on the raw pattern only, not on a copy or a world. Computability of F is a separate hypothesis.

* `Refines.minimal_iff`: the minimal copies of p are exactly the minimal ones among the projected minimal copies; `Refines.minimal_least`: with least copies in N, among
  the projected least copies.
* `Refines.below`: every raw copy is above a minimal one, if N has this property with finitely many minima.
* `Refines.occ`, `Refines.front`: **the first part and the second score pass from N to R** if F is computable. `Refines.front_passes`: so a passed test above gives the
  second score below.
The converse, the other parts of the test, completion and the counterexamples are in `BenchForgetIff`.
-/

namespace LogicUnity.CrossRepo.MainBench
open RoadCrossRoot.Comp

set_option autoImplicit false

universe a b a' b' u v

/-! ### Computable functions on lists -/

section Lists
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem flat_comp {l : α → List β} {g : α → β → List γ} (hl : Computable l) (hg : Computable fun p : α × β => g p.1 p.2) :
    Computable fun a => (l a).flatMap (g a) := by
  have := foldl_comp (g := fun a (s : List γ) b => s ++ g a b) hl (Computable.const [])
    (Primrec.list_append.to_comp.comp (Computable.fst.comp .snd) (hg.comp (.pair .fst (.comp .snd .snd))))
  refine this.of_eq fun a => ?_
  have key : ∀ (l : List β) (s : List γ), l.foldl (fun s b => s ++ g a b) s = s ++ l.flatMap (g a) := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons b l ih => intro s; simp [ih]
  rw [key]; rfl

theorem all_comp {l : α → List β} {g : α → β → Bool} (hl : Computable l) (hg : Computable fun p : α × β => g p.1 p.2) :
    Computable fun a => (l a).all (g a) := by
  have := foldl_comp (g := fun a (s : Bool) b => s && g a b) hl (Computable.const true)
    (Primrec.and.to_comp.comp (Computable.fst.comp .snd) (hg.comp (.pair .fst (.comp .snd .snd))))
  refine this.of_eq fun a => ?_
  have key : ∀ (l : List β) (s : Bool), l.foldl (fun s b => s && g a b) s = (s && l.all (g a)) := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons b l ih => intro s; simp [ih, Bool.and_assoc]
  rw [key]; rfl

theorem sift_comp {l : α → List β} {g : α → β → Bool} (hl : Computable l) (hg : Computable fun p : α × β => g p.1 p.2) :
    Computable fun a => (l a).filter (g a) := by
  refine (flat_comp (g := fun a b => bif g a b then [b] else []) hl
    (Computable.cond hg (Primrec.list_cons.to_comp.comp .snd (Computable.const [])) (Computable.const []))).of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons b l ih => rw [List.flatMap_cons, ih, List.filter_cons]; cases g a b <;> rfl
end Lists

/-! ### Projection -/

section Proj
variable {X : Type u} {Y : Type v}

/-- d is the tuple c at the places l, after φ. -/
def Proj (φ : X → Y) (l : List ℕ) {n m : ℕ} (c : Fin n → X) (d : Fin m → Y) : Prop :=
  l.length = m ∧ ∀ a : Fin m, ∃ i : Fin n, l[a.1]? = some i.1 ∧ φ (c i) = d a

/-- The places fit. -/
def Fits (l : List ℕ) (n m : ℕ) : Prop := l.length = m ∧ ∀ i ∈ l, i < n

variable {φ : X → Y} {l : List ℕ} {n m : ℕ}

theorem Fits.proj (h : Fits l n m) (c : Fin n → X) : ∃ d : Fin m → Y, Proj φ l c d := by
  obtain ⟨rfl, h⟩ := h
  exact ⟨fun a => φ (c ⟨l[a.1], h _ (List.getElem_mem _)⟩), rfl, fun a => ⟨⟨l[a.1], h _ (List.getElem_mem _)⟩, List.getElem?_eq_getElem a.2, rfl⟩⟩

theorem Proj.unique {c : Fin n → X} {d d' : Fin m → Y} (h : Proj φ l c d) (h' : Proj φ l c d') : d = d' := funext fun a => by
  obtain ⟨i, e, k⟩ := h.2 a
  obtain ⟨i', e', k'⟩ := h'.2 a
  obtain rfl : i = i' := Fin.ext (Option.some.inj (e.symm.trans e'))
  exact k.symm.trans k'

theorem Proj.mono [Preorder X] [Preorder Y] (hφ : Monotone φ) {c c' : Fin n → X} {d d' : Fin m → Y} (h : Proj φ l c d) (h' : Proj φ l c' d') (k : c ≤ c') : d ≤ d' := fun a => by
  obtain ⟨i, e, r⟩ := h.2 a
  obtain ⟨i', e', r'⟩ := h'.2 a
  obtain rfl : i = i' := Fin.ext (Option.some.inj (e.symm.trans e'))
  rw [← r, ← r']; exact hφ (k i)
end Proj

namespace Level
variable {N : Level.{a, b}} {R : Level.{a', b'}}

/-- **F gives references for the raw patterns, in the worlds w of N and w' of R.** -/
structure Refines (F : R.Pat → List (N.Pat × List ℕ)) (w : N.World) (w' : R.World) (φ : N.Pt w ↪o R.Pt w') : Prop where
  fits : ∀ p, ∀ q ∈ F p, Fits q.2 (N.size q.1) (R.size p)
  sound : ∀ p, ∀ q ∈ F p, ∀ c d, N.Copy q.1 w c → Proj φ q.2 c d → R.Copy p w' d
  exhaust : ∀ p d, R.Copy p w' d → ∃ q ∈ F p, ∃ c d', N.Copy q.1 w c ∧ Proj φ q.2 c d' ∧ d' ≤ d

/-- Every copy is above a minimal one. -/
def Below (L : Level.{a, b}) (w : L.World) : Prop := ∀ q c, L.Copy q w c → ∃ c₀ ≤ c, Minimal (L.Copy q w) c₀

theorem Least.below {w : N.World} (h : N.Least w) : N.Below w := fun q c hc => by
  obtain ⟨c₀, k⟩ := h q ⟨c, hc⟩
  exact ⟨c₀, k.2 c hc, k.minimal_iff.mpr rfl⟩

theorem Front.below {w : N.World} (h : N.Front w) : N.Below w := fun q c hc => by
  obtain ⟨_, _, _, _, _, -, -, -, H⟩ := h
  obtain ⟨c₀, l, m, -⟩ := (H q).2 c hc
  exact ⟨c₀, l, m⟩

variable {F : R.Pat → List (N.Pat × List ℕ)} {w : N.World} {w' : R.World} {φ : N.Pt w ↪o R.Pt w'}

/-- The projected minimal copies. -/
def Cand (F : R.Pat → List (N.Pat × List ℕ)) (w : N.World) (φ : N.Pt w ↪o R.Pt w') (p : R.Pat) (d : Fin (R.size p) → R.Pt w') : Prop :=
  ∃ q ∈ F p, ∃ c, Minimal (N.Copy q.1 w) c ∧ Proj φ q.2 c d

namespace Refines
variable (H : Refines F w w' φ)
include H

theorem cand_copy {p d} (h : Cand F w φ p d) : R.Copy p w' d := by
  obtain ⟨q, hq, c, hc, k⟩ := h
  exact H.sound p q hq c d hc.prop k

theorem cand_below (hN : N.Below w) {p d} (h : R.Copy p w' d) : ∃ d₀ ≤ d, Cand F w φ p d₀ := by
  obtain ⟨q, hq, c, d', hc, k, l⟩ := H.exhaust p d h
  obtain ⟨c₀, l₀, m⟩ := hN _ c hc
  obtain ⟨d₀, k₀⟩ := (H.fits p q hq).proj (φ := φ) c₀
  exact ⟨d₀, (k₀.mono φ.monotone k l₀).trans l, q, hq, c₀, m, k₀⟩

/-- **The minimal raw copies are the minimal ones among the projected minimal copies.** -/
theorem minimal_iff (hN : N.Below w) (p : R.Pat) (d) : Minimal (R.Copy p w') d ↔ Minimal (Cand F w φ p) d := by
  constructor
  · intro m
    obtain ⟨d₀, l, h⟩ := H.cand_below hN m.prop
    obtain rfl := le_antisymm l (m.le_of_le (H.cand_copy h) l)
    exact ⟨h, fun e he k => m.le_of_le (H.cand_copy he) k⟩
  · intro m
    refine ⟨H.cand_copy m.prop, fun e he k => ?_⟩
    obtain ⟨d₀, l, h⟩ := H.cand_below hN he
    exact (m.le_of_le h (l.trans k)).trans l

/-- **The minimal raw copies are the minimal ones among the projected least copies.** -/
theorem minimal_least (hN : N.Least w) (p : R.Pat) (d) : Minimal (R.Copy p w') d ↔ Minimal (fun d => ∃ q ∈ F p, ∃ c, N.LeastCopy q.1 w c ∧ Proj φ q.2 c d) d := by
  rw [H.minimal_iff hN.below]
  refine iff_of_eq (congrArg (fun P => Minimal P d) (funext fun d => propext ?_))
  refine exists_congr fun q => and_congr_right fun _ => exists_congr fun c => and_congr_left fun _ => ⟨fun m => ?_, fun k => k.minimal_iff.mpr rfl⟩
  obtain ⟨c₀, k⟩ := hN _ ⟨c, m.prop⟩
  exact k.minimal_iff.mp m ▸ k

/-- **Every raw copy is above a minimal one**, if N has least copies. Here the lists have to be finite. -/
theorem below (hN : N.Least w) : R.Below w' := by
  intro p d h
  obtain ⟨d₀, l, k⟩ := H.cand_below hN.below h
  have fin : {d | Cand F w φ p d}.Finite := by
    classical
    have : {d | Cand F w φ p d} ⊆ ⋃ q ∈ {q | q ∈ F p}, {d | ∃ c, Minimal (N.Copy q.1 w) c ∧ Proj φ q.2 c d} := by
      rintro d ⟨q, hq, h⟩
      exact Set.mem_biUnion (show q ∈ {q | q ∈ F p} from hq) h
    refine (Set.Finite.biUnion (s := {q | q ∈ F p}) (List.finite_toSet (F p)) fun q _ => Set.Subsingleton.finite ?_).subset this
    rintro d ⟨c, m, k⟩ d' ⟨c', m', k'⟩
    obtain ⟨c₀, k₀⟩ := hN _ ⟨c, m.prop⟩
    obtain rfl := k₀.minimal_iff.mp m
    obtain rfl := k₀.minimal_iff.mp m'
    exact k.unique k'
  obtain ⟨e, l', m⟩ := fin.exists_le_minimal k
  exact ⟨e, l'.trans l, (H.minimal_iff hN.below p e).mpr m⟩

/-- **Which raw patterns occur is decidable**, if it is above. -/
theorem occ (hF : Computable F) (h : N.Occ w) : R.Occ w' := by
  classical
  obtain ⟨D, hD⟩ := h
  have hD : Computable fun q => decide (N.Occurs q w) := hD.of_eq fun q => by congr
  have g : Computable fun p : R.Pat × (N.Pat × List ℕ) => !decide (N.Occurs p.2.1 w) := Primrec.not.to_comp.comp (hD.comp (Computable.fst.comp .snd))
  refine computablePred_of (Primrec.not.to_comp.comp (all_comp (g := fun _ q => !decide (N.Occurs q.1 w)) hF g)) fun p => ?_
  have e : (!(F p).all fun q => !decide (N.Occurs q.1 w)) = true ↔ ∃ q ∈ F p, N.Occurs q.1 w := by simp
  refine e.trans ?_
  constructor
  · rintro ⟨q, hq, c, hc⟩
    obtain ⟨d, k⟩ := (H.fits p q hq).proj (φ := φ) c
    exact ⟨d, H.sound p q hq c d hc k⟩
  · rintro ⟨d, hd⟩
    obtain ⟨q, hq, c, -, hc, -⟩ := H.exhaust p d hd
    exact ⟨q, hq, c, hc⟩

end Refines

/-! ### The second score -/

section Score
variable {M : Type} [Primcodable M]

/-- The comparison of possibly missing names. -/
def le2 (le : M × M → Bool) (x y : Option (Option M)) : Bool := (x.join.bind fun x => y.join.map fun y => le (x, y)).getD false

theorem le2_comp {le : M × M → Bool} (h : Computable le) : Computable fun p : Option (Option M) × Option (Option M) => le2 le p.1 p.2 := by
  have j : Computable (Option.join : Option (Option M) → Option M) :=
    (Primrec.option_bind Primrec.id Primrec.snd.to₂).to_comp.of_eq fun x => by cases x <;> rfl
  have k : Computable fun q : (Option (Option M) × Option (Option M)) × M => q.1.2.join.map fun y => le (q.2, y) := by
    have a : Computable fun q : (Option (Option M) × Option (Option M)) × M => q.1.2.join := j.comp (Computable.snd.comp .fst)
    have b : Computable₂ fun (q : (Option (Option M) × Option (Option M)) × M) (y : M) => le (q.2, y) := h.comp ((Computable.snd.comp .fst).pair .snd)
    exact Computable.option_map a b
  have a : Computable fun p : Option (Option M) × Option (Option M) => p.1.join := j.comp .fst
  have t : Computable fun p : Option (Option M) × Option (Option M) => p.1.join.bind fun x => p.2.join.map fun y => le (x, y) := Computable.option_bind a k
  exact Computable.option_getD t (Computable.const false)

attribute [irreducible] le2

/-- Pointwise comparison of lists of names. -/
def leL (le : M × M → Bool) (u v : List (Option M)) : Bool := (List.range u.length).all fun i => le2 le u[i]? v[i]?

theorem leL_comp {le : M × M → Bool} (h : Computable le) : Computable fun p : List (Option M) × List (Option M) => leL le p.1 p.2 := by
  have l : Computable fun p : List (Option M) × List (Option M) => List.range p.1.length :=
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)).to_comp
  have x : Computable fun p : (List (Option M) × List (Option M)) × ℕ => p.1.1[p.2]? := (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to_comp
  have y : Computable fun p : (List (Option M) × List (Option M)) × ℕ => p.1.2[p.2]? := (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp
  have g : Computable fun p : (List (Option M) × List (Option M)) × ℕ => le2 le p.1.1[p.2]? p.1.2[p.2]? := (le2_comp h).comp (x.pair y)
  exact (all_comp (g := fun (p : List (Option M) × List (Option M)) (i : ℕ) => le2 le p.1[i]? p.2[i]?) l g).of_eq fun p => rfl

attribute [irreducible] leL

omit [Primcodable M]
variable {L : Level.{a, b}} {z : L.World} {ν : M → Option (L.Pt z)}

theorem Names.get {v : List M} {n : ℕ} {c : Fin n → L.Pt z} (h : Names ν v c) : v.length = n ∧ ∀ i : Fin n, ∃ x, v[i.1]? = some x ∧ ν x = some (c i) := by
  have l : v.length = n := by simpa using congrArg List.length h
  refine ⟨l, fun i => ⟨v[i.1]'(l ▸ i.2), List.getElem?_eq_getElem _, ?_⟩⟩
  have := congrArg (·[i.1]?) h
  simpa [l, i.2] using this

theorem Names.of_get {v : List M} {n : ℕ} {c : Fin n → L.Pt z} (l : v.length = n) (h : ∀ i : Fin n, ∃ x, v[i.1]? = some x ∧ ν x = some (c i)) : Names ν v c := by
  refine List.ext_getElem (by simp [l]) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h2
  obtain ⟨x, e, k⟩ := h ⟨i, hi⟩
  rw [List.getElem?_eq_getElem (l ▸ hi)] at e
  simp only [List.getElem_map, List.getElem_ofFn]
  rw [Option.some.inj e]; exact k

theorem Names.uniq {v : List M} {n : ℕ} {c d : Fin n → L.Pt z} (h : Names ν v c) (k : Names ν v d) : c = d := by
  have := List.map_injective_iff.mpr (Option.some_injective _) (h.symm.trans k)
  exact List.ofFn_injective this

theorem leL_iff {le : M × M → Bool} (hle : ∀ a b x y, ν a = some x → ν b = some y → (le (a, b) = true ↔ x ≤ y)) {n : ℕ} {u v : List (Option M)} {c d : Fin n → L.Pt z}
    (hu : Names (fun x : Option M => x.bind ν) u c) (hv : Names (fun x : Option M => x.bind ν) v d) : leL le u v = true ↔ c ≤ d := by
  obtain ⟨lu, hu⟩ := hu.get
  obtain ⟨-, hv⟩ := hv.get
  have key (i : Fin n) : le2 le u[i.1]? v[i.1]? = true ↔ c i ≤ d i := by
    obtain ⟨x, e, k⟩ := hu i
    obtain ⟨y, e', k'⟩ := hv i
    obtain ⟨x, rfl, k⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨y, rfl, k'⟩ := Option.bind_eq_some_iff.mp k'
    rw [e, e']; unfold le2; exact hle _ _ _ _ k k'
  unfold leL
  rw [List.all_eq_true]
  exact ⟨fun h i => (key i).mp (h _ (List.mem_range.mpr (lu ▸ i.2))), fun h i hi => (key ⟨i, lu ▸ List.mem_range.mp hi⟩).mpr (h _)⟩

end Score

/-- **The second score passes from the level with names to the raw level.** -/
theorem Refines.front (H : Refines F w w' φ) (hF : Computable F) (h : N.Front w) : R.Front w' := by
  have hN := h.below
  obtain ⟨M, _, ν, le, G, hle, hG, ord, spec⟩ := h
  let ν' : Option M → Option (R.Pt w') := fun x => x.bind fun x => (ν x).map φ
  have ord' (a b x y) (ha : (ν a).map φ = some x) (hb : (ν b).map φ = some y) : le (a, b) = true ↔ x ≤ y := by
    obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨y, h2, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact (ord a b x y h1 h2).trans φ.le_iff_le.symm
  -- the projected lists of names
  let cs (p : R.Pat) : List (List (Option M)) := (F p).flatMap fun q => (G q.1).map fun v => q.2.map fun i => v[i]?
  have cs_comp : Computable cs := by
    refine flat_comp (g := fun _ q => (G q.1).map fun v => q.2.map fun i => v[i]?) hF ?_
    refine map_comp (l := fun p : R.Pat × (N.Pat × List ℕ) => G p.2.1) (g := fun p v => p.2.2.map fun i => v[i]?) (hG.comp (Computable.fst.comp .snd)) ?_
    exact map_comp (l := fun p : (R.Pat × (N.Pat × List ℕ)) × List M => p.1.2.2) (g := fun p i => p.2[i]?)
      (Computable.snd.comp (Computable.snd.comp .fst)) (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp
  have nm {q : N.Pat × List ℕ} {v : List M} {n : ℕ} {c : Fin n → N.Pt w} {m : ℕ} {d : Fin m → R.Pt w'} (hv : Names ν v c) (k : Proj φ q.2 c d) :
      Names ν' (q.2.map fun i => v[i]?) d := by
    obtain ⟨-, hv⟩ := hv.get
    refine Names.of_get (by simpa using k.1) fun a => ?_
    obtain ⟨i, e1, e2⟩ := k.2 a
    obtain ⟨x, e3, e4⟩ := hv i
    exact ⟨some x, by rw [List.getElem?_map, e1]; exact congrArg some e3, by change (ν x).map φ = _; rw [e4, ← e2]; rfl⟩
  have to_cand {p u} (hu : u ∈ cs p) : ∃ d, Cand F w φ p d ∧ Names ν' u d := by
    obtain ⟨q, hq, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    obtain ⟨c, m, hc⟩ := (spec q.1).1 v hv
    obtain ⟨d, k⟩ := (H.fits p q hq).proj (φ := φ) c
    exact ⟨d, ⟨q, hq, c, m, k⟩, nm hc k⟩
  have of_cand {p d} (hd : Cand F w φ p d) : ∃ u ∈ cs p, Names ν' u d := by
    obtain ⟨q, hq, c, m, k⟩ := hd
    obtain ⟨c₀, l, m₀, v, hv, hc⟩ := (spec q.1).2 c m.prop
    obtain rfl := le_antisymm l (m.le_of_le m₀.prop l)
    exact ⟨_, List.mem_flatMap.mpr ⟨q, hq, List.mem_map_of_mem hv⟩, nm hc k⟩
  let E (p : R.Pat) : List (List (Option M)) := (cs p).filter fun u => (cs p).all fun v => !leL le v u || leL le u v
  have E_comp : Computable E := by
    refine sift_comp (g := fun p u => (cs p).all fun v => !leL le v u || leL le u v) cs_comp ?_
    have a : Computable fun q : (R.Pat × List (Option M)) × List (Option M) => leL le q.2 q.1.2 :=
      (leL_comp hle).comp (f := fun p : List (Option M) × List (Option M) => leL le p.1 p.2) (Computable.snd.pair (Computable.snd.comp .fst))
    have b : Computable fun q : (R.Pat × List (Option M)) × List (Option M) => leL le q.1.2 q.2 :=
      (leL_comp hle).comp (f := fun p : List (Option M) × List (Option M) => leL le p.1 p.2) ((Computable.snd.comp .fst).pair .snd)
    refine all_comp (l := fun q : R.Pat × List (Option M) => cs q.1) (g := fun q v => !leL le v q.2 || leL le q.2 v) (cs_comp.comp .fst) ?_
    exact Primrec.or.to_comp.comp (Primrec.not.to_comp.comp a) b
  have mE {p u d} (hu : u ∈ cs p) (hd : Names ν' u d) : u ∈ E p ↔ Minimal (R.Copy p w') d := by
    rw [H.minimal_iff hN, List.mem_filter, List.all_eq_true]
    constructor
    · rintro ⟨-, k⟩
      obtain ⟨d', c', hd'⟩ := to_cand hu
      obtain rfl := hd.uniq hd'
      refine ⟨c', fun e he l => ?_⟩
      obtain ⟨v, hv, hve⟩ := of_cand he
      have := k v hv
      rw [(leL_iff ord' hve hd).mpr l] at this
      exact (leL_iff ord' hd hve).mp (by simpa using this)
    · intro m
      refine ⟨hu, fun v hv => ?_⟩
      obtain ⟨e, he, hve⟩ := to_cand hv
      by_cases l : leL le v u = true
      · rw [(leL_iff ord' hd hve).mpr (m.le_of_le he ((leL_iff ord' hve hd).mp l)), Bool.or_true]
      · simp [l]
  refine ⟨Option M, inferInstance, ν', fun p => le2 le (some p.1) (some p.2), E, ?_, E_comp, ?_, fun p => ⟨fun u hu => ?_, fun d hd => ?_⟩⟩
  · exact (le2_comp hle).comp ((Computable.option_some.comp .fst).pair (Computable.option_some.comp .snd))
  · rintro a b x y ha hb
    obtain ⟨a, rfl, ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨b, rfl, hb⟩ := Option.bind_eq_some_iff.mp hb
    change le2 le (some (some a)) (some (some b)) = true ↔ _
    unfold le2
    exact ord' a b x y ha hb
  · have hc := (List.mem_filter.mp hu).1
    obtain ⟨d, -, hd⟩ := to_cand hc
    exact ⟨d, (mE hc hd).mp hu, hd⟩
  · obtain ⟨d₀, l, hc⟩ := H.cand_below hN hd
    have fin : {d | Cand F w φ p d}.Finite := by
      have : {d | Cand F w φ p d} ⊆ ⋃ u ∈ {u | u ∈ cs p}, {d | Names ν' u d} := fun d hd => by
        obtain ⟨u, hu, k⟩ := of_cand hd
        exact Set.mem_biUnion (show u ∈ {u | u ∈ cs p} from hu) k
      exact (Set.Finite.biUnion (s := {u | u ∈ cs p}) (List.finite_toSet (cs p)) fun u _ => Set.Subsingleton.finite fun d h d' h' => h.uniq h').subset this
    obtain ⟨e, l', m⟩ := fin.exists_le_minimal hc
    obtain ⟨u, hu, k⟩ := of_cand m.prop
    have m := (H.minimal_iff hN p e).mpr m
    exact ⟨e, l'.trans l, m, u, (mE hu k).mpr m, k⟩

/-- **A level that passes the test gives the second score to every raw level that it refines computably.** -/
theorem Refines.front_passes (H : Refines F w w' φ) (hF : Computable F) (h : N.Passes) : R.Front w' := H.front hF (h.front w)

end Level
end LogicUnity.CrossRepo.MainBench
