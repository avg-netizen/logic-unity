import LogicUnity.CrossRepo.RoadCrossRootMainBenchForgetDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchGuard

/-!
# Forgetting names: how much the theorem says, and which parts pass

* `front_iff`: **a raw level has the second score in a world iff some level that passes the whole test refines it there by a computable F.** One direction is `Refines.front`. For
  the other one the names are the entries of the list of minima itself. So `Refines.front` is bookkeeping: a named level is evidence only if it does not come from such a list.
* `Refines.exhaust_iff`: given sound references and a minimal copy below each raw copy, "exhaust" says exactly that **every minimal raw copy is a projection**. It is not asked that all copies are.
* `Refines.search`: **where a list is a real gain**: it is enough to compute finitely many candidates and to decide a condition on each one that makes it sound. Nobody has to ask which raw copies are
  minimal: this is left to the comparison of names in N. `Refines.more`: sound references may be added freely.
* `agree_points`, `Refines.agree_minimal`: if N agrees on two worlds, then the projected least copies compare alike in both, and the same references give minimal copies.
* `Exact`, `Exact.carries`, `Recover.iff_exact`: Recover passes if each level refines the other one *exactly*: every copy is itself a projection. The references may be
  infinitely many and need no program.
* `Refines.completes`: if every copy of each reference q of p can be completed to a copy of some q', and the projections of these are completions of the projections, then below every copy of p there is one
  that can be completed.

Counterexamples (all with one point and one world; `dot P`: the pattern a occurs iff P a; `Halts` is the halting problem). In each one the named level passes the whole test and the raw level does
not even decide which patterns occur.
* `need_finite`: infinitely many references, listed by a program; sound, and every raw copy is a projection.
* `need_computable`: at most one reference for each pattern, not computed; sound and exhausting.
* `need_exhaust`: finitely many, computed, sound; not exhausting.
* `need_sound`: finitely many, computed, exhausting; not sound.
* `not_all_completed`: completion passes only to raw copies below: a level that passes the test, a refinement of it, all copies of the reference completed, and a raw copy that cannot be completed.
* `need_above`: finitely many, computed, sound, exhausting; the named level does not have the second score.
-/

namespace LogicUnity.CrossRepo.MainBench
open RoadCrossRoot.Comp Nat.Partrec

set_option autoImplicit false

universe a b a' b'

namespace Level
variable {N : Level.{a, b}} {R : Level.{a', b'}}

/-! ### The converse -/

/-- The entries of the lists G as patterns with one copy each. -/
def listed (R : Level.{a', b'}) (w' : R.World) {M : Type} [Primcodable M] (ν : M → Option (R.Pt w')) (G : R.Pat → List (List M)) : Level.{0, b'} where
  Pat := R.Pat × ℕ
  size q := R.size q.1
  size_comp := R.size_comp.comp .fst
  World := Unit
  Pt _ := R.Pt w'
  Copy q _ c := ∃ v, (G q.1)[q.2]? = some v ∧ Names ν v c
  Emb _ _ g := ∀ (q : R.Pat × ℕ) (c : Fin (R.size q.1) → R.Pt w'), (∃ v, (G q.1)[q.2]? = some v ∧ Names ν v c) → ∃ v, (G q.1)[q.2]? = some v ∧ Names ν v (g ∘ c)

/-- **The second score is the existence of a refinement that passes the test.** -/
theorem front_iff (w' : R.World) : R.Front w' ↔ ∃ (N : Level.{0, b'}) (w : N.World) (φ : N.Pt w ↪o R.Pt w') (F : R.Pat → List (N.Pat × List ℕ)),
    N.Passes ∧ Computable F ∧ Refines F w w' φ := by
  refine ⟨?_, fun ⟨N, w, φ, F, h, hF, H⟩ => H.front_passes hF h⟩
  rintro ⟨M, _, ν, le, G, hle, hG, ord, spec⟩
  have one {q : R.Pat × ℕ} {c} (h : (listed R w' ν G).Copy q () c) : (listed R w' ν G).LeastCopy q () c := by
    obtain ⟨v, e, k⟩ := h
    refine ⟨⟨v, e, k⟩, ?_⟩
    rintro d ⟨v', e', k'⟩
    obtain rfl := Option.some.inj (e.symm.trans e')
    exact (k.uniq k').le
  have len : Computable fun p => (G p).length := Primrec.list_length.to_comp.comp hG
  have occ (q : R.Pat × ℕ) : q.2 < (G q.1).length ↔ (listed R w' ν G).Occurs q () := by
    constructor
    · intro h
      obtain ⟨c, -, k⟩ := (spec q.1).1 _ (List.getElem_mem h)
      exact ⟨c, _, List.getElem?_eq_getElem h, k⟩
    · rintro ⟨c, v, e, -⟩
      exact (List.getElem?_eq_some_iff.mp e).1
  let nm (n : (R.Pat × ℕ) × ℕ) : Option M := ((G n.1.1)[n.1.2]?).bind fun v => v[n.2]?
  have nm_comp : Computable nm := by
    have a : Computable fun n : (R.Pat × ℕ) × ℕ => (G n.1.1)[n.1.2]? :=
      Primrec.list_getElem?.to_comp.comp (hG.comp (Computable.fst.comp .fst)) (Computable.snd.comp .fst)
    exact Computable.option_bind a (Primrec.list_getElem?.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to_comp
  have uni : (listed R w' ν G).Uniform := by
    refine ⟨fun n => le2 le (some (nm n.1)) (some (nm n.2)), ?_, fun _ p q ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c, d, one hc, one hd, fun i j => ?_⟩⟩
    · exact (le2_comp hle).comp (f := fun p : Option (Option M) × Option (Option M) => le2 le p.1 p.2)
        ((Computable.option_some.comp (nm_comp.comp .fst)).pair (Computable.option_some.comp (nm_comp.comp .snd)))
    · obtain ⟨v, e, k⟩ := hc
      obtain ⟨v', e', k'⟩ := hd
      obtain ⟨x, h1, h2⟩ := k.get.2 i
      obtain ⟨y, h3, h4⟩ := k'.get.2 j
      have n1 : nm (p, i.1) = some x := by simp only [nm, e]; exact h1
      have n2 : nm (q, j.1) = some y := by simp only [nm, e']; exact h3
      change le2 le (some (nm (p, i.1))) (some (nm (q, j.1))) = true ↔ _
      rw [n1, n2]; unfold le2
      exact ord x y _ _ h2 h4
  refine ⟨listed R w' ν G, (), RelEmbedding.refl _, fun p => (List.range (G p).length).map fun k => ((p, k), List.range (R.size p)),
    passes_of (fun _ => computablePred_of (f := fun q : R.Pat × ℕ => decide (q.2 < (G q.1).length)) ?_ fun q => decide_eq_true_iff.trans (occ q)) uni fun _ _ g => Iff.rfl, ?_, ?_⟩
  · exact Primrec.nat_lt.decide.to_comp.comp .snd (len.comp .fst)
  · refine map_comp (g := fun p k => (((p, k), List.range (R.size p)) : (R.Pat × ℕ) × List ℕ)) (Primrec.list_range.to_comp.comp len) ?_
    exact Computable.pair .id (Primrec.list_range.to_comp.comp (R.size_comp.comp .fst))
  have pr {m : ℕ} (c d : Fin m → R.Pt w') : Proj (RelEmbedding.refl (α := R.Pt w') (· ≤ ·)) (List.range m) c d ↔ c = d := by
    constructor
    · intro h
      funext i
      obtain ⟨j, e, k⟩ := h.2 i
      rw [List.getElem?_range i.2] at e
      obtain rfl : i = j := Fin.ext (Option.some.inj e)
      exact k
    · rintro rfl
      exact ⟨List.length_range, fun i => ⟨i, List.getElem?_range i.2, rfl⟩⟩
  constructor
  · intro p q hq
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
    exact ⟨List.length_range, fun i hi => List.mem_range.mp hi⟩
  · intro p q hq c d hc h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    obtain rfl := (pr c d).mp h
    obtain ⟨v, e, hv⟩ := hc
    obtain ⟨c', m, k'⟩ := (spec p).1 v (List.mem_of_getElem? e)
    obtain rfl := hv.uniq k'
    exact m.prop
  · intro p d hd
    obtain ⟨c, l, m, v, hv, k⟩ := (spec p).2 d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ⟨_, List.mem_map_of_mem (List.mem_range.mpr hi), c, c, ⟨_, List.getElem?_eq_getElem hi, k⟩, (pr c c).mpr rfl, l⟩

/-! ### What a list has to contain, and how to find one -/

section Find
variable {F : R.Pat → List (N.Pat × List ℕ)} {w : N.World} {w' : R.World} {φ : N.Pt w ↪o R.Pt w'}

/-- **"Exhaust" is a condition on the minimal copies only.** -/
theorem Refines.exhaust_iff (hb : R.Below w') (hf : ∀ p, ∀ q ∈ F p, Fits q.2 (N.size q.1) (R.size p)) (hs : ∀ p, ∀ q ∈ F p, ∀ c d, N.Copy q.1 w c → Proj φ q.2 c d → R.Copy p w' d) :
    Refines F w w' φ ↔ ∀ p d, Minimal (R.Copy p w') d → ∃ q ∈ F p, ∃ c, N.Copy q.1 w c ∧ Proj φ q.2 c d := by
  constructor
  · intro H p d m
    obtain ⟨q, hq, c, d', hc, k, l⟩ := H.exhaust p d m.prop
    obtain rfl := le_antisymm l (m.le_of_le (H.sound p q hq c d' hc k) l)
    exact ⟨q, hq, c, hc, k⟩
  · refine fun H => ⟨hf, hs, fun p d hd => ?_⟩
    obtain ⟨d₀, l, m⟩ := hb p d hd
    obtain ⟨q, hq, c, hc, k⟩ := H p d₀ m
    exact ⟨q, hq, c, d₀, hc, k, l⟩

/-- Sound references may be added. -/
theorem Refines.more (H : Refines F w w' φ) {G : R.Pat → List (N.Pat × List ℕ)} (sub : ∀ p, F p ⊆ G p) (hf : ∀ p, ∀ q ∈ G p, Fits q.2 (N.size q.1) (R.size p))
    (hs : ∀ p, ∀ q ∈ G p, ∀ c d, N.Copy q.1 w c → Proj φ q.2 c d → R.Copy p w' d) : Refines G w w' φ :=
  ⟨hf, hs, fun p d hd => have ⟨q, hq, k⟩ := H.exhaust p d hd; ⟨q, sub p hq, k⟩⟩

/-- **A bounded search is enough**: finitely many candidates, computed from the raw pattern; a decidable condition S that makes a reference sound; and below each raw copy a projection by a candidate with S.
Minimality is not mentioned. -/
theorem Refines.search {C : R.Pat → List (N.Pat × List ℕ)} (hC : Computable C) {S : R.Pat → N.Pat × List ℕ → Bool} (hS : Computable fun x : R.Pat × (N.Pat × List ℕ) => S x.1 x.2)
    (hf : ∀ p, ∀ q ∈ C p, S p q = true → Fits q.2 (N.size q.1) (R.size p)) (hs : ∀ p, ∀ q ∈ C p, S p q = true → ∀ c d, N.Copy q.1 w c → Proj φ q.2 c d → R.Copy p w' d)
    (he : ∀ p d, R.Copy p w' d → ∃ q ∈ C p, S p q = true ∧ ∃ c d', N.Copy q.1 w c ∧ Proj φ q.2 c d' ∧ d' ≤ d) :
    Computable (fun p => (C p).filter (S p)) ∧ Refines (fun p => (C p).filter (S p)) w w' φ := by
  refine ⟨sift_comp hC hS, fun p q hq => ?_, fun p q hq => ?_, fun p d hd => ?_⟩
  · exact hf p q (List.mem_filter.mp hq).1 (List.mem_filter.mp hq).2
  · exact hs p q (List.mem_filter.mp hq).1 (List.mem_filter.mp hq).2
  · obtain ⟨q, hq, s, k⟩ := he p d hd
    exact ⟨q, List.mem_filter.mpr ⟨hq, s⟩, k⟩
end Find

/-! ### Two worlds -/

section Two
variable {F : R.Pat → List (N.Pat × List ℕ)} {w v : N.World} {w' v' : R.World} {φ : N.Pt w ↪o R.Pt w'} {ψ : N.Pt v ↪o R.Pt v'}

/-- Projections of least copies compare alike in both worlds. -/
theorem agree_points (A : N.Agree w v) {q q₁ : N.Pat × List ℕ} {m m₁ : ℕ} {c c' c₁ c₁'} {d : Fin m → R.Pt w'} {d' : Fin m → R.Pt v'} {d₁ : Fin m₁ → R.Pt w'} {d₁' : Fin m₁ → R.Pt v'}
    (hc : N.LeastCopy q.1 w c) (hc' : N.LeastCopy q.1 v c') (hc₁ : N.LeastCopy q₁.1 w c₁) (hc₁' : N.LeastCopy q₁.1 v c₁')
    (hd : Proj φ q.2 c d) (hd' : Proj ψ q.2 c' d') (hd₁ : Proj φ q₁.2 c₁ d₁) (hd₁' : Proj ψ q₁.2 c₁' d₁') (i : Fin m) (j : Fin m₁) : d i ≤ d₁ j ↔ d' i ≤ d₁' j := by
  obtain ⟨x, y, x', y', h1, h2, h3, h4, e⟩ := A q.1 q₁.1 ⟨c, hc.1⟩ ⟨c', hc'.1⟩ ⟨c₁, hc₁.1⟩ ⟨c₁', hc₁'.1⟩
  obtain rfl := least_unique h1 hc
  obtain rfl := least_unique h2 hc₁
  obtain rfl := least_unique h3 hc'
  obtain rfl := least_unique h4 hc₁'
  obtain ⟨a, r1, r2⟩ := hd.2 i
  obtain ⟨a', r1', r2'⟩ := hd'.2 i
  obtain rfl : a = a' := Fin.ext (Option.some.inj (r1.symm.trans r1'))
  obtain ⟨b, s1, s2⟩ := hd₁.2 j
  obtain ⟨b', s1', s2'⟩ := hd₁'.2 j
  obtain rfl : b = b' := Fin.ext (Option.some.inj (s1.symm.trans s1'))
  rw [← r2, ← s2, ← r2', ← s2', φ.le_iff_le, ψ.le_iff_le]
  exact e a b

/-- **The same references give the minimal copies in both worlds**, if N agrees and the same references occur. -/
theorem Refines.agree_minimal (H : Refines F w w' φ) (K : Refines F v v' ψ) (A : N.Agree w v) (hw : N.Least w) (hv : N.Least v) {p : R.Pat}
    (o : ∀ q ∈ F p, (N.Occurs q.1 w ↔ N.Occurs q.1 v)) {q : N.Pat × List ℕ} (hq : q ∈ F p) {c c' d d'} (hc : N.LeastCopy q.1 w c) (hc' : N.LeastCopy q.1 v c')
    (hd : Proj φ q.2 c d) (hd' : Proj ψ q.2 c' d') : Minimal (R.Copy p w') d ↔ Minimal (R.Copy p v') d' := by
  rw [H.minimal_least hw, K.minimal_least hv]
  constructor
  · intro m
    refine ⟨⟨q, hq, c', hc', hd'⟩, ?_⟩
    rintro e' ⟨q₁, hq₁, c₁', hc₁', he'⟩ l
    obtain ⟨c₁, hc₁⟩ := hw _ ((o q₁ hq₁).mpr ⟨_, hc₁'.1⟩)
    obtain ⟨e, he⟩ := (H.fits p q₁ hq₁).proj (φ := φ) c₁
    have := m.le_of_le ⟨q₁, hq₁, c₁, hc₁, he⟩ fun i => (agree_points A hc₁ hc₁' hc hc' he he' hd hd' i i).mpr (l i)
    exact fun i => (agree_points A hc hc' hc₁ hc₁' hd hd' he he' i i).mp (this i)
  · intro m
    refine ⟨⟨q, hq, c, hc, hd⟩, ?_⟩
    rintro e ⟨q₁, hq₁, c₁, hc₁, he⟩ l
    obtain ⟨c₁', hc₁'⟩ := hv _ ((o q₁ hq₁).mp ⟨_, hc₁.1⟩)
    obtain ⟨e', he'⟩ := (K.fits p q₁ hq₁).proj (φ := ψ) c₁'
    have := m.le_of_le ⟨q₁, hq₁, c₁', hc₁', he'⟩ fun i => (agree_points A hc₁ hc₁' hc hc' he he' hd hd' i i).mp (l i)
    exact fun i => (agree_points A hc hc' hc₁ hc₁' hd hd' he he' i i).mpr (this i)
end Two

/-! ### Recovery -/

section Exact
variable {w v : N.World} {w' v' : R.World}

variable (N R) in
/-- **Every raw copy in w' is itself a projection**, by a reference that is sound in v'. -/
def Exact (φ : N.Pt w → R.Pt w') (ψ : N.Pt v → R.Pt v') : Prop := ∀ p d, R.Copy p w' d → ∃ (q : N.Pat) (l : List ℕ) (c : _), N.Copy q w c ∧ Proj φ l c d ∧
  Fits l (N.size q) (R.size p) ∧ ∀ c' d', N.Copy q v c' → Proj ψ l c' d' → R.Copy p v' d'

theorem Exact.carries {φ : N.Pt w → R.Pt w'} {ψ : N.Pt v → R.Pt v'} (E : Exact N R φ ψ) {g : N.Pt w → N.Pt v} {g' : R.Pt w' → R.Pt v'} (e : ∀ x, ψ (g x) = g' (φ x))
    (h : N.Carries w v g) : R.Carries w' v' g' := by
  intro p d hd
  obtain ⟨q, l, c, hc, k, -, s⟩ := E p d hd
  refine s _ _ (h q c hc) ⟨k.1, fun a => ?_⟩
  obtain ⟨i, h1, h2⟩ := k.2 a
  exact ⟨i, h1, by rw [Function.comp_apply, e, h2]; rfl⟩

/-- **Recovery passes in both directions** if each level refines the other one exactly. -/
theorem Recover.iff_exact (φ : N.Pt w ≃ R.Pt w') (ψ : N.Pt v ≃ R.Pt v') (E : Exact N R φ ψ) (E' : Exact R N φ.symm ψ.symm)
    (emb : ∀ g, N.Emb w v g ↔ R.Emb w' v' (ψ ∘ g ∘ φ.symm)) : N.Recover w v ↔ R.Recover w' v' := by
  have key (g : N.Pt w → N.Pt v) : N.Carries w v g ↔ R.Carries w' v' (ψ ∘ g ∘ φ.symm) :=
    ⟨E.carries fun x => by simp, E'.carries fun x => by simp⟩
  constructor
  · intro H g
    have := (key (ψ.symm ∘ g ∘ φ)).symm.trans ((H _).trans (emb _))
    have e : ψ ∘ (ψ.symm ∘ g ∘ φ) ∘ φ.symm = g := funext fun x => by simp
    rwa [e] at this
  · exact fun H g => (key g).trans ((H _).trans (emb g).symm)
end Exact

/-! ### Completion -/

/-- Every copy of p is the restriction, to the places l, of a copy of p'. -/
def Completes (L : Level.{a, b}) (z : L.World) (p p' : L.Pat) (l : List ℕ) : Prop := ∀ d, L.Copy p z d → ∃ d', L.Copy p' z d' ∧ Proj id l d' d

/-- **Completion passes if it is compatible with projection**: each reference q of p can be completed to some q', and the projection of a copy of q extends to a copy of p' if this copy of q extends to one of
q'. The raw copy itself need not be completed, only one below it. -/
theorem Refines.completes {F : R.Pat → List (N.Pat × List ℕ)} {w : N.World} {w' : R.World} {φ : N.Pt w ↪o R.Pt w'} (H : Refines F w w' φ) {p p' : R.Pat} {l : List ℕ}
    (C : ∀ q ∈ F p, ∃ q' m, N.Completes w q.1 q' m ∧ ∀ c' (c : Fin (N.size q.1) → N.Pt w) (d : Fin (R.size p) → R.Pt w'), N.Copy q' w c' → Proj id m c' c → Proj φ q.2 c d → ∃ d', R.Copy p' w' d' ∧ Proj id l d' d) {d} (hd : R.Copy p w' d) :
    ∃ d₀ ≤ d, R.Copy p w' d₀ ∧ ∃ d', R.Copy p' w' d' ∧ Proj id l d' d₀ := by
  obtain ⟨q, hq, c, d₀, hc, k, le⟩ := H.exhaust p d hd
  obtain ⟨q', m, h1, h2⟩ := C q hq
  obtain ⟨c', hc', k'⟩ := h1 c hc
  exact ⟨d₀, le, H.sound p q hq c d₀ hc k, h2 c' c d₀ hc' k' k⟩

/-- If all raw copies are projections of copies that can be completed, then all raw copies can be completed. -/
theorem completes_exact {w : N.World} {w' : R.World} (φ : N.Pt w → R.Pt w') {p p' : R.Pat} {l : List ℕ} (E : ∀ d, R.Copy p w' d → ∃ q k c, N.Copy q w c ∧ Proj φ k c d ∧
    ∃ q' m, N.Completes w q q' m ∧ ∀ c' (c : Fin (N.size q) → N.Pt w), N.Copy q' w c' → Proj id m c' c → Proj φ k c d → ∃ d', R.Copy p' w' d' ∧ Proj id l d' d) : R.Completes w' p p' l := fun d hd => by
  obtain ⟨q, k, c, hc, e, q', m, h1, h2⟩ := E d hd
  obtain ⟨c', hc', e'⟩ := h1 c hc
  exact h2 c' c hc' e' e

end Level

/-! ### Counterexamples -/

section Counter
variable {α : Type} [Primcodable α]

/-- One point; the pattern a occurs iff P a. -/
def dot (P : α → Prop) : Level.{0, 0} where
  Pat := α
  size _ := 1
  size_comp := Computable.const 1
  World := Unit
  Pt _ := Unit
  Copy a _ _ := P a
  Emb _ _ _ := True

theorem dot_occurs {P : α → Prop} (x : α) : (dot P).Occurs x () ↔ P x := ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => (), h⟩⟩

theorem dot_passes {P : α → Prop} (h : ComputablePred P) : (dot P).Passes := by
  refine Level.passes_of (fun _ => h.of_eq fun x => (dot_occurs x).symm) ⟨fun _ => true, Computable.const true, fun _ p q ⟨c, hc⟩ ⟨d, hd⟩ => ?_⟩ fun _ _ g => ⟨fun _ => trivial, fun _ _ _ h => h⟩
  exact ⟨c, d, ⟨hc, fun _ _ _ => le_rfl⟩, ⟨hd, fun _ _ _ => le_rfl⟩, fun _ _ => iff_of_true rfl (le_refl ())⟩

theorem dot_not_occ : ¬ (dot Halts).Occ () := fun h => halts_not (h.of_eq fun x => dot_occurs x)

/-- The code halts on 0 within s steps. -/
def HaltsIn (x : Code × ℕ) : Prop := (Code.evaln x.2 x.1 0).isSome = true

theorem haltsIn_comp : ComputablePred HaltsIn :=
  computablePred_of (f := fun x : Code × ℕ => (Code.evaln x.2 x.1 0).isSome)
    (Primrec.option_isSome.comp (Code.primrec_evaln.comp ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))).to_comp fun _ => Iff.rfl

theorem halts_iff (c : Code) : Halts c ↔ ∃ s, HaltsIn (c, s) := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Code.evaln_complete.mp (Part.get_mem h)
    exact ⟨s, Option.isSome_iff_exists.mpr ⟨_, hs⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
    exact Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound hx⟩

theorem fits_one : Fits [0] 1 1 := ⟨rfl, fun i hi => by rw [List.mem_singleton.mp hi]; exact Nat.one_pos⟩

open Level

/-- **Finitely many is needed.** The references (c, s), s = 0, 1, 2, …, are listed by a program, they are sound, and every raw copy is the projection of a copy of one of them. -/
theorem need_finite : (dot HaltsIn).Passes ∧ ¬ (dot Halts).Occ () ∧ ¬ (dot Halts).Front () ∧
    ∃ e : Code × ℕ → (Code × ℕ) × List ℕ, Computable e ∧ (∀ p s, Fits (e (p, s)).2 1 1) ∧
      (∀ p s c d, (dot HaltsIn).Copy (e (p, s)).1 () c → Proj id (e (p, s)).2 c d → (dot Halts).Copy p () d) ∧
      ∀ p d, (dot Halts).Copy p () d → ∃ s c, (dot HaltsIn).Copy (e (p, s)).1 () c ∧ Proj id (e (p, s)).2 c d := by
  refine ⟨dot_passes haltsIn_comp, dot_not_occ, fun h => dot_not_occ h.occ, fun x => (x, [0]), Computable.id.pair (Computable.const _), fun _ _ => fits_one,
    fun p s c d hc _ => (halts_iff p).mpr ⟨s, hc⟩, fun p d hd => ?_⟩
  obtain ⟨s, hs⟩ := (halts_iff p).mp hd
  obtain ⟨d', k⟩ := fits_one.proj (φ := (id : Unit → Unit)) d
  exact ⟨s, d, hs, k⟩

theorem always : (dot fun _ : Unit => True).Passes := dot_passes (computablePred_of (Computable.const true) fun _ => iff_of_true rfl trivial)

open Classical in
/-- **A program for the references is needed.** -/
theorem need_computable : (dot fun _ : Unit => True).Passes ∧ ¬ (dot Halts).Front () ∧
    Refines (N := dot fun _ : Unit => True) (R := dot Halts) (fun p => if Halts p then [((), [0])] else []) () () (RelEmbedding.refl _) := by
  have hq {p : Code} {q : Unit × List ℕ} (h : q ∈ if Halts p then [((), [0])] else []) : Halts p ∧ q = ((), [0]) := by
    split at h
    · exact ⟨‹_›, List.mem_singleton.mp h⟩
    · exact absurd h List.not_mem_nil
  refine ⟨always, fun h => dot_not_occ h.occ, fun p q h => ?_, fun p q h _ _ _ _ => (hq h).1, fun p d hd => ?_⟩
  · obtain ⟨-, rfl⟩ := hq h; exact fits_one
  · have hd : Halts p := hd
    obtain ⟨d', k⟩ := fits_one.proj (φ := RelEmbedding.refl (α := Unit) (· ≤ ·)) d
    exact ⟨((), [0]), by rw [if_pos hd]; exact List.mem_singleton.mpr rfl, d, d', trivial, k, fun _ => le_refl ()⟩

/-- **The copies must be exhausted.** The empty lists are computed, they fit and are sound. -/
theorem need_exhaust : (dot fun _ : Unit => True).Passes ∧ ¬ (dot Halts).Front () ∧ ∃ F : Code → List (Unit × List ℕ), Computable F ∧ (∀ p, ∀ q ∈ F p, Fits q.2 1 1) ∧
    ∀ p, ∀ q ∈ F p, ∀ c d, (dot fun _ : Unit => True).Copy q.1 () c → Proj id q.2 c d → (dot Halts).Copy p () d :=
  ⟨always, fun h => dot_not_occ h.occ, fun _ => [], Computable.const _, fun _ _ h => absurd h List.not_mem_nil, fun _ _ h => absurd h List.not_mem_nil⟩

/-- **Projections must be copies.** One and the same reference for all patterns: computed, it fits and exhausts the copies. -/
theorem need_sound : (dot fun _ : Unit => True).Passes ∧ ¬ (dot Halts).Front () ∧ ∃ F : Code → List (Unit × List ℕ), Computable F ∧ (∀ p, ∀ q ∈ F p, Fits q.2 1 1) ∧
    ∀ p d, (dot Halts).Copy p () d → ∃ q ∈ F p, ∃ c d', (dot fun _ : Unit => True).Copy q.1 () c ∧ Proj id q.2 c d' ∧ d' ≤ d := by
  refine ⟨always, fun h => dot_not_occ h.occ, fun _ => [((), [0])], Computable.const _, fun _ q h => ?_, fun p d _ => ?_⟩
  · obtain rfl := List.mem_singleton.mp h; exact fits_one
  · obtain ⟨d', k⟩ := fits_one.proj (φ := (id : Unit → Unit)) d
    exact ⟨((), [0]), List.mem_singleton.mpr rfl, d, d', trivial, k, fun _ => le_refl ()⟩

/-- **The named level must have the second score**: every level refines itself by a computable F. -/
theorem need_above : ∃ F : Code → List (Code × List ℕ), Computable F ∧ Refines (N := dot Halts) (R := dot Halts) F () () (RelEmbedding.refl _) ∧ ¬ (dot Halts).Front () := by
  refine ⟨fun p => [(p, [0])], Primrec.list_cons.to_comp.comp (Computable.id.pair (Computable.const _)) (Computable.const []), ⟨fun p q h => ?_, fun p q h c d hc _ => ?_, fun p d hd => ?_⟩, fun h => dot_not_occ h.occ⟩
  · obtain rfl := List.mem_singleton.mp h; exact fits_one
  · obtain rfl := List.mem_singleton.mp h; exact hc
  · obtain ⟨d', k⟩ := fits_one.proj (φ := RelEmbedding.refl (α := Unit) (· ≤ ·)) d
    exact ⟨(p, [0]), List.mem_singleton.mpr rfl, d, d', hd, k, fun _ => le_refl ()⟩

/-- Points: the natural numbers. Pattern false: one point in A. Pattern true: two points, the first one is 0 and in A. -/
def twoLev (A : Set ℕ) : Level.{0, 0} where
  Pat := Bool
  size b := 1 + b.toNat
  size_comp := (Primrec.dom_finite _).to_comp
  World := Unit
  Pt _ := ℕ
  Copy b _ c := c ⟨0, by omega⟩ ∈ A ∧ (b = true → c ⟨0, by omega⟩ = 0)
  Emb _ _ g := ∀ (b : Bool) (c : Fin (1 + b.toNat) → ℕ), (c ⟨0, by omega⟩ ∈ A ∧ (b = true → c ⟨0, by omega⟩ = 0)) → g (c ⟨0, by omega⟩) ∈ A ∧ (b = true → g (c ⟨0, by omega⟩) = 0)

theorem two_passes : (twoLev {0}).Passes := by
  have z (b : Bool) : (twoLev {0}).LeastCopy b () fun _ => (0 : ℕ) := ⟨⟨rfl, fun _ => rfl⟩, fun _ _ _ => Nat.zero_le _⟩
  exact passes_of (fun _ => computablePred_of (Computable.const true) fun b => iff_of_true rfl ⟨_, (z b).1⟩)
    ⟨fun _ => true, Computable.const true, fun _ p q _ _ => ⟨_, _, z p, z q, fun _ _ => iff_of_true rfl (le_refl (0 : ℕ))⟩⟩ fun _ _ _ => Iff.rfl

/-- **Completion passes only to copies below.** The named level passes the test, the raw pattern false has one reference, all of whose copies extend to copies of the pattern true, compatibly with the
projection; but the raw copy 1 does not. -/
theorem not_all_completed : (twoLev {0}).Passes ∧ Refines (N := twoLev {0}) (R := twoLev Set.univ) (fun b => [(b, List.range (1 + b.toNat))]) () () (RelEmbedding.refl (α := ℕ) (· ≤ ·)) ∧
    (twoLev {0}).Completes () false true [0] ∧ (∀ (c : Fin (1 + true.toNat) → ℕ) (d : Fin (1 + false.toNat) → ℕ), (twoLev {0}).Copy true () c → Proj id [0] c d → ∃ d', (twoLev Set.univ).Copy true () d' ∧ Proj id [0] d' d) ∧
    ¬ (twoLev Set.univ).Completes () false true [0] := by
  refine ⟨two_passes, ⟨?_, ?_, ?_⟩, ?_, fun c d hc k => ⟨c, ⟨trivial, hc.2⟩, k⟩, ?_⟩
  · intro b q hq
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨List.length_range, fun i hi => List.mem_range.mp hi⟩
  · intro b q hq c d hc k
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨i, e, k⟩ := k.2 ⟨0, by change 0 < 1 + b.toNat; omega⟩
    rw [List.getElem?_range (by change 0 < 1 + b.toNat; omega)] at e
    obtain rfl : (⟨0, by omega⟩ : Fin (1 + b.toNat)) = i := Fin.ext (Option.some.inj e)
    exact ⟨trivial, fun hb => k.symm.trans (hc.2 hb)⟩
  · intro b d _
    exact ⟨_, List.mem_singleton.mpr rfl, fun _ => (0 : ℕ), fun _ => (0 : ℕ), ⟨rfl, fun _ => rfl⟩, ⟨List.length_range, fun a => ⟨a, List.getElem?_range a.2, rfl⟩⟩, fun _ => Nat.zero_le _⟩
  · intro d hd
    refine ⟨fun _ => (0 : ℕ), ⟨rfl, fun _ => rfl⟩, rfl, fun a => ⟨⟨0, by decide⟩, ?_, ?_⟩⟩
    · obtain rfl : a = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp a.2)
      rfl
    · obtain rfl : a = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp a.2)
      exact (show d _ = (0 : ℕ) from hd.1).symm
  · intro H
    obtain ⟨d', h1, h2⟩ := H (fun _ => (1 : ℕ)) ⟨trivial, fun h => absurd h Bool.false_ne_true⟩
    obtain ⟨i, e, k⟩ := h2.2 ⟨0, by decide⟩
    obtain rfl : (⟨0, by decide⟩ : Fin (1 + true.toNat)) = i := Fin.ext (Option.some.inj e)
    exact absurd (k.symm.trans (h1.2 rfl)) Nat.one_ne_zero

end Counter
end LogicUnity.CrossRepo.MainBench
