import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepFm

/-!
# Patterns without quantifiers: which diagrams occur

`Rich S I K pt`: what is used about a structure S with membership E and predicate P, a transitive linearly ordered part K ("the ordinals
below the image of κ") and points pt i in K, i ∈ I. The iterates are of this kind (`RoadCrossRootMainMeasMemIter.siter_rich`).

`Dia E Pn Bn I`: the conditions on a finite diagram (nodes, E: membership, Pn: "is a point", Bn: "is in V"). Let the forced ordinals `Od` be
the points, and all nodes below forced ordinals or below nodes with Bn. Conditions: no cycles; on the forced ordinals E is linear and
transitive; nodes with Bn are not forced ordinals; there are not more points than indices.

**`dia_iff`: a diagram occurs, with different nodes at different sets, iff it satisfies these conditions.** So only the obvious
restrictions remain, and of the index order only the number of its elements matters.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set

set_option autoImplicit false

universe u v w

/-- What is used about the structure. -/
structure Rich (S : Str.{v}) (I : Type w) [LinearOrder I] (K : S.M → Prop) (pt : I → S.M) : Prop where
  wf : ∀ (n : ℕ) (x : Fin n → S.M), ∃ r : Fin n → ℕ, ∀ i j, S.E (x i) (x j) → r i < r j
  lin : ∀ x y, K x → K y → S.E x y ∨ x = y ∨ S.E y x
  tr : ∀ y z, K z → S.E y z → K y ∧ ∀ x, S.E x y → S.E x z
  zero : ∃ o, K o ∧ ∀ z, ¬ S.E z o
  sc : ∀ x, K x → ∃ y, K y ∧ ∀ z, S.E z y ↔ S.E z x ∨ z = x
  pK : ∀ i, K (pt i)
  pmono : ∀ i j, i < j → S.E (pt i) (pt j)
  pne : ∀ i, ∃ z, S.E z (pt i)
  plim : ∀ i x y, S.E x (pt i) → K y → (∀ z, S.E z y ↔ S.E z x ∨ z = x) → S.E y (pt i)
  ins : ∀ a b, ∃ c, ∀ z, S.E z c ↔ z = a ∨ S.E z b
  bigE : ∀ u z, S.P u → S.E z u → K z
  bigK : ∀ u, S.P u → ¬ K u
  full : ∃ u, S.P u ∧ ∀ z, S.E z u ↔ K z
  del : ∀ u y, S.P u → K y → ∃ u', S.P u' ∧ ∀ z, S.E z u' ↔ S.E z u ∧ z ≠ y

section Diagram
variable {n : ℕ} (E : Fin n → Fin n → Prop) (Pn Bn : Fin n → Prop)

/-- The forced ordinals. -/
inductive Od : Fin n → Prop
  | pt {i} : Pn i → Od i
  | below {i j} : E i j → Od j → Od i
  | big {i j} : E i j → Bn j → Od i

/-- The conditions on a diagram. -/
structure Dia (I : Type w) : Prop where
  rank : ∃ r : Fin n → ℕ, ∀ i j, E i j → r i < r j
  lin : ∀ i j, Od E Pn Bn i → Od E Pn Bn j → E i j ∨ i = j ∨ E j i
  tr : ∀ i j k, Od E Pn Bn k → E j k → E i j → E i k
  big : ∀ j, Bn j → ¬ Od E Pn Bn j
  few : ∃ σ : {k // Pn k} → I, Function.Injective σ

/-- The diagram occurs: x shows exactly the facts given by E, Pn, Bn. -/
structure Shows (S : Str.{v}) {I : Type w} (pt : I → S.M) (x : Fin n → S.M) : Prop where
  inj : Function.Injective x
  mem : ∀ i j, S.E (x i) (x j) ↔ E i j
  pts : ∀ k, (∃ i, x k = pt i) ↔ Pn k
  bigs : ∀ k, S.P (x k) ↔ Bn k
end Diagram

namespace Rich
variable {S : Str.{v}} {I : Type w} [LinearOrder I] {K : S.M → Prop} {pt : I → S.M} (R : Rich S I K pt)
include R

theorem irr (x : S.M) : ¬ S.E x x := fun h => by
  obtain ⟨r, hr⟩ := R.wf 1 fun _ => x
  exact absurd (hr 0 0 h) (lt_irrefl _)

theorem asy {x y : S.M} (h : S.E x y) (k : S.E y x) : False := by
  obtain ⟨r, hr⟩ := R.wf 2 ![x, y]
  exact absurd (hr 0 1 h) (hr 1 0 k).asymm

/-- **Increasing chains with given points**: q j = some i asks for the point i at place j, q j = none for an ordinal that is no point. -/
theorem chain : ∀ (m : ℕ) (q : Fin m → Option I) (_ : ∀ a b i j, a < b → q a = some i → q b = some j → i < j),
    ∃ v : Fin m → S.M, (∀ a, K (v a)) ∧ (∀ a b, a < b → S.E (v a) (v b)) ∧ (∀ a i, v a = pt i ↔ q a = some i) ∧
      ∀ i, (∀ a j, q a = some j → j < i) → ∀ a, S.E (v a) (pt i) := by
  have pinj {i j : I} (h : pt i = pt j) : i = j := by
    rcases lt_trichotomy i j with l | l | l
    · exact absurd (h ▸ R.pmono i j l) (R.irr _)
    · exact l
    · exact absurd (h ▸ R.pmono j i l) (R.irr _)
  intro m
  induction m with
  | zero => exact fun q _ => ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun _ _ a => a.elim0⟩
  | succ m ih =>
    intro q hq
    obtain ⟨v, h1, h2, h3, h4⟩ := ih (fun a => q a.castSucc) fun a b i j l => hq _ _ i j (Fin.castSucc_lt_castSucc_iff.mpr l)
    -- the new top
    obtain ⟨t, t1, t2, t3, t4⟩ : ∃ t, K t ∧ (∀ a, S.E (v a) t) ∧ (∀ i, t = pt i ↔ q (Fin.last m) = some i) ∧
        ∀ i, (∀ a j, q a = some j → j < i) → S.E t (pt i) := by
      cases e : q (Fin.last m) with
      | some i =>
        refine ⟨pt i, R.pK i, h4 i fun a j k => hq _ _ j i (Fin.castSucc_lt_last a) k e, fun j => ⟨fun k => congrArg some (pinj k), fun k => ?_⟩, fun j k => R.pmono _ _ (k _ i e)⟩
        rw [Option.some.inj k]
      | none =>
        cases m with
        | zero =>
          obtain ⟨o, ho, k⟩ := R.zero
          have low (i : I) : S.E o (pt i) := by
            rcases R.lin o (pt i) ho (R.pK i) with h | h | h
            · exact h
            · obtain ⟨z, hz⟩ := R.pne i; exact (k z (h ▸ hz)).elim
            · exact (k _ h).elim
          exact ⟨o, ho, fun a => a.elim0, fun i => ⟨fun h => (R.irr _ (h ▸ low i)).elim, fun h => by simp at h⟩, fun i _ => low i⟩
        | succ m =>
          obtain ⟨t, ht, k⟩ := R.sc _ (h1 (Fin.last m))
          have nl (i : I) (h : S.E (v (Fin.last m)) (pt i)) : S.E t (pt i) := R.plim i _ t h ht k
          refine ⟨t, ht, fun a => (k _).mpr ?_, fun i => ⟨fun h => (R.irr t ?_).elim, fun h => by simp at h⟩, fun i h => nl i (h4 i (fun a j => h _ j) _)⟩
          · rcases (Fin.le_last a).lt_or_eq with l | rfl
            · exact .inl (h2 _ _ l)
            · exact .inr rfl
          · have := nl i (h ▸ (k _).mpr (.inr rfl)); rwa [← h] at this
    refine ⟨Fin.snoc v t, fun a => ?_, fun a b => ?_, fun a => ?_, fun i h a => ?_⟩
    · refine Fin.lastCases ?_ (fun a => ?_) a
      · rw [Fin.snoc_last]; exact t1
      · rw [Fin.snoc_castSucc]; exact h1 a
    · refine Fin.lastCases (fun l => absurd l (Fin.le_last b).not_gt) (fun a => ?_) a
      refine Fin.lastCases (fun _ => ?_) (fun b l => ?_) b
      · rw [Fin.snoc_last, Fin.snoc_castSucc]; exact t2 a
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact h2 a b (Fin.castSucc_lt_castSucc_iff.mp l)
    · refine Fin.lastCases ?_ (fun a => ?_) a
      · rw [Fin.snoc_last]; exact t3
      · rw [Fin.snoc_castSucc]; exact h3 a
    · refine Fin.lastCases ?_ (fun a => ?_) a
      · rw [Fin.snoc_last]; exact t4 i h
      · rw [Fin.snoc_castSucc]; exact h4 i (fun a j => h _ j) a

/-- Finite sets. -/
theorem fin {T : Set S.M} (hT : T.Finite) : ∃ c, ∀ z, S.E z c ↔ z ∈ T := by
  induction T, hT using Set.Finite.induction_on with
  | empty => obtain ⟨o, -, h⟩ := R.zero; exact ⟨o, fun z => ⟨fun k => h z k, fun k => k.elim⟩⟩
  | @insert a T _ _ ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := R.ins a b
    exact ⟨c, fun z => by rw [hc, hb]; rfl⟩

/-- Sets in V: all of K without finitely many elements. -/
theorem cofin {D : Set S.M} (hD : D.Finite) (hK : ∀ y ∈ D, K y) : ∃ u, S.P u ∧ ∀ z, S.E z u ↔ K z ∧ z ∉ D := by
  induction D, hD using Set.Finite.induction_on with
  | empty => obtain ⟨u, h, k⟩ := R.full; exact ⟨u, h, fun z => by simp [k]⟩
  | @insert a T _ _ ih =>
    obtain ⟨u, h, k⟩ := ih fun y hy => hK y (.inr hy)
    obtain ⟨u', h', k'⟩ := R.del u a h (hK a (.inl rfl))
    refine ⟨u', h', fun z => ?_⟩
    rw [k', k, Set.mem_insert_iff]; tauto

variable {n : ℕ} {E : Fin n → Fin n → Prop} {Pn Bn : Fin n → Prop}

/-- The conditions are necessary. -/
theorem dia_of {x : Fin n → S.M} (h : Shows E Pn Bn S pt x) : Dia E Pn Bn I := by
  have od (i) (o : Od E Pn Bn i) : K (x i) := by
    induction o with
    | pt k => obtain ⟨i, e⟩ := (h.pts _).mpr k; rw [e]; exact R.pK i
    | below k _ ih => exact (R.tr _ _ ih ((h.mem _ _).mpr k)).1
    | big k b => exact R.bigE _ _ ((h.bigs _).mpr b) ((h.mem _ _).mpr k)
  refine ⟨?_, fun i j hi hj => ?_, fun i j k hk h1 h2 => ?_, fun j b o => R.bigK _ ((h.bigs j).mpr b) (od j o), ?_⟩
  · obtain ⟨r, hr⟩ := R.wf n x
    exact ⟨r, fun i j k => hr i j ((h.mem i j).mpr k)⟩
  · rw [← h.mem, ← h.mem, ← h.inj.eq_iff]
    exact R.lin _ _ (od i hi) (od j hj)
  · rw [← h.mem] at h1 h2 ⊢
    exact (R.tr _ _ (od k hk) h1).2 _ h2
  · choose σ e using fun k : {k // Pn k} => (h.pts k).mpr k.2
    exact ⟨σ, fun a b k => Subtype.ext (h.inj ((e a).trans ((congrArg pt k).trans (e b).symm)))⟩

/-- The conditions are sufficient. -/
theorem of_dia (h : Dia E Pn Bn I) : ∃ x, Shows E Pn Bn S pt x := by
  classical
  let Q : Type := {k // Od E Pn Bn k}
  obtain ⟨r, hr⟩ := h.rank
  have irrE (i) : ¬ E i i := fun k => lt_irrefl _ (hr i i k)
  have asyE (i j) (k : E i j) (k' : E j i) : False := absurd (hr i j k) (hr j i k').asymm
  let _ : IsStrictTotalOrder Q fun a b => E a.1 b.1 :=
    { trichotomous := fun a b k1 k2 => by
        rcases h.lin a.1 b.1 a.2 b.2 with k | k | k
        · exact (k1 k).elim
        · exact Subtype.ext k
        · exact (k2 k).elim
      irrefl := fun a => irrE a.1
      trans := fun a b d k1 k2 => h.tr _ _ _ d.2 k2 k1 }
  let _ : LinearOrder Q := linearOrderOfSTO fun a b : Q => E a.1 b.1
  have ltE (a b : Q) : a < b ↔ E a.1 b.1 := Iff.rfl
  let m := Fintype.card Q
  let e : Fin m ≃o Q := Fintype.orderIsoFinOfCardEq Q rfl
  -- the points, in the order of the nodes
  obtain ⟨σ, hσ⟩ := h.few
  obtain ⟨τ, hτ⟩ : ∃ τ : {k // Pn k} → I, ∀ a b, E a.1 b.1 → τ a < τ b := by
    let P' : Type := {k // Pn k}
    let ι : P' → Q := fun k => ⟨k.1, .pt k.2⟩
    have hι : Function.Injective ι := fun a b k => Subtype.ext (congrArg (fun q : Q => q.1) k)
    let _ : LinearOrder P' := LinearOrder.lift' ι hι
    let F : Finset I := Finset.univ.image σ
    have hF : F.card = Fintype.card P' := by rw [Finset.card_image_of_injective _ hσ]; rfl
    let g : Fin (Fintype.card P') ≃o P' := Fintype.orderIsoFinOfCardEq P' rfl
    exact ⟨fun k => F.orderEmbOfFin hF (g.symm k), fun a b k => (F.orderEmbOfFin hF).strictMono (g.symm.strictMono (show ι a < ι b from k))⟩
  sorry

end Rich
end LogicUnity.CrossRepo.MainCoitPart
