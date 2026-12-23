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
  | dn {i j} : E i j → Od j → Od i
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

/-- A finite linear order as a list. -/
theorem enum {Q : Type} [Fintype Q] (r : Q → Q → Prop) (h1 : ∀ a, ¬ r a a) (h2 : ∀ a b c, r a b → r b c → r a c)
    (h3 : ∀ a b, r a b ∨ a = b ∨ r b a) : ∃ e : Fin (Fintype.card Q) ≃ Q, ∀ a b, a < b ↔ r (e a) (e b) := by
  classical
  let _ : IsStrictTotalOrder Q r :=
    { trichotomous := fun a b k1 k2 => ((h3 a b).resolve_left k1).resolve_right k2, irrefl := h1, trans := h2 }
  let _ : LinearOrder Q := linearOrderOfSTO r
  let e : Fin (Fintype.card Q) ≃o Q := Fintype.orderIsoFinOfCardEq Q rfl
  exact ⟨e.toEquiv, fun a b => e.lt_iff_lt.symm⟩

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
    | dn k _ ih => exact (R.tr _ _ ih ((h.mem _ _).mpr k)).1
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
  obtain ⟨e, he⟩ := enum (Q := Q) (fun a b => E a.1 b.1) (fun a => irrE a.1) (fun a b d k1 k2 => h.tr _ _ _ d.2 k2 k1)
    fun a b => (h.lin a.1 b.1 a.2 b.2).imp_right (Or.imp_left Subtype.ext)
  let m := Fintype.card Q
  -- the points, in the order of the nodes
  obtain ⟨σ, hσ⟩ := h.few
  obtain ⟨τ, hτ⟩ : ∃ τ : {k // Pn k} → I, ∀ a b, E a.1 b.1 → τ a < τ b := by
    let P' : Type := {k // Pn k}
    obtain ⟨g, hg⟩ := enum (Q := P') (fun a b => E a.1 b.1) (fun a => irrE a.1) (fun a b d k1 k2 => h.tr _ _ _ (.pt d.2) k2 k1)
      fun a b => (h.lin a.1 b.1 (.pt a.2) (.pt b.2)).imp_right (Or.imp_left Subtype.ext)
    let F : Finset I := Finset.univ.image σ
    have hF : F.card = Fintype.card P' := by rw [Finset.card_image_of_injective _ hσ]; rfl
    exact ⟨fun k => F.orderEmbOfFin hF (g.symm k), fun a b k => (F.orderEmbOfFin hF).strictMono ((hg _ _).mpr (by simpa using k))⟩
  -- the ordinals, and n+2 more above them
  let q : Fin (m + (n+2)) → Option I := Fin.append (fun a => if k : Pn (e a).1 then some (τ ⟨_, k⟩) else none) fun _ => none
  obtain ⟨v, v1, v2, v3, -⟩ := R.chain _ q (by
    intro a b i j l ha hb
    refine Fin.addCases (fun a l ha => ?_) (fun a l ha => ?_) a l ha
    · refine Fin.addCases (fun b l hb => ?_) (fun b l hb => ?_) b l hb
      · simp only [q, Fin.append_left] at ha hb
        split_ifs at ha hb with k1 k2
        · rw [← Option.some.inj ha, ← Option.some.inj hb]
          exact hτ _ _ ((he _ _).mp (show a.val < b.val from l))
      · simp [q] at hb
    · simp [q] at ha)
  have vinj : Function.Injective v := fun a b k => by
    rcases lt_trichotomy a b with l | l | l
    · exact absurd (k ▸ v2 a b l) (R.irr _)
    · exact l
    · exact absurd (k ▸ v2 b a l) (R.irr _)
  have viff (a b) : S.E (v a) (v b) ↔ a < b := by
    refine ⟨fun k => ?_, v2 a b⟩
    rcases lt_trichotomy a b with l | l | l
    · exact l
    · exact absurd (l ▸ k) (R.irr _)
    · exact (R.asy k (v2 b a l)).elim
  let y : Q → S.M := fun k => v (Fin.castAdd _ (e.symm k))
  let t : ℕ → S.M := fun j => if k : j < n+2 then v (Fin.natAdd m ⟨j, k⟩) else v (Fin.natAdd m 0)
  have tv (j) (k : j < n+2) : t j = v (Fin.natAdd m ⟨j, k⟩) := dif_pos k
  have yK (k) : K (y k) := v1 _
  have tK (j) (k : j < n+2) : K (t j) := by rw [tv j k]; exact v1 _
  have yy (a b) : S.E (y a) (y b) ↔ E a.1 b.1 := (viff _ _).trans (by
    have := he (e.symm a) (e.symm b); simp only [Equiv.apply_symm_apply] at this; rw [← this]; exact Iff.rfl)
  have yinj : Function.Injective y := fun a b k => by simpa using vinj k
  have yt (a) (j) (k : j < n+2) : y a ≠ t j := fun h => by
    rw [tv j k] at h
    have := congrArg Fin.val (vinj h); simp at this; have := (e.symm a).2; omega
  have tt (i j) (hi : i < n+2) (hj : j < n+2) (l : i < j) : S.E (t i) (t j) := by
    rw [tv i hi, tv j hj]; exact v2 _ _ (by simpa using l)
  have tinj (i j) (hi : i < n+2) (hj : j < n+2) (k : t i = t j) : i = j := by
    rcases lt_trichotomy i j with l | l | l
    · exact absurd (k ▸ tt i j hi hj l) (R.irr _)
    · exact l
    · exact absurd (k ▸ tt j i hj hi l) (R.irr _)
  have ypt (k : Q) : (∃ i, y k = pt i) ↔ Pn k.1 := by
    have : q (Fin.castAdd _ (e.symm k)) = if h : Pn k.1 then some (τ ⟨_, h⟩) else none := by simp [q]
    simp only [y, v3, this]
    split_ifs with h <;> simp [h]
  -- the sets in V
  have hu (j : Fin n) : ∃ u, S.P u ∧ ∀ z, S.E z u ↔ K z ∧ z ∉ ({z | ∃ k : Q, ¬ E k.1 j ∧ z = y k} ∪ {t j.1} : Set S.M) := by
    refine R.cofin ((Set.Finite.subset (Set.finite_range y) ?_).union (Set.finite_singleton _)) ?_
    · rintro _ ⟨k, -, rfl⟩; exact ⟨k, rfl⟩
    · rintro z (⟨k, -, rfl⟩ | rfl)
      · exact yK k
      · exact tK _ (by omega)
  choose u uP uE using hu
  have uu (j : Fin n) : ¬ S.E (t j.1) (u j) := fun k => ((uE j _).mp k).2 (.inr rfl)
  have ut (j : Fin n) (i : ℕ) (hi : i < n+2) (ne : i ≠ j.1) : S.E (t i) (u j) := by
    refine (uE j _).mpr ⟨tK i hi, ?_⟩
    rintro (⟨k, -, e⟩ | e)
    · exact yt k i hi e.symm
    · exact ne (tinj _ _ hi (by omega) e)
  -- the marks {{t (j+1)}}
  choose sg sgE using fun a : S.M => R.fin (Set.finite_singleton a)
  have sg_inj {a b : S.M} (k : sg a = sg b) : a = b := (sgE b a).mp (k ▸ (sgE a a).mpr rfl)
  have sgK (j : ℕ) (hj : j + 1 < n+2) : ¬ K (sg (t (j+1))) := fun k => by
    have := (R.tr _ _ k ((sgE _ _).mpr rfl)).2 (t 0) (tt 0 (j+1) (by omega) hj (by omega))
    exact absurd (tinj _ _ (by omega) hj ((sgE _ _).mp this)) (by omega)
  let mk : Fin n → S.M := fun j => sg (sg (t (j.1+1)))
  have mkK (j) : ¬ K (mk j) := fun k => sgK j.1 (by omega) (R.tr _ _ k ((sgE _ _).mpr rfl)).1
  have mkP (j) : ¬ S.P (mk j) := fun k => sgK j.1 (by omega) (R.bigE _ _ k ((sgE _ _).mpr rfl))
  have mkinj (i j) (k : mk i = mk j) : i = j := Fin.ext (by have := tinj _ _ (by omega) (by omega) (sg_inj (sg_inj k)); omega)
  have mkmem (i j) : ¬ S.E (mk i) (mk j) := fun k => by
    have k1 : sg (sg (t (i.1+1))) = sg (t (j.1+1)) := (sgE _ _).mp k
    exact sgK i.1 (by omega) (sg_inj k1 ▸ tK _ (by omega))
  -- all nodes
  obtain ⟨x, xO, xB, xN⟩ : ∃ x : Fin n → S.M, (∀ k : Q, x k.1 = y k) ∧ (∀ j, Bn j → x j = u j) ∧
      ∀ j, ¬ Od E Pn Bn j → ¬ Bn j → ∀ z, S.E z (x j) ↔ z = mk j ∨ ∃ i, E i j ∧ z = x i := by
    have : Nonempty S.M := ⟨t 0⟩
    choose! fs hfs using fun (T : Set S.M) (hT : T.Finite) => R.fin hT
    let step (j : Fin n) (f : ∀ i, r i < r j → S.M) : S.M :=
      if o : Od E Pn Bn j then y ⟨j, o⟩ else if Bn j then u j else fs ({mk j} ∪ {z | ∃ i, ∃ k : E i j, z = f i (hr i j k)})
    let x : Fin n → S.M := (measure r).wf.fix step
    have ex (j) : x j = step j fun i _ => x i := (measure r).wf.fix_eq step j
    refine ⟨x, fun k => ?_, fun j b => ?_, fun j o b z => ?_⟩
    · rw [ex]; exact dif_pos k.2
    · rw [ex]; exact (dif_neg (h.big j b)).trans (if_pos b)
    · have : x j = fs ({mk j} ∪ {z | ∃ i, ∃ _ : E i j, z = x i}) := by rw [ex]; exact (dif_neg o).trans (if_neg b)
      rw [this, hfs]
      · simp
      · refine (Set.finite_singleton _).union (Set.Finite.subset (Set.finite_range x) ?_)
        rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
  have kB (j) (b : Bn j) : ¬ K (x j) := by rw [xB j b]; exact R.bigK _ (uP j)
  have mN (j) (o : ¬ Od E Pn Bn j) (b : ¬ Bn j) : S.E (mk j) (x j) := (xN j o b _).mpr (.inl rfl)
  have kN (j) (o : ¬ Od E Pn Bn j) (b : ¬ Bn j) : ¬ K (x j) := fun k => mkK j (R.tr _ _ k (mN j o b)).1
  have pN (j) (o : ¬ Od E Pn Bn j) (b : ¬ Bn j) : ¬ S.P (x j) := fun k => mkK j (R.bigE _ _ k (mN j o b))
  have kO (j) : K (x j) ↔ Od E Pn Bn j := by
    refine ⟨fun k => by_contra fun o => ?_, fun o => by rw [xO ⟨j, o⟩]; exact yK _⟩
    by_cases b : Bn j
    · exact kB j b k
    · exact kN j o b k
  have pB (j) : S.P (x j) ↔ Bn j := by
    refine ⟨fun k => by_contra fun b => ?_, fun b => by rw [xB j b]; exact uP j⟩
    by_cases o : Od E Pn Bn j
    · exact R.bigK _ k ((kO j).mpr o)
    · exact pN j o b k
  have xmk (i j) : x i ≠ mk j := fun k => by
    by_cases o : Od E Pn Bn i
    · exact mkK j (k ▸ (kO i).mpr o)
    by_cases b : Bn i
    · exact mkP j (k ▸ (pB i).mpr b)
    · exact mkmem i j (k ▸ mN i o b)
  have xinj : Function.Injective x := fun i j k => by
    by_cases o : Od E Pn Bn i
    · have o' := (kO j).mp (k ▸ (kO i).mpr o)
      rw [xO ⟨i, o⟩, xO ⟨j, o'⟩] at k
      exact congrArg (fun q : Q => q.1) (yinj k)
    by_cases b : Bn i
    · have b' := (pB j).mp (k ▸ (pB i).mpr b)
      rw [xB i b, xB j b'] at k
      by_contra ne
      exact uu i (k ▸ ut j i.1 (by omega) fun e => ne (Fin.ext e))
    · have o' : ¬ Od E Pn Bn j := fun k' => o ((kO i).mp (k ▸ (kO j).mpr k'))
      have b' : ¬ Bn j := fun k' => b ((pB i).mp (k ▸ (pB j).mpr k'))
      rcases (xN j o' b' _).mp (k ▸ mN i o b) with e | ⟨i', -, e⟩
      · exact mkinj _ _ e
      · exact (xmk _ _ e.symm).elim
  refine ⟨x, xinj, fun i j => ?_, fun k => ?_, pB⟩
  · by_cases o : Od E Pn Bn j
    · constructor
      · intro k
        have o' := (kO i).mp (R.tr _ _ ((kO j).mpr o) k).1
        rw [xO ⟨i, o'⟩, xO ⟨j, o⟩] at k
        exact (yy _ _).mp k
      · intro k
        have o' : Od E Pn Bn i := .dn k o
        rw [xO ⟨i, o'⟩, xO ⟨j, o⟩]
        exact (yy _ _).mpr k
    by_cases b : Bn j
    · rw [xB j b, uE]
      constructor
      · rintro ⟨k, l⟩
        have o' := (kO i).mp k
        by_contra ne
        exact l (.inl ⟨⟨i, o'⟩, ne, xO ⟨i, o'⟩⟩)
      · intro k
        have o' : Od E Pn Bn i := .big k b
        refine ⟨(kO i).mpr o', ?_⟩
        rw [xO ⟨i, o'⟩]
        rintro (⟨k', ne, e⟩ | e)
        · exact ne (yinj e ▸ k)
        · exact yt _ _ (by omega) e
    · rw [xN j o b]
      constructor
      · rintro (e | ⟨i', k, e⟩)
        · exact (xmk _ _ e).elim
        · exact xinj e ▸ k
      · exact fun k => .inr ⟨i, k, rfl⟩
  · by_cases o : Od E Pn Bn k
    · rw [xO ⟨k, o⟩]; exact ypt _
    · exact ⟨fun ⟨i, e⟩ => (o ((kO k).mp (e ▸ R.pK i))).elim, fun p => (o (.pt p)).elim⟩

/-- **Which diagrams occur**: exactly those that satisfy the conditions `Dia`. -/
theorem dia_iff : (∃ x, Shows E Pn Bn S pt x) ↔ Dia E Pn Bn I := ⟨fun ⟨_, h⟩ => R.dia_of h, R.of_dia⟩

end Rich
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.Rich.dia_iff
