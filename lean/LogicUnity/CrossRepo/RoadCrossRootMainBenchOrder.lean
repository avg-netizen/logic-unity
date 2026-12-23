import LogicUnity.CrossRepo.RoadCrossRootMainBenchDef
import LogicUnity.CrossRepo.RoadCrossRootMainMeasCalcMove

/-!
# The order calculus of one measure passes the test

The level `order`: a pattern is a number m of seeds and a finite list of names over these seeds; the worlds are the
iterates of the order of a regular uncountable θ along a well-order I; the points are the points without parameters,
which are the points with a name (`named_iff_free`). The other points (constants from ω^ω on) have no name, and no
finite pattern of names says anything about them. The embeddings are the shifts by increasing maps I → J.

`order_passes`: this level passes. `order_common`: any two worlds embed in one world with the same θ as the first.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasCalc

set_option autoImplicit false

universe u v

set_option linter.checkUnivs false in
/-- An iterate: a regular uncountable θ and a well-order of indices. -/
structure Iterate where
  θ : Cardinal.{u}
  reg : θ.IsRegular
  unc : ℵ₀ < θ
  I : Type v
  [ord : LinearOrder I]
  [wf : WellFoundedLT I]

attribute [instance] Iterate.ord Iterate.wf

/-- A name over ℕ as a name over m seeds; a number that is not below m is read as "no seed". -/
def fit (m : ℕ) (t : Nm ℕ) : Nm (Fin m) := (t.1.bind fun k => if h : k < m then some ⟨k, h⟩ else none, t.2)

/-- The same as a name over ℕ. -/
def fitN (m : ℕ) (t : Nm ℕ) : Nm ℕ := (t.1.bind fun k => if k < m then some k else none, t.2)

theorem ren_fit (m : ℕ) (t : Nm ℕ) : ren Fin.val (fit m t) = fitN m t := by
  obtain ⟨_ | k, l⟩ := t
  · rfl
  · by_cases h : k < m <;> simp [ren, fit, fitN, h]

theorem ren_ren {A B C : Type*} (σ : A → B) (τ : B → C) (t : Nm A) : ren τ (ren σ t) = ren (τ ∘ σ) t := by
  simp [ren]

/-- The points of an iterate that have a name. -/
abbrev NPt (w : Iterate.{u, v}) : Type (max (u+1) v) := {p : Pos w.θ w.I // ∃ t, ev w.unc t = p}

/-- The value of a name. -/
noncomputable def pv (w : Iterate.{u, v}) (t : Nm w.I) : NPt w := ⟨ev w.unc t, t, rfl⟩

theorem pv_le (w : Iterate.{u, v}) (t t' : Nm w.I) : pv w t ≤ pv w t' ↔ nlt t' t = false := by
  rw [← not_lt, ← Bool.not_eq_true]
  exact not_congr (nlt_ev w.unc t' t).symm

set_option linter.checkUnivs false in
/-- **The order calculus.** `Copy` is the copy relation of `RoadCrossRootMainMeasCalcPat`. -/
noncomputable def order : Level.{max (u+1) (v+1), max (u+1) v} where
  Pat := ℕ × List (Nm ℕ)
  size p := p.2.length
  size_comp := (Primrec.list_length.comp Primrec.snd).to_comp
  World := Iterate.{u, v}
  Pt := NPt
  Copy p w c := MainMeasCalc.Copy (fun x => ev w.unc (fit p.1 (p.2.get x))) fun x => (c x).1
  Emb w w' g := ∃ σ : w.I → w'.I, StrictMono σ ∧ ∀ t, g (pv w t) = pv w' (ren σ t)

theorem copy_iff (p : ℕ × List (Nm ℕ)) (w : Iterate.{u, v}) (c : Fin p.2.length → NPt w) :
    order.Copy p w c ↔ ∃ σ : Fin p.1 → w.I, StrictMono σ ∧ c = fun x => pv w (ren σ (fit p.1 (p.2.get x))) := by
  refine exists_congr fun σ => and_congr_right fun _ => ?_
  constructor
  · intro e
    exact funext fun x => Subtype.ext ((congrFun e x).trans (ev_ren w.unc σ _).symm)
  · rintro rfl
    exact funext fun x => ev_ren w.unc σ _

/-- From `occurs_iff`: a pattern occurs iff it has at most as many seeds as there are indices. -/
theorem order_occurs (p : ℕ × List (Nm ℕ)) (w : Iterate.{u, v}) :
    order.Occurs p w ↔ (p.1 : Cardinal.{v}) ≤ #w.I := by
  rw [← occurs_iff (fun x => ev w.unc (fit p.1 (p.2.get x)))]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, hc⟩
  · rintro ⟨_, σ, hσ, -⟩
    exact ⟨_, (copy_iff p w _).mpr ⟨σ, hσ, rfl⟩⟩

theorem order_occ (w : Iterate.{u, v}) : order.Occ w := by
  classical
  have key : PrimrecPred fun p : ℕ × List (Nm ℕ) => (p.1 : Cardinal.{v}) ≤ #w.I := by
    rcases lt_or_ge #w.I ℵ₀ with h | h
    · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp h
      exact (Primrec.nat_le.comp Primrec.fst (Primrec.const n)).of_eq fun p => by rw [hn, Nat.cast_le]
    · exact (Primrec.nat_le.comp (Primrec.const 0) (Primrec.const 0)).of_eq fun p =>
        iff_of_true le_rfl (Cardinal.natCast_le_aleph0.trans h)
  exact (key.of_eq fun p => (order_occurs p w).symm).computablePred

/-- The first m indices, from `least_copy` for the pattern of m seeds. -/
theorem first_seeds {I : Type v} [LinearOrder I] [WellFoundedLT I] {m : ℕ} (h : (m : Cardinal.{v}) ≤ #I) :
    ∃ σ : Fin m → I, StrictMono σ ∧ ∀ τ : Fin m → I, StrictMono τ → σ ≤ τ := by
  obtain ⟨_, ⟨σ, hσ, rfl⟩, H⟩ := least_copy (seeds.{0} 1 m) ((occurs_iff _).mpr h)
  refine ⟨σ, hσ, fun τ hτ a => not_lt.mp fun l => absurd (H _ ⟨τ, hτ, rfl⟩ a) (not_le.mpr ?_)⟩
  exact Sum.Lex.inr_lt_inr_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr (.inl l))

/-- The first m of the first n indices are the first m indices. -/
theorem first_castLE {I : Type v} [LinearOrder I] {m n : ℕ} (h : m ≤ n) {σ : Fin m → I} {τ : Fin n → I}
    (hσ : StrictMono σ) (hτ : StrictMono τ) (lσ : ∀ ρ : Fin m → I, StrictMono ρ → σ ≤ ρ)
    (lτ : ∀ ρ : Fin n → I, StrictMono ρ → τ ≤ ρ) : σ = τ ∘ Fin.castLE h := by
  have a : σ ≤ τ ∘ Fin.castLE h := lσ _ fun i j l => hτ (by simpa using l)
  refine le_antisymm a fun i => ?_
  have := lτ (fun j => if k : j.val < m then σ ⟨j, k⟩ else τ j) (fun j j' l => ?_) (Fin.castLE h i)
  · simpa using this
  · have l' : j.val < j'.val := l
    by_cases k' : j'.val < m
    · simp only [dif_pos k', dif_pos (l'.trans k')]
      exact hσ (Fin.mk_lt_mk.mpr l')
    · by_cases k : j.val < m
      · simp only [dif_pos k, dif_neg k']
        exact (a ⟨j, k⟩).trans_lt (hτ (by simpa using l))
      · simp only [dif_neg k, dif_neg k']
        exact hτ l

theorem order_least {p : ℕ × List (Nm ℕ)} {w : Iterate.{u, v}} {σ : Fin p.1 → w.I} (hσ : StrictMono σ)
    (h : ∀ τ : Fin p.1 → w.I, StrictMono τ → σ ≤ τ) :
    order.LeastCopy p w fun x => pv w (ren σ (fit p.1 (p.2.get x))) := by
  refine ⟨(copy_iff p w _).mpr ⟨σ, hσ, rfl⟩, fun d hd => ?_⟩
  obtain ⟨τ, hτ, rfl⟩ := (copy_iff p w d).mp hd
  intro x
  refine Subtype.coe_le_coe.mp ?_
  change ev w.unc _ ≤ ev w.unc _
  rw [ev_ren, ev_ren]
  exact move_mono (h τ hτ) _

/-- The comparison of pointed patterns: the comparison of names. -/
def orderTest (n : ((ℕ × List (Nm ℕ)) × ℕ) × ((ℕ × List (Nm ℕ)) × ℕ)) : Bool :=
  !nlt (fitN n.2.1.1 (n.2.1.2.getD n.2.2 (none, []))) (fitN n.1.1.1 (n.1.1.2.getD n.1.2 (none, [])))

theorem fitN_primrec : Primrec₂ fitN := by
  have c : PrimrecPred fun q : (ℕ × Nm ℕ) × ℕ => q.2 < q.1.1 :=
    Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst)
  have b : Primrec₂ fun (q : ℕ × Nm ℕ) (k : ℕ) => if k < q.1 then some k else none :=
    Primrec.ite c (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact (Primrec.option_bind (Primrec.fst.comp Primrec.snd) b).pair (Primrec.snd.comp Primrec.snd)

theorem orderTest_primrec : Primrec orderTest := by
  have get {α : Type} [Primcodable α] {f : α → (ℕ × List (Nm ℕ)) × ℕ} (hf : Primrec f) :
      Primrec fun a => fitN (f a).1.1 ((f a).1.2.getD (f a).2 (none, [])) :=
    fitN_primrec.comp (Primrec.fst.comp (Primrec.fst.comp hf))
      ((Primrec.list_getD (none, [])).comp (Primrec.snd.comp (Primrec.fst.comp hf)) (Primrec.snd.comp hf))
  exact Primrec.not.comp ((nlt_primrec Primrec.nat_lt).comp (get Primrec.snd) (get Primrec.fst))

/-- **One comparison for all iterates**, from `nlt_ren` and `nlt_primrec`. -/
theorem order_uniform : (order.{u, v}).Uniform := by
  refine ⟨orderTest, orderTest_primrec.to_comp, fun w p q hp hq => ?_⟩
  have hp := (order_occurs p w).mp hp
  have hq := (order_occurs q w).mp hq
  obtain ⟨σ, hσ, lσ⟩ := first_seeds hp
  obtain ⟨τ, hτ, lτ⟩ := first_seeds hq
  obtain ⟨ρ, hρ, lρ⟩ : ∃ ρ : Fin (max p.1 q.1) → w.I, StrictMono ρ ∧ ∀ τ, StrictMono τ → ρ ≤ τ := by
    refine first_seeds ?_
    rcases max_choice p.1 q.1 with e | e <;> rw [e] <;> assumption
  refine ⟨_, _, order_least hσ lσ, order_least hτ lτ, fun i j => ?_⟩
  have e {m : ℕ} (h : m ≤ max p.1 q.1) (t : Nm ℕ) : fitN m t = ren Fin.val (ren (Fin.castLE h) (fit m t)) := by
    rw [ren_ren, ← ren_fit]; rfl
  refine Iff.trans ?_ (pv_le w _ _).symm
  rw [first_castLE (le_max_left _ _) hσ hρ lσ lρ, first_castLE (le_max_right _ _) hτ hρ lτ lρ, ← ren_ren, ← ren_ren,
    nlt_ren hρ]
  have g1 : p.2.getD i.val (none, []) = p.2.get i := List.getD_eq_getElem _ _ i.2
  have g2 : q.2.getD j.val (none, []) = q.2.get j := List.getD_eq_getElem _ _ j.2
  simp only [orderTest, g1, g2, e (le_max_left _ _), e (le_max_right _ _), nlt_ren Fin.val_strictMono]
  simp

/-- **Recovery**: the maps of the named points that carry copies to copies are the shifts. The proof is that of
`recover`, with names in place of labels, and allows different θ. -/
theorem order_recover (w w' : Iterate.{u, v}) : order.Recover w w' := by
  intro g
  constructor
  · intro H
    have use (m : ℕ) (l : List (Nm ℕ)) (σ : Fin m → w.I) (hσ : StrictMono σ) : ∃ τ : Fin m → w'.I, StrictMono τ ∧
        ∀ x : Fin l.length, g (pv w (ren σ (fit m (l.get x)))) = pv w' (ren τ (fit m (l.get x))) := by
      obtain ⟨τ, hτ, e⟩ := (copy_iff (m, l) w' _).mp (H (m, l) _ ((copy_iff (m, l) w _).mpr ⟨σ, hσ, rfl⟩))
      exact ⟨τ, hτ, fun x => congrFun e x⟩
    have inj {i j : w'.I} (e : pv w' (some i, []) = pv w' (some j, [])) : i = j := by
      have := (ev_eq_iff w'.unc (some i, []) (some j, [])).mp (congrArg Subtype.val e)
      exact Option.some.inj (congrArg Prod.fst this)
    have one (i : w.I) (l : List ℕ) : ∃ j, g (pv w (some i, [])) = pv w' (some j, []) ∧
        g (pv w (some i, l)) = pv w' (some j, l) := by
      obtain ⟨τ, -, e⟩ := use 1 [(some 0, []), (some 0, l)] (fun _ => i) fun a b l => by omega
      exact ⟨τ 0, e ⟨0, by simp⟩, e ⟨1, by simp⟩⟩
    choose σ hσ using fun i => (one i []).imp fun _ h => h.1
    refine ⟨σ, fun i j l => ?_, ?_⟩
    · obtain ⟨τ, hτ, e⟩ := use 2 [(some 0, []), (some 1, [])] ![i, j] (by
        intro a b l; fin_cases a <;> fin_cases b <;> simp_all)
      have e0 : g (pv w (some i, [])) = pv w' (some (τ 0), []) := e ⟨0, by simp⟩
      have e1 : g (pv w (some j, [])) = pv w' (some (τ 1), []) := e ⟨1, by simp⟩
      rw [hσ] at e0 e1
      rw [inj e0, inj e1]
      exact hτ (by decide)
    · rintro ⟨_ | i, l⟩
      · obtain ⟨τ, -, e⟩ := use 0 [(none, l)] Fin.elim0 fun a => a.elim0
        exact e ⟨0, by simp⟩
      · obtain ⟨j, e, e'⟩ := one i l
        rw [hσ] at e
        rw [e', ← inj e]
        rfl
  · rintro ⟨σ, hσ, e⟩ p c hc
    obtain ⟨ρ, hρ, rfl⟩ := (copy_iff p w c).mp hc
    refine (copy_iff p w' _).mpr ⟨σ ∘ ρ, hσ.comp hρ, funext fun x => ?_⟩
    rw [Function.comp, e, ren_ren]

/-- **The order calculus of one measure passes the test**: for every regular uncountable θ and every well-order of
the indices, and between any two such worlds. -/
theorem order_passes : (order.{u, v}).Passes :=
  Level.passes_of order_occ order_uniform order_recover

/-- The test is not empty here: along ω, with θ = ℵ₁, every pattern occurs. -/
theorem order_full : ∃ w : Iterate.{u, 0}, ∀ p, order.Occurs p w :=
  ⟨⟨ℵ_ 1, isRegular_aleph_one, by simp, ℕ⟩, fun p => (order_occurs p _).mpr (by
    rw [Cardinal.mk_nat]; exact Cardinal.natCast_le_aleph0)⟩

/-- Any two worlds embed in one world. Only the index orders are put one after the other. -/
theorem order_common : (order.{u, v}).Common := by
  intro w w'
  have wf : WellFoundedLT (w.I ⊕ₗ w'.I) := ⟨Sum.lex_wf w.wf.wf w'.wf.wf⟩
  let W : Iterate.{u, v} := ⟨w.θ, w.reg, w.unc, w.I ⊕ₗ w'.I⟩
  have go (x : Iterate.{u, v}) (σ : x.I → W.I) (hσ : StrictMono σ) : ∃ g, order.Emb x W g := by
    refine ⟨fun p => pv W (ren σ p.2.choose), σ, hσ, fun t => Subtype.ext ?_⟩
    have : ev x.unc (pv x t).2.choose = ev x.unc t := (pv x t).2.choose_spec
    refine (ev_eq_iff W.unc _ _).mpr ((nf_ren (K := W.I) hσ.injective _ _).mpr ((ev_eq_iff x.unc _ _).mp this))
  obtain ⟨g, hg⟩ := go w (fun i => Sum.inlₗ i) Sum.Lex.inl_strictMono
  obtain ⟨g', hg'⟩ := go w' (fun i => Sum.inrₗ i) Sum.Lex.inr_strictMono
  exact ⟨W, g, g', hg, hg'⟩

end LogicUnity.CrossRepo.MainBench
