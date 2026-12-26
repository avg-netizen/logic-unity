import RoadFoothillClosure
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Collapses of term systems

D is a system in the sense of `RoadFoothillSystems`. If in D the greatest argument does not decide, the closure E = X + D(E) is not well-founded (`clo_iff`). A *collapse* (`Col`) keeps only part of
the order: E is generated from X by the terms ϑ(p), p a term over E, each argument of p is below ϑ(p), and p < q gives ϑ(p) < ϑ(q) only if all arguments of p are below ϑ(q). This is the
Bachmann–Howard fixed point of X + D in the sense of Freund, and as a rule it is the lexicographic path order of term rewriting.

* `up_iff_mono`: the finite test `Up` for D says that **each constructor grows in each of its arguments** (one comparison for each place).
* `Col.wf`: a system that keeps well-orders has well-founded collapses. `Col.wf_base`: if the collapse over X is well-founded, so is D(X). `exists_col`: a collapse exists.
* `col_iff`, `col_iff_mono`: together. For finitely many constructors, all collapses over well-orders are well-founded iff each constructor grows in each argument.
-/

namespace LogicUnity.FoothillSystems
open Set Cardinal

section path
variable {T : Type} {ar : T → ℕ}

/-- Each constructor grows in each argument. -/
def Mono (D : Sys ar) (X : Type) [LinearOrder X] : Prop := ∀ (s : T) (v w : Fin (ar s) → X) (hv : StrictMono v) (hw : StrictMono w) (i : Fin (ar s)),
  (∀ l ≠ i, v l = w l) → v i < w i → D.lt X ⟨s, v, hv⟩ ⟨s, w, hw⟩

theorem Mono.le {D : Sys ar} {X : Type} [LinearOrder X] (h : Mono D X) {s : T} {v w : Fin (ar s) → X} (hv : StrictMono v) (hw : StrictMono w) (l : ∀ i, v i ≤ w i) :
    v = w ∨ D.lt X ⟨s, v, hv⟩ ⟨s, w, hw⟩ := by
  let m : ℕ → Fin (ar s) → X := fun j i => if j ≤ i.1 then w i else v i
  have sm : ∀ j, StrictMono (m j) := fun j a b hab => by
    have : a.1 < b.1 := hab
    simp only [m]; split_ifs with h1 h2 h2
    · exact hw hab
    · omega
    · exact (hv hab).trans_le (l b)
    · exact hv hab
  have key : ∀ j, j ≤ ar s → v = m (ar s - j) ∨ D.lt X ⟨s, v, hv⟩ ⟨s, m (ar s - j), sm _⟩ := fun j => by
    induction j with
    | zero => exact fun _ => .inl (funext fun i => by simp [m, Nat.not_le.2 i.2])
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      let i : Fin (ar s) := ⟨ar s - (j + 1), by omega⟩
      have e : ∀ x ≠ i, m (ar s - j) x = m (ar s - (j + 1)) x := fun x hx => by
        have : x.1 ≠ ar s - (j + 1) := fun c => hx (Fin.ext c)
        simp only [m]; split_ifs <;> first | rfl | omega
      have a1 : m (ar s - j) i = v i := if_neg (by show ¬ ar s - j ≤ ar s - (j + 1); omega)
      have a2 : m (ar s - (j + 1)) i = w i := if_pos le_rfl
      rcases (l i).lt_or_eq with c | c
      · have c := h s _ _ (sm (ar s - j)) (sm (ar s - (j + 1))) i e (by rw [a1, a2]; exact c)
        rcases ih with ih | ih
        · right; convert c using 2
        · exact .inr (D.tr _ _ _ _ ih c)
      · have : m (ar s - j) = m (ar s - (j + 1)) := funext fun x => by
          by_cases hx : x = i
          · rw [hx, a1, a2, c]
          · exact e x hx
        rcases ih with ih | ih
        · exact .inl (ih.trans this)
        · right; convert ih using 2; exact this.symm
  have e : m (ar s - ar s) = w := funext fun i => by simp [m]
  rcases key _ le_rfl with k | k
  · exact .inl (k.trans e)
  · right; convert k using 2; exact e.symm

/-- **The test is monotonicity.** -/
theorem up_iff_mono (D : Sys ar) (X : Type) [LinearOrder X] : Up D X ↔ Mono D X := by
  constructor
  · intro h s v w hv hw i h1 h2
    exact h s v w hv hw {i} ⟨i, by simp⟩ (fun l hl => h1 l (by simpa using hl)) fun a ha b hb => by
      rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]; exact h2
  · intro h s v w hv hw I ⟨i, hi⟩ h1 h2
    refine (h.le hv hw fun j => ?_).resolve_left fun c => ?_
    · by_cases hj : j ∈ I
      · exact (h2 j hj j hj).le
      · exact (h1 j hj).le
    · exact (h2 i hi i hi).ne (congrFun c i)
theorem wf_iff_mono [Finite T] (D : Sys ar) : (∀ (X : Type) [LinearOrder X] [WellFoundedLT X], D.Wf X) ↔ Mono D ℕ := by
  rw [wf_iff_up, up_iff_mono]

/-- E is a collapse of D over X. -/
structure Col (D : Sys ar) (X E : Type) [LinearOrder X] [LinearOrder E] where
  at' : X → E
  th : Tm ar E → E
  at_lt : StrictMono at'
  at_th : ∀ x p, at' x < th p
  arg : ∀ p i, p.v i < th p
  th_lt : ∀ p q, D.lt E p q → (∀ i, p.v i < th q) → th p < th q
  gen : ∀ S : Set E, (∀ x, at' x ∈ S) → (∀ p, (∀ i, p.v i ∈ S) → th p ∈ S) → ∀ e, e ∈ S

namespace Col
variable {D : Sys ar} {X E : Type} [LinearOrder X] [LinearOrder E] (C : Col D X E)
include C

/-- The rule of the path order. -/
theorem lt_iff {p q : Tm ar E} : C.th p < C.th q ↔ (D.lt E p q ∧ ∀ i, p.v i < C.th q) ∨ ∃ i, C.th p ≤ q.v i := by
  constructor
  · intro h
    by_contra c; push Not at c
    have h1 : ∀ i, p.v i < C.th q := fun i => (C.arg p i).trans h
    rcases D.tot E p q with l | rfl | l
    · obtain ⟨i, hi⟩ := c.1 l; exact hi.not_gt (h1 i)
    · exact lt_irrefl _ h
    · exact (C.th_lt _ _ l c.2).asymm h
  · rintro (⟨h1, h2⟩ | ⟨i, h⟩)
    · exact C.th_lt _ _ h1 h2
    · exact h.trans_lt (C.arg q i)
theorem cases (e : E) : (∃ x, e = C.at' x) ∨ ∃ p, e = C.th p := C.gen {e | (∃ x, e = C.at' x) ∨ ∃ p, e = C.th p} (fun x => .inl ⟨x, rfl⟩) (fun p _ => .inr ⟨p, rfl⟩) e

theorem th_inj {p q : Tm ar E} (h : C.th p = C.th q) : p = q := by
  rcases D.tot E p q with l | e | l
  · exact absurd (C.th_lt _ _ l fun i => h ▸ C.arg p i) (h ▸ lt_irrefl _)
  · exact e
  · exact absurd (C.th_lt _ _ l fun i => h ▸ C.arg q i) (h ▸ lt_irrefl _)
/-- **D over X sits inside its collapse.** -/
theorem wf_base (h : WellFoundedLT E) : D.Wf X :=
  Subrelation.wf (r := InvImage (· < ·) fun p : Tm ar X => C.th (p.map C.at' C.at_lt)) (fun {p q} l => C.th_lt _ _ ((D.nat _ _ _ C.at_lt p q).1 l) fun _ => C.at_th _ _) (InvImage.wf _ h.wf)

/-- **Collapses of a system that keeps well-orders are well-founded.** -/
theorem wf [WellFoundedLT X] (h : ∀ (Y : Type) [LinearOrder Y] [WellFoundedLT Y], D.Wf Y) : WellFoundedLT E := by
  have base : ∀ x, Acc (fun a b : E => a < b) (C.at' x) := fun x => by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      refine ⟨_, fun e l => ?_⟩
      obtain ⟨y, rfl⟩ | ⟨p, rfl⟩ := C.cases e
      · exact ih y (C.at_lt.lt_iff_lt.1 l)
      · exact absurd l (C.at_th x p).asymm
  let W : Type := {e : E // Acc (fun a b : E => a < b) e}
  haveI : WellFoundedLT W := ⟨⟨fun a => by
    obtain ⟨e, he⟩ := a
    induction he with
    | intro e h ih => exact ⟨_, fun b hb => ih b.1 hb⟩⟩⟩
  have key : ∀ p : Tm ar W, Acc (fun a b : E => a < b) (C.th (p.map Subtype.val fun _ _ l => l)) := fun p => by
    induction p using (h W).induction with
    | _ p ihp =>
      refine ⟨_, C.gen {e | e < _ → Acc _ e} (fun x _ => base x) fun q hq l => ?_⟩
      rcases C.lt_iff.1 l with ⟨h1, h2⟩ | ⟨i, hi⟩
      · let q' : Tm ar W := ⟨q.t, fun i => ⟨q.v i, hq i (h2 i)⟩, fun i j hij => q.sm hij⟩
        exact ihp q' ((D.nat _ _ Subtype.val (fun _ _ l => l) q' p).2 h1)
      · rcases hi.lt_or_eq with hi | hi
        · exact (p.v i).2.inv hi
        · rw [hi]; exact (p.v i).2
  exact ⟨⟨C.gen {e | Acc _ e} base fun p hp => key ⟨p.t, fun i => ⟨p.v i, hp i⟩, fun i j hij => p.sm hij⟩⟩⟩

/-- Embedding of terms as trees: into a subterm, or argument by argument with the same constructor. -/
inductive Em : E → E → Prop
  | atom {x y : X} : x ≤ y → Em (C.at' x) (C.at' y)
  | sub {e : E} (p : Tm ar E) (i) : Em e (p.v i) → Em e (C.th p)
  | cong (s : T) (v w : Fin (ar s) → E) (hv : StrictMono v) (hw : StrictMono w) : (∀ i, Em (v i) (w i)) → Em (C.th ⟨s, v, hv⟩) (C.th ⟨s, w, hw⟩)
/-- **If each constructor grows in each argument, the collapse extends the tree embedding.** So its order type is at most the maximal order type of trees with these constructors. -/
theorem Em.le (h : Mono D ℕ) {a b : E} (l : C.Em a b) : a ≤ b := by
  have hE : Mono D E := (up_iff_mono D E).1 (up_of_nat ((up_iff_mono D ℕ).2 h) E)
  induction l with
  | atom l => exact C.at_lt.monotone l
  | sub p i _ ih => exact ih.trans (C.arg p i).le
  | cong s v w hv hw _ ih =>
    rcases hE.le hv hw ih with e | l
    · subst e; exact le_rfl
    · exact (C.th_lt _ _ l fun i => (ih i).trans_lt (C.arg ⟨s, w, hw⟩ i)).le
end Col

/-! ### Existence -/

/-- A well-order in which few points are bounded and initial segments are small. -/
theorem big (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ) : ∃ (O : Type) (_ : LinearOrder O), WellFoundedLT O ∧ (∀ (ι : Type) (g : ι → O), #ι ≤ μ → ∃ b, ∀ i, g i < b) ∧ ∀ b : O, #(Iio b) ≤ μ := by
  refine ⟨(Order.succ μ).ord.ToType, inferInstance, inferInstance, fun ι g h => ?_, fun b => ?_⟩
  · by_contra c; push Not at c
    have : IsCofinal (range g) := fun b => by obtain ⟨i, hi⟩ := c b; exact ⟨_, ⟨i, rfl⟩, hi⟩
    have h1 := Order.cof_le this
    rw [Ordinal.cof_toType, (isRegular_succ hμ).cof_ord] at h1
    exact absurd (h1.trans (mk_range_le.trans h)) (Order.lt_succ μ).not_ge
  · exact Order.lt_succ_iff.1 (mk_Iio_toType_ord_lt b)

/-- **There is a collapse over every well-order**, if D keeps well-orders. -/
theorem exists_col (D : Sys ar) (h : ∀ (Y : Type) [LinearOrder Y] [WellFoundedLT Y], D.Wf Y) (X : Type) [LinearOrder X] [WellFoundedLT X] :
    ∃ (E : Type) (_ : LinearOrder E), Nonempty (Col D X E) := by
  classical
  let μ : Cardinal := max ℵ₀ (max #T #X)
  obtain ⟨O, _, _, hB, hI⟩ := big μ (le_max_left _ _)
  let Y : Type := X ⊕ₗ O
  haveI : WellFoundedLT Y := ⟨Sum.lex_wf (wellFounded_lt (α := X)) (wellFounded_lt (α := O))⟩
  let i2 : O → Y := fun o => toLex (Sum.inr o)
  have i2l : ∀ {a b}, i2 a < i2 b ↔ a < b := Sum.Lex.inr_lt_inr_iff
  have small : ∀ b : O, #{τ : Tm ar Y // ∀ i, τ.v i < i2 b} ≤ μ := fun b => by
    let Z : Type := {y : Y // y < i2 b}
    have hZ : #Z ≤ μ := by
      have : #Z ≤ #(X ⊕ Iio b) := by
        refine mk_le_of_surjective (f := fun z : X ⊕ Iio b => match z with
          | .inl x => (⟨toLex (Sum.inl x), Sum.Lex.inl_lt_inr _ _⟩ : Z)
          | .inr o => ⟨i2 o.1, i2l.2 o.2⟩) ?_
        rintro ⟨y, hy⟩
        rcases e : ofLex y with x | o
        · exact ⟨.inl x, Subtype.ext e.symm⟩
        · have e : y = i2 o := e
          subst e; exact ⟨.inr ⟨o, i2l.1 hy⟩, rfl⟩
      refine this.trans ?_
      rw [mk_sum, lift_id, lift_id]
      exact add_le_of_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)) (hI b)
    have : #{τ : Tm ar Y // ∀ i, τ.v i < i2 b} ≤ #(T × List Z) := by
      refine mk_le_of_injective (f := fun τ => (τ.1.t, List.ofFn fun i => (⟨τ.1.v i, τ.2 i⟩ : Z))) ?_
      rintro ⟨⟨s, v, hv⟩, h1⟩ ⟨⟨t, w, hw⟩, h2⟩ e
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      have e := List.ofFn_injective e
      have : v = w := funext fun i => congrArg Subtype.val (congrFun e i)
      subst this; rfl
    refine this.trans ?_
    rw [mk_prod, lift_id, lift_id]
    exact mul_le_of_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) ((mk_list_le_max _).trans (max_le (le_max_left _ _) hZ))
  -- closed points
  have closed : ∀ (f : Tm ar Y → O) (b : O), ∃ a, b < a ∧ ∀ τ : Tm ar Y, (∀ i, τ.v i < i2 a) → f τ < a := fun f b => by
    have st : ∀ c, ∃ d, c < d ∧ ∀ τ : Tm ar Y, (∀ i, τ.v i < i2 c) → f τ < d := fun c => by
      obtain ⟨d, hd⟩ := hB (Option {τ : Tm ar Y // ∀ i, τ.v i < i2 c}) (fun o => o.elim c fun τ => f τ.1) (by
        rw [mk_option]; exact add_le_of_le (le_max_left _ _) (small c) (one_le_aleph0.trans (le_max_left _ _)))
      exact ⟨d, hd none, fun τ hτ => hd (some ⟨τ, hτ⟩)⟩
    choose g g1 g2 using st
    let s : ℕ → O := fun n => g^[n] b
    have ss : ∀ n, s (n + 1) = g (s n) := fun n => Function.iterate_succ_apply' g n b
    have sm : StrictMono s := strictMono_nat_of_lt_succ fun n => by rw [ss]; exact g1 _
    obtain ⟨u, hu⟩ := hB ℕ s (mk_nat ▸ le_max_left _ _)
    obtain ⟨a, ha, mina⟩ := WellFounded.has_min (wellFounded_lt (α := O)) {a | ∀ n, s n < a} ⟨u, hu⟩
    refine ⟨a, ha 0, fun τ hτ => ?_⟩
    have : ∀ i, ∃ n, τ.v i < i2 (s n) := fun i => by
      have hi := hτ i
      rcases e : ofLex (τ.v i) with x | o
      · exact ⟨0, by rw [show τ.v i = toLex (Sum.inl x) from e]; exact Sum.Lex.inl_lt_inr _ _⟩
      · rw [show τ.v i = i2 o from e] at hi ⊢
        by_contra c; rw [not_exists] at c
        exact mina o (fun n => (sm n.lt_succ_self).trans_le (not_lt.1 fun c' => c (n + 1) (i2l.2 c'))) (i2l.1 hi)
    choose n hn using this
    have := g2 (s (Finset.univ.sup n)) τ fun i => (hn i).trans_le (not_lt.1 fun c => (i2l.1 c).not_ge (sm.monotone (Finset.le_sup (Finset.mem_univ i))))
    rw [← ss] at this; exact this.trans (ha _)
  -- the collapse
  have ex : ∀ (σ : Tm ar Y) (f : ∀ τ, D.lt Y τ σ → O), ∃ a, (∀ i, σ.v i < i2 a) ∧ ∀ τ (l : D.lt Y τ σ), (∀ i, τ.v i < i2 a) → f τ l < a := fun σ f => by
    obtain ⟨b0, _⟩ := hB PEmpty (fun x => x.elim) (by simp)
    obtain ⟨b, hb⟩ := hB (Fin (ar σ.t)) (fun i => match ofLex (σ.v i) with | .inl _ => b0 | .inr o => o) ((mk_le_aleph0).trans (le_max_left _ _))
    obtain ⟨a, h1, h2⟩ := closed (fun τ => if l : D.lt Y τ σ then f τ l else b0) b
    refine ⟨a, fun i => ?_, fun τ l hτ => by have := h2 τ hτ; rwa [dif_pos l] at this⟩
    have hi := hb i
    rcases e : ofLex (σ.v i) with x | o
    · rw [show σ.v i = toLex (Sum.inl x) from e]; exact Sum.Lex.inl_lt_inr _ _
    · rw [e] at hi; rw [show σ.v i = i2 o from e]; exact i2l.2 (hi.trans h1)
  let θ : Tm ar Y → O := (h Y).fix fun σ f => (ex σ f).choose
  have θe : ∀ σ, θ σ = (ex σ fun τ _ => θ τ).choose := fun σ => (h Y).fix_eq _ σ
  have θ1 : ∀ σ i, σ.v i < i2 (θ σ) := fun σ i => by rw [θe]; exact (ex σ fun τ _ => θ τ).choose_spec.1 i
  have θ2 : ∀ σ τ, D.lt Y τ σ → (∀ i, τ.v i < i2 (θ σ)) → θ τ < θ σ := fun σ τ l => by rw [θe σ]; exact (ex σ fun τ _ => θ τ).choose_spec.2 τ l
  let G : Set Y := ⋂₀ {S | (∀ x, toLex (Sum.inl x) ∈ S) ∧ ∀ σ : Tm ar Y, (∀ i, σ.v i ∈ S) → i2 (θ σ) ∈ S}
  have g1 : ∀ x, toLex (Sum.inl x) ∈ G := fun x S hS => hS.1 x
  have g2 : ∀ σ : Tm ar Y, (∀ i, σ.v i ∈ G) → i2 (θ σ) ∈ G := fun σ hσ S hS => hS.2 σ fun i => hσ i S hS
  have vm : StrictMono (Subtype.val : G → Y) := fun _ _ l => l
  refine ⟨G, inferInstance, ⟨{
    at' := fun x => ⟨_, g1 x⟩
    th := fun p => ⟨_, g2 (p.map Subtype.val vm) fun i => (p.v i).2⟩
    at_lt := fun _ _ l => Sum.Lex.inl_lt_inl_iff.2 l
    at_th := fun _ _ => Sum.Lex.inl_lt_inr _ _
    arg := fun p i => θ1 (p.map Subtype.val vm) i
    th_lt := fun p q l hp => i2l.2 (θ2 _ _ ((D.nat _ _ _ vm p q).1 l) hp)
    gen := fun S h1 h2 e => ?_ }⟩⟩
  have := e.2 {y | ∃ h : y ∈ G, (⟨y, h⟩ : G) ∈ S} ⟨fun x => ⟨g1 x, h1 x⟩, fun σ hσ => ?_⟩
  · exact this.2
  · choose k1 k2 using hσ
    exact ⟨g2 σ k1, h2 ⟨σ.t, fun i => ⟨σ.v i, k1 i⟩, fun _ _ l => σ.sm l⟩ k2⟩

/-- **When is the collapse well-founded?** Exactly when D keeps well-orders; the condition `Top` is no longer needed. -/
theorem col_iff (D : Sys ar) : (∀ (X : Type) [LinearOrder X] [WellFoundedLT X], ∃ (E : Type) (_ : LinearOrder E), WellFoundedLT E ∧ Nonempty (Col D X E)) ↔
    ∀ (X : Type) [LinearOrder X] [WellFoundedLT X], D.Wf X := by
  refine ⟨fun h X _ _ => ?_, fun h X _ _ => ?_⟩
  · obtain ⟨E, _, hE, ⟨C⟩⟩ := h X; exact C.wf_base hE
  · obtain ⟨E, _, ⟨C⟩⟩ := exists_col D h X; exact ⟨E, _, C.wf h, ⟨C⟩⟩
/-- **Finitely many constructors: one comparison for each place of each constructor.** -/
theorem col_iff_mono [Finite T] (D : Sys ar) : (∀ (X : Type) [LinearOrder X] [WellFoundedLT X], ∃ (E : Type) (_ : LinearOrder E), WellFoundedLT E ∧ Nonempty (Col D X E)) ↔ Mono D ℕ := by
  rw [col_iff, wf_iff_mono]
end path

end LogicUnity.FoothillSystems
#print axioms LogicUnity.FoothillSystems.col_iff_mono
