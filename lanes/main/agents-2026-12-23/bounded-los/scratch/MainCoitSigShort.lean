import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoLong
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigBounded

/-!
# The theorem of Łoś for bounded formulas, and the initial part

`Short M A` has the data of `Long M A`: an order A that begins with Ω, functions Ωⁿ → A, and a relation C on A that
enumerates sets. But less is asked: the relations a < b and C a b become relations of M after substitution of
functions, and a bounded existential statement "φ(g(s),x) for some x < g_j(s)", with φ bounded, has a witness
x = h(s) by a function. That largeness and all bounded formulas give relations of M is then a theorem
(`define`).

`los`: the theorem of Łoś for bounded formulas. `los_sigma`: for Σ₁ formulas, if they have witnesses; one direction holds
always. `iter_obeys`: every rule passes to the iterate, because it is a bounded statement at all pairs.
`ext`: the maps between the iterates; they respect bounded formulas, and Σ₁ formulas if the functions of the
structure are bounded and the constants are among them.
`initial_part`: the theorem on initial parts from these hypotheses.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Cardinal Ordinal Set
open MainCoit (Stage ClubIn clubs)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-- Change of variables in a bounded formula. -/
theorem bdd_vars {n : ℕ} {φ : Lset.BoundedFormula Empty n} (h : Bdd φ) : ∀ {m : ℕ} (ρ : Fin n → Fin m),
    ∃ ψ : Lset.BoundedFormula Empty m, Bdd ψ ∧ ∀ {B : Type u} [LinearOrder B] (C : B → B → Prop) (P : B → Prop)
      (w : Fin m → B), Sat C P ψ w ↔ Sat C P φ (w ∘ ρ) := by
  induction h with
  | bot => exact fun ρ => ⟨_, .bot, fun C P w => Iff.rfl⟩
  | eq i j => exact fun ρ => ⟨_, .eq (ρ i) (ρ j), fun C P w => Iff.rfl⟩
  | lt i j => exact fun ρ => ⟨_, .lt (ρ i) (ρ j), fun C P w => Iff.rfl⟩
  | mem i j => exact fun ρ => ⟨_, .mem (ρ i) (ρ j), fun C P w => Iff.rfl⟩
  | big i => exact fun ρ => ⟨_, .big (ρ i), fun C P w => Iff.rfl⟩
  | imp _ _ h h' =>
    intro m ρ
    obtain ⟨ψ, hψ, e⟩ := h ρ
    obtain ⟨ψ', hψ', e'⟩ := h' ρ
    exact ⟨_, .imp hψ hψ', fun C P w => imp_congr (e C P w) (e' C P w)⟩
  | @all n j φ _ h =>
    intro m ρ
    obtain ⟨ψ, hψ, e⟩ := h (Fin.snoc (fun i => (ρ i).castSucc) (Fin.last m) : Fin (n+1) → Fin (m+1))
    refine ⟨_, .all (ρ j) hψ, fun C P w => ?_⟩
    change Sat _ _ (allB (ρ j) fun _ => ψ) _ ↔ Sat _ _ (allB j fun _ => φ) _
    simp only [sat_allB, e]
    refine forall_congr' fun x => imp_congr Iff.rfl (iff_of_eq (congrArg _ ?_))
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i <;> simp

/-- A structure of sets of ordinals above M, with conditions for bounded formulas only. -/
structure Short {Ω : Type u} [LinearOrder Ω] (M : Measured Ω) (A : Type u) [LinearOrder A] where
  /-- Ω as an initial part of A. -/
  inc : Ω → A
  inc_strict : StrictMono inc
  initial : ∀ a x, a < inc x → ∃ y, a = inc y
  /-- The functions Ωⁿ → A of the structure. -/
  fn : ∀ n : ℕ, Set ((Fin n → Ω) → A)
  comp : ∀ {n m : ℕ} {f : (Fin m → Ω) → A} {g : Fin m → (Fin n → Ω) → Ω},
    f ∈ fn m → (∀ k, g k ∈ M.fn n) → (fun s => f fun k => g k s) ∈ fn n
  inc_fn : ∀ {n : ℕ} {f : (Fin n → Ω) → Ω}, f ∈ M.fn n → (fun s => inc (f s)) ∈ fn n
  back : ∀ {n : ℕ} {f : (Fin n → Ω) → A}, f ∈ fn n → ∃ g ∈ M.fn n, ∀ s x, f s = inc x → g s = x
  /-- `C a b`: a is in the set with the number b. -/
  C : A → A → Prop
  lt : ∀ {n : ℕ} {f g : (Fin n → Ω) → A}, f ∈ fn n → g ∈ fn n → {s | f s < g s} ∈ M.rel n
  mem : ∀ {n : ℕ} {f g : (Fin n → Ω) → A}, f ∈ fn n → g ∈ fn n → {s | C (f s) (g s)} ∈ M.rel n
  witness : ∀ {n k : ℕ} {φ : Lset.BoundedFormula Empty (k+1)}, Bdd φ → ∀ {g : Fin k → (Fin n → Ω) → A},
    (∀ i, g i ∈ fn n) → ∀ j : Fin k, ∃ h ∈ fn n, ∀ s a, a < g j s →
      Sat C (fun b => {x | C (inc x) b} ∈ M.D) φ (Fin.snoc (fun i => g i s) a) →
        h s < g j s ∧ Sat C (fun b => {x | C (inc x) b} ∈ M.D) φ (Fin.snoc (fun i => g i s) (h s))

/-- A structure with the full conditions has the bounded ones. -/
def Long.short {Ω : Type u} [LinearOrder Ω] {M : Measured Ω} {A : Type u} [LinearOrder A] (L : Long M A) :
    Short M A where
  inc := L.inc
  inc_strict := L.inc_strict
  initial := L.initial
  fn := L.fn
  comp := L.comp
  inc_fn := L.inc_fn
  back := L.back
  C := L.C
  lt hf hg := L.define (ltF 0 1) (g := ![_, _]) (by intro k; fin_cases k; exacts [hf, hg])
  mem hf hg := L.define (memF 0 1) (g := ![_, _]) (by intro k; fin_cases k; exacts [hf, hg])
  witness := by
    intro n k φ _ g hg j
    obtain ⟨h, hh, c⟩ := L.witness (andF (ltF (Fin.last k) j.castSucc) φ) hg
    refine ⟨h, hh, fun s a l m => ?_⟩
    have := c s a ((sat_andF _ _ _ _ _).mpr ⟨by simpa only [sat_lt, Fin.snoc_last, Fin.snoc_castSucc] using l, m⟩)
    have := (sat_andF _ _ _ _ _).mp this
    simpa only [sat_lt, Fin.snoc_last, Fin.snoc_castSucc] using this

namespace Short
variable {Ω : Type u} [LinearOrder Ω] {M : Measured Ω} {A : Type u} [LinearOrder A] (L : Short M A)

/-- The set with the number b is large. -/
def P (b : A) : Prop := {x | L.C (L.inc x) b} ∈ M.D

/-- Truth in the structure. -/
abbrev Holds {n : ℕ} (φ : Lset.BoundedFormula Empty n) (v : Fin n → A) : Prop := Sat L.C L.P φ v

/-- Largeness gives relations of M, by amenability. -/
theorem big {n : ℕ} {f : (Fin n → Ω) → A} (hf : f ∈ L.fn n) : {s | L.P (f s)} ∈ M.rel n := by
  have h0 : (fun t : Fin (n+1) → Ω => L.inc (t (Fin.last n))) ∈ L.fn (n+1) := L.inc_fn (M.coord _)
  have h1 : (fun t : Fin (n+1) → Ω => f fun k => t k.castSucc) ∈ L.fn (n+1) :=
    L.comp hf fun k => M.coord k.castSucc
  convert M.amen (L.mem h0 h1) using 1
  ext s
  simp [P, sn]

/-- The functions g₁, …, g_k, h. -/
theorem snoc_fn {n k : ℕ} {g : Fin k → (Fin n → Ω) → A} (hg : ∀ i, g i ∈ L.fn n) {h : (Fin n → Ω) → A}
    (hh : h ∈ L.fn n) (i : Fin (k+1)) : (Fin.snoc (α := fun _ => (Fin n → Ω) → A) g h i) ∈ L.fn n := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using hh
  · simpa using hg j

theorem snoc_at {n k : ℕ} (g : Fin k → (Fin n → Ω) → A) (h : (Fin n → Ω) → A) (s : Fin n → Ω) :
    (fun i => Fin.snoc (α := fun _ => (Fin n → Ω) → A) g h i s) = (Fin.snoc (fun i => g i s) (h s) : Fin (k+1) → A) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- **Bounded formulas give relations of M.** -/
theorem define {k : ℕ} {φ : Lset.BoundedFormula Empty k} (hφ : Bdd φ) : ∀ {n : ℕ} {g : Fin k → (Fin n → Ω) → A},
    (∀ i, g i ∈ L.fn n) → {s | L.Holds φ fun i => g i s} ∈ M.rel n := by
  induction hφ with
  | bot => intro n g _; exact M.empty_mem n
  | eq i j =>
    intro n g hg
    convert M.inter (M.compl (L.lt (hg i) (hg j))) (M.compl (L.lt (hg j) (hg i))) using 1
    ext s
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, not_lt, sat_eq]
    exact ⟨fun e => ⟨e.ge, e.le⟩, fun h => le_antisymm h.2 h.1⟩
  | lt i j => intro n g hg; exact L.lt (hg i) (hg j)
  | mem i j => intro n g hg; exact L.mem (hg i) (hg j)
  | big i => intro n g hg; exact L.big (hg i)
  | imp _ _ h h' =>
    intro n g hg
    convert M.compl (M.inter (h hg) (M.compl (h' hg))) using 1
    ext s
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, sat_imp]; tauto
  | @all k j φ hφ ih =>
    intro n g hg
    obtain ⟨h, hh, c⟩ := L.witness hφ.not hg j
    convert M.compl (M.inter (L.lt hh (hg j)) (M.compl (ih (L.snoc_fn hg hh)))) using 1
    ext s
    simp only [snoc_at, mem_setOf_eq, mem_inter_iff, mem_compl_iff]
    change Sat _ _ (allB j fun _ => φ) _ ↔ _
    rw [sat_allB]
    constructor
    · exact fun a m => m.2 (a _ m.1)
    · intro m a l
      by_contra no
      exact m (c s a l no)

section Iterate
variable {I : Type u} [LinearOrder I]

variable (I) in
/-- Functions of the sample point with values in A. -/
def names : Set ((I → Ω) → A) :=
  {p | ∃ (n : ℕ) (f : (Fin n → Ω) → A) (a : Fin n → I), f ∈ L.fn n ∧ p = fun s => f (s ∘ a)}

theorem names_common {m : ℕ} (p : Fin m → (I → Ω) → A) (h : ∀ k, p k ∈ L.names I) :
    ∃ (N : ℕ) (a : Fin N → I) (f : Fin m → (Fin N → Ω) → A),
      (∀ k, f k ∈ L.fn N) ∧ ∀ k, p k = fun s => f k (s ∘ a) := by
  choose n f a hf e using h
  obtain ⟨N, ⟨E⟩⟩ : ∃ N, Nonempty ((Σ k, Fin (n k)) ≃ Fin N) := ⟨_, ⟨finSigmaFinEquiv⟩⟩
  refine ⟨N, fun j => a (E.symm j).1 (E.symm j).2, fun k t => f k fun l => t (E ⟨k, l⟩),
    fun k => L.comp (hf k) fun l => M.coord _, fun k => ?_⟩
  rw [e k]
  funext s
  congr 1
  funext l
  have e : E.symm (E ⟨k, l⟩) = ⟨k, l⟩ := E.symm_apply_apply _
  exact (congrArg (fun y : Σ k, Fin (n k) => s (a y.1 y.2)) e).symm

/-- The sets given by formulas are decided. -/
theorem tame {k : ℕ} {φ : Lset.BoundedFormula Empty k} (hφ : Bdd φ) (g : Fin k → (I → Ω) → A) (h : ∀ i, g i ∈ L.names I) :
    M.Tame {s | L.Holds φ fun i => g i s} := by
  obtain ⟨N, a, f, hf, e⟩ := L.names_common g h
  refine ⟨N, _, a, L.define hφ hf, ?_⟩
  ext s
  simp only [e]; rfl

theorem tame_lt {f g : (I → Ω) → A} (hf : f ∈ L.names I) (hg : g ∈ L.names I) : M.Tame {s | f s < g s} := by
  have := L.tame (.lt 0 1) ![f, g] (by intro k; fin_cases k; exacts [hf, hg])
  simp only [Holds, sat_lt] at this
  exact this

variable (I) in
/-- **The iterate along I.** -/
def Iter : Type u := {p : (M.prod I).Germ A // ∃ f ∈ L.names I, p = (f : (M.prod I).Germ A)}

def el (f : (I → Ω) → A) (h : f ∈ L.names I) : L.Iter I := ⟨(f : (M.prod I).Germ A), f, h, rfl⟩

noncomputable def nm (p : L.Iter I) : (I → Ω) → A := p.2.choose

theorem nm_mem (p : L.Iter I) : L.nm p ∈ L.names I := p.2.choose_spec.1

theorem el_nm (p : L.Iter I) : L.el (L.nm p) (L.nm_mem p) = p := Subtype.ext p.2.choose_spec.2.symm

theorem el_eq {f g : (I → Ω) → A} {hf : f ∈ L.names I} {hg : g ∈ L.names I} :
    L.el f hf = L.el g hg ↔ M.ae {s | f s = g s} := Subtype.ext_iff.trans Filter.Germ.coe_eq

theorem nm_el {f : (I → Ω) → A} (h : f ∈ L.names I) : M.ae {s | L.nm (L.el f h) s = f s} :=
  (L.el_eq (hf := L.nm_mem _) (hg := h)).mp (L.el_nm _)

noncomputable instance : LinearOrder (L.Iter I) where
  le p q := p.1 ≤ q.1
  le_refl p := le_refl p.1
  le_trans p q r := le_trans (a := p.1)
  le_antisymm p q h h' := Subtype.ext (le_antisymm h h')
  le_total p q := by
    obtain ⟨_, f, hf, rfl⟩ := p
    obtain ⟨_, g, hg, rfl⟩ := q
    rcases M.dich (L.tame_lt hf hg) with h | h
    · exact .inl (Filter.Germ.coe_le.mpr (AE.mono h fun s m => le_of_lt m))
    · exact .inr (Filter.Germ.coe_le.mpr (AE.mono h fun s m => not_lt.mp m))
  toDecidableLE := Classical.decRel _

theorem el_lt {f g : (I → Ω) → A} {hf : f ∈ L.names I} {hg : g ∈ L.names I} :
    L.el f hf < L.el g hg ↔ M.ae {s | f s < g s} := by
  have le : L.el g hg ≤ L.el f hf ↔ M.ae {s | g s ≤ f s} := Filter.Germ.coe_le
  rw [← not_le, le, ← not_iff_not, not_not, ← M.ae_compl (L.tame_lt hf hg)]
  have e : {s : I → Ω | f s < g s}ᶜ = {s | g s ≤ f s} := by ext s; exact not_lt
  rw [e]

theorem lt_iff (p q : L.Iter I) : p < q ↔ M.ae {s | L.nm p s < L.nm q s} := by
  conv_lhs => rw [← L.el_nm p, ← L.el_nm q]
  exact L.el_lt

/-- Membership and largeness in the iterate. -/
def C' (p q : L.Iter I) : Prop := M.ae {s | L.C (L.nm p s) (L.nm q s)}
def P' (p : L.Iter I) : Prop := M.ae {s | L.P (L.nm p s)}

theorem snoc_nm {n : ℕ} (v : Fin n → L.Iter I) (p : L.Iter I) (s : I → Ω) :
    (fun k => L.nm (Fin.snoc (α := fun _ => L.Iter I) v p k) s) =
      (Fin.snoc (fun k => L.nm (v k) s) (L.nm p s) : Fin (n+1) → A) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k <;> simp

/-- **The theorem of Łoś** for bounded formulas in order, membership and largeness. -/
theorem los {n : ℕ} {φ : Lset.BoundedFormula Empty n} (hφ : Bdd φ) : ∀ v : Fin n → L.Iter I,
    Sat L.C' L.P' φ v ↔ M.ae {s : I → Ω | L.Holds φ fun k => L.nm (v k) s} := by
  induction hφ with
  | bot => intro v; exact ⟨False.elim, fun h => (M.ae_ne h).elim fun _ m => m⟩
  | eq i j =>
    intro v
    change v i = v j ↔ _
    conv_lhs => rw [← L.el_nm (v i), ← L.el_nm (v j)]
    exact L.el_eq
  | lt i j => intro v; exact L.lt_iff _ _
  | mem i j => intro v; exact Iff.rfl
  | big i => intro v; exact Iff.rfl
  | @imp n φ ψ hφ _ h h' =>
    intro v
    rw [sat_imp, h, h']
    constructor
    · intro i
      rcases M.dich (L.tame hφ (fun k => L.nm (v k)) fun k => L.nm_mem _) with m | m
      · exact AE.mono (i m) fun s x _ => x
      · exact AE.mono m fun s x y => absurd y x
    · exact fun i m => AE.mono (AE.inter i m) fun s x => x.1 x.2
  | @all n j φ hφ h =>
    intro v
    change Sat _ _ (allB j fun _ => φ) _ ↔ M.ae {s | Sat _ _ (allB j fun _ => φ) _}
    simp only [sat_allB, h, snoc_nm]
    constructor
    · intro a
      obtain ⟨N, b, f, hf, e⟩ := L.names_common (fun k => L.nm (v k)) fun k => L.nm_mem _
      obtain ⟨w, hw, c⟩ := L.witness hφ.not hf j
      have hn : (fun s : I → Ω => w (s ∘ b)) ∈ L.names I := ⟨N, w, b, hw, rfl⟩
      have es (s : I → Ω) : (fun k => L.nm (v k) s) = fun k => f k (s ∘ b) := funext fun k => congrFun (e k) s
      rcases M.dich (L.tame_lt hn (L.nm_mem (v j))) with l | l
      · have l' : L.el _ hn < v j := by
          conv_rhs => rw [← L.el_nm (v j)]
          exact L.el_lt.mpr l
        refine AE.mono (AE.inter (a _ l') (L.nm_el hn)) ?_
        rintro s ⟨m, e'⟩ x hx
        by_contra no
        have m : L.Holds φ (Fin.snoc (fun k => L.nm (v k) s) (L.nm (L.el _ hn) s)) := m
        have e' : L.nm (L.el _ hn) s = w (s ∘ b) := e'
        rw [e', es] at m
        rw [es] at no
        have hx : x < f j (s ∘ b) := by rw [← congrFun (es s) j]; exact hx
        exact (c (s ∘ b) x hx no).2 m
      · refine AE.mono l fun s m x hx => ?_
        by_contra no
        rw [es] at no
        have ej := congrFun (es s) j
        have ej : L.nm (v j) s = f j (s ∘ b) := ej
        have hx : x < f j (s ∘ b) := by rw [← ej]; exact hx
        refine m ?_
        change w (s ∘ b) < L.nm (v j) s
        rw [ej]; exact (c (s ∘ b) x hx no).1
    · intro a p hp
      exact AE.mono (AE.inter a ((L.lt_iff _ _).mp hp)) fun s m => m.1 _ m.2

/-- Σ₁ truths of the iterate hold almost everywhere. -/
theorem sigma_down {n : ℕ} {φ : Fin (n+1) → Lset.BoundedFormula Empty (n+1)} (hφ : Bdd (φ (Fin.last n)))
    (v : Fin n → L.Iter I) (h : Sat L.C' L.P' (exA φ) v) :
    M.ae {s : I → Ω | L.Holds (exA φ) fun k => L.nm (v k) s} := by
  obtain ⟨p, hp⟩ := (sat_exA _ _ _ _).mp h
  have := (L.los hφ _).mp hp
  simp only [snoc_nm] at this
  exact AE.mono this fun s m => (sat_exA _ _ _ _).mpr ⟨_, m⟩

/-- **The theorem of Łoś for Σ₁ formulas**, if they have witnesses by functions. -/
theorem los_sigma {n : ℕ} {φ : Fin (n+1) → Lset.BoundedFormula Empty (n+1)} (hφ : Bdd (φ (Fin.last n)))
    (wit : ∀ {m : ℕ} {g : Fin n → (Fin m → Ω) → A}, (∀ i, g i ∈ L.fn m) → ∃ h ∈ L.fn m, ∀ s a,
      L.Holds (φ (Fin.last n)) (Fin.snoc (fun i => g i s) a) →
        L.Holds (φ (Fin.last n)) (Fin.snoc (fun i => g i s) (h s))) (v : Fin n → L.Iter I) :
    Sat L.C' L.P' (exA φ) v ↔ M.ae {s : I → Ω | L.Holds (exA φ) fun k => L.nm (v k) s} := by
  refine ⟨L.sigma_down hφ v, fun a => ?_⟩
  obtain ⟨N, b, f, hf, e⟩ := L.names_common (fun k => L.nm (v k)) fun k => L.nm_mem _
  obtain ⟨w, hw, c⟩ := wit hf
  have hn : (fun s : I → Ω => w (s ∘ b)) ∈ L.names I := ⟨N, w, b, hw, rfl⟩
  refine (sat_exA _ _ _ _).mpr ⟨L.el _ hn, (L.los hφ _).mpr ?_⟩
  simp only [snoc_nm]
  refine AE.mono (AE.inter a (L.nm_el hn)) ?_
  rintro s ⟨m, e'⟩
  have e' : L.nm (L.el _ hn) s = w (s ∘ b) := e'
  have es : (fun k => L.nm (v k) s) = fun k => f k (s ∘ b) := funext fun k => congrFun (e k) s
  have m : L.Holds (exA φ) fun k => L.nm (v k) s := m
  obtain ⟨x, hx⟩ := (sat_exA _ _ _ _).mp m
  change L.Holds _ (Fin.snoc (fun k => L.nm (v k) s) (L.nm (L.el _ hn) s))
  rw [e', es]
  rw [es] at hx
  exact c _ x hx

/-- **Every rule passes to the iterate.** -/
theorem iter_obeys {φ : Lset.BoundedFormula Empty 1} (o : Obeys L.C L.P φ) : Obeys (L.C' (I := I)) L.P' φ :=
  (obeys_iff _ _ _).mpr fun v => (L.los (rule_bdd φ) v).mpr (ae_of_forall _ fun _ => (obeys_iff _ _ _).mp o _)

/-- The iterate is well-ordered. -/
theorem wellFounded [WellFoundedLT A] [WellFoundedLT I] (hc : Common M.D) : WellFoundedLT (L.Iter I) := by
  refine ⟨RelEmbedding.wellFounded_iff_isEmpty.mpr ⟨fun g => ?_⟩⟩
  have step (k : ℕ) : M.ae {s : I → Ω | L.nm (g (k+1)) s < L.nm (g k) s} :=
    (L.lt_iff _ _).mp (g.map_rel_iff.mpr (Nat.lt_succ_self k))
  obtain ⟨s, hs⟩ := fusion (fun _ : I => M.D) (fun _ => hc) _ step
  obtain ⟨m, hm⟩ := WellFounded.has_min (r := ((· < ·) : A → A → Prop)) wellFounded_lt
    (range fun k => L.nm (g k) s) ⟨_, 0, rfl⟩
  obtain ⟨⟨k, rfl⟩, h⟩ := hm
  exact h _ ⟨k+1, rfl⟩ (hs k)

/-! ### The iterate of M as a beginning -/

theorem inc_names {f : (I → Ω) → Ω} (h : f ∈ M.names I) : (fun s => L.inc (f s)) ∈ L.names I := by
  obtain ⟨n, g, a, hg, rfl⟩ := h
  exact ⟨n, _, a, L.inc_fn hg, rfl⟩

/-- The iterate of M in the iterate of L. -/
noncomputable def inc' (p : M.Iter I) : L.Iter I := L.el _ (L.inc_names (M.nm_mem p))

theorem inc'_strict : StrictMono (L.inc' (I := I)) := by
  intro p q h
  rw [← M.el_nm p, ← M.el_nm q, Measured.el_lt] at h
  exact L.el_lt.mpr (AE.mono h fun s m => L.inc_strict m)

/-- An element with almost all values in Ω comes from the iterate of M. -/
theorem inc'_range {q : L.Iter I} (h : M.ae {s | ∃ y, L.nm q s = L.inc y}) : ∃ p, q = L.inc' p := by
  obtain ⟨n, f, a, hf, e⟩ := L.nm_mem q
  obtain ⟨g, hg, b⟩ := L.back hf
  have hn : (fun s : I → Ω => g (s ∘ a)) ∈ M.names I := ⟨n, g, a, hg, rfl⟩
  refine ⟨M.el _ hn, ?_⟩
  rw [← L.el_nm q]
  refine L.el_eq.mpr (AE.mono (AE.inter h (M.nm_el hn)) ?_)
  rintro s ⟨⟨y, hy⟩, h3⟩
  have h3 : M.nm (M.el _ hn) s = g (s ∘ a) := h3
  change L.nm q s = L.inc (M.nm (M.el _ hn) s)
  rw [h3, hy, b (s ∘ a) y (by rw [← hy, e])]

theorem inc'_initial {q : L.Iter I} {p : M.Iter I} (h : q < L.inc' p) : ∃ p', q = L.inc' p' := by
  refine L.inc'_range (AE.mono (AE.inter ((L.lt_iff _ _).mp h) (L.nm_el (L.inc_names (M.nm_mem p)))) ?_)
  rintro s ⟨h1, h2⟩
  have h1 : L.nm q s < L.nm (L.inc' p) s := h1
  have h2 : L.nm (L.inc' p) s = L.inc (M.nm p s) := h2
  rw [h2] at h1
  exact L.initial _ _ h1

/-- The iterate of M as an initial segment. -/
noncomputable def seg : InitialSeg ((· < ·) : M.Iter I → M.Iter I → Prop) ((· < ·) : L.Iter I → L.Iter I → Prop) where
  toFun := L.inc'
  inj' := L.inc'_strict.injective
  map_rel_iff' := L.inc'_strict.lt_iff_lt
  mem_range_of_rel' _ _ h := (L.inc'_initial h).imp fun _ e => e.symm

/-- The set with the number q has in the part of M a name that is large exactly if q is. -/
theorem trace (q : L.Iter I) : ∃ (n : ℕ) (R : Set (Fin (n+1) → Ω)) (a : Fin n → I), R ∈ M.rel (n+1) ∧
    (∀ x : M.Iter I, x ∈ M.Sect R a ↔ L.C' (L.inc' x) q) ∧ (M.Large R a ↔ L.P' q) := by
  obtain ⟨n, f, a, hf, e⟩ := L.nm_mem q
  let R : Set (Fin (n+1) → Ω) := {t | L.C (L.inc (t (Fin.last n))) (f (t ∘ Fin.castSucc))}
  have hR : R ∈ M.rel (n+1) := by
    have h0 : (fun t : Fin (n+1) → Ω => L.inc (t (Fin.last n))) ∈ L.fn (n+1) := L.inc_fn (M.coord _)
    have h1 : (fun t : Fin (n+1) → Ω => f fun k => t k.castSucc) ∈ L.fn (n+1) :=
      L.comp hf fun k => M.coord k.castSucc
    exact L.mem h0 h1
  have mR (s : Fin n → Ω) (x : Ω) : sn s x ∈ R ↔ L.C (L.inc x) (f s) := by
    have e : sn s x ∘ Fin.castSucc = s := by funext k; simp [sn]
    change L.C (L.inc (sn s x (Fin.last n))) (f (sn s x ∘ Fin.castSucc)) ↔ _
    rw [e]; simp [sn]
  refine ⟨n, R, a, hR, fun x => ?_, ?_⟩
  · refine Measured.ae_congr (L.nm_el (L.inc_names (M.nm_mem x))) fun s h => ?_
    have h : L.nm (L.inc' x) s = L.inc (M.nm x s) := h
    change sn (s ∘ a) (M.nm x s) ∈ R ↔ L.C (L.nm (L.inc' x) s) (L.nm q s)
    rw [mR, h, e]
  · change M.ae {s : I → Ω | {x | sn (s ∘ a) x ∈ R} ∈ M.D} ↔ M.ae {s : I → Ω | {x | L.C (L.inc x) (L.nm q s)} ∈ M.D}
    simp only [mR, e]

end Iterate

/-! ### Maps between the iterates -/

section Maps
variable {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ)

theorem names_map {f : (I → Ω) → A} (h : f ∈ L.names I) : (fun s : J → Ω => f (s ∘ σ)) ∈ L.names J := by
  obtain ⟨n, g, a, hg, rfl⟩ := h
  exact ⟨n, g, σ ∘ a, hg, rfl⟩

variable (σ) in
/-- The map of iterates given by a map of the index sets. -/
noncomputable def ext (p : L.Iter I) : L.Iter J := L.el _ (L.names_map (σ := σ) (L.nm_mem p))

theorem ext_nm (p : L.Iter I) : M.ae {s : J → Ω | L.nm (L.ext σ p) s = L.nm p (s ∘ σ)} := L.nm_el _

include hσ in
/-- **The maps respect bounded formulas.** -/
theorem ext_bounded {n : ℕ} {φ : Lset.BoundedFormula Empty n} (hφ : Bdd φ) (v : Fin n → L.Iter I) :
    Sat L.C' L.P' φ (L.ext σ ∘ v) ↔ Sat L.C' L.P' φ v := by
  rw [L.los hφ, L.los hφ, ← M.ae_map_iff hσ (L.tame hφ _ fun k => L.nm_mem _)]
  have all : M.ae {s : J → Ω | ∀ k, L.nm (L.ext σ (v k)) s = L.nm (v k) (s ∘ σ)} := by
    rw [← Measured.mem_prod]
    exact Filter.eventually_all.mpr fun k => L.ext_nm (v k)
  constructor <;> intro h <;> refine AE.mono (AE.inter h all) ?_ <;> rintro s ⟨m, e⟩
  · have m : L.Holds φ fun k => L.nm (L.ext σ (v k)) s := m
    change L.Holds φ fun k => L.nm (v k) (s ∘ σ)
    rwa [show (fun k => L.nm (L.ext σ (v k)) s) = _ from funext e] at m
  · change L.Holds φ fun k => L.nm (L.ext σ (v k)) s
    rw [show (fun k => L.nm (L.ext σ (v k)) s) = _ from funext e]
    exact m

include hσ in
theorem ext_strict : StrictMono (L.ext σ) := by
  intro p q h
  have := L.ext_bounded hσ (Bdd.lt 0 1) ![p, q]
  simp only [sat_lt] at this
  exact this.mpr h

/-- Every function of the structure is bounded, and the constants are among them. -/
def Tight : Prop := (∀ c : A, ∀ n, (fun _ => c) ∈ L.fn n) ∧ ∀ {n : ℕ} {f}, f ∈ L.fn n → ∃ c : A, ∀ s, f s < c

include hσ in
/-- The maps are then cofinal. -/
theorem ext_cofinal (t : L.Tight) (q : L.Iter J) : ∃ p : L.Iter I, q < L.ext σ p := by
  obtain ⟨n, f, a, hf, e⟩ := L.nm_mem q
  obtain ⟨c, hc⟩ := t.2 hf
  have hn : (fun _ : I → Ω => c) ∈ L.names I := ⟨0, _, Fin.elim0, t.1 c 0, rfl⟩
  refine ⟨L.el _ hn, (L.lt_iff _ _).mpr ?_⟩
  refine AE.mono (AE.inter (L.ext_nm (σ := σ) (L.el _ hn)) (M.ae_map hσ (L.nm_el hn))) ?_
  rintro s ⟨h1, h2⟩
  have h1 : L.nm (L.ext σ (L.el _ hn)) s = L.nm (L.el _ hn) (s ∘ σ) := h1
  have h2 : L.nm (L.el _ hn) (s ∘ σ) = c := h2
  change L.nm q s < L.nm (L.ext σ (L.el _ hn)) s
  rw [h1, h2, e]
  exact hc _

include hσ in
/-- **The maps respect Σ₁ formulas**, if functions are bounded and constants exist. -/
theorem ext_sigma (t : L.Tight) {n : ℕ} {φ : Fin (n+1) → Lset.BoundedFormula Empty (n+1)}
    (hφ : Bdd (φ (Fin.last n))) (v : Fin n → L.Iter I) :
    Sat L.C' L.P' (exA φ) (L.ext σ ∘ v) ↔ Sat L.C' L.P' (exA φ) v := by
  rw [sat_exA, sat_exA]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨p, l⟩ := L.ext_cofinal hσ t q
    -- the variables: v, the bound p, the witness
    let ρ : Fin (n+1) → Fin (n+2) := Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n+1))
    obtain ⟨ψ, hψ, e⟩ : ∃ ψ : Lset.BoundedFormula Empty (n+2), Bdd ψ ∧
        ∀ {B : Type u} [LinearOrder B] (C : B → B → Prop) (P : B → Prop) (w : Fin (n+2) → B),
          Sat C P ψ w ↔ Sat C P (φ (Fin.last n)) (w ∘ ρ) := bdd_vars hφ ρ
    have r {B : Type u} [LinearOrder B] (w : Fin n → B) (p x : B) :
        ((Fin.snoc (Fin.snoc w p : Fin (n+1) → B) x : Fin (n+2) → B) ∘ ρ) = (Fin.snoc w x : Fin (n+1) → B) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [ρ]
    have h : Sat L.C' L.P' (exB (Fin.last n) fun _ => ψ) (L.ext σ ∘ (Fin.snoc v p : Fin (n+1) → L.Iter I)) := by
      rw [sat_exB, Fin.comp_snoc]
      refine ⟨q, by simpa using l, ?_⟩
      rw [e, r]; exact hq
    rw [L.ext_bounded hσ (Bdd.ex (Fin.last n) (φ := fun _ => ψ) hψ), sat_exB] at h
    obtain ⟨x, -, hx⟩ := h
    rw [e, r] at hx
    exact ⟨x, hx⟩
  · rintro ⟨p, hp⟩
    refine ⟨L.ext σ p, ?_⟩
    rw [← Fin.comp_snoc]
    exact (L.ext_bounded hσ hφ _).mpr hp

end Maps

/-! ### At a regular cardinal -/

section Stages
variable {θ : Cardinal.{u}} [WellFoundedLT (L.Iter (Stage θ))]

theorem base_wellFounded {I : Type u} [LinearOrder I] [WellFoundedLT (L.Iter I)] : WellFoundedLT (M.Iter I) :=
  L.seg.toRelEmbedding.isWellFounded

theorem place_inc [WellFoundedLT (M.Iter (Stage θ))] (p : M.Iter (Stage θ)) : place (L.inc' p) = M.pos p :=
  typein_apply L.seg p

/-- **Largeness in the iterate is the club filter on θ.** -/
theorem large_iff (r : θ.IsRegular) (h : ℵ₀ < θ) (f : M.size < θ) (q : L.Iter (Stage θ)) :
    L.P' q ↔ place '' {p | L.C' p q} ∈ clubs θ := by
  have := L.base_wellFounded (I := Stage θ)
  obtain ⟨n, R, a, hR, tr, la⟩ := L.trace q
  rw [← la, M.large_iff_club a hR r h f]
  constructor
  · rintro ⟨C, hC, sub⟩
    refine ⟨C, hC, fun o ho => ?_⟩
    obtain ⟨x, hx, rfl⟩ := sub ho
    exact ⟨_, (tr x).mp hx, L.place_inc x⟩
  · rintro ⟨C, hC, sub⟩
    refine ⟨C, hC, fun o ho => ?_⟩
    obtain ⟨p, hp, e⟩ := sub ho
    obtain ⟨x, hx⟩ := M.pos_onto (I := Stage θ) (o := o) (by rw [M.height_eq h f]; exact hC.1 ho)
    have : p = L.inc' x := place_inj (e.trans (hx.symm.trans (L.place_inc x).symm))
    exact ⟨x, (tr x).mpr (this ▸ hp), hx⟩

/-- The order type of the iterate is at least θ. -/
theorem theta_le (h : ℵ₀ < θ) (f : M.size < θ) : θ.ord ≤ typeLT (L.Iter (Stage θ)) := by
  have := L.base_wellFounded (I := Stage θ)
  exact (M.height_eq h f).ge.trans L.seg.ordinal_type_le

/-- **The iterate at θ is a level of the hierarchy over the club filter.** -/
theorem iter_level (r : θ.IsRegular) (h : ℵ₀ < θ) (f : M.size < θ) {φ : Lset.BoundedFormula Empty 1}
    (o : Obeys L.C L.P φ) (q : L.Iter (Stage θ)) :
    place '' {p | L.C' p q} = hier φ (clubs θ) (place q) :=
  level (L.iter_obeys o) (L.large_iff r h f) q

end Stages

/-! ### Two structures -/

section Compare
variable {Λ : Type u} [LinearOrder Λ] {N : Measured Λ} {B : Type u} [LinearOrder B] (K : Short N B)
  {θ : Cardinal.{u}} [WellFoundedLT (L.Iter (Stage θ))] [WellFoundedLT (K.Iter (Stage θ))]

/-- **One iterate is an initial part of the other.** Both structures obey the same rule; θ is regular,
uncountable and larger than the number of functions of M and of N on Ω and Λ. If the iterate of L has
the smaller order type, it has an embedding onto an initial part of the iterate of K that keeps places,
membership and largeness. -/
theorem initial_part (r : θ.IsRegular) (h : ℵ₀ < θ) (f : M.size < θ) (g : N.size < θ)
    {φ : Lset.BoundedFormula Empty 1} (o : Obeys L.C L.P φ) (o' : Obeys K.C K.P φ)
    (l : typeLT (L.Iter (Stage θ)) ≤ typeLT (K.Iter (Stage θ))) :
    ∃ e : InitialSeg ((· < ·) : L.Iter (Stage θ) → L.Iter (Stage θ) → Prop)
        ((· < ·) : K.Iter (Stage θ) → K.Iter (Stage θ) → Prop),
      (∀ p, place (e p) = place p) ∧ (∀ p q, L.C' p q ↔ K.C' (e p) (e q)) ∧ ∀ q, L.P' q ↔ K.P' (e q) := by
  obtain ⟨e⟩ := Ordinal.type_le_iff.mp l
  have pl (p) : place (e p) = place p := typein_apply e p
  have mem (p q) : L.C' p q ↔ K.C' (e p) (e q) := by
    have h1 : L.C' p q ↔ place p ∈ hier φ (clubs θ) (place q) := by
      rw [← L.iter_level r h f o q]
      exact ⟨fun c => ⟨p, c, rfl⟩, fun ⟨z, c, e⟩ => place_inj e ▸ c⟩
    have h2 : K.C' (e p) (e q) ↔ place (e p) ∈ hier φ (clubs θ) (place (e q)) := by
      rw [← K.iter_level r h g o' (e q)]
      exact ⟨fun c => ⟨_, c, rfl⟩, fun ⟨z, c, e⟩ => place_inj e ▸ c⟩
    rw [h1, h2, pl, pl]
  refine ⟨e, pl, mem, fun q => ?_⟩
  rw [L.large_iff r h f, K.large_iff r h g, L.iter_level r h f o, K.iter_level r h g o', pl]

/-- One of the two cases holds. -/
theorem initial_or (r : θ.IsRegular) (h : ℵ₀ < θ) (f : M.size < θ) (g : N.size < θ)
    {φ : Lset.BoundedFormula Empty 1} (o : Obeys L.C L.P φ) (o' : Obeys K.C K.P φ) :
    (∃ e : InitialSeg ((· < ·) : L.Iter (Stage θ) → L.Iter (Stage θ) → Prop)
        ((· < ·) : K.Iter (Stage θ) → K.Iter (Stage θ) → Prop),
      (∀ p q, L.C' p q ↔ K.C' (e p) (e q)) ∧ ∀ q, L.P' q ↔ K.P' (e q)) ∨
    ∃ e : InitialSeg ((· < ·) : K.Iter (Stage θ) → K.Iter (Stage θ) → Prop)
        ((· < ·) : L.Iter (Stage θ) → L.Iter (Stage θ) → Prop),
      (∀ p q, K.C' p q ↔ L.C' (e p) (e q)) ∧ ∀ q, K.P' q ↔ L.P' (e q) := by
  rcases le_total (typeLT (L.Iter (Stage θ))) (typeLT (K.Iter (Stage θ))) with l | l
  · obtain ⟨e, -, x⟩ := L.initial_part K r h f g o o' l
    exact .inl ⟨e, x⟩
  · obtain ⟨e, -, x⟩ := K.initial_part L r h g f o' o l
    exact .inr ⟨e, x⟩

end Compare
end Short
end LogicUnity.CrossRepo.MainCoitPart
