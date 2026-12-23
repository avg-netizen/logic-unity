import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoLevel
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoIterate
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartCompare

/-!
# Structures with sets of ordinals, and the initial part

`Long M A`: a structure on an order A that begins with Ω, over a structure M with a measure on Ω. It has
functions Ωⁿ → A, and a relation C on A that enumerates sets. The set with the number b is large if its part in
Ω is in the measure of M. For the formulas in order, membership and largeness it is asked that their sets are
relations of M after substitution of functions, and that every formula has witnesses by functions, if there are any. The
formulas may quantify over all of A, so also over all large sets that `C` enumerates.

`Iter`: the iterate along I, with elements named by functions Ωⁿ → A. `los`: the theorem of Łoś.
`iter_level`: at a regular uncountable θ above the number of functions of M, the iterate of a structure that
obeys a rule φ is the part of `hier φ (clubs θ)` below its order type.
`initial_part`: for two structures with the same rule one iterate is an initial part of the other, with the
same sets and the same large sets. No property of the iterates other than being well-ordered is assumed.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Cardinal Ordinal Set
open MainCoit (Stage ClubIn clubs)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-- A structure of sets of ordinals above M. -/
structure Long {Ω : Type u} [LinearOrder Ω] (M : Measured Ω) (A : Type u) [LinearOrder A] where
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
  define : ∀ {n k : ℕ} (φ : Lset.BoundedFormula Empty k) {g : Fin k → (Fin n → Ω) → A}, (∀ i, g i ∈ fn n) →
    {s | Sat C (fun b => {x | C (inc x) b} ∈ M.D) φ fun i => g i s} ∈ M.rel n
  witness : ∀ {n k : ℕ} (φ : Lset.BoundedFormula Empty (k+1)) {g : Fin k → (Fin n → Ω) → A},
    (∀ i, g i ∈ fn n) → ∃ h ∈ fn n, ∀ s a,
      Sat C (fun b => {x | C (inc x) b} ∈ M.D) φ (Fin.snoc (fun i => g i s) a) →
        Sat C (fun b => {x | C (inc x) b} ∈ M.D) φ (Fin.snoc (fun i => g i s) (h s))

namespace Long
variable {Ω : Type u} [LinearOrder Ω] {M : Measured Ω} {A : Type u} [LinearOrder A] (L : Long M A)

/-- The set with the number b is large. -/
def P (b : A) : Prop := {x | L.C (L.inc x) b} ∈ M.D

/-- Truth in the structure. -/
abbrev Holds {n : ℕ} (φ : Lset.BoundedFormula Empty n) (v : Fin n → A) : Prop := Sat L.C L.P φ v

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
theorem tame {k : ℕ} (φ : Lset.BoundedFormula Empty k) (g : Fin k → (I → Ω) → A) (h : ∀ i, g i ∈ L.names I) :
    M.Tame {s | L.Holds φ fun i => g i s} := by
  obtain ⟨N, a, f, hf, e⟩ := L.names_common g h
  refine ⟨N, _, a, L.define φ hf, ?_⟩
  ext s
  simp only [e]; rfl

theorem tame_lt {f g : (I → Ω) → A} (hf : f ∈ L.names I) (hg : g ∈ L.names I) : M.Tame {s | f s < g s} := by
  have := L.tame (ltF 0 1) ![f, g] (by intro k; fin_cases k; exacts [hf, hg])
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

/-- **The theorem of Łoś** for formulas in order, membership and largeness. -/
theorem los : ∀ (n : ℕ) (φ : Lset.BoundedFormula Empty n) (v : Fin n → L.Iter I),
    Sat L.C' L.P' φ v ↔ M.ae {s : I → Ω | L.Holds φ fun k => L.nm (v k) s} := by
  refine formula_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n v
    exact ⟨False.elim, fun h => (M.ae_ne h).elim fun _ m => m⟩
  · intro n i j v
    change v i = v j ↔ _
    conv_lhs => rw [← L.el_nm (v i), ← L.el_nm (v j)]
    exact L.el_eq
  · intro n i j v
    exact L.lt_iff _ _
  · intro n i j v; exact Iff.rfl
  · intro n i v; exact Iff.rfl
  · intro n φ ψ h h' v
    rw [sat_imp, h, h']
    constructor
    · intro i
      rcases M.dich (L.tame φ (fun k => L.nm (v k)) fun k => L.nm_mem _) with m | m
      · exact AE.mono (i m) fun s x _ => x
      · exact AE.mono m fun s x y => absurd y x
    · exact fun i m => AE.mono (AE.inter i m) fun s x => x.1 x.2
  · intro n φ h v
    rw [sat_all]
    simp only [h, snoc_nm]
    constructor
    · intro a
      obtain ⟨N, b, f, hf, e⟩ := L.names_common (fun k => L.nm (v k)) fun k => L.nm_mem _
      obtain ⟨w, hw, c⟩ := L.witness (.imp φ .falsum) hf
      have hn : (fun s : I → Ω => w (s ∘ b)) ∈ L.names I := ⟨N, w, b, hw, rfl⟩
      refine AE.mono (AE.inter (a (L.el _ hn)) (L.nm_el hn)) ?_
      rintro s ⟨m, e'⟩ x
      by_contra no
      have m : L.Holds φ (Fin.snoc (fun k => L.nm (v k) s) (L.nm (L.el _ hn) s)) := m
      have e' : L.nm (L.el _ hn) s = w (s ∘ b) := e'
      have es : (fun k => L.nm (v k) s) = fun k => f k (s ∘ b) := funext fun k => congrFun (e k) s
      rw [e', es] at m
      refine c (s ∘ b) x ?_ m
      intro m'
      refine no ?_
      change L.Holds φ (Fin.snoc (fun k => L.nm (v k) s) x)
      rw [es]; exact m'
    · exact fun a p => AE.mono a fun s m => m _

/-- The rule passes to the iterate. -/
theorem iter_obeys {φ : Lset.BoundedFormula Empty 1} (o : Obeys L.C L.P φ) : Obeys (L.C' (I := I)) L.P' φ :=
  (obeys_iff _ _ _).mpr fun v => (L.los 2 _ v).mpr (ae_of_forall _ fun _ => (obeys_iff _ _ _).mp o _)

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
    exact L.define (memF 0 1) (g := ![fun t => L.inc (t (Fin.last n)), fun t => f fun k => t k.castSucc])
      (by intro k; fin_cases k; exacts [h0, h1])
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
variable {Λ : Type u} [LinearOrder Λ] {N : Measured Λ} {B : Type u} [LinearOrder B] (K : Long N B)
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
end Long
end LogicUnity.CrossRepo.MainCoitPart
