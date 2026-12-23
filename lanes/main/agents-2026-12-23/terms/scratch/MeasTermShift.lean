import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartIterate

/-!
# Moving indices up moves the points up

M is a structure with a measure, with definable choice and constants, on a well-order Ω. σ, τ : I → J are increasing and σ(i) ≤ τ(i) for all i.
* `shift`: **M.ext σ p ≤ M.ext τ p for each point p of the iterate along I.**

No completeness of the measure and no well-foundedness of the iterates is assumed. The proof of `no_drop` (one index i between other indices is moved to j > i, and
the value goes down) stays inside the structure: for a sample b of the indices above, take z < b₀ in the large set X of all x for which the value goes down for almost
all y, with the least value of f(x, b). By pressing down z does not depend on b. But then almost all y have smaller values.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set
namespace Measured

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

variable {Ω : Type u} [LinearOrder Ω] (M : Measured Ω)

/-! ### The iterated quantifier for tuples -/

/-- For almost all t₀, for almost all t₁, … -/
def Al : ∀ k : ℕ, Set (Fin k → Ω) → Prop
  | 0, T => Fin.elim0 ∈ T
  | k+1, T => Al k {t | {x | sn t x ∈ T} ∈ M.D}

variable {M}

theorem Al.mono : ∀ {k : ℕ} {T T' : Set (Fin k → Ω)}, M.Al k T → T ⊆ T' → M.Al k T'
  | 0, _, _, h, s => s h
  | k+1, T, T', h, s => Al.mono (k := k) (T := {t | {x | sn t x ∈ T} ∈ M.D}) (T' := {t | {x | sn t x ∈ T'} ∈ M.D}) h
      fun _ ht => Filter.mem_of_superset ht fun _ hx => s hx

theorem Al.inter : ∀ {k : ℕ} {T T' : Set (Fin k → Ω)}, M.Al k T → M.Al k T' → M.Al k (T ∩ T')
  | 0, _, _, h, h' => ⟨h, h'⟩
  | k+1, T, T', h, h' => Al.mono (T' := {t | {x | sn t x ∈ T ∩ T'} ∈ M.D})
      (Al.inter (k := k) (T := {t | {x | sn t x ∈ T} ∈ M.D}) (T' := {t | {x | sn t x ∈ T'} ∈ M.D}) h h') fun _ ht => Filter.inter_mem ht.1 ht.2

theorem al_all : ∀ {k : ℕ} {T : Set (Fin k → Ω)}, (∀ t, t ∈ T) → M.Al k T
  | 0, _, h => h _
  | k+1, T, h => al_all (k := k) (T := {t | {x | sn t x ∈ T} ∈ M.D}) fun _ => Filter.mem_of_superset Filter.univ_mem fun _ _ => h _

theorem Al.nonempty : ∀ {k : ℕ} {T : Set (Fin k → Ω)}, M.Al k T → T.Nonempty
  | 0, _, h => ⟨_, h⟩
  | k+1, T, h => by
    obtain ⟨t, ht⟩ := Al.nonempty (k := k) (T := {t | {x | sn t x ∈ T} ∈ M.D}) h
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (show {x | sn t x ∈ T} ∈ M.D from ht)
    exact ⟨_, hx⟩

theorem app_sn {m k : ℕ} (t : Fin m → Ω) (b : Fin k → Ω) (x : Ω) : (Fin.append t (sn b x) : Fin (m+(k+1)) → Ω) = sn (Fin.append t b) x :=
  Fin.append_snoc t b x

theorem app_zero {m : ℕ} (t : Fin m → Ω) (b : Fin 0 → Ω) : (Fin.append t b : Fin (m+0) → Ω) = t := by
  funext i
  exact Fin.append_left t b i

theorem al_rel {m : ℕ} : ∀ {k : ℕ} {R : Set (Fin (m+k) → Ω)}, R ∈ M.rel (m+k) → {t : Fin m → Ω | M.Al k {b | Fin.append t b ∈ R}} ∈ M.rel m
  | 0, R, h => by
    have : {t : Fin m → Ω | M.Al 0 {b | Fin.append t b ∈ R}} = R := by
      ext t; change Fin.append t Fin.elim0 ∈ R ↔ _; rw [app_zero]
    rw [this]; exact h
  | k+1, R, h => by
    have := al_rel (k := k) (M.amen (n := m+k) h)
    refine cast (congrArg (· ∈ M.rel m) ?_) this
    ext t
    change M.Al k _ ↔ M.Al k _
    refine iff_of_eq (congrArg _ ?_)
    ext b
    change {x | sn (Fin.append t b) x ∈ R} ∈ M.D ↔ {x | Fin.append t (sn b x) ∈ R} ∈ M.D
    simp only [app_sn]

theorem al_append {m : ℕ} : ∀ {k : ℕ} {T : Set (Fin (m+k) → Ω)}, M.Al (m+k) T ↔ M.Al m {t | M.Al k {b | Fin.append t b ∈ T}}
  | 0, T => by
    refine iff_of_eq (congrArg _ ?_)
    ext t; change _ ↔ Fin.append t Fin.elim0 ∈ T; rw [app_zero]
  | k+1, T => by
    refine (al_append (k := k) (T := {t | {x | sn t x ∈ T} ∈ M.D})).trans (iff_of_eq (congrArg _ ?_))
    ext t
    change M.Al k _ ↔ M.Al k _
    refine iff_of_eq (congrArg _ ?_)
    ext b
    change {x | sn (Fin.append t b) x ∈ T} ∈ M.D ↔ {x | Fin.append t (sn b x) ∈ T} ∈ M.D
    simp only [app_sn]

/-- One more coordinate that is not used. -/
theorem Al.dummy {k : ℕ} {T : Set (Fin k → Ω)} (h : M.Al k T) : M.Al (k+1) {b | b ∘ Fin.castSucc ∈ T} :=
  Al.mono (k := k) h fun t ht => Filter.mem_of_superset Filter.univ_mem fun x _ => by
    change sn t x ∘ Fin.castSucc ∈ T
    have : sn t x ∘ Fin.castSucc = t := funext fun i => Fin.snoc_castSucc (α := fun _ => Ω) x t i
    rwa [this]

theorem ae_al {J : Type v} [LinearOrder J] : ∀ {n : ℕ} {R : Set (Fin n → Ω)} {a : Fin n → J}, R ∈ M.rel n → StrictMono a →
    (M.ae {s : J → Ω | s ∘ a ∈ R} ↔ M.Al n R)
  | 0, R, a, _, _ => by
    constructor
    · intro h
      obtain ⟨s, hs⟩ := M.ae_ne h
      change s ∘ a ∈ R at hs
      rwa [Subsingleton.elim (s ∘ a) Fin.elim0] at hs
    · intro h
      refine ae_of_forall _ fun s => ?_
      change s ∘ a ∈ R
      rwa [Subsingleton.elim (s ∘ a) Fin.elim0]
  | n+1, R, a, hR, ha => by
    have lt : ∀ k, (a ∘ Fin.castSucc) k < a (Fin.last n) := fun k => ha (Fin.castSucc_lt_last k)
    refine Iff.trans ?_ ((M.ae_last hR lt).trans (ae_al (a := a ∘ Fin.castSucc) (M.amen hR) (ha.comp Fin.strictMono_castSucc)))
    refine iff_of_eq (congrArg _ ?_)
    ext s
    change s ∘ a ∈ R ↔ sn (s ∘ a ∘ Fin.castSucc) (s (a (Fin.last n))) ∈ R
    rw [sn_comp]

/-- The first of the coordinates is above any given element. -/
theorem al_first (y : Ω) : ∀ k : ℕ, M.Al (k+1) {b | y < b 0}
  | 0 => M.tail y
  | k+1 => Al.mono (Al.dummy (al_first y k)) fun _ hb => hb

/-- **Pressing down k+1 times.** -/
theorem press_all : ∀ {k : ℕ} {h : (Fin (k+1) → Ω) → Ω}, h ∈ M.fn (k+1) → M.Al (k+1) {b | h b < b 0} → ∃ z, M.Al (k+1) {b | h b = z}
  | 0, h, hh, l => by
    obtain ⟨g, -, e⟩ := M.press hh
    exact ⟨g Fin.elim0, e _ l⟩
  | k+1, h, hh, l => by
    obtain ⟨g, hg, e⟩ := M.press hh
    have l1 : M.Al (k+1) {t | {x | h (sn t x) < t 0} ∈ M.D} := l
    have l2 : M.Al (k+1) {t | {x | h (sn t x) = g t} ∈ M.D} := l1.mono fun t ht => e t (by
      filter_upwards [ht, M.tail (t 0)] with x h1 h2 using lt_trans h1 h2)
    have l3 : M.Al (k+1) {t | g t < t 0} := (l1.inter l2).mono fun t ht => by
      obtain ⟨x, h1, h2⟩ := Filter.nonempty_of_mem (Filter.inter_mem ht.1 ht.2)
      have h1 : h (sn t x) < t 0 := h1
      have h2 : h (sn t x) = g t := h2
      change g t < t 0
      rwa [← h2]
    obtain ⟨z, hz⟩ := press_all hg l3
    exact ⟨z, (hz.inter l2).mono fun t ht => Filter.mem_of_superset ht.2 fun x (hx : _ = _) => hx.trans ht.1⟩

/-! ### No descent -/

theorem const_fn (hc : M.Constants) (m : ℕ) (x : Ω) : (fun _ => x) ∈ M.fn m := M.comp (m := 0) (g := fun i => i.elim0) (hc x) fun i => i.elim0

/-- Projections. -/
theorem ex_rel (ch : M.Choice) {n : ℕ} {R : Set (Fin (n+1) → Ω)} (hR : R ∈ M.rel (n+1)) : {s : Fin n → Ω | ∃ x, sn s x ∈ R} ∈ M.rel n := by
  obtain ⟨f, hf, e⟩ := ch hR
  have := M.pull (g := fun k s => (sn s (f s) : Fin (n+1) → Ω) k) hR (Fin.lastCases (by simpa [sn] using hf) fun i => by simpa [sn] using M.coord i)
  refine cast (congrArg (· ∈ M.rel n) ?_) this
  ext s
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, hx⟩ => e s x hx⟩

/-- **One index moves up between other indices**: the value does not go down. -/
theorem no_drop [WellFoundedLT Ω] (ch : M.Choice) (hc : M.Constants) {n k : ℕ} {f : (Fin (n+1+(k+1)) → Ω) → Ω} (hf : f ∈ M.fn (n+1+(k+1))) :
    ¬ M.Al n {a | {x | {y | M.Al (k+1) {b | f (Fin.append (sn a y) b) < f (Fin.append (sn a x) b)}} ∈ M.D} ∈ M.D} := by
  intro h
  obtain ⟨a, ha⟩ := h.nonempty
  let g (x : Ω) (b : Fin (k+1) → Ω) : Ω := f (Fin.append (sn a x) b)
  let X : Set Ω := {x | {y | M.Al (k+1) {b | g y b < g x b}} ∈ M.D}
  have hX : X ∈ M.D := ha
  -- g is a function of the structure, in any variables
  have gfn {m : ℕ} (i : Fin m) (j : Fin (k+1) → Fin m) : (fun u : Fin m → Ω => g (u i) (u ∘ j)) ∈ M.fn m := by
    refine M.comp (g := fun l u => (Fin.append (sn a (u i)) (u ∘ j) : Fin (n+1+(k+1)) → Ω) l) hf fun l => ?_
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simp only [Fin.append_left]
      refine Fin.lastCases ?_ (fun l => ?_) l
      · simpa [sn] using M.coord i
      · simpa [sn] using const_fn hc m (a l)
    · simp only [Fin.append_right]; exact M.coord (j l)
  have rX : {u : Fin 1 → Ω | u 0 ∈ X} ∈ M.rel 1 := by
    have h1 := al_rel (m := 2) (k := k+1) (M.lt (gfn (Fin.castAdd (k+1) 1) (Fin.natAdd (1+1))) (gfn (Fin.castAdd (k+1) 0) (Fin.natAdd (1+1))))
    have h2 := M.amen (n := 1) h1
    refine cast (congrArg (· ∈ M.rel 1) ?_) h2
    ext u
    change {y | M.Al (k+1) _} ∈ M.D ↔ {y | M.Al (k+1) _} ∈ M.D
    refine iff_of_eq (congrArg (· ∈ M.D) (Set.ext fun y => iff_of_eq (congrArg (M.Al (k+1)) (Set.ext fun b => ?_))))
    have e : (Fin.append (sn u y : Fin 2 → Ω) b) ∘ Fin.natAdd (1+1) = b := funext fun i => Fin.append_right ..
    change g (Fin.append (sn u y : Fin 2 → Ω) b (Fin.castAdd (k+1) 1)) (Fin.append (sn u y : Fin 2 → Ω) b ∘ Fin.natAdd (1+1)) < g (Fin.append (sn u y : Fin 2 → Ω) b (Fin.castAdd (k+1) 0)) (Fin.append (sn u y : Fin 2 → Ω) b ∘ Fin.natAdd (1+1)) ↔ _
    rw [e, Fin.append_left, Fin.append_left]
    exact Iff.rfl
  have inX {m : ℕ} (i : Fin m) : {u : Fin m → Ω | u i ∈ X} ∈ M.rel m := M.pull (g := fun _ u => u i) rX fun _ => M.coord i
  -- z is in X, below the first of the b, with least value
  let E : Set (Fin (k+3) → Ω) := {w | w (Fin.last _) < w 0} ∩ ({w | w (Fin.last _) ∈ X} ∩
    {w | g (w (Fin.last _)) (w ∘ fun i => i.castSucc.castSucc) < g (w (Fin.last (k+1)).castSucc) (w ∘ fun i => i.castSucc.castSucc)})
  have hE : E ∈ M.rel (k+3) := M.inter (M.lt (M.coord _) (M.coord _)) (M.inter (inX _) (M.lt (gfn _ _) (gfn _ _)))
  let R : Set (Fin (k+2) → Ω) := {v | v (Fin.last _) < v 0} ∩ ({v | v (Fin.last _) ∈ X} ∩ {v | ∃ x, sn v x ∈ E}ᶜ)
  have hR : R ∈ M.rel (k+2) := M.inter (M.lt (M.coord _) (M.coord _)) (M.inter (inX _) (M.compl (ex_rel ch hE)))
  have kR (b : Fin (k+1) → Ω) (z : Ω) : sn b z ∈ R ↔ z < b 0 ∧ z ∈ X ∧ ∀ z' < b 0, z' ∈ X → g z b ≤ g z' b := by
    have e0 : (sn b z : Fin (k+2) → Ω) 0 = b 0 := Fin.snoc_castSucc (α := fun _ => Ω) z b 0
    have el : (sn b z : Fin (k+2) → Ω) (Fin.last _) = z := Fin.snoc_last ..
    have kE (x : Ω) : sn (sn b z : Fin (k+2) → Ω) x ∈ E ↔ x < b 0 ∧ x ∈ X ∧ g x b < g z b := by
      have e1 : (sn (sn b z : Fin (k+2) → Ω) x : Fin (k+3) → Ω) 0 = b 0 := (Fin.snoc_castSucc (α := fun _ => Ω) x (sn b z : Fin (k+2) → Ω) 0).trans e0
      have e2 : (sn (sn b z : Fin (k+2) → Ω) x : Fin (k+3) → Ω) (Fin.last _) = x := Fin.snoc_last ..
      have e3 : (sn (sn b z : Fin (k+2) → Ω) x : Fin (k+3) → Ω) (Fin.last (k+1)).castSucc = z := (Fin.snoc_castSucc ..).trans el
      have e4 : (sn (sn b z : Fin (k+2) → Ω) x : Fin (k+3) → Ω) ∘ (fun i : Fin (k+1) => i.castSucc.castSucc) = b := funext fun i =>
        (Fin.snoc_castSucc (α := fun _ => Ω) x (sn b z : Fin (k+2) → Ω) i.castSucc).trans (Fin.snoc_castSucc ..)
      simp only [E, mem_inter_iff, mem_setOf_eq, e1, e2, e3, e4]
    simp only [R, mem_inter_iff, mem_setOf_eq, mem_compl_iff, e0, el, kE]
    push Not
    exact Iff.rfl
  obtain ⟨h', hh, eh⟩ := ch hR
  have ex (b : Fin (k+1) → Ω) (y : Ω) (h1 : y < b 0) (h2 : y ∈ X) : h' b < b 0 ∧ h' b ∈ X ∧ ∀ z' < b 0, z' ∈ X → g (h' b) b ≤ g z' b := by
    have ne : (({z | z < b 0 ∧ z ∈ X} : Set Ω).image fun z => g z b).Nonempty := ⟨_, y, ⟨h1, h2⟩, rfl⟩
    obtain ⟨_, ⟨z, ⟨z1, z2⟩, rfl⟩, mz⟩ := WellFounded.has_min (r := ((· < ·) : Ω → Ω → Prop)) wellFounded_lt _ ne
    exact (kR b _).mp (eh b z ((kR b z).mpr ⟨z1, z2, fun z' l1 l2 => not_lt.mp (mz _ ⟨z', ⟨l1, l2⟩, rfl⟩)⟩))
  obtain ⟨y₀, hy₀⟩ := Filter.nonempty_of_mem hX
  have low : M.Al (k+1) {b | h' b < b 0 ∧ h' b ∈ X} := (al_first y₀ k).mono fun b hb => And.intro (ex b y₀ hb hy₀).1 (ex b y₀ hb hy₀).2.1
  obtain ⟨z, hz⟩ := press_all hh (low.mono fun b hb => hb.1)
  have zX : z ∈ X := by
    obtain ⟨b, ⟨-, h1⟩, h2⟩ := (low.inter hz).nonempty
    have h2 : h' b = z := h2
    rwa [← h2]
  obtain ⟨y, h1, h2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hX zX)
  obtain ⟨b, b1, b2, b3⟩ := ((al_first y k).inter (Al.inter hz (show M.Al (k+1) {b | g y b < g z b} from h2))).nonempty
  have b2 : h' b = z := b2
  have := (ex b y b1 h1).2.2 y b1 h1
  rw [b2] at this
  exact absurd (show g y b < g z b from b3) (not_lt.mpr this)

/-! ### Tuples of indices -/

/-- The places without j, and without i. -/
def pl₁ (n k : ℕ) : Fin (n+1+k) → Fin (n+1+1+k) := Fin.append (sn (fun i => Fin.castAdd k i.castSucc.castSucc) (Fin.castAdd k (Fin.last n).castSucc)) (Fin.natAdd (n+1+1))
def pl₂ (n k : ℕ) : Fin (n+1+k) → Fin (n+1+1+k) := Fin.append (sn (fun i => Fin.castAdd k i.castSucc.castSucc) (Fin.castAdd k (Fin.last (n+1)))) (Fin.natAdd (n+1+1))

theorem pl₁_app {W : Type v} {n k : ℕ} (a : Fin n → W) (i j : W) (b : Fin k → W) :
    (Fin.append (sn (sn a i) j) b : Fin (n+1+1+k) → W) ∘ pl₁ n k = Fin.append (sn a i) b := by
  funext x
  refine Fin.addCases (fun x => ?_) (fun x => ?_) x
  · refine Fin.lastCases ?_ (fun x => ?_) x <;> simp [pl₁, sn]
  · simp [pl₁]
theorem pl₂_app {W : Type v} {n k : ℕ} (a : Fin n → W) (i j : W) (b : Fin k → W) :
    (Fin.append (sn (sn a i) j) b : Fin (n+1+1+k) → W) ∘ pl₂ n k = Fin.append (sn a j) b := by
  funext x
  refine Fin.addCases (fun x => ?_) (fun x => ?_) x
  · refine Fin.lastCases ?_ (fun x => ?_) x <;> simp [pl₂, sn]
  · simp [pl₂]

section Indices
variable {J : Type v} [LinearOrder J] [WellFoundedLT Ω] (ch : M.Choice) (hc : M.Constants)
include ch hc

theorem comp_app {m k : ℕ} (s : J → Ω) (a : Fin m → J) (b : Fin k → J) : s ∘ (Fin.append a b : Fin (m+k) → J) = Fin.append (s ∘ a) (s ∘ b) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- One index moves up. -/
theorem step_up {n k : ℕ} {f : (Fin (n+1+k) → Ω) → Ω} (hf : f ∈ M.fn (n+1+k)) {a : Fin n → J} {i j : J} {b : Fin k → J}
    (h : StrictMono (Fin.append (sn (sn a i) j) b : Fin (n+1+1+k) → J)) :
    M.ae {s : J → Ω | f (s ∘ (Fin.append (sn a i) b : Fin (n+1+k) → J)) ≤ f (s ∘ (Fin.append (sn a j) b : Fin (n+1+k) → J))} := by
  let c : Fin (n+1+1+k) → J := Fin.append (sn (sn a i) j) b
  let l := pl₁ n k
  let r := pl₂ n k
  have hl : (fun u : Fin (n+1+1+k) → Ω => f (u ∘ l)) ∈ M.fn _ := M.comp hf fun x => M.coord (l x)
  have hr : (fun u : Fin (n+1+1+k) → Ω => f (u ∘ r)) ∈ M.fn _ := M.comp hf fun x => M.coord (r x)
  have rR := M.lt hr hl
  have key (s : J → Ω) : s ∘ c ∈ {u : Fin (n+1+1+k) → Ω | f (u ∘ r) < f (u ∘ l)} ↔
      f (s ∘ (Fin.append (sn a j) b : Fin (n+1+k) → J)) < f (s ∘ (Fin.append (sn a i) b : Fin (n+1+k) → J)) := by
    change f (s ∘ (c ∘ r)) < f (s ∘ (c ∘ l)) ↔ _
    rw [pl₁_app, pl₂_app]
  rcases M.dich_increasing (a := c) rR h with d | d
  · exfalso
    have d := al_append.mp ((ae_al rR h).mp d)
    -- one more index above
    let f' : (Fin (n+1+(k+1)) → Ω) → Ω := fun u => f (u ∘ Fin.castSucc)
    have hf' : f' ∈ M.fn (n+1+(k+1)) := M.comp hf fun x => M.coord _
    refine no_drop ch hc hf' (Al.mono (k := n) d fun a ha => Filter.mem_of_superset ha fun x hx => Filter.mem_of_superset hx fun y hy => ?_)
    refine (Al.dummy (k := k) hy).mono fun t ht => ?_
    have ht : f ((Fin.append (sn (sn a x) y) (t ∘ Fin.castSucc) : Fin (n+1+1+k) → Ω) ∘ r) < f ((Fin.append (sn (sn a x) y) (t ∘ Fin.castSucc) : Fin (n+1+1+k) → Ω) ∘ l) := ht
    rw [pl₁_app, pl₂_app] at ht
    have e (z : Ω) : (Fin.append (sn a z) t : Fin (n+1+(k+1)) → Ω) ∘ Fin.castSucc = Fin.append (sn a z) (t ∘ Fin.castSucc) := by
      have := sn_comp t id
      have q : (sn (t ∘ Fin.castSucc) (t (Fin.last k)) : Fin (k+1) → Ω) = t := this
      conv_lhs => rw [← q, app_sn]
      funext i; exact Fin.snoc_castSucc (α := fun _ => Ω) _ _ i
    change f _ < f _
    rw [e, e]; exact ht
  · exact AE.mono d fun s hs => not_lt.mp fun l => hs ((key s).mpr l)

theorem tuple_up {N : ℕ} {f : (Fin N → Ω) → Ω} (hf : f ∈ M.fn N) : ∀ (m : ℕ) {α β : Fin N → J}, StrictMono α → StrictMono β → (∀ x, α x ≤ β x) →
    (∀ x : Fin N, m ≤ x.1 → α x = β x) → M.ae {s : J → Ω | f (s ∘ α) ≤ f (s ∘ β)} := by
  classical
  intro m
  induction m with
  | zero =>
    intro α β _ _ _ e
    obtain rfl : α = β := funext fun x => e x (Nat.zero_le _)
    exact ae_of_forall _ fun s => le_refl _
  | succ m ih =>
    intro α β hα hβ le e
    by_cases hm : m < N
    · let x₀ : Fin N := ⟨m, hm⟩
      let γ : Fin N → J := Function.update α x₀ (β x₀)
      have γ0 : γ x₀ = β x₀ := Function.update_self ..
      have γ1 {x} (h : x ≠ x₀) : γ x = α x := Function.update_of_ne h ..
      have hγ : StrictMono γ := by
        intro x y l
        by_cases h1 : x = x₀
        · subst h1
          rw [γ0, γ1 l.ne', e y l]; exact hβ l
        · rw [γ1 h1]
          by_cases h2 : y = x₀
          · subst h2; rw [γ0]; exact (hα l).trans_le (le _)
          · rw [γ1 h2]; exact hα l
      have s1 : M.ae {s : J → Ω | f (s ∘ γ) ≤ f (s ∘ β)} := ih hγ hβ (fun x => by
        by_cases h1 : x = x₀
        · subst h1; exact γ0.le
        · rw [γ1 h1]; exact le x) fun x hx => by
          by_cases h1 : x = x₀
          · subst h1; exact γ0
          · rw [γ1 h1]; exact e x (by have : x.1 ≠ m := fun e => h1 (Fin.ext e); omega)
      have s2 : M.ae {s : J → Ω | f (s ∘ α) ≤ f (s ∘ γ)} := by
        rcases (le x₀).lt_or_eq with l | l
        · obtain ⟨k, rfl⟩ : ∃ k, N = m + 1 + k := ⟨N - (m+1), by omega⟩
          let a : Fin m → J := fun i => α (Fin.castAdd k i.castSucc)
          let b : Fin k → J := fun i => α (Fin.natAdd (m+1) i)
          have ex : x₀ = Fin.castAdd k (Fin.last m) := Fin.ext rfl
          have eα : α = Fin.append (sn a (α x₀)) b := by
            funext x
            refine Fin.addCases (fun x => ?_) (fun x => ?_) x
            · refine Fin.lastCases ?_ (fun x => ?_) x
              · simp [sn, ex]
              · simp [sn, a]
            · simp [b]
          have eγ : γ = Fin.append (sn a (β x₀)) b := by
            funext x
            refine Fin.addCases (fun x => ?_) (fun x => ?_) x
            · refine Fin.lastCases ?_ (fun x => ?_) x
              · rw [← ex, γ0]; simp [sn, ex]
              · rw [γ1 (fun h => by have := congrArg Fin.val h; simp [x₀] at this; omega)]; simp [sn, a]
            · rw [γ1 (fun h => by have := congrArg Fin.val h; simp [x₀] at this; omega)]; simp [b]
          have mono : StrictMono (Fin.append (sn (sn a (α x₀)) (β x₀)) b : Fin (m+1+1+k) → J) := by
            have hb (i : Fin k) : β x₀ < b i := by
              have : b i = β (Fin.natAdd (m+1) i) := e _ (by simp)
              rw [this]; exact hβ (Fin.lt_def.mpr (by simp [x₀]; omega))
            have ha (i : Fin m) : a i < α x₀ := hα (Fin.lt_def.mpr (by simp [x₀]))
            intro x y
            refine Fin.addCases (fun x => ?_) (fun x => ?_) x <;> refine Fin.addCases (fun y => ?_) (fun y => ?_) y <;> intro lxy
            · simp only [Fin.append_left]
              have lxy : x.1 < y.1 := lxy
              revert lxy
              refine Fin.lastCases ?_ (fun y => ?_) y
              · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun x _ => ?_) x
                simp only [sn, Fin.snoc_last, Fin.snoc_castSucc]
                refine Fin.lastCases ?_ (fun x => ?_) x
                · simpa using l
                · simpa using (ha x).trans l
              · refine Fin.lastCases (fun h => absurd h (by simp)) (fun x h => ?_) x
                simp only [sn, Fin.snoc_castSucc]
                revert h
                refine Fin.lastCases ?_ (fun y => ?_) y
                · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun x _ => ?_) x
                  simpa using ha x
                · refine Fin.lastCases (fun h => absurd h (by simp)) (fun x h => ?_) x
                  simp only [Fin.snoc_castSucc]
                  exact hα (Fin.lt_def.mpr h)
            · simp only [Fin.append_left, Fin.append_right]
              refine Fin.lastCases ?_ (fun x => ?_) x
              · simpa [sn] using hb y
              · simp only [sn, Fin.snoc_castSucc]
                refine Fin.lastCases ?_ (fun x => ?_) x
                · simpa using l.trans (hb y)
                · simpa using ((ha x).trans l).trans (hb y)
            · exact absurd (Fin.lt_def.mp lxy) (by simp; omega)
            · simp only [Fin.append_right]
              exact hα (Fin.lt_def.mpr (by have := Fin.lt_def.mp lxy; simp at this ⊢; omega))
          rw [eγ]; nth_rw 1 [eα]
          exact step_up ch hc hf mono
        · have : γ = α := by rw [show γ = Function.update α x₀ (β x₀) from rfl, ← l, Function.update_eq_self]
          rw [this]; exact ae_of_forall _ fun s => le_refl _
      exact AE.mono (AE.inter s2 s1) fun s hs => le_trans hs.1 hs.2
    · exact ih hα hβ le fun x hx => absurd x.2 (by omega)

/-- **Moving indices up moves the points up.** -/
theorem shift {I : Type v} [LinearOrder I] {σ τ : I → J} (hσ : StrictMono σ) (hτ : StrictMono τ) (le : ∀ i, σ i ≤ τ i) (p : M.Iter I) :
    M.ext hσ p ≤ M.ext hτ p := by
  obtain ⟨n, f, a, hf, ha, rfl⟩ := M.name_increasing p
  rw [ext_el, ext_el, el_le]
  exact tuple_up ch hc hf n (hσ.comp ha) (hτ.comp ha) (fun x => le _) fun x hx => absurd x.2 (by omega)

end Indices
end Measured
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.Measured.shift
