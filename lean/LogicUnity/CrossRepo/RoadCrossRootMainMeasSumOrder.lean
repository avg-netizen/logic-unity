import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumGame

/-!
# The ordinals below θ with order and addition, and the club filter

θ is a regular uncountable cardinal. `sumRel n`: the relations between n ordinals below θ that respect the
types for some number of moves. Among them are < and the graph of + (`lt_mem`, `add_mem`), and they are closed under
Boolean operations, change of variables and quantifiers, so all relations with a first order definition from
< and + without parameters are among them.
* `generic`: for almost all x the type of (s, x) depends on the type of s only.
* `sumDecided`: so the club filter decides these relations, also with parameters.
* `plus`: the structure with a measure. Its iterates are well-ordered and it has definable choice.
-/

namespace LogicUnity.CrossRepo.MainMeasSum
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

variable {θ : Cardinal.{u}}

/-- The ordinals of a tuple. -/
def vl {n : ℕ} (s : Fin n → Pt θ) : Fin n → Ordinal.{u} := fun i => s i

theorem vl_sn {n : ℕ} (s : Fin n → Pt θ) (x : Pt θ) : vl (sn s x) = sn (vl s) (x : Ordinal.{u}) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [vl, sn]

theorem vl_lt {n : ℕ} (s : Fin n → Pt θ) (i : Fin n) : vl s i < θ.ord := (s i).2

/-! ### Many fixed points of x ↦ ω^x -/

theorem ord_limit (h : ℵ₀ < θ) : Order.IsSuccLimit θ.ord := isSuccLimit_ord h.le

theorem opow_lt (h : ℵ₀ < θ) {a : Ordinal.{u}} (ha : a < θ.ord) : ω ^ a < θ.ord :=
  isPrincipal_opow_ord h.le (by rw [← ord_aleph0]; exact ord_lt_ord.mpr h) ha

theorem opow_ord (h : ℵ₀ < θ) : (ω : Ordinal.{u}) ^ θ.ord = θ.ord := by
  refine le_antisymm (not_lt.mp fun l => ?_) (right_le_opow _ one_lt_omega0)
  obtain ⟨g, hg, l'⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero (ord_limit h)).mp l
  exact lt_asymm l' (opow_lt h hg)

theorem club_fix (r : θ.IsRegular) (h : ℵ₀ < θ) : IsClub {x : Pt θ | ω ^ (x : Ordinal.{u}) = x} := by
  constructor
  · intro d hd ne _ m lub
    have key : ω ^ (m : Ordinal.{u}) ≤ m := by
      by_cases top : m ∈ d
      · exact (hd top).le
      · have lim : ∀ a < (m : Ordinal.{u}), ∃ z ∈ d, a < (z : Ordinal.{u}) := by
          intro a ha
          by_contra c
          push Not at c
          exact absurd (lub.2 (show (⟨a, ha.trans m.2⟩ : Pt θ) ∈ upperBounds d from fun z hz => c z hz))
            (not_le.mpr ha)
        have pos : (m : Ordinal.{u}) ≠ 0 := by
          intro e
          obtain ⟨z, hz⟩ := ne
          have : (z : Ordinal.{u}) = 0 := le_antisymm (e ▸ lub.1 hz) zero_le
          have := hd hz
          simp_all
        have li : Order.IsSuccLimit (m : Ordinal.{u}) := by
          refine Ordinal.isSuccLimit_iff.mpr ⟨pos, Order.isSuccPrelimit_of_succ_lt fun a ha => ?_⟩
          obtain ⟨z, hz, l⟩ := lim a ha
          refine (Order.succ_le_of_lt l).trans_lt (lt_of_le_of_ne (lub.1 hz) fun e => top ?_)
          exact (Subtype.ext e : z = m) ▸ hz
        refine not_lt.mp fun l => ?_
        obtain ⟨g, hg, l'⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero li).mp l
        obtain ⟨z, hz, l''⟩ := lim g hg
        have : ω ^ (z : Ordinal.{u}) = z := hd hz
        exact absurd (lub.1 hz : (z : Ordinal.{u}) ≤ m)
          (not_le.mpr (l'.trans_le ((opow_le_opow_right omega0_pos l''.le).trans this.le)))
    exact le_antisymm key (right_le_opow _ one_lt_omega0)
  · intro b
    have lt : nfp (fun a => ω ^ a) (b : Ordinal.{u}) < θ.ord :=
      nfp_lt_ord_of_isRegular r h.ne' (fun a ha => opow_lt h ha) b.2
    exact ⟨⟨_, lt⟩, Ordinal.nfp_fp (isNormal_opow one_lt_omega0) _, le_nfp _ _⟩

/-! ### Types of generic points -/

/-- A number e₀ for `small` with Λ = θ. -/
theorem exists_low (h : ℵ₀ < θ) (k : ℕ) : ∃ e₀ : Pt θ, 0 < (e₀ : Ordinal.{u}) ∧ ∀ e ≤ θ.ord, Fill e₀ e →
    ∀ {n : ℕ} (t : Fin n → Ordinal.{u}), (∀ i, t i < ω ^ e) → (∃ z, t z = 0) → tp (ω ^ e) k t = tp θ.ord k t := by
  obtain ⟨e₀, h1, h2, h3⟩ := small (isPrincipal_add_ord h.le) (ord_limit h).ne_bot (ord_limit h) k
  refine ⟨⟨e₀, h1⟩, h2, fun e he F n t ht z => ?_⟩
  have := h3 e he F t ht z
  rwa [opow_ord h] at this

noncomputable def low (h : ℵ₀ < θ) (k : ℕ) : Pt θ := (exists_low h k).choose

/-- x is a fixed point of ω^x, beyond the bound for k moves. -/
def Gd (h : ℵ₀ < θ) (k : ℕ) (x : Pt θ) : Prop := ω ^ (x : Ordinal.{u}) = x ∧ low h k < x

theorem Gd.limit {h : ℵ₀ < θ} {k : ℕ} {x : Pt θ} (g : Gd h k x) : Order.IsSuccLimit (x : Ordinal.{u}) := by
  have := g.1
  rw [← this]
  exact isSuccLimit_opow_left isSuccLimit_omega0
    (fun z => by rw [z, opow_zero] at this; exact one_ne_zero this)

/-- Below a good x the types are those of θ. -/
theorem Gd.small {h : ℵ₀ < θ} {k : ℕ} {x : Pt θ} (g : Gd h k x) {n : ℕ} {t : Fin n → Ordinal.{u}}
    (ht : ∀ i, t i < x) (z : ∃ z, t z = 0) : tp (x : Ordinal.{u}) k t = tp θ.ord k t := by
  have := (exists_low h k).choose_spec.2 x x.2.le ?_ t (by rwa [g.1]) z
  · rwa [g.1] at this
  · intro y hy
    obtain ⟨c, hc, l⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero g.limit).mp hy
    have p := isPrincipal_add_omega0_opow (x : Ordinal.{u})
    rw [g.1] at p
    exact ⟨c, (p hc g.2).le, l⟩

theorem mul_ord (h : ℵ₀ < θ) {x : Ordinal.{u}} (hx : x < θ.ord) : ω ^ x * θ.ord = θ.ord := by
  conv_lhs => rw [← opow_ord h, ← opow_add, (isPrincipal_add_ord h.le).add_eq_right_of_le hx le_rfl]
  exact opow_ord h

/-- The product theorem at a good point: x·q + b. -/
theorem prod_good {h : ℵ₀ < θ} {k : ℕ} {x x' : Pt θ} (g : Gd h k x) (g' : Gd h k x') {n : ℕ}
    {q q' b b' : Fin n → Ordinal.{u}} (hb : ∀ i, b i < x) (hb' : ∀ i, b' i < x') (z : ∃ z, q z = 0)
    (zb : ∃ z, b z = 0) (zb' : ∃ z, b' z = 0) (h1 : tp θ.ord k b = tp θ.ord k b')
    (h2 : tp θ.ord k q = tp θ.ord k q') :
    tp θ.ord k (fun i => x * q i + b i) = tp θ.ord k fun i => x' * q' i + b' i := by
  rw [← g.small hb zb, ← g'.small hb' zb'] at h1
  have pos : 0 < θ.ord := (ord_limit h).bot_lt
  have := prod (γ := x) (γ' := x') k (by rwa [g.1]) (by rwa [g'.1]) pos z (by rwa [g.1, g'.1]) h2
  rwa [mul_ord h x.2, mul_ord h x'.2, g.1, g'.1] at this

/-- A zero can be added for one move. -/
theorem add_zero_type (h : ℵ₀ < θ) {k n : ℕ} {t t' : Fin n → Ordinal.{u}}
    (e : tp θ.ord (k+1) t = tp θ.ord (k+1) t') : tp θ.ord k (sn t 0) = tp θ.ord k (sn t' 0) := by
  have pos : 0 < θ.ord := (ord_limit h).bot_lt
  obtain ⟨y, -, e⟩ := (tp_succ.mp e).1 0 pos
  have := (zero_of_atoms (tp_atoms pos e).2 (Fin.last n)).mp (sn_last _ _)
  rw [sn_last] at this
  rwa [this] at e

/-- **Generic points**: the type of (s, x) depends only on the type of s, for good x beyond s. -/
theorem generic {h : ℵ₀ < θ} {k n : ℕ} {s s' : Fin n → Pt θ} {x x' : Pt θ} (g : Gd h k x) (g' : Gd h k x')
    (l : ∀ i, s i < x) (l' : ∀ i, s' i < x') (e : tp θ.ord (k+1) (vl s) = tp θ.ord (k+1) (vl s')) :
    tp θ.ord k (vl (sn s x)) = tp θ.ord k (vl (sn s' x')) := by
  have e0 := add_zero_type h e
  -- the tuples (s, 0, 0) and (0, 0, 1)
  let σ : Fin (n+2) → Fin (n+1) := sn id (Fin.last n)
  have b (s : Fin n → Pt θ) : sn (vl s) 0 ∘ σ = sn (sn (vl s) 0) 0 := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [σ, sn]
  have e1 := tp_vars σ e0
  rw [b, b] at e1
  have lt {s : Fin n → Pt θ} {x : Pt θ} (g : Gd h k x) (l : ∀ i, s i < x) (i) :
      sn (sn (vl s) 0) 0 i < (x : Ordinal.{u}) := by
    have p : (0 : Ordinal.{u}) < x := lt_of_le_of_lt zero_le (show (low h k : Ordinal.{u}) < x from g.2)
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [sn_last]; exact p
    · rw [sn_cast]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [sn_last]; exact p
      · rw [sn_cast]; exact l i
  have := prod_good g g' (q := sn (sn (zs n) 0) 1) (q' := sn (sn (zs n) 0) 1) (lt g l) (lt g' l')
    ⟨(Fin.last n).castSucc, by rw [sn_cast, sn_last]⟩ ⟨Fin.last _, sn_last _ _⟩ ⟨Fin.last _, sn_last _ _⟩ e1 rfl
  let τ : Fin (n+1) → Fin (n+2) := sn (fun i => i.castSucc.castSucc) (Fin.last _)
  have := tp_vars τ this
  have f (s : Fin n → Pt θ) (x : Pt θ) : (fun i => (x : Ordinal.{u}) * sn (sn (zs n) 0) 1 i +
      sn (sn (vl s) 0) 0 i) ∘ τ = vl (sn s x) := by
    rw [vl_sn]
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [τ, sn, Function.comp]
  rwa [f, f] at this

/-- Almost all x are good and beyond a given tuple. -/
theorem most (r : θ.IsRegular) (h : ℵ₀ < θ) (k : ℕ) {n : ℕ} (s : Fin n → Pt θ) :
    {x : Pt θ | Gd h k x ∧ ∀ i, s i < x} ∈ club r h := by
  have tail (a : Pt θ) : ∀ᶠ x : Pt θ in club r h, a < x :=
    mem_club.mpr ⟨_, SubtleOmega.isClub_tail h a, subset_rfl⟩
  exact Filter.inter_mem (Filter.inter_mem (mem_club.mpr ⟨_, club_fix r h, subset_rfl⟩) (tail _))
    (Filter.eventually_all.mpr fun i => tail (s i))

/-! ### The structure -/

/-- The relations that respect the types for some number of moves. -/
def sumRel (θ : Cardinal.{u}) (n : ℕ) : Set (Set (Fin n → Pt θ)) :=
  {R | ∃ k, ∀ s s' : Fin n → Pt θ, tp θ.ord k (vl s) = tp θ.ord k (vl s') → s ∈ R → s' ∈ R}

/-- **The club filter decides the relations definable from order and addition.** -/
def sumDecided (r : θ.IsRegular) (h : ℵ₀ < θ) : Decided r h where
  rel := sumRel θ
  lt i j := ⟨0, fun _ _ e (l : _ < _) => Subtype.coe_lt_coe.mp (((tp_zero.mp e).1 i j).mp l)⟩
  compl := by
    rintro n R ⟨k, hR⟩
    exact ⟨k, fun s s' e m m' => m (hR s' s e.symm m')⟩
  inter := by
    rintro n R S ⟨k, hR⟩ ⟨l, hS⟩
    have pos : 0 < θ.ord := (ord_limit h).bot_lt
    exact ⟨max k l, fun s s' e m => ⟨hR s s' (tp_mono pos (le_max_left _ _) e) m.1,
      hS s s' (tp_mono pos (le_max_right _ _) e) m.2⟩⟩
  vars := by
    rintro n m R σ ⟨k, hR⟩
    exact ⟨k, fun s s' e => hR _ _ (tp_vars σ e)⟩
  ex := by
    rintro n R ⟨k, hR⟩
    refine ⟨k+1, ?_⟩
    rintro s s' e ⟨x, hx⟩
    obtain ⟨y, hy, e⟩ := (tp_succ.mp e).1 x x.2
    exact ⟨⟨y, hy⟩, hR _ _ (by rw [vl_sn, vl_sn]; exact e) hx⟩
  decide := by
    rintro n R ⟨k, hR⟩ s
    have := club_neBot r h
    have g := most r h k s
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem g
    by_cases m : sn s x ∈ R
    · exact .inl (Filter.mem_of_superset g fun y hy => hR _ _ (generic hx.1 hy.1 hx.2 hy.2 rfl) m)
    · exact .inr (Filter.mem_of_superset g fun y hy hm => m (hR _ _ (generic hy.1 hx.1 hy.2 hx.2 rfl) hm))
  amen := by
    rintro n R ⟨k, hR⟩
    refine ⟨k+1, fun s s' e m => ?_⟩
    have := club_neBot r h
    obtain ⟨x, hx, hm⟩ := Filter.nonempty_of_mem (Filter.inter_mem (most r h k s) m)
    exact Filter.mem_of_superset (most r h k s') fun y hy => hR _ _ (generic hx.1 hy.1 hx.2 hy.2 e) hm

variable (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- **The ordinals below θ with the relations of order and addition and the club filter.** -/
def plus : Measured (Pt θ) := (sumDecided r h).measured

theorem plus_choice : (plus r h).Choice := (sumDecided r h).measured_choice

theorem plus_common : Common (plus r h).D := (sumDecided r h).measured_common

/-- The graph of addition is a relation of the structure. -/
theorem add_mem {n : ℕ} (i j l : Fin n) :
    {s : Fin n → Pt θ | (s i : Ordinal.{u}) + s j = s l} ∈ (plus r h).rel n :=
  ⟨0, fun _ _ e => ((tp_zero.mp e).2 i j l).mp⟩

/-- Addition below θ. -/
def add (a b : Pt θ) : Pt θ := ⟨a + b, isPrincipal_add_ord h.le a.2 b.2⟩

/-- Addition is a function of the structure. -/
theorem add_fn : (fun s : Fin 2 → Pt θ => add h (s 0) (s 1)) ∈ (plus r h).fn 2 := by
  have := add_mem r h (0 : Fin 3) 1 2
  change {t : Fin 3 → Pt θ | t (Fin.last 2) = add h (t 0) (t 1)} ∈ (plus r h).rel 3
  convert this using 1
  ext t
  exact ⟨fun e => (congrArg Subtype.val e).symm, fun e => Subtype.ext e.symm⟩

/-- The iterates are well-ordered. -/
instance {I : Type u} [LinearOrder I] [WellFoundedLT I] : WellFoundedLT ((plus r h).Iter I) :=
  (plus r h).wellFounded (plus_common r h)

end LogicUnity.CrossRepo.MainMeasSum
