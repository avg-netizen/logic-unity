import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnCode
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoLevel
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartStructure

/-!
# A measure for the sets of its own hierarchy

A is a well-order of type δ and c an element with the place κ; Ω is the part of A below c. U is a class of subsets of κ. T is
the hierarchy of `pairRule` over U, where a set of ordinals counts as large if its part below κ is in U (`lift`).

`IsMeasure c U`: U decides the subsets of κ that have a number below δ, it contains the final segments and is closed under
intersections of two such sets, and each regressive function with a number below δ is constant on a set in U.

`inner`: if δ is a closed limit of closed ordinals, the functions and relations on Ω with a number below δ form a structure
`Measured`. `inner_iff`: `IsMeasure c U` is also necessary for this.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] (c : A) (U : Set (Set Ordinal.{u}))

/-- The places of the elements of a subset of Ω. -/
def im (X : Set (Iio c)) : Set Ordinal.{u} := {o | ∃ x ∈ X, place x.1 = o}

/-- U as a predicate for all sets of ordinals: only the part below κ counts. -/
def lift : Set (Set Ordinal.{u}) := {Y | Y ∩ Iio (place c) ∈ U}

/-- The places of a tuple. -/
noncomputable def pl {n : ℕ} (s : Fin n → Iio c) : Fin n → Ordinal.{u} := fun i => place (s i).1

/-- A subset of Ω with a number below δ. -/
def Numb (X : Set (Iio c)) : Prop := ∃ b < typeLT A, T (lift c U) b = im c X

/-- A relation on Ω with a number below δ. -/
def NumR {n : ℕ} (R : Set (Fin n → Iio c)) : Prop :=
  ∃ b < typeLT A, T (lift c U) b = {p | ∃ s ∈ R, p = cod (pl c s)}

/-- A function from tuples of Ω to A with a number below δ. -/
def NumF {n : ℕ} (f : (Fin n → Iio c) → A) : Prop :=
  ∃ b < typeLT A, T (lift c U) b = {p | ∃ s, p = pr (cod (pl c s)) (place (f s))}

/-- **What is assumed of U**: a normal measure on κ, for the sets and functions with a number below δ. -/
structure IsMeasure : Prop where
  empty : ∅ ∉ U
  inter : ∀ X Y : Set (Iio c), Numb c U X → Numb c U Y → im c X ∈ U → im c Y ∈ U → im c (X ∩ Y) ∈ U
  ultra : ∀ X : Set (Iio c), Numb c U X → im c X ∈ U ∨ im c Xᶜ ∈ U
  tail : ∀ a : Iio c, im c (Ioi a) ∈ U
  normal : ∀ f : (Fin 1 → Iio c) → Iio c, NumF c U (fun s => (f s).1) →
    im c {x | f (fun _ => x) < x} ∈ U → ∃ y, im c {x | f (fun _ => x) = y} ∈ U

variable {c U} {n : ℕ}

theorem mem_im {X : Set (Iio c)} (x : Iio c) : place x.1 ∈ im c X ↔ x ∈ X :=
  ⟨fun ⟨y, hy, e⟩ => (Subtype.ext (place_inj e) : y = x) ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem im_sub (X : Set (Iio c)) : im c X ⊆ Iio (place c) := by
  rintro _ ⟨x, -, rfl⟩; exact place_lt.mpr x.2

theorem im_inj {X Y : Set (Iio c)} (h : im c X = im c Y) : X = Y := by
  ext x; rw [← mem_im, h, mem_im]

/-- Ordinals below κ are places. -/
theorem below {o : Ordinal.{u}} (h : o < place c) : ∃ x : Iio c, place x.1 = o := by
  obtain ⟨a, rfl⟩ := place_onto (h.trans (typein_lt_type _ c))
  exact ⟨⟨a, place_lt.mp h⟩, rfl⟩

theorem pl_inj {s s' : Fin n → Iio c} (h : pl c s = pl c s') : s = s' :=
  funext fun i => Subtype.ext (place_inj (congrFun h i))

theorem im_lift (X : Set (Iio c)) : im c X ∈ lift c U ↔ im c X ∈ U := by
  rw [lift, mem_setOf_eq, inter_eq_left.mpr (im_sub X)]

theorem pl_sn (s : Fin n → Iio c) (x : Iio c) : cod (pl c (sn s x)) = pr (cod (pl c s)) (place x.1) := by
  rw [← cod_snoc]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [pl, sn]

/-! ### Between numbers and definitions -/

section Level
variable {d : Ordinal.{u}}

/-- A tuple of Ω in the level d. -/
noncomputable def em (h : place c < d) (s : Fin n → Iio c) : Fin n → Iio d :=
  fun i => ⟨pl c s i, (place_lt.mpr (s i).2).trans h⟩

theorem em_sn (h : place c < d) (s : Fin n → Iio c) (x : Iio c) :
    em h (sn s x) = Fin.snoc (em h s) ⟨place x.1, (place_lt.mpr x.2).trans h⟩ := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> exact Subtype.ext (by simp [em, pl, sn])

variable (hd : Closed d) (h : place c < d)
include hd

theorem fnc_cod (N : Set (Set Ordinal.{u})) : Fnc N d n fun v => cod fun i => (v i).1 :=
  Fnc.cod hd fun i => .proj i fun _ => rfl

theorem rel_def {b : Ordinal.{u}} (hb : b < d) {R : Set (Fin n → Iio c)}
    (e : T (lift c U) b = {p | ∃ s ∈ R, p = cod (pl c s)}) :
    Dt (lift c U) d n (fun v => cod (fun i => (v i).1) ∈ T (lift c U) b) ∧
      ∀ s, s ∈ R ↔ cod (pl c s) ∈ T (lift c U) b := by
  refine ⟨Dt.mem (fnc_cod hd _) (.const hb), fun s => ?_⟩
  rw [e]
  exact ⟨fun k => ⟨s, k, rfl⟩, fun ⟨s', k, e'⟩ => pl_inj (cod_inj e') ▸ k⟩

include h in
theorem fn_def {b : Ordinal.{u}} (hb : b < d) {f : (Fin n → Iio c) → A}
    (e : T (lift c U) b = {p | ∃ s, p = pr (cod (pl c s)) (place (f s))}) :
    ∃ F, Fnc (lift c U) d n F ∧ ∀ s, F (em h s) = place (f s) := by
  have q := fnc_cod (n := n) hd (lift c U)
  obtain ⟨F, hF, k⟩ := exists_least (N := lift c U) hd
    (G := fun v y => pr (cod fun i => (v i).1) y ∈ T (lift c U) b)
    (Dt.mem (Fnc.pr hd q.init (.proj (Fin.last n) fun _ => rfl)) (.const hb))
  have key (s) (y) : pr (cod fun i => (em h s i).1) y ∈ T (lift c U) b ↔ y = place (f s) := by
    rw [e]
    constructor
    · rintro ⟨s', e'⟩
      obtain ⟨e1, e2⟩ := pr_inj e'
      rw [e2, ← pl_inj (cod_inj e1 : pl c s = pl c s')]
    · rintro rfl
      exact ⟨s, rfl⟩
  refine ⟨F, hF, fun s => ?_⟩
  have m := (key s _).mpr rfl
  have := T_sub b m
  have lt : place (f s) < d := by
    have l2 : pi2 (pr (cod fun i => (em h s i).1) (place (f s))) ≤ _ := pi2_le _
    rw [pi2_pr] at l2
    exact (l2.trans_lt this).trans hb
  exact (key s _).mp ((k _).1 ⟨_, lt, m⟩).1

variable {d' : Ordinal.{u}} (hd' : Closed d') (hdd : d < d')
include h hd' hdd

theorem set_num {X : Set (Iio c)} {Q : Ordinal.{u} → Prop} (hQ : Dt (lift c U) d 1 fun v => Q (v 0).1)
    (e : ∀ x : Iio c, x ∈ X ↔ Q (place x.1)) : ∃ b < d', T (lift c U) b = im c X := by
  obtain ⟨b, hb, k⟩ := Dt.num hd hd' hdd (N := lift c U) (Q := fun o => o < place c ∧ Q o)
    ((Dt.lt (.proj 0 fun _ => rfl) (.const h)).and hQ)
  refine ⟨b, hb, k.trans ?_⟩
  ext o
  constructor
  · rintro ⟨-, h1, h2⟩
    obtain ⟨x, rfl⟩ := below h1
    exact ⟨x, (e x).mpr h2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have := place_lt.mpr x.2
    exact ⟨this.trans h, this, (e x).mp hx⟩

theorem rel_num {R : Set (Fin n → Iio c)} {Q : (Fin n → Iio d) → Prop} (hQ : Dt (lift c U) d n Q)
    (e : ∀ s, s ∈ R ↔ Q (em h s)) : ∃ b < d', T (lift c U) b = {p | ∃ s ∈ R, p = cod (pl c s)} := by
  have f0 : Fnc (lift c U) d 1 fun v => (v 0).1 := .proj 0 fun _ => rfl
  have fi (i : Fin n) := Fnc.dec hd f0 i
  obtain ⟨b, hb, k⟩ := Dt.num hd hd' hdd (N := lift c U)
    (Q := fun p => p = cod (dec n p) ∧ (∀ i, dec n p i < place c) ∧
      ∃ l : ∀ i, dec n p i < d, Q fun i => ⟨dec n p i, l i⟩)
    ((Dt.eq f0 (Fnc.cod hd fi)).and ((Dt.allFin fun i => Dt.lt (fi i) (.const h)).and
      ((hQ.sub fi).congr fun v => ⟨fun ⟨_, q⟩ => q, fun q => ⟨_, q⟩⟩)))
  refine ⟨b, hb, k.trans ?_⟩
  ext p
  constructor
  · rintro ⟨-, e1, e2, l, q⟩
    choose s hs using fun i => below (e2 i)
    have es : pl c s = dec n p := funext hs
    refine ⟨s, (e s).mpr ?_, by rw [es]; exact e1⟩
    convert q using 1
    funext i; exact Subtype.ext (hs i)
  · rintro ⟨s, hs, rfl⟩
    have lt (i) : pl c s i < place c := place_lt.mpr (s i).2
    refine ⟨cod_lt hd _ fun i => (lt i).trans h, by rw [dec_cod], fun i => by rw [dec_cod]; exact lt i,
      fun i => by rw [dec_cod]; exact (lt i).trans h, ?_⟩
    convert (e s).mp hs using 1
    funext i; exact Subtype.ext (congrFun (dec_cod _) i)

theorem fn_num {f : (Fin n → Iio c) → A} {F : (Fin n → Iio d) → Ordinal.{u}} (hF : Fnc (lift c U) d n F)
    (e : ∀ s, F (em h s) = place (f s)) :
    ∃ b < d', T (lift c U) b = {p | ∃ s, p = pr (cod (pl c s)) (place (f s))} := by
  have f0 : Fnc (lift c U) d 1 fun v => (v 0).1 := .proj 0 fun _ => rfl
  have f1 := Fnc.pi1 hd f0
  have fi (i : Fin n) := Fnc.dec hd f1 i
  obtain ⟨b, hb, k⟩ := Dt.num hd hd' hdd (N := lift c U)
    (Q := fun p => p = pr (cod (dec n (pi1 p))) (pi2 p) ∧ (∀ i, dec n (pi1 p) i < place c) ∧
      ∃ l : ∀ i, dec n (pi1 p) i < d, pi2 p = F fun i => ⟨dec n (pi1 p) i, l i⟩)
    ((Dt.eq f0 (Fnc.pr hd (Fnc.cod hd fi) (Fnc.pi2 hd f0))).and ((Dt.allFin fun i => Dt.lt (fi i) (.const h)).and
      ((Dt.eq (Fnc.pi2 hd f0) (hF.sub fi)).congr fun v => ⟨fun ⟨_, q⟩ => q, fun q => ⟨_, q⟩⟩)))
  refine ⟨b, hb, k.trans ?_⟩
  ext p
  constructor
  · rintro ⟨-, e1, e2, l, q⟩
    choose s hs using fun i => below (e2 i)
    have es : pl c s = dec n (pi1 p) := funext hs
    refine ⟨s, ?_⟩
    have : F (em h s) = pi2 p := by
      rw [q]; exact congrArg F (funext fun i => Subtype.ext (hs i))
    rw [es, ← e s, this]; exact e1
  · rintro ⟨s, rfl⟩
    have lt (i) : pl c s i < place c := place_lt.mpr (s i).2
    have fl : place (f s) < d := e s ▸ hF.1 _
    refine ⟨hd.pr (cod_lt hd _ fun i => (lt i).trans h) fl, by simp only [pi1_pr, pi2_pr, dec_cod],
      fun i => by rw [pi1_pr, dec_cod]; exact lt i, fun i => by rw [pi1_pr, dec_cod]; exact (lt i).trans h, ?_⟩
    rw [pi2_pr, ← e s]
    refine congrArg F (funext fun i => Subtype.ext ?_)
    change pl c s i = dec n (pi1 (pr (cod (pl c s)) _)) i
    rw [pi1_pr, dec_cod]

end Level

/-! ### The structure -/

section Inner
theorem fin_bound {δ : Ordinal.{u}} (h0 : 0 < δ) : ∀ {k : ℕ} (b : Fin k → Ordinal.{u}), (∀ i, b i < δ) → ∃ m < δ, ∀ i, b i ≤ m
  | 0, _, _ => ⟨0, h0, fun i => i.elim0⟩
  | k+1, b, h => by
    obtain ⟨m, hm, k1⟩ := fin_bound h0 (fun i => b (Fin.castSucc i)) fun i => h _
    refine ⟨max m (b (Fin.last k)), max_lt hm (h _), fun i => ?_⟩
    exact Fin.lastCases (le_max_right _ _) (fun i => (k1 i).trans (le_max_left _ _)) i

variable (hδ : LimC (typeLT A))
include hδ

/-- Two closed ordinals below δ, above κ and finitely many given numbers. -/
theorem two_closed {k : ℕ} (b : Fin k → Ordinal.{u}) (hb : ∀ i, b i < typeLT A) : ∃ d d', Closed d ∧ Closed d' ∧
    place c < d ∧ (∀ i, b i < d) ∧ d < d' ∧ d' < typeLT A := by
  obtain ⟨m, hm, k⟩ := fin_bound hδ.1.zero b hb
  obtain ⟨d, h1, h2, h3⟩ := hδ.2 _ (max_lt hm (typein_lt_type (α := A) (· < ·) c))
  obtain ⟨d', h4, h5, h6⟩ := hδ.2 _ h2
  exact ⟨d, d', h3, h6, (le_max_right _ _).trans_lt h1, fun i => (k i).trans_lt ((le_max_left _ _).trans_lt h1), h4, h5⟩

theorem numb_compl {X : Set (Iio c)} (hX : Numb c U X) : Numb c U Xᶜ := by
  obtain ⟨b, hb, e⟩ := hX
  obtain ⟨d, d', hd, hd', h, hbd, hdd, l⟩ := two_closed (c := c) hδ ![b] (by simpa using hb)
  have hbd : b < d := hbd 0
  obtain ⟨b', h1, h2⟩ := set_num (U := U) (X := Xᶜ) hd h hd' hdd (Q := fun o => ¬ o ∈ T (lift c U) b)
    (Dt.not (Dt.mem (.proj 0 fun _ => rfl) (.const hbd))) fun x => by rw [e, mem_im]; exact Iff.rfl
  exact ⟨b', h1.trans l, h2⟩

theorem numb_inter {X Y : Set (Iio c)} (hX : Numb c U X) (hY : Numb c U Y) : Numb c U (X ∩ Y) := by
  obtain ⟨b, hb, e⟩ := hX
  obtain ⟨a, ha, e'⟩ := hY
  obtain ⟨d, d', hd, hd', h, hbd, hdd, l⟩ := two_closed (c := c) hδ ![b, a] (by simp [Fin.forall_fin_two, hb, ha])
  have hb : b < d := hbd 0
  have ha : a < d := hbd 1
  obtain ⟨b', h1, h2⟩ := set_num (U := U) (X := X ∩ Y) hd h hd' hdd
    (Q := fun o => o ∈ T (lift c U) b ∧ o ∈ T (lift c U) a)
    ((Dt.mem (.proj 0 fun _ => rfl) (.const hb)).and (Dt.mem (.proj 0 fun _ => rfl) (.const ha)))
    fun x => by rw [e, e', mem_im, mem_im]; exact Iff.rfl
  exact ⟨b', h1.trans l, h2⟩

theorem numb_univ : Numb c U univ := by
  obtain ⟨d, d', hd, hd', h, -, hdd, l⟩ := two_closed (c := c) (k := 0) hδ Fin.elim0 (fun i => i.elim0)
  obtain ⟨b', h1, h2⟩ := set_num (U := U) (X := univ) hd h hd' hdd (Q := fun _ => True) (Dt.const _) fun x => Iff.rfl
  exact ⟨b', h1.trans l, h2⟩

theorem numb_ioi (a : Iio c) : Numb c U (Ioi a) := by
  obtain ⟨d, d', hd, hd', h, -, hdd, l⟩ := two_closed (c := c) (k := 0) hδ Fin.elim0 (fun i => i.elim0)
  obtain ⟨b', h1, h2⟩ := set_num (U := U) (X := Ioi a) hd h hd' hdd (Q := fun o => place a.1 < o)
    (Dt.lt (.const ((place_lt.mpr a.2).trans h)) (.proj 0 fun _ => rfl)) fun x => place_lt.symm
  exact ⟨b', h1.trans l, h2⟩

/-- Where a function of one variable is regressive. -/
theorem numb_reg {f : (Fin 1 → Iio c) → Iio c} (fs : NumF c U fun t => (f t).1) : Numb c U {x | f (fun _ => x) < x} := by
  obtain ⟨a, ha, k1⟩ := fs
  obtain ⟨d1, d2, g1, g2, g3, g4, g5, g6⟩ := two_closed (c := c) hδ ![a] (by simpa using ha)
  obtain ⟨G, hG, eG⟩ := fn_def g1 g3 (g4 0) k1
  obtain ⟨a', k3, k4⟩ := set_num (U := U) (X := {x | f (fun _ => x) < x}) g1 g3 g2 g5
    (Q := fun o => ∃ l : o < d1, G (fun _ => ⟨o, l⟩) < o)
    ((Dt.lt (hG.sub (f := fun _ v => (v 0).1) fun _ => .proj 0 fun _ => rfl) (.proj 0 fun _ => rfl)).congr
      fun v => ⟨fun ⟨_, k⟩ => k, fun k => ⟨_, k⟩⟩) fun x => by
        have := eG fun _ => x
        have l : place x.1 < d1 := (place_lt.mpr x.2).trans g3
        have e3 : (fun _ => ⟨place x.1, l⟩ : Fin 1 → Iio d1) = em g3 fun _ => x := rfl
        constructor
        · intro k
          exact ⟨l, by rw [e3, this]; exact place_lt.mpr k⟩
        · rintro ⟨_, k⟩
          rw [e3, this] at k
          exact place_lt.mp k
  exact ⟨a', k3.trans g6, k4⟩

/-- Where it has the value z. -/
theorem numb_fiber {f : (Fin 1 → Iio c) → Iio c} (fs : NumF c U fun t => (f t).1) (z : Iio c) :
    Numb c U {x | f (fun _ => x) = z} := by
  obtain ⟨a, ha, k1⟩ := fs
  obtain ⟨d1, d2, g1, g2, g3, g4, g5, g6⟩ := two_closed (c := c) hδ ![a] (by simpa using ha)
  have g4 : a < d1 := g4 0
  obtain ⟨a', k3, k4⟩ := set_num (U := U) (X := {x | f (fun _ => x) = z}) g1 g3 g2 g5
    (Q := fun o => pr (pr 0 o) (place z.1) ∈ T (lift c U) a)
    (Dt.mem (Fnc.pr g1 (Fnc.pr g1 (.const g1.zero) (.proj 0 fun _ => rfl)) (.const ((place_lt.mpr z.2).trans g3)))
      (.const g4)) fun x => by
        rw [k1]
        constructor
        · intro k
          have k0 : f (fun _ => x) = z := k
          refine ⟨fun _ => x, ?_⟩
          change _ = pr (pr 0 (place x.1)) (place (f fun _ => x).1)
          rw [k0]
        · rintro ⟨t, k⟩
          obtain ⟨e1, e2⟩ := pr_inj k
          have e1 : pr 0 (place x.1) = pr 0 (place (t 0).1) := e1
          have e4 : (fun _ => x) = t := funext fun i => by
            rw [Subsingleton.elim i 0]; exact Subtype.ext (place_inj (pr_inj e1).2)
          rw [mem_setOf_eq, e4]
          exact Subtype.ext (place_inj e2.symm)
  exact ⟨a', k3.trans g6, k4⟩

/-- A subset of Ω as a relation with one argument. -/
theorem numR_of_numb {X : Set (Iio c)} (hX : Numb c U X) : NumR c U {s : Fin 1 → Iio c | s 0 ∈ X} := by
  obtain ⟨b, hb, e⟩ := hX
  obtain ⟨d, d', hd, hd', h, hbd, hdd, l⟩ := two_closed (c := c) hδ ![b] (by simpa using hb)
  obtain ⟨b', h1, h2⟩ := rel_num (U := U) (R := {s : Fin 1 → Iio c | s 0 ∈ X}) hd h hd' hdd
    (Dt.mem (.proj 0 fun _ => rfl) (.const (hbd 0))) fun s => by
      change _ ↔ place (s 0).1 ∈ T (lift c U) b
      rw [e, mem_im]; exact Iff.rfl
  exact ⟨b', h1.trans l, h2⟩

variable (m : IsMeasure c U)
include m

theorem IsMeasure.mono {X Y : Set (Iio c)} (hX : Numb c U X) (hY : Numb c U Y) (h : X ⊆ Y) (k : im c X ∈ U) :
    im c Y ∈ U := by
  refine (m.ultra Y hY).resolve_right fun k' => m.empty ?_
  have := m.inter X Yᶜ hX (numb_compl hδ hY) k k'
  rw [show X ∩ Yᶜ = ∅ from (disjoint_compl_right_iff_subset.mpr h).inter_eq] at this
  convert this using 1
  ext o; simp [im]

theorem IsMeasure.univ_mem : im c (univ : Set (Iio c)) ∈ U := by
  refine (m.ultra univ (numb_univ hδ)).resolve_right fun k => m.empty ?_
  rw [compl_univ] at k
  convert k using 1
  ext o; simp [im]

/-- **The filter on Ω** generated by the sets in U that have a number below δ. -/
def IsMeasure.D : Filter (Iio c) where
  sets := {X | ∃ Y ⊆ X, Numb c U Y ∧ im c Y ∈ U}
  univ_sets := ⟨univ, subset_rfl, numb_univ hδ, m.univ_mem hδ⟩
  sets_of_superset := fun ⟨Y, h1, h2⟩ h => ⟨Y, h1.trans h, h2⟩
  inter_sets := fun ⟨Y, h1, h2, h3⟩ ⟨Y', h1', h2', h3'⟩ =>
    ⟨Y ∩ Y', inter_subset_inter h1 h1', numb_inter hδ h2 h2', m.inter _ _ h2 h2' h3 h3'⟩

/-- For sets with a number it is U. -/
theorem IsMeasure.mem_D {X : Set (Iio c)} (hX : Numb c U X) : X ∈ m.D hδ ↔ im c X ∈ U :=
  ⟨fun ⟨_, h1, h2, h3⟩ => m.mono hδ h2 hX h1 h3, fun h => ⟨X, subset_rfl, hX, h⟩⟩

/-- **Largeness of sections is definable**, because U is a predicate of the hierarchy. W o v: o is in the section at v. -/
theorem IsMeasure.section_def {d0 d : Ordinal.{u}} (h0 : Closed d0) (hd : Closed d) (h : place c < d0) (h01 : d0 < d)
    (hl : d < typeLT A) {W : (Fin n → Iio d) → Ordinal.{u} → Prop}
    (hW : Dt (lift c U) d (n+1) fun v => W (Fin.init v) (v (Fin.last n)).1) :
    ∃ Q, Dt (lift c U) d n Q ∧ ∀ v (X : Set (Iio c)) (W' : Ordinal.{u} → Prop),
      (∀ x : Iio c, x ∈ X ↔ W v (place x.1)) → Dt (lift c U) d0 1 (fun w => W' (w 0).1) →
      (∀ x : Iio c, x ∈ X ↔ W' (place x.1)) → (Q v ↔ X ∈ m.D hδ) := by
  have hc := h.trans h01
  refine ⟨fun v => ∃ b, b < d ∧ (∀ o, o < d → (o ∈ T (lift c U) b ↔ o < place c ∧ W v o)) ∧ T (lift c U) b ∈ lift c U, ?_, ?_⟩
  · have hW2 : Dt (lift c U) d (n+2) fun v => W (Fin.init (Fin.init v)) (v (Fin.last (n+1))).1 := by
      refine (hW.rename (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2))).congr fun v => ?_
      have e : Fin.init (v ∘ (Fin.snoc (fun i : Fin n => i.castSucc.castSucc) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2))) =
          Fin.init (Fin.init v) := by
        funext i; simp [Fin.init]
      simp [e]
    dfn hd
  · intro v X W' e hW' e'
    obtain ⟨b, hb, k⟩ := set_num (U := U) (X := X) h0 h hd h01 hW' e'
    have nX : Numb c U X := ⟨b, hb.trans hl, k⟩
    have key (o) : o ∈ im c X ↔ o < place c ∧ W v o := by
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨place_lt.mpr x.2, (e x).mp hx⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨x, rfl⟩ := below h1
        exact ⟨x, (e x).mpr h2, rfl⟩
    rw [m.mem_D hδ nX, ← im_lift]
    constructor
    · rintro ⟨b', hb', k1, k2⟩
      have : T (lift c U) b' = im c X := by
        ext o
        by_cases ho : o < d
        · rw [k1 o ho, key]
        · exact ⟨fun q => absurd ((T_sub b' q).trans hb') ho, fun q => absurd ((im_sub X q).trans hc) ho⟩
      rwa [this] at k2
    · intro q
      exact ⟨b, hb, fun o _ => by rw [k, key], by rw [k]; exact q⟩

/-- **The structure of the functions and relations with a number below δ.** -/
def inner : Measured (Iio c) where
  fn n := {f | NumF c U fun s => (f s).1}
  rel n := {R | NumR c U R}
  D := m.D hδ
  neBot := Filter.neBot_iff.mpr fun e => by
    have : (∅ : Set (Iio c)) ∈ m.D hδ := by rw [e]; exact Filter.mem_bot
    obtain ⟨Y, h1, h2, h3⟩ := this
    rw [subset_empty_iff.mp h1] at h3
    refine m.empty ?_
    convert h3 using 1
    ext o; simp [im]
  coord i := by
    obtain ⟨d, d', hd, hd', h, -, hdd, l⟩ := two_closed (c := c) (k := 0) hδ Fin.elim0 (fun i => i.elim0)
    obtain ⟨b, h1, h2⟩ := fn_num (U := U) (f := fun s : Fin _ → Iio c => (s i).1) hd h hd' hdd
      (.proj i fun _ => rfl) fun s => rfl
    exact ⟨b, h1.trans l, h2⟩
  comp := by
    rintro n k f g ⟨b, hb, e⟩ hg
    choose a ha e' using hg
    obtain ⟨d, d', hd, hd', h, hbd, hdd, l⟩ := two_closed (c := c) hδ (Fin.snoc a b : Fin (k+1) → _)
      (fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hb, ha])
    obtain ⟨F, hF, eF⟩ := fn_def hd h (by simpa using hbd (Fin.last k)) e
    choose G hG eG using fun i => fn_def hd h (by simpa using hbd (Fin.castSucc i)) (e' i)
    obtain ⟨b', h1, h2⟩ := fn_num (U := U) (f := fun s => (f fun k => g k s).1) hd h hd' hdd (hF.sub hG) fun s => by
      rw [← eF]
      exact congrArg F (funext fun i => Subtype.ext (eG i s))
    exact ⟨b', h1.trans l, h2⟩
  lt := by
    rintro n f g ⟨b, hb, e⟩ ⟨a, ha, e'⟩
    obtain ⟨d, d', hd, hd', h, hbd, hdd, l⟩ := two_closed (c := c) hδ ![b, a] (by simp [Fin.forall_fin_two, hb, ha])
    obtain ⟨F, hF, eF⟩ := fn_def hd h (hbd 0) e
    obtain ⟨G, hG, eG⟩ := fn_def hd h (hbd 1) e'
    obtain ⟨b', h1, h2⟩ := rel_num (U := U) (R := {s | f s < g s}) hd h hd' hdd (Dt.lt hF hG) fun s => by
      rw [eF, eG, place_lt]; exact Iff.rfl
    exact ⟨b', h1.trans l, h2⟩
  compl := by
    rintro n R ⟨b, hb, e⟩
    obtain ⟨d, d', hd, hd', h, hbd, hdd, l⟩ := two_closed (c := c) hδ ![b] (by simpa using hb)
    obtain ⟨hQ, eQ⟩ := rel_def hd (hbd 0) e
    obtain ⟨b', h1, h2⟩ := rel_num (U := U) (R := Rᶜ) hd h hd' hdd hQ.not fun s => not_congr (eQ s)
    exact ⟨b', h1.trans l, h2⟩
  inter := by
    rintro n R S ⟨b, hb, e⟩ ⟨a, ha, e'⟩
    obtain ⟨d, d', hd, hd', h, hbd, hdd, l⟩ := two_closed (c := c) hδ ![b, a] (by simp [Fin.forall_fin_two, hb, ha])
    obtain ⟨hQ, eQ⟩ := rel_def hd (hbd 0) e
    obtain ⟨hS, eS⟩ := rel_def hd (hbd 1) e'
    obtain ⟨b', h1, h2⟩ := rel_num (U := U) (R := R ∩ S) hd h hd' hdd (hQ.and hS) fun s => and_congr (eQ s) (eS s)
    exact ⟨b', h1.trans l, h2⟩
  pull := by
    rintro n k R g ⟨b, hb, e⟩ hg
    choose a ha e' using hg
    obtain ⟨d, d', hd, hd', h, hbd, hdd, l⟩ := two_closed (c := c) hδ (Fin.snoc a b : Fin (k+1) → _)
      (fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hb, ha])
    obtain ⟨hQ, eQ⟩ := rel_def hd (by simpa using hbd (Fin.last k)) e
    choose G hG eG using fun i => fn_def hd h (by simpa using hbd (Fin.castSucc i)) (e' i)
    obtain ⟨b', h1, h2⟩ := rel_num (U := U) (R := {s | (fun k => g k s) ∈ R}) hd h hd' hdd (hQ.sub hG) fun s => by
      rw [mem_setOf_eq, eQ]
      refine iff_of_eq (congrArg (fun w => cod w ∈ _) (funext fun i => (eG i s).symm))
    exact ⟨b', h1.trans l, h2⟩
  tail a := (m.mem_D hδ (numb_ioi hδ a)).mpr (m.tail a)
  decide := by
    rintro n R ⟨b, hb, e⟩ s
    obtain ⟨d, d', hd, hd', h, hbd, hdd, l⟩ := two_closed (c := c) hδ ![b] (by simpa using hb)
    have hbd : b < d := hbd 0
    have hs : cod (pl c s) < d := cod_lt hd _ fun i => (place_lt.mpr (s i).2).trans h
    obtain ⟨b', h1, h2⟩ := set_num (U := U) (X := {x | sn s x ∈ R}) hd h hd' hdd
      (Q := fun o => pr (cod (pl c s)) o ∈ T (lift c U) b)
      (Dt.mem (Fnc.pr hd (.const hs) (.proj 0 fun _ => rfl)) (.const hbd)) fun x => by
        rw [← pl_sn]; exact (rel_def hd hbd e).2 _
    have nX : Numb c U {x | sn s x ∈ R} := ⟨b', h1.trans l, h2⟩
    exact (m.ultra _ nX).imp (m.mem_D hδ nX).mpr (m.mem_D hδ (numb_compl hδ nX)).mpr
  amen := by
    rintro n R ⟨b, hb, e⟩
    obtain ⟨d0, d, h0, hd, h, hbd, h01, l⟩ := two_closed (c := c) hδ ![b] (by simpa using hb)
    obtain ⟨d', hdd, l', hd'⟩ := hδ.2 _ l
    have hb0 : b < d0 := hbd 0
    have q := (fnc_cod (n := n) hd (lift c U)).init
    obtain ⟨Q, hQ, eQ⟩ := m.section_def hδ h0 hd h h01 l
      (W := fun v o => pr (cod fun i => (v i).1) o ∈ T (lift c U) b)
      (Dt.mem (Fnc.pr hd q (.proj (Fin.last n) fun _ => rfl)) (.const (hb0.trans h01)))
    obtain ⟨b', h1, h2⟩ := rel_num (U := U) (R := {s | {x | sn s x ∈ R} ∈ m.D hδ}) hd (h.trans h01) hd' hdd hQ fun s => by
      have hs : cod (pl c s) < d0 := cod_lt h0 _ fun i => (place_lt.mpr (s i).2).trans h
      have k (x : Iio c) : x ∈ {x | sn s x ∈ R} ↔ pr (cod (pl c s)) (place x.1) ∈ T (lift c U) b := by
        rw [← pl_sn]; exact (rel_def hd (hb0.trans h01) e).2 _
      exact (eQ _ _ (fun o => pr (cod (pl c s)) o ∈ T (lift c U) b) k
        (Dt.mem (Fnc.pr h0 (.const hs) (.proj 0 fun _ => rfl)) (.const hb0)) k).symm
    exact ⟨b', h1.trans l', h2⟩
  press := by
    rintro n f ⟨b, hb, e⟩
    obtain ⟨d0, d, h0, hd, h, hbd, h01, l⟩ := two_closed (c := c) hδ ![b] (by simpa using hb)
    obtain ⟨d', hdd, l', hd'⟩ := hδ.2 _ l
    have hb0 : b < d0 := hbd 0
    have hb1 := hb0.trans h01
    have hc1 := h.trans h01
    -- the value y is taken at x in the section at s
    have val (s : Fin n → Iio c) (x : Iio c) (y : Ordinal.{u}) :
        pr (pr (cod (pl c s)) (place x.1)) y ∈ T (lift c U) b ↔ y = place (f (sn s x)).1 := by
      rw [e, ← pl_sn]
      constructor
      · rintro ⟨s', e'⟩
        obtain ⟨e1, e2⟩ := pr_inj e'
        rw [e2, ← pl_inj (cod_inj e1)]
      · rintro rfl; exact ⟨_, rfl⟩
    have q := (fnc_cod (n := n) hd (lift c U)).init.init
    obtain ⟨Q, hQ, eQ⟩ := m.section_def (n := n+1) hδ h0 hd h h01 l
      (W := fun v o => pr (pr (cod fun i => (Fin.init v i).1) o) (v (Fin.last n)).1 ∈ T (lift c U) b)
      (Dt.mem (Fnc.pr hd (Fnc.pr hd q (.proj (Fin.last (n+1)) fun _ => rfl))
        (.proj (Fin.last n).castSucc fun _ => rfl)) (.const hb1))
    obtain ⟨F, hF, eF⟩ := exists_least (N := lift c U) (n := n) hd
      (G := fun v y => y < place c ∧ ∃ l : y < d, Q (Fin.snoc v ⟨y, l⟩))
      (Dt.and (Dt.lt (.proj (Fin.last n) fun _ => rfl) (.const hc1)) (hQ.congr fun v => by
        have : (Fin.snoc (Fin.init v) (⟨(v (Fin.last n)).1, (v (Fin.last n)).2⟩ : Iio d) : Fin (n+1) → Iio d) = v :=
          Fin.snoc_init_self v
        exact ⟨fun ⟨_, k⟩ => this ▸ k, fun k => ⟨(v (Fin.last n)).2, this.symm ▸ k⟩⟩))
    have Ne : Nonempty (Iio c) := by
      by_contra no
      rw [not_nonempty_iff] at no
      refine m.empty ?_
      convert m.univ_mem hδ using 1
      ext o; simp only [im, mem_empty_iff_false, false_iff]
      rintro ⟨x, -⟩; exact no.elim x
    have pos : 0 < place c := lt_of_le_of_lt zero_le (place_lt.mpr Ne.some.2)
    have lt (v) : F v < place c := by
      by_cases ex : ∃ y < d, y < place c ∧ ∃ l : y < d, Q (Fin.snoc v ⟨y, l⟩)
      · exact ((eF v).1 ex).1.1
      · rw [(eF v).2 ex]; exact pos
    choose y hy using fun s : Fin n → Iio c => below (lt (em hc1 s))
    obtain ⟨b', h1, h2⟩ := fn_num (U := U) (f := fun s => (y s).1) hd hc1 hd' hdd hF fun s => (hy s).symm
    refine ⟨y, ⟨b', h1.trans l', h2⟩, fun s reg => ?_⟩
    have hs : cod (pl c s) < d0 := cod_lt h0 _ fun i => (place_lt.mpr (s i).2).trans h
    -- a constant value on a large set, as a statement of the level
    have big (z : Iio c) : Q (Fin.snoc (em hc1 s) ⟨place z.1, (place_lt.mpr z.2).trans hc1⟩) ↔
        {x | f (sn s x) = z} ∈ m.D hδ := by
      have k (x : Iio c) : x ∈ {x | f (sn s x) = z} ↔
          pr (pr (cod (pl c s)) (place x.1)) (place z.1) ∈ T (lift c U) b := by
        rw [val]
        exact ⟨fun k => by rw [← (k : _ = z)], fun k => Subtype.ext (place_inj k.symm)⟩
      refine eQ _ _ (fun o => pr (pr (cod (pl c s)) o) (place z.1) ∈ T (lift c U) b) (fun x => ?_)
        (Dt.mem (Fnc.pr h0 (Fnc.pr h0 (.const hs) (.proj 0 fun _ => rfl)) (.const ((place_lt.mpr z.2).trans h)))
          (.const hb0)) k
      rw [k, Fin.init_snoc, Fin.snoc_last]
      exact Iff.rfl
    -- the section of f is a function of one variable with a number
    have fs : NumF c U fun t : Fin 1 → Iio c => (f (sn s (t 0))).1 := by
      obtain ⟨G, hG, eG⟩ := fn_def h0 h hb0 e
      have hh (i : Fin (n+1)) : Fnc (lift c U) d0 1
          (Fin.snoc (α := fun _ => (Fin 1 → Iio d0) → Ordinal.{u}) (fun i _ => pl c s i) (fun v => (v 0).1) i) := by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last]; exact .proj 0 fun _ => rfl
        · rw [Fin.snoc_castSucc]; exact .const ((place_lt.mpr (s i).2).trans h)
      obtain ⟨a, k1, k2⟩ := fn_num (U := U) (f := fun t : Fin 1 → Iio c => (f (sn s (t 0))).1) h0 h hd h01
        (hG.sub hh) fun t => by
          rw [← eG]
          refine congrArg G (funext fun i => Subtype.ext ?_)
          refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [em, pl, sn]
      exact ⟨a, k1.trans l, k2⟩
    have nreg : Numb c U {x | f (sn s x) < x} := numb_reg hδ fs
    obtain ⟨z, hz⟩ := m.normal (fun t => f (sn s (t 0))) fs ((m.mem_D hδ nreg).mp reg)
    have nz : Numb c U {x | f (sn s x) = z} := numb_fiber hδ fs z
    have ex : ∃ y < d, y < place c ∧ ∃ l : y < d, Q (Fin.snoc (em hc1 s) ⟨y, l⟩) :=
      ⟨place z.1, (place_lt.mpr z.2).trans hc1, place_lt.mpr z.2, _, (big z).mpr ((m.mem_D hδ nz).mpr hz)⟩
    obtain ⟨-, l3, k3⟩ := ((eF (em hc1 s)).1 ex).1
    refine (big (y s)).mp ?_
    convert k3 using 3
    exact hy s

end Inner
end LogicUnity.CrossRepo.MainCoitPart
