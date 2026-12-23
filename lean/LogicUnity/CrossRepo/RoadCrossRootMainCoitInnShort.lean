import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnMeas
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevSame

/-!
# The levels of T over their own measure as a starting structure

`inner_iff`: `IsMeasure c U` holds iff the functions and relations with a number below δ and the class U form a structure
`Measured`. `innerShort`: with δ itself above it this is a structure `Short`, and it obeys `pairRule`.

`inner_initial`: of two such structures with well-ordered iterates, the shorter iterate along θ is an initial part of the longer
one. `inner_sets`: up to an ample E the sets of the iterate are those of L_E over the club filter.
`numb_level`: for an ample δ, "has a number below δ" is "is an element of L_δ[U]".

`ofNormal`: a normal measure on all subsets of Ω gives such a U.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel (Lev cls os)
open MainCoit (Stage clubs)
open SubtleOmega (NormalMeasure)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {U : Set (Set Ordinal.{u})}

theorem sn_one (x : Iio c) : sn Fin.elim0 x = fun _ : Fin 1 => x := by
  funext i
  obtain rfl : i = Fin.last 0 := Fin.ext (by omega)
  rfl

/-! ### The assumption is necessary -/

/-- **The assumption on U says exactly that there is a structure.** -/
theorem inner_iff (hδ : LimC (typeLT A)) : IsMeasure c U ↔ ∃ M : Measured (Iio c),
    (∀ n, M.fn n = {f | NumF c U fun s => (f s).1}) ∧ (∀ n, M.rel n = {R | NumR c U R}) ∧
      ∀ X, Numb c U X → (X ∈ M.D ↔ im c X ∈ U) := by
  constructor
  · intro m
    exact ⟨inner hδ m, fun _ => rfl, fun _ => rfl, fun X hX => m.mem_D hδ hX⟩
  · rintro ⟨M, hf, hR, hD⟩
    have hu := numb_univ (c := c) (U := U) hδ
    have he : Numb c U (∅ : Set (Iio c)) := compl_univ ▸ numb_compl hδ hu
    have sec (X : Set (Iio c)) (x : Iio c) : sn Fin.elim0 x ∈ {s : Fin 1 → Iio c | s 0 ∈ X} ↔ x ∈ X := Iff.rfl
    refine ⟨fun h => ?_, fun X Y hX hY h k => ?_, fun X hX => ?_, fun a => ?_, fun f fs h => ?_⟩
    · have : (∅ : Set (Iio c)) ∈ M.D := (hD _ he).mpr (by
        convert h using 1
        ext o; simp [im])
      exact M.neBot.ne (Filter.empty_mem_iff_bot.mp this)
    · exact (hD _ (numb_inter hδ hX hY)).mp (Filter.inter_mem ((hD X hX).mpr h) ((hD Y hY).mpr k))
    · have r : {s : Fin 1 → Iio c | s 0 ∈ X} ∈ M.rel 1 := by rw [hR]; exact numR_of_numb hδ hX
      exact (M.decide r Fin.elim0).imp (hD X hX).mp (hD _ (numb_compl hδ hX)).mp
    · exact (hD _ (numb_ioi hδ a)).mp (M.tail a)
    · have ff : f ∈ M.fn 1 := by rw [hf]; exact fs
      obtain ⟨g, -, k⟩ := M.press (n := 0) ff
      have k := k Fin.elim0
      simp only [sn_one] at k
      exact ⟨_, (hD _ (numb_fiber hδ fs _)).mp (k ((hD _ (numb_reg hδ fs)).mpr h))⟩

/-! ### The structure on δ -/

section Structure
variable (hδ : LimC (typeLT A)) (m : IsMeasure c U)
include hδ m

/-- Largeness in the structure is the predicate of the hierarchy. -/
theorem IsMeasure.large (b : A) :
    {x : Iio c | place x.1 ∈ T (lift c U) (place b)} ∈ m.D hδ ↔ T (lift c U) (place b) ∈ lift c U := by
  obtain ⟨d, d', hd, hd', h, hbd, hdd, l⟩ := two_closed (c := c) hδ ![place b] (Fin.forall_fin_one.mpr (typein_lt_type _ b))
  obtain ⟨b', h1, h2⟩ := set_num (U := U) (X := {x : Iio c | place x.1 ∈ T (lift c U) (place b)}) hd h hd' hdd
    (Q := fun o => o ∈ T (lift c U) (place b)) (Dt.mem (.proj 0 fun _ => rfl) (.const (hbd 0))) fun x => Iff.rfl
  rw [m.mem_D hδ ⟨b', h1.trans l, h2⟩]
  refine iff_of_eq (congrArg (· ∈ U) ?_)
  ext o
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨hx, place_lt.mpr x.2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨x, rfl⟩ := below h2
    exact ⟨x, h1, rfl⟩

/-- **The structure on δ.** Its functions Ωⁿ → A are those with a number below δ, and the set with the number b is T b. -/
def innerShort : Short (inner hδ m) A where
  inc x := x.1
  inc_strict _ _ h := h
  initial a x h := ⟨⟨a, lt_trans h x.2⟩, rfl⟩
  fn n := {f | NumF c U f}
  comp := by
    rintro n k f g ⟨b, hb, e⟩ hg
    choose a ha e' using hg
    obtain ⟨d, d', hd, hd', h, hbd, hdd, l⟩ := two_closed (c := c) hδ (Fin.snoc a b : Fin (k+1) → _)
      (fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hb, ha])
    obtain ⟨F, hF, eF⟩ := fn_def hd h (by simpa using hbd (Fin.last k)) e
    choose G hG eG using fun i => fn_def hd h (by simpa using hbd (Fin.castSucc i)) (e' i)
    obtain ⟨b', h1, h2⟩ := fn_num (U := U) (f := fun s => f fun k => g k s) hd h hd' hdd (hF.sub hG) fun s => by
      rw [← eF]
      exact congrArg F (funext fun i => Subtype.ext (eG i s))
    exact ⟨b', h1.trans l, h2⟩
  inc_fn h := h
  back := by
    rintro n f ⟨b, hb, e⟩
    obtain ⟨d, d', hd, hd', h, hbd, hdd, l⟩ := two_closed (c := c) hδ ![b] (by simpa using hb)
    obtain ⟨F, hF, eF⟩ := fn_def hd h (hbd 0) e
    obtain ⟨G, hG, eG⟩ := exists_least (N := lift c U) hd (G := fun v y => y = F v ∧ y < place c)
      ((Dt.eq (.proj (Fin.last n) fun _ => rfl) hF.init).and (Dt.lt (.proj (Fin.last n) fun _ => rfl) (.const h)))
    have pos : 0 < place c := by
      obtain ⟨x⟩ := (Filter.nonempty_of_neBot (inner hδ m).D)
      exact lt_of_le_of_lt zero_le (place_lt.mpr x.2)
    have lt (v) : G v < place c := by
      by_cases ex : ∃ y < d, y = F v ∧ y < place c
      · exact ((eG v).1 ex).1.2
      · rw [(eG v).2 ex]; exact pos
    choose g hg using fun s : Fin n → Iio c => below (lt (em h s))
    obtain ⟨b', h1, h2⟩ := fn_num (U := U) (f := fun s => (g s).1) hd h hd' hdd hG fun s => (hg s).symm
    refine ⟨g, ⟨b', h1.trans l, h2⟩, fun s x k => Subtype.ext (place_inj ?_)⟩
    have ex : ∃ y < d, y = F (em h s) ∧ y < place c :=
      ⟨place x.1, (place_lt.mpr x.2).trans h, by rw [eF, k], place_lt.mpr x.2⟩
    rw [hg, ((eG _).1 ex).1.1, eF, k]
  C a b := place a ∈ T (lift c U) (place b)
  lt := by
    rintro n f g ⟨b, hb, e⟩ ⟨a, ha, e'⟩
    obtain ⟨d, d', hd, hd', h, hbd, hdd, l⟩ := two_closed (c := c) hδ ![b, a] (by simp [Fin.forall_fin_two, hb, ha])
    obtain ⟨F, hF, eF⟩ := fn_def hd h (hbd 0) e
    obtain ⟨G, hG, eG⟩ := fn_def hd h (hbd 1) e'
    obtain ⟨b', h1, h2⟩ := rel_num (U := U) (R := {s | f s < g s}) hd h hd' hdd (Dt.lt hF hG) fun s => by
      rw [eF, eG, place_lt]; exact Iff.rfl
    exact ⟨b', h1.trans l, h2⟩
  mem := by
    rintro n f g ⟨b, hb, e⟩ ⟨a, ha, e'⟩
    obtain ⟨d, d', hd, hd', h, hbd, hdd, l⟩ := two_closed (c := c) hδ ![b, a] (by simp [Fin.forall_fin_two, hb, ha])
    obtain ⟨F, hF, eF⟩ := fn_def hd h (hbd 0) e
    obtain ⟨G, hG, eG⟩ := fn_def hd h (hbd 1) e'
    obtain ⟨b', h1, h2⟩ := rel_num (U := U) (R := {s | place (f s) ∈ T (lift c U) (place (g s))}) hd h hd' hdd
      (Dt.mem hF hG) fun s => by rw [eF, eG]; exact Iff.rfl
    exact ⟨b', h1.trans l, h2⟩
  witness := by
    intro n k φ hφ g hg j
    choose a ha e' using hg
    obtain ⟨d, d', hd, hd', h, hbd, hdd, l⟩ := two_closed (c := c) hδ a ha
    choose G hG eG using fun i => fn_def hd h (hbd i) (e' i)
    let C (a b : A) : Prop := place a ∈ T (lift c U) (place b)
    let P (b : A) : Prop := {x : Iio c | C x.1 b} ∈ (inner hδ m).D
    -- truth in A is truth in the level d
    have tr (w : Fin (k+1) → A) (w' : Fin (k+1) → Iio d) (e : ∀ i, place (w i) = (w' i).1) :
        Sat C P φ w ↔ SatBelow (In (lift c U)) (fun x => T (lift c U) x ∈ lift c U) d φ w' := by
      rw [bdd_below hφ]
      have := bdd_initial (e := fun a : A => place a) (fun _ _ h => place_lt.mpr h)
        (fun a b hb => (place_onto (A := A) (hb.trans (typein_lt_type _ _))).imp fun _ h => h.symm)
        (C := C) (P := P) (C' := In (lift c U)) (P' := fun x => T (lift c U) x ∈ lift c U)
        (fun _ _ => Iff.rfl) (fun b => m.large hδ b) hφ w
      refine this.trans (iff_of_eq (congrArg _ (funext e)))
    have hfun (i : Fin (k+1)) : Fnc (lift c U) d (n+1) (Fin.snoc (α := fun _ => (Fin (n+1) → Iio d) → Ordinal.{u})
        (fun i v => G i (Fin.init v)) (fun v => (v (Fin.last n)).1) i) := by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact .proj _ fun _ => rfl
      · rw [Fin.snoc_castSucc]; exact (hG i).init
    have sat : Dt (lift c U) d (k+1) fun w => SatBelow (In (lift c U)) (fun x => T (lift c U) x ∈ lift c U) d φ w :=
      Df.of φ
    let W (v : Fin n → Iio d) (y : Ordinal.{u}) : Prop := y < G j v ∧ ∃ l : y < d,
      SatBelow (In (lift c U)) (fun x => T (lift c U) x ∈ lift c U) d φ
        (Fin.snoc (fun i => ⟨G i v, (hG i).1 v⟩) ⟨y, l⟩)
    have hW : Dt (lift c U) d (n+1) fun v => W (Fin.init v) (v (Fin.last n)).1 := by
      refine (Dt.lt (.proj (Fin.last n) fun _ => rfl) (hG j).init).and ((sat.sub hfun).congr fun v => ?_)
      have e : (Fin.snoc (fun i => ⟨G i (Fin.init v), (hG i).1 _⟩) ⟨(v (Fin.last n)).1, (v (Fin.last n)).2⟩ :
          Fin (k+1) → Iio d) = fun i => ⟨_, (hfun i).1 v⟩ := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> exact Subtype.ext (by simp)
      rw [← e]
      exact ⟨fun ⟨_, q⟩ => q, fun q => ⟨_, q⟩⟩
    obtain ⟨F, hF, eF⟩ := exists_least (N := lift c U) hd hW
    choose f hf using fun s : Fin n → Iio c => place_onto (A := A) ((hF.1 (em h s)).trans (hdd.trans l))
    obtain ⟨b', h1, h2⟩ := fn_num (U := U) (f := f) hd h hd' hdd hF fun s => (hf s).symm
    refine ⟨f, ⟨b', h1.trans l, h2⟩, fun s a la sa => ?_⟩
    have wd (y : A) (ly : place y < d) (i : Fin (k+1)) : place ((Fin.snoc (fun i => g i s) y : Fin (k+1) → A) i) =
        ((Fin.snoc (fun i => ⟨G i (em h s), (hG i).1 _⟩) ⟨place y, ly⟩ : Fin (k+1) → Iio d) i).1 := by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp [eG]
    have la' : place a < G j (em h s) := by rw [eG]; exact place_lt.mpr la
    have ld : place a < d := la'.trans ((hG j).1 _)
    have ex : ∃ y < d, W (em h s) y := ⟨place a, ld, la', ld, (tr _ _ (wd a ld)).mp sa⟩
    obtain ⟨q1, q2, q3⟩ := ((eF _).1 ex).1
    constructor
    · rw [← place_lt, hf, ← eG]; exact q1
    · have lf : place (f s) < d := by rw [hf]; exact q2
      refine (tr _ _ (wd (f s) lf)).mpr ?_
      convert q3 using 3
      exact hf s

/-- **It obeys `pairRule`.** -/
theorem innerShort_obeys : Obeys (innerShort hδ m).C (innerShort hδ m).P pairRule := by
  intro b a
  change place a ∈ hier pairRule (lift c U) (place b) ↔ _
  rw [hier_eq]
  have sw (h : a < b) := sat_iso (belowIso b) (C := fun x y => (innerShort hδ m).C x.1 y.1)
    (P := fun x => (innerShort hδ m).P x.1) (C' := fun x y => x.1 ∈ hier pairRule (lift c U) y.1)
    (P' := fun x => hier pairRule (lift c U) x.1 ∈ lift c U) (fun _ _ => Iff.rfl) (fun x => m.large hδ x.1)
    1 pairRule fun _ => ⟨a, h⟩
  exact ⟨fun ⟨h, s⟩ => ⟨place_lt.mp h, (sw _).mpr s⟩, fun ⟨h, s⟩ => ⟨place_lt.mpr h, (sw h).mp s⟩⟩

/-- The structure has at most |δ| functions. -/
theorem inner_size {θ : Cardinal.{u}} (h : ℵ₀ < θ) (hA : #A < θ) : (inner hδ m).size < θ := by
  have key (x : Σ n, (inner hδ m).fn n) : ∃ a : A,
      T (lift c U) (place a) = {p | ∃ s, p = pr (cod (pl c s)) (place (x.2.1 s).1)} := by
    obtain ⟨b, hb, e⟩ := x.2.2
    obtain ⟨a, rfl⟩ := place_onto hb
    exact ⟨a, e⟩
  choose i hi using key
  have inj : Function.Injective fun x : Σ n, (inner hδ m).fn n => (x.1, i x) := by
    rintro ⟨n, f, hf⟩ ⟨n', f', hf'⟩ e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    have k := (hi ⟨n, f, hf⟩).symm.trans ((congrArg (fun a => T (lift c U) (place a)) e).trans (hi ⟨n, f', hf'⟩))
    have : f = f' := by
      funext s
      have : pr (cod (pl c s)) (place (f s).1) ∈ {p | ∃ s, p = pr (cod (pl c s)) (place (f' s).1)} := by
        rw [← k]; exact ⟨s, rfl⟩
      obtain ⟨s', e'⟩ := this
      obtain ⟨e1, e2⟩ := pr_inj e'
      obtain rfl := pl_inj (cod_inj e1)
      exact Subtype.ext (place_inj e2)
    subst this; rfl
  have := Cardinal.mk_le_of_injective inj
  simp only [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0] at this
  refine lt_of_le_of_lt this (Cardinal.mul_lt_of_lt h.le h hA)

/-- The iterates are well-ordered if countably many large sets always have a common element. -/
theorem inner_wellFounded {I : Type u} [LinearOrder I] [WellFoundedLT I] (hc : Common (m.D hδ)) :
    WellFoundedLT ((innerShort hδ m).Iter I) := (innerShort hδ m).wellFounded hc

/-- **The sets of the iterate**, up to an ample E. -/
theorem inner_sets {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ)
    [WellFoundedLT ((innerShort hδ m).Iter (Stage θ))] {E : Ordinal.{u}} (hE : Ample E)
    (len : E ≤ typeLT ((innerShort hδ m).Iter (Stage θ))) (X : Set Ordinal.{u}) :
    (∃ q : (innerShort hδ m).Iter (Stage θ), place q < E ∧ place '' {p | (innerShort hδ m).C' p q} = X) ↔
      ∃ b < E, X ⊆ Iio b ∧ os b X ∈ Lev (cls (clubs θ)) E :=
  (innerShort hδ m).iterate_sets r h (inner_size hδ m h hA) (innerShort_obeys hδ m) hE len X

end Structure

/-- **For an ample δ the sets with a number below δ are the subsets of κ in L_δ[U].** -/
theorem numb_level (hδ : Ample (typeLT A)) (X : Set (Iio c)) :
    Numb c U X ↔ os (place c) (im c X) ∈ Lev (cls (lift c U)) (typeLT A) := by
  have cut {b b' : Ordinal.{u}} {Y : Set Ordinal.{u}} (h : Y ⊆ Iio b) (h' : Y ⊆ Iio b') : os b Y = os b' Y := by
    ext z
    rw [Rel.mem_os, Rel.mem_os]
    exact exists_congr fun a => ⟨fun ⟨_, k, e⟩ => ⟨h' k, k, e⟩, fun ⟨_, k, e⟩ => ⟨h k, k, e⟩⟩
  refine (same_sets hδ (im c X)).trans ⟨fun ⟨b, _, sub, k⟩ => ?_, fun k => ⟨_, typein_lt_type _ c, im_sub X, k⟩⟩
  rw [cut (im_sub X) sub]; exact k

/-! ### Two structures -/

section Two
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {U' : Set (Set Ordinal.{u})}

/-- **The shorter iterate is an initial part of the longer one.** δ and δ' are closed limits of closed ordinals, U and U' are
measures for the sets of their own hierarchies, on κ < δ and κ' < δ'. θ is regular, uncountable and larger than |δ| and |δ'|.
Both iterates along θ are well-ordered. -/
theorem inner_initial (hδ : LimC (typeLT A)) (m : IsMeasure c U) (hδ' : LimC (typeLT B)) (m' : IsMeasure c' U')
    {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) (hB : #B < θ)
    [WellFoundedLT ((innerShort hδ m).Iter (Stage θ))] [WellFoundedLT ((innerShort hδ' m').Iter (Stage θ))] :
    (∃ e : InitialSeg ((· < ·) : (innerShort hδ m).Iter (Stage θ) → (innerShort hδ m).Iter (Stage θ) → Prop)
        ((· < ·) : (innerShort hδ' m').Iter (Stage θ) → (innerShort hδ' m').Iter (Stage θ) → Prop),
      (∀ p q, (innerShort hδ m).C' p q ↔ (innerShort hδ' m').C' (e p) (e q)) ∧
        ∀ q, (innerShort hδ m).P' q ↔ (innerShort hδ' m').P' (e q)) ∨
    ∃ e : InitialSeg ((· < ·) : (innerShort hδ' m').Iter (Stage θ) → (innerShort hδ' m').Iter (Stage θ) → Prop)
        ((· < ·) : (innerShort hδ m).Iter (Stage θ) → (innerShort hδ m).Iter (Stage θ) → Prop),
      (∀ p q, (innerShort hδ' m').C' p q ↔ (innerShort hδ m).C' (e p) (e q)) ∧
        ∀ q, (innerShort hδ' m').P' q ↔ (innerShort hδ m).P' (e q) :=
  (innerShort hδ m).initial_or (innerShort hδ' m') r h (inner_size hδ m h hA) (inner_size hδ' m' h hB)
    (innerShort_obeys hδ m) (innerShort_obeys hδ' m')

end Two

/-! ### From a normal measure on all subsets -/

section Normal
variable (W : NormalMeasure (Iio c))

/-- The class of the sets in W, as sets of ordinals. -/
def ofW : Set (Set Ordinal.{u}) := {Y | ∃ X ∈ W.U, Y = im c X}

theorem mem_ofW {X : Set (Iio c)} : im c X ∈ ofW W ↔ X ∈ W.U :=
  ⟨fun ⟨_, h, e⟩ => im_inj e ▸ h, fun h => ⟨X, h, rfl⟩⟩

/-- **A normal measure on all subsets is a measure for the sets of its own hierarchy**, for every δ. -/
theorem ofNormal : IsMeasure c (ofW W) where
  empty h := by
    have : im c (∅ : Set (Iio c)) = ∅ := by ext o; simp [im]
    rw [← this, mem_ofW] at h
    exact W.U.empty_notMem h
  inter X Y _ _ h k := (mem_ofW W).mpr (Filter.inter_mem ((mem_ofW W).mp h) ((mem_ofW W).mp k))
  ultra X _ := (W.U.mem_or_compl_mem X).imp (mem_ofW W).mpr (mem_ofW W).mpr
  tail a := (mem_ofW W).mpr (W.tail a)
  normal f _ h := by
    obtain ⟨g, -, k⟩ := (allSets W).press (n := 0) (f := f) trivial
    have k := k Fin.elim0
    simp only [sn_one] at k
    exact ⟨_, (mem_ofW W).mpr (k ((mem_ofW W).mp h))⟩

theorem ofNormal_common (hδ : LimC (typeLT A)) : Common ((ofNormal W).D hδ) := by
  intro H hH
  refine allSets_common W H fun n => ?_
  obtain ⟨Y, h1, -, h3⟩ := hH n
  exact Filter.mem_of_superset (f := (W.U : Filter (Iio c))) ((mem_ofW W).mp h3) h1

/-- The iterates of L_δ[W] are well-ordered. -/
instance ofNormal_wellFounded (hδ : LimC (typeLT A)) {I : Type u} [LinearOrder I] [WellFoundedLT I] :
    WellFoundedLT ((innerShort hδ (ofNormal W)).Iter I) := inner_wellFounded hδ _ (ofNormal_common W hδ)

end Normal
end LogicUnity.CrossRepo.MainCoitPart
