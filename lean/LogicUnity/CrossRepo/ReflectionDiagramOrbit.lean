import LogicUnity.CrossRepo.ReflectionForestOrbit
import LogicUnity.CrossRepo.ReflectionDiagramInterpolation
import LogicUnity.CrossRepo.ReflectionFiniteSuffix
import LogicUnity.CrossRepo.ReflectionConverse

/-! Finite elementary orbits of the canonical relational diagrams.
No membership language or forcing is used in this reduction. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

open FirstOrder FirstOrder.Language
open Clipping ReflectionCompletion ReflectionCompletion.SuffixTransport
open LogicUnity.TrackA.Raw RawBLPWellFormed RawMacroLeaves

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

private def castTarget {R : Data Ω} {e c d : Ω} {high : Bool}
    (f : Map R e c high) (h : c = d) : Map R e d high := h ▸ f

omit [WellFoundedLT Ω] in
@[simp] private theorem castTarget_val {R : Data Ω} {e c d : Ω} {high : Bool}
    (f : Map R e c high) (h : c = d) (x : Point e) :
    ((castTarget f h).fn x).val = (f.fn x).val := by
  cases h
  rfl

private noncomputable def identity (R : Data Ω) (c : Ω) (high : Bool) : Map R c c high :=
  @ElementaryEmbedding.refl DiagramLanguage.language (Point c)
    (DiagramLanguage.structureOf (view R c high))

private noncomputable def compose {R : Data Ω} {e c d : Ω} {high : Bool}
    (g : Map R c d high) (f : Map R e c high) : Map R e d high :=
  @ElementaryEmbedding.comp DiagramLanguage.language _ _ _
    (DiagramLanguage.structureOf (view R e high))
    (DiagramLanguage.structureOf (view R c high))
    (DiagramLanguage.structureOf (view R d high)) g f

private noncomputable def remask {R : Data Ω} {e c : Ω} (f : Map R e c true)
    (cap : (f.fn ⟨e,le_rfl⟩).val = c) (high : Bool) : Map R e c high :=
  castTarget (restrictView f ⟨e,le_rfl⟩ high) cap

omit [WellFoundedLT Ω] in
@[simp] private theorem remask_val {R : Data Ω} {e c : Ω} (f : Map R e c true)
    (cap : (f.fn ⟨e,le_rfl⟩).val = c) (high : Bool) (x : Point e) :
    ((remask f cap high).fn x).val = (f.fn x).val := by
  rw [remask,castTarget_val,restrictView_apply]
  rfl

/-- Shift the portion of the chart from a through r by d, with the
source cap r included. All points below the first pin are fixed. -/
structure Strip (X : ℕ → Ω) (a d r : ℕ) (high : Bool) where
  map : Map Fact (X r) (X (r+d)) high
  fixed : ∀ x : Point (X r), x.val < X a → (map.fn x).val = x.val
  moves : ∀ i, a ≤ i → ∀ h : X i ≤ X r, i ≤ r →
    (map.fn ⟨X i,h⟩).val = X (i+d)
  cap : (map.fn ⟨X r,le_rfl⟩).val = X (r+d)

/-- The finite part of one elementary orbit, including the extra
ceiling beyond the largest raw name. -/
structure FiniteOrbit (X : ℕ → Ω) (B : ℕ) where
  e : Ω
  c : Ω
  map : Map Fact e c true
  ordered : ∀ i j, i < j → j ≤ B+1 → X i < X j
  bounded : ∀ i ≤ B, X i < e
  fixed : ∀ x : Point e, x.val < X 0 → (map.fn x).val = x.val
  moves : ∀ i, i ≤ B → ∀ h : X i ≤ e, (map.fn ⟨X i,h⟩).val = X (i+1)

private noncomputable def rootStep {X : ℕ → Ω} {B : ℕ} (O : FiniteOrbit X B)
    {r : ℕ} (hr : r ≤ B) : Strip X 0 1 r true := by
  let t : Point O.e := ⟨X r,(O.bounded r (by omega)).le⟩
  have eq : (O.map.fn t).val = X (r+1) := O.moves r hr t.prop
  refine ⟨castTarget (restrictView O.map t true) eq,?_,?_,?_⟩
  · intro x hx
    rw [castTarget_val,restrictView_apply]
    exact O.fixed _ hx
  · intro i _ cont ir
    rw [castTarget_val,restrictView_apply]
    exact O.moves i (ir.trans hr) _
  · exact (castTarget_val ..).trans (restrictView_apply ..) |>.trans eq

private noncomputable def rootStrip {X : ℕ → Ω} {B : ℕ} (O : FiniteOrbit X B)
    (r d : ℕ) (h : r+d ≤ B+1) : Strip X 0 d r true := by
  induction d with
  | zero =>
    exact ⟨identity Fact (X r) true,fun _ _ => rfl,fun _ _ _ _ => rfl,rfl⟩
  | succ d ih =>
    have f := ih (by omega)
    let g := rootStep O (r := r+d) (by omega)
    let comp := compose g.map f.map
    have eq : X ((r+d)+1) = X (r+(d+1)) := rfl
    refine ⟨castTarget comp eq,?_,?_,?_⟩
    · intro x hx
      rw [castTarget_val]
      change (g.map.fn (f.map.fn x)).val = x.val
      rw [g.fixed _ (by simpa [f.fixed x hx] using hx), f.fixed x hx]
    · intro i _ hi ir
      rw [castTarget_val]
      change (g.map.fn (f.map.fn ⟨X i,hi⟩)).val = X (i+(d+1))
      obtain ep := f.moves i (Nat.zero_le i) hi ir
      have eqx : f.map.fn ⟨X i,hi⟩ = ⟨X (i+d),ep ▸ (f.map.fn ⟨X i,hi⟩).prop⟩ :=
        Subtype.ext ep
      rw [eqx]
      exact g.moves _ (Nat.zero_le _) _ (by omega)
    · rw [castTarget_val]
      change (g.map.fn (f.map.fn ⟨X r,le_rfl⟩)).val = X (r+(d+1))
      have cap : f.map.fn ⟨X r,le_rfl⟩ = ⟨X (r+d),le_rfl⟩ := Subtype.ext f.cap
      rw [cap]
      exact g.cap

private abbrev interval (X : ℕ → Ω) (a n : ℕ) : List Ω :=
  (List.range' a (n+1)).map X

omit [LinearOrder Ω] [WellFoundedLT Ω] in
private theorem interval_len (X : ℕ → Ω) (a n : ℕ) :
    (interval X a n).length = n+1 := by simp

omit [LinearOrder Ω] [WellFoundedLT Ω] in
private theorem interval_get {X : ℕ → Ω} {a n i : ℕ} (hi : i < n+1) :
    (interval X a n)[i]? = some (X (a+i)) := by
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp

omit [LinearOrder Ω] [WellFoundedLT Ω] in
private theorem interval_end (X : ℕ → Ω) (a n : ℕ) :
    (interval X a n).getLast? = some (X (a+n)) := by
  rw [List.getLast?_eq_getElem?, interval_len, show n + 1 - 1 = n by omega]
  exact interval_get (by omega)

private theorem interval_fact_ordered {X : ℕ → Ω} {B : ℕ}
    (ordered : ∀ i j, i < j → j ≤ B+1 → X i < X j)
    {a n l : ℕ} (pos : 0 < l) (fit : l < n+1) (len : 3 ≤ n+1) (bd : a+n ≤ B+1)
    (G : Strip X a l (a+n-l) true) : Fact (interval X a n) l := by
  have eidx : a+(n-l) = a+n-l := by omega
  have idx : a+(n-l) < a+n := by omega
  have ceq : X ((a+n-l)+l) = X (a+n) := by congr 1; omega
  let f := remask (castTarget G.map ceq)
    ((castTarget_val ..).trans (G.cap.trans ceq)) (l != 1)
  have f_eq (p : Point (X (a+n-l))) : (f.fn p).val = (G.map.fn p).val := by
    simp [f]
  apply (fact_iff_candidate (interval_end X a n)).2
  refine ⟨⟨?_,pos,by simpa using fit⟩,by simpa using len,X a,X (a+n-l),?_,?_,
    ordered _ _ (by omega) bd, f,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    have ji : j < n+1 := by simpa using hj
    simp only [interval, List.getElem_map, List.getElem_range', Nat.one_mul]
    exact ordered _ _ (by omega) (by omega)
  · rw [List.head?_eq_getElem?]
    simp
  · simp only [interval_len]
    rw [show n+1-1-l = n-l by omega, interval_get (by omega), eidx]
  · refine ⟨?_,?_,?_⟩
    · intro p hp
      change (f.fn p).val = p.val
      rw [f_eq]
      exact G.fixed p hp
    · intro i p q hp hq
      have ip : i < n+1 := by simpa using (List.getElem?_eq_some_iff.mp hp).1
      have iq : i+l < n+1 := by simpa using (List.getElem?_eq_some_iff.mp hq).1
      have pe := Option.some.inj ((interval_get ip).symm.trans hp)
      have qe := Option.some.inj ((interval_get iq).symm.trans hq)
      change (f.fn p).val = q
      rw [f_eq,← qe]
      have same : p = ⟨X (a+i),pe ▸ p.prop⟩ := Subtype.ext pe.symm
      rw [same, G.moves _ (by omega) _ (by omega)]
      congr 1
      omega
    · change (f.fn ⟨X (a+n-l),le_rfl⟩).val = X (a+n)
      rw [f_eq, G.cap, ceq]

private theorem interval_fact {X : ℕ → Ω} {B : ℕ} (O : FiniteOrbit X B)
    {a n l : ℕ} (pos : 0 < l) (fit : l < n+1) (len : 3 ≤ n+1) (bd : a+n ≤ B+1)
    (G : Strip X a l (a+n-l) true) : Fact (interval X a n) l :=
  interval_fact_ordered O.ordered pos fit len bd G

private theorem carry_rows {e c : Ω} {high : Bool}
    (f : Map Fact e c high) (X : ℕ → Ω) (g : ℕ → ℕ)
    (xs : List ℕ) (l : ℕ) (inCut : ∀ i ∈ xs, X i < e)
    (move : ∀ i (hi : i ∈ xs), (f.fn ⟨X i,(inCut i hi).le⟩).val = X (g i))
    (known : Fact (xs.map X) l) : Fact ((xs.map g).map X) l := by
  let points : List (Point e) := xs.attach.map
    (fun i => ⟨X i.val,(inCut _ i.prop).le⟩)
  have rootEq : points.map Subtype.val = xs.map X := by
    simp only [points,List.map_map]
    change xs.attach.map (X ∘ Subtype.val) = xs.map X
    rw [← List.map_map, List.attach_map_subtype_val]
  have old : view Fact e high points l := by
    refine ⟨by rwa [rootEq],Or.inl ?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact inCut _ i.prop
  have image := (DiagramLanguage.map_row_iff (view Fact e high) (view Fact c high) f points l).2 old
  have act := image.1
  change Fact ((points.map f.fn).map Subtype.val) l at act
  have eq : ((points.map f.fn).map Subtype.val) = (xs.map g).map X := by
    simp only [points,List.map_map]
    calc
      _ = xs.attach.map ((X ∘ g) ∘ Subtype.val) := by
        apply List.map_congr_left
        intro i hi
        exact move i.val i.prop
      _ = _ := by rw [← List.map_map, List.attach_map_subtype_val]
  rwa [eq] at act

private theorem strip_of_range {X : ℕ → Ω}
    {a n l : ℕ} (fit : l < n+1) (h : Fact (interval X a n) l) :
    Nonempty (Strip X a l (a+n-l) (l != 1)) := by
  obtain ⟨_,_,u,e,hfirst,he,ec,f,pins⟩ := (fact_iff_candidate (interval_end X a n)).1 h
  have ueq : u = X a := by
    rw [List.head?_eq_getElem?] at hfirst
    exact Option.some.inj (hfirst.symm.trans (by simp))
  have eeq : e = X (a+n-l) := by
    rw [interval_len] at he
    rw [show n+1-1-l = n-l by omega, interval_get (by omega)] at he
    exact (Option.some.inj he).symm.trans (congrArg X (by omega))
  subst u
  subst e
  have ceq : X (a+n) = X ((a+n-l)+l) := by congr 1; omega
  let f' : Map Fact (X (a+n-l)) (X (a+n)) (l != 1) := f
  have pin : Pins f'.fn (X a) (interval X a n) l := pins
  let g : Map Fact (X (a+n-l)) (X ((a+n-l)+l)) (l != 1) := castTarget f' ceq
  refine ⟨⟨g,(fun x hx => (castTarget_val f' ceq x).trans (pin.fixed x hx)),?_,?_⟩⟩
  · intro i ai hi ir
    have j : i-a < n+1 := by omega
    have jl : i-a+l < n+1 := by omega
    have eq₀ := interval_get (X := X) (a := a) j
    have eq₁ := interval_get (X := X) (a := a) jl
    rw [show a+(i-a) = i by omega] at eq₀
    rw [show a+(i-a+l) = i+l by omega] at eq₁
    rw [castTarget_val]
    exact pin.row (i-a) ⟨X i,hi⟩ _ eq₀ eq₁
  · rw [castTarget_val,pin.cap,ceq]

private theorem translate_range {X : ℕ → Ω} {B : ℕ} (O : FiniteOrbit X B)
    (n l : ℕ) : ∀ a, a+n ≤ B+1 → Fact (interval X 0 n) l → Fact (interval X a n) l := by
  intro a
  induction a with
  | zero => exact fun _ f => f
  | succ a ih =>
    intro bd initial
    have old := ih (by omega) initial
    let xs := List.range' a (n+1)
    have maxidx (i : ℕ) (hi : i ∈ xs) : i ≤ B := by
      obtain ⟨j,hj,eq⟩ := List.mem_range'.mp hi
      omega
    have out := carry_rows O.map X (fun i => i+1) xs l
      (fun i hi => O.bounded i (by have := maxidx i hi; omega))
      (fun i hi => O.moves i (maxidx i hi) _) old
    have eq : xs.map (fun i => i+1) = List.range' (a+1) (n+1) := by
      apply List.ext_getElem
      · simp [xs]
      · intro i hi hj
        simp only [xs,List.getElem_map,List.getElem_range',Nat.one_mul]
        omega
    rwa [eq] at out

private theorem range_from_orbit {X : ℕ → Ω} {B : ℕ} (O : FiniteOrbit X B)
    {a n l : ℕ} (pos : 0 < l) (fit : l < n+1) (len : 3 ≤ n+1) (bd : a+n ≤ B+1) :
    Fact (interval X a n) l := by
  have G := rootStrip O (n-l) l (by omega)
  have start : Fact (interval X 0 n) l :=
    interval_fact O pos fit len (by omega) (by simpa using G)
  exact translate_range O n l a bd start

theorem suffix_from_orbit {X : ℕ → Ω} {B : ℕ} (O : FiniteOrbit X B)
    (xs : List ℕ) (l a d : ℕ) (dp : 0 < d)
    (bounded : ∀ y ∈ xs.map (push a d), y ≤ B)
    (old : Fact (xs.map X) l) : Fact ((xs.map (push a d)).map X) l := by
  classical
  have ne : xs ≠ [] := by
    intro eq
    subst xs
    have h := (fact_shape old).2
    simp at h
  have tn : xs.toFinset.Nonempty := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil xs ne
    exact ⟨i,List.mem_toFinset.mpr hi⟩
  let R := xs.toFinset.max' tn
  have inR : R ∈ xs := List.mem_toFinset.mp (Finset.max'_mem _ _)
  have leR (i : ℕ) (hi : i ∈ xs) : i ≤ R := Finset.le_max' _ _ (List.mem_toFinset.mpr hi)
  by_cases ar : a ≤ R
  · have bd := bounded (R+d) ((List.mem_map.mpr ⟨R,inR,if_neg (not_lt.mpr ar)⟩) :
        R+d ∈ xs.map (push a d))
    let n := R+d+1-a
    have nBound : a+n = R+d+1 := by dsimp [n]; omega
    have f : Fact (interval X a n) d :=
      range_from_orbit O dp (by dsimp [n]; omega) (by dsimp [n]; omega) (by omega)
    obtain ⟨G⟩ := strip_of_range (by dsimp [n]; omega) f
    have re : a+n-d = R+1 := by omega
    rw [re] at G
    apply carry_rows G.map X (push a d) xs l (fun i hi =>
      O.ordered _ _ (by have := leR i hi; omega) (by omega)) _ old
    intro i hi
    by_cases ia : i < a
    · simp only [push,if_pos ia]
      exact G.fixed _ (O.ordered _ _ ia (by omega))
    · simp only [push,if_neg ia]
      exact G.moves _ (by omega) _ (by have := leR i hi; omega)
  · rwa [map_push_below (fun i hi => by have := leR i hi; omega)]

/-- A bounded full ordinal-diagram orbit realizes all rows of its seed. -/
theorem cert_of_finite_orbit {X : ℕ → Ω} {P : Pat} (v : Valid P)
    (O : FiniteOrbit X (P.length+1)) : Cert system P X := by
  refine ⟨fun _ j lt hj => O.ordered _ j lt (by omega),?_⟩
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
  have row := v.rows i hi
  let B := P.length+1
  let F := fun (xs : List ℕ) (l : ℕ) => xs.length < 3 ∨ Fact (xs.map X) l
  have ranged : ∀ a n l, a+n ≤ B → 0 < l → l < n+1 → F (List.range' a (n+1)) l := by
    intro a n l bd pos fit
    by_cases h : n+1 < 3
    · exact Or.inl (by simpa using h)
    · exact Or.inr (range_from_orbit O pos fit (by omega) (by omega))
  have shift : ∀ xs l a d, 0 < d → (∀ y ∈ xs.map (push a d), y ≤ B) →
      F xs l → F (xs.map (push a d)) l := by
    intro xs l a d dp bound hx
    rcases hx with small | old
    · exact Or.inl (by simpa using small)
    · exact Or.inr (suffix_from_orbit O xs l a d dp bound old)
  have rb (x : ℕ) (hx : x ∈ P[i].1) : x ≤ B := by
    have := row.entry_le hx
    dsimp [B]
    omega
  have result := all_lists_bounded B F ranged shift row.increasing rb row.step_pos (by
    have := row.step_fits
    omega)
  exact result.resolve_left (by have := row.nontrivial; have := row.step_pos; omega)

theorem ranked_of_finite_orbit {X : ℕ → Ω} {P : Pat} (v : Valid P)
    (O : FiniteOrbit X (P.length+1)) : Ranked P :=
  ranked_of_imageCert imageSystem v (cert_of_finite_orbit v O)

/-- Each input length can use its own ordinal carrier and its own
elementary map. No coherent infinite orbit is needed. -/
theorem general_i1_of_diagram_orbits
    (supply : ∀ B : ℕ, ∃ κ : Ordinal.{0}, ∃ X : ℕ → Set.Iio κ, Nonempty (FiniteOrbit X B)) :
    ∀ P : Pat, Valid P → Ranked P := by
  intro P v
  obtain ⟨κ,X,⟨O⟩⟩ := supply (P.length+1)
  exact ranked_of_finite_orbit (Ω := Set.Iio κ) v O

/-- An explicit small target: one canonical diagram map moving the
named orbit through index seven suffices for the full two-leaf tape. -/
theorem full_twoLeaf_of_finite_orbit {X : ℕ → Ω} (O : FiniteOrbit X 6) :
    Cert system ReflectionCertificates.Converse.twoLeaf X := by
  apply cert_of_finite_orbit ReflectionCertificates.Converse.twoLeaf_valid
  exact O


/-- The chart alternates actual names at even indices and spare ceilings
at odd indices. The map advances by two chart entries. -/
structure TwoStrideOrbit (Z : ℕ → Ω) (L : ℕ) where
  e : Ω
  c : Ω
  map : Map Fact e c true
  ordered : ∀ i j, i < j → j ≤ 2*L+3 → Z i < Z j
  bounded : ∀ i ≤ 2*L+1, Z i < e
  fixed : ∀ x : Point e, x.val < Z 0 → (map.fn x).val = x.val
  moves : ∀ i, i ≤ 2*L+1 → ∀ h : Z i ≤ e, (map.fn ⟨Z i,h⟩).val = Z (i+2)

namespace TwoStrideOrbit

variable {Z : ℕ → Ω} {L : ℕ} (O : TwoStrideOrbit Z L)

private noncomputable def evenOrbit : FiniteOrbit (fun i => Z (2*i)) L where
  e := O.e
  c := O.c
  map := O.map
  ordered := by
    intro i j ij jb
    exact O.ordered _ _ (by omega) (by omega)
  bounded := fun i hi => O.bounded _ (by omega)
  fixed := fun x hx => O.fixed x hx
  moves := by
    intro i hi h
    simpa only [Nat.mul_add, Nat.mul_one] using O.moves (2*i) (by omega) h

private noncomputable def step {r : ℕ} (hr : r ≤ 2*L+1) : Strip Z 0 2 r true := by
  let t : Point O.e := ⟨Z r,(O.bounded r hr).le⟩
  have eq : (O.map.fn t).val = Z (r+2) := O.moves r hr t.prop
  refine ⟨castTarget (restrictView O.map t true) eq,?_,?_,?_⟩
  · intro x hx
    rw [castTarget_val,restrictView_apply]
    exact O.fixed _ hx
  · intro i _ cont ir
    rw [castTarget_val,restrictView_apply]
    exact O.moves i (ir.trans hr) _
  · exact (castTarget_val ..).trans (restrictView_apply ..) |>.trans eq

private noncomputable def root {r : ℕ} (d : ℕ) (h : r+2*d ≤ 2*L+3) :
    Strip Z 0 (2*d) r true := by
  induction d with
  | zero =>
    exact ⟨identity Fact (Z r) true,fun _ _ => rfl,fun _ _ _ _ => rfl,rfl⟩
  | succ d ih =>
    let f := ih (by omega)
    let g := O.step (r := r+2*d) (by omega)
    let comp := compose g.map f.map
    have eq : Z ((r+2*d)+2) = Z (r+2*(d+1)) := by congr 1
    refine ⟨castTarget comp eq,?_,?_,?_⟩
    · intro x hx
      rw [castTarget_val]
      change (g.map.fn (f.map.fn x)).val = x.val
      rw [g.fixed _ (by simpa [f.fixed x hx] using hx), f.fixed x hx]
    · intro i _ hi ir
      rw [castTarget_val]
      change (g.map.fn (f.map.fn ⟨Z i,hi⟩)).val = Z (i+2*(d+1))
      have ep := f.moves i (Nat.zero_le i) hi ir
      have eqx : f.map.fn ⟨Z i,hi⟩ = ⟨Z (i+2*d),ep ▸ (f.map.fn ⟨Z i,hi⟩).prop⟩ :=
        Subtype.ext ep
      rw [eqx,g.moves _ (Nat.zero_le _) _ (by omega)]
      congr 1
    · rw [castTarget_val]
      change (g.map.fn (f.map.fn ⟨Z r,le_rfl⟩)).val = Z (r+2*(d+1))
      have cap : f.map.fn ⟨Z r,le_rfl⟩ = ⟨Z (r+2*d),le_rfl⟩ := Subtype.ext f.cap
      rw [cap,g.cap,eq]

include O

/-- Move a whole interval by an even number of chart entries, retaining
the same raw step. The last output can be above the map's source cap. -/
private theorem translate (n l : ℕ) : ∀ a, 2*a+n ≤ 2*L+3 →
    Fact (interval Z 0 n) l → Fact (interval Z (2*a) n) l := by
  intro a
  induction a with
  | zero => exact fun _ f => f
  | succ a ih =>
    intro bd initial
    have old := ih (by omega) initial
    let xs := List.range' (2*a) (n+1)
    have maxidx (i : ℕ) (hi : i ∈ xs) : i ≤ 2*L+1 := by
      obtain ⟨j,hj,eq⟩ := List.mem_range'.mp hi
      omega
    have out := carry_rows O.map Z (fun i => i+2) xs l
      (fun i hi => O.bounded i (maxidx i hi))
      (fun i hi => O.moves i (maxidx i hi) _) old
    have eq : xs.map (fun i => i+2) = List.range' (2*(a+1)) (n+1) := by
      apply List.ext_getElem
      · simp [xs]
      · intro i _ _
        simp only [xs,List.getElem_map,List.getElem_range',Nat.one_mul]
        omega
    rwa [eq] at out

private theorem rangeTwo {a n d : ℕ} (pos : 0 < d) (fit : 2*d < n+1)
    (len : 3 ≤ n+1) (bd : 2*a+n ≤ 2*L+3) : Fact (interval Z (2*a) n) (2*d) := by
  let G := O.root (r := n-2*d) d (by omega)
  have init : Fact (interval Z 0 n) (2*d) :=
    interval_fact_ordered (B := 2*L+2) O.ordered (by omega) fit len (by omega)
      (by simpa using G)
  exact O.translate n (2*d) a bd init

/-- A cap at 2R+1 exposes every row on the even names through 2R.
In particular the transported fact may be higher-step and end at the
last even name 2L+2. -/
theorem suffix (xs : List ℕ) (l a d : ℕ) (dp : 0 < d)
    (bounded : ∀ y ∈ xs.map (push a d), y ≤ L+1)
    (old : Fact (xs.map (fun i => Z (2*i))) l) :
    Fact ((xs.map (push a d)).map (fun i => Z (2*i))) l := by
  classical
  have ne : xs ≠ [] := by
    intro eq
    have h := (fact_shape old).2
    simp [eq] at h
  have tn : xs.toFinset.Nonempty := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil xs ne
    exact ⟨i,List.mem_toFinset.mpr hi⟩
  let R := xs.toFinset.max' tn
  have inR : R ∈ xs := List.mem_toFinset.mp (Finset.max'_mem _ _)
  have leR (i : ℕ) (hi : i ∈ xs) : i ≤ R := Finset.le_max' _ _ (List.mem_toFinset.mpr hi)
  by_cases ar : a ≤ R
  · have bd := bounded (R+d) (List.mem_map.mpr ⟨R,inR,if_neg (not_lt.mpr ar)⟩)
    let n := 2*(R+d-a)+1
    have f : Fact (interval Z (2*a) n) (2*d) :=
      O.rangeTwo dp (by dsimp [n]; omega) (by dsimp [n]; omega) (by dsimp [n]; omega)
    obtain ⟨G⟩ := strip_of_range (by dsimp [n]; omega) f
    have capIndex : 2*a+n-2*d = 2*R+1 := by dsimp [n]; omega
    rw [capIndex] at G
    let ys := xs.map (fun i => 2*i)
    let k (j : ℕ) := push (2*a) (2*d) j
    have low (j : ℕ) (hj : j ∈ ys) : Z j < Z (2*R+1) := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      exact O.ordered _ _ (by have := leR i hi; omega) (by omega)
    have pin (j : ℕ) (hj : j ∈ ys) :
        (G.map.fn ⟨Z j,(low j hj).le⟩).val = Z (k j) := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      by_cases ia : i < a
      · have q : 2*i < 2*a := by omega
        simp only [k,push,if_pos q]
        exact G.fixed _ (O.ordered _ _ q (by omega))
      · have q : 2*a ≤ 2*i := by omega
        simp only [k,push,if_neg (not_lt.mpr q)]
        exact G.moves _ q _ (by have := leR i hi; omega)
    have known : Fact (ys.map Z) l := by simpa [ys,List.map_map,Function.comp_def] using old
    have r := carry_rows G.map Z k ys l low pin known
    have ek (i : ℕ) : k (2*i) = 2*(push a d i) := by
      unfold k push
      split_ifs <;> omega
    simpa [ys,List.map_map,Function.comp_def,ek] using r
  · rwa [map_push_below (fun i hi => by have := leR i hi; omega)]

/-- The last chart point can be target-only. One extra tagged ceiling
above the last source point is enough even for higher-step facts. -/
theorem cert {P : Pat} (v : Valid P) (length : P.length = L) :
    Cert system P (fun i => Z (2*i)) := by
  refine ⟨fun i j lt bd => O.ordered _ _ (by omega) (by omega),?_⟩
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
  have row := v.rows i hi
  let F := fun (xs : List ℕ) (l : ℕ) => xs.length < 3 ∨ Fact (xs.map (fun i => Z (2*i))) l
  have ranges : ∀ a n l, a+n ≤ L+1 → 0 < l → l < n+1 → F (List.range' a (n+1)) l := by
    intro a n l bd pos fit
    by_cases h : n+1 < 3
    · exact Or.inl (by simpa using h)
    · exact Or.inr (range_from_orbit O.evenOrbit pos fit (by omega) bd)
  have steps : ∀ xs l a d, 0 < d → (∀ y ∈ xs.map (push a d), y ≤ L+1) →
      F xs l → F (xs.map (push a d)) l := by
    intro xs l a d dp bd h
    rcases h with short | fact
    · exact Or.inl (by simpa using short)
    · exact Or.inr (O.suffix xs l a d dp bd fact)
  have bound (x : ℕ) (hx : x ∈ P[i].1) : x ≤ L+1 := by
    have := row.entry_le hx
    omega
  exact (all_lists_bounded (L+1) F ranges steps row.increasing bound
    row.step_pos (by have := row.step_fits; omega)).resolve_left (by have := row.nontrivial; omega)

theorem ranked {P : Pat} (v : Valid P) (length : P.length = L) : Ranked P :=
  ranked_of_imageCert imageSystem v (O.cert v length)

end TwoStrideOrbit

/-! Three-point windows can be supplied by different maps. This is
enough for every full forest row: all its source pins are in the
same initial triple, and a separate clipped window can stretch
the second and third images without disturbing the first. -/

private noncomputable def clipWindow {X : ℕ → Ω} (inc : StrictMono X)
    {a r : ℕ} (W : Strip X a 1 (a+2) true) (ar : a ≤ r) (rr : r ≤ a+2) :
    Strip X a 1 r true := by
  let t : Point (X (a+2)) := ⟨X r,inc.monotone rr⟩
  have eq : (W.map.fn t).val = X (r+1) := W.moves r ar t.prop rr
  refine ⟨castTarget (restrictView W.map t true) eq,?_,?_,?_⟩
  · intro x hx
    rw [castTarget_val,restrictView_apply]
    exact W.fixed _ hx
  · intro i ai hi ir
    rw [castTarget_val,restrictView_apply]
    exact W.moves i ai _ (ir.trans rr)
  · exact (castTarget_val ..).trans (restrictView_apply ..) |>.trans eq

private noncomputable def shiftWindows {X : ℕ → Ω} {N : ℕ} (inc : StrictMono X)
    (W : ∀ i ≤ N, Strip X i 1 (i+2) true) (a r d : ℕ)
    (ar : a ≤ r) (rr : r ≤ a+2) (nd : r+d ≤ N) :
    Strip X a d r true := by
  induction d with
  | zero => exact ⟨identity Fact (X r) true,fun _ _ => rfl,fun _ _ _ _ => rfl,rfl⟩
  | succ d ih =>
    let f := ih (by omega)
    let g := clipWindow inc (W (a+d) (by omega))
      (r := r+d) (by omega) (by omega)
    refine ⟨compose g.map f.map,?_,?_,?_⟩
    · intro x hx
      change (g.map.fn (f.map.fn x)).val = x.val
      have lower : (f.map.fn x).val < X (a+d) := by
        rw [f.fixed x hx]
        exact hx.trans_le (inc.monotone (by omega))
      rw [g.fixed _ lower, f.fixed x hx]
    · intro i ai hi ir
      change (g.map.fn (f.map.fn ⟨X i,hi⟩)).val = X (i+(d+1))
      have ep := f.moves i ai hi ir
      have same : f.map.fn ⟨X i,hi⟩ = ⟨X (i+d),ep ▸ (f.map.fn ⟨X i,hi⟩).prop⟩ :=
        Subtype.ext ep
      rw [same]
      exact g.moves _ (by omega) _ (by omega)
    · change (g.map.fn (f.map.fn ⟨X r,le_rfl⟩)).val = X (r+(d+1))
      have same : f.map.fn ⟨X r,le_rfl⟩ = ⟨X (r+d),le_rfl⟩ := Subtype.ext f.cap
      rw [same]
      exact g.cap

private structure ThreePins (X : ℕ → Ω) (a p q r : ℕ) where
  map : Map Fact (X (a+2)) (X r) true
  fixed : ∀ x : Point (X (a+2)), x.val < X a → (map.fn x).val = x.val
  first : ∀ h : X a ≤ X (a+2), (map.fn ⟨X a,h⟩).val = X p
  second : ∀ h : X (a+1) ≤ X (a+2), (map.fn ⟨X (a+1),h⟩).val = X q
  cap : (map.fn ⟨X (a+2),le_rfl⟩).val = X r

private noncomputable def threePins {X : ℕ → Ω} {N : ℕ}
    (inc : StrictMono X) (W : ∀ i ≤ N, Strip X i 1 (i+2) true)
    {a p q r : ℕ} (ap : a ≤ p) (pq : p < q) (qr : q < r) (rn : r ≤ N) :
    ThreePins X a p q r := by
  let f := shiftWindows inc W a (a+2) (p-a) (by omega) (by omega) (by omega)
  let g := shiftWindows inc W (p+1) (p+2) (q-(p+1)) (by omega) (by omega) (by omega)
  let h := shiftWindows inc W (q+1) (q+1) (r-(q+1)) le_rfl (by omega) (by omega)
  have af : a+2+(p-a) = p+2 := by omega
  have ag : p+2+(q-(p+1)) = q+1 := by omega
  have ah : q+1+(r-(q+1)) = r := by omega
  let f' := castTarget f.map (congrArg X af)
  let g' := castTarget g.map (congrArg X ag)
  let h' := castTarget h.map (congrArg X ah)
  have ef (x : Point (X (a+2))) : (f'.fn x).val = (f.map.fn x).val := castTarget_val ..
  have eg (x : Point (X (p+2))) : (g'.fn x).val = (g.map.fn x).val := castTarget_val ..
  have eh (x : Point (X (q+1))) : (h'.fn x).val = (h.map.fn x).val := castTarget_val ..
  have eqf (k : ℕ) (hi : a+k ≤ a+2) :
      f'.fn ⟨X (a+k),inc.monotone hi⟩ =
        ⟨X (p+k),inc.monotone (by omega)⟩ := by
    apply Subtype.ext
    rw [ef, f.moves _ (by omega) _ hi]
    congr 1
    omega
  have eqg1 : g'.fn ⟨X p,inc.monotone (by omega)⟩ =
      ⟨X p,inc.monotone (by omega)⟩ := by
    apply Subtype.ext
    rw [eg]
    exact g.fixed _ (inc (by omega))
  have eqg2 : g'.fn ⟨X (p+1),inc.monotone (by omega)⟩ =
      ⟨X q,inc.monotone (by omega)⟩ := by
    apply Subtype.ext
    rw [eg, g.moves _ le_rfl _ (by omega)]
    congr 1
    omega
  have eqg3 : g'.fn ⟨X (p+2),le_rfl⟩ = ⟨X (q+1),le_rfl⟩ := by
    apply Subtype.ext
    rw [eg,g.cap,ag]
  let combined := compose h' (compose g' f')
  refine ⟨combined,?_,?_,?_,?_⟩
  · intro x hx
    change (h'.fn (g'.fn (f'.fn x))).val = x.val
    have pf : (f'.fn x).val = x.val := (ef x).trans (f.fixed x hx)
    have pg : (g'.fn (f'.fn x)).val = x.val := by
      rw [eg, g.fixed _,pf]
      rw [pf]
      exact hx.trans_le (inc.monotone (by omega))
    rw [eh, h.fixed _,pg]
    rw [pg]
    exact hx.trans_le (inc.monotone (by omega))
  · intro hl
    change (h'.fn (g'.fn (f'.fn ⟨X (a+0),hl⟩))).val = X p
    rw [eqf 0 (by omega)]
    change (h'.fn (g'.fn ⟨X p,_⟩)).val = X p
    rw [eqg1,eh]
    exact h.fixed _ (inc (by omega))
  · intro hl
    change (h'.fn (g'.fn (f'.fn ⟨X (a+1),hl⟩))).val = X q
    rw [eqf 1 (by omega),eqg2,eh]
    exact h.fixed _ (inc (by omega))
  · change (h'.fn (g'.fn (f'.fn ⟨X (a+2),le_rfl⟩))).val = X r
    rw [eqf 2 (by omega),eqg3,eh,h.cap,ah]

/-- An exact row with three consecutive source pins can use an
arbitrary integer spacing of its three target pins. -/
theorem fact_of_three_windows {X : ℕ → Ω} {N : ℕ}
    (inc : StrictMono X) (W : ∀ i ≤ N, Strip X i 1 (i+2) true)
    {xs : List ℕ} {l a p q r : ℕ} (sorted : xs.Pairwise (· < ·))
    (pos : 0 < l) (len : xs.length = l+3)
    (src : xs.take 3 = [a,a+1,a+2]) (dst : xs.drop l = [p,q,r])
    (ap : a < p) (pq : p < q) (qr : q < r) (rn : r ≤ N) :
    Fact (xs.map X) l := by
  let H := threePins inc W ap.le pq qr rn
  have srcAt : ∀ i < 3, xs[i]? = [a,a+1,a+2][i]? := by
    intro i ii
    rw [← src, List.getElem?_take]
    simp [ii]
  have dstAt (i : ℕ) : xs[l+i]? = [p,q,r][i]? := by
    rw [← dst,List.getElem?_drop]
  have endAt : xs.getLast? = some r := by
    rw [List.getLast?_eq_getElem?,len,show l+3-1=l+2 by omega,dstAt]
    rfl
  have endMapped : (xs.map X).getLast? = some (X r) := by simp [List.getLast?_map,endAt]
  have capAt : xs[xs.length-1-l]? = some (a+2) := by
    rw [len,show l+3-1-l=2 by omega,srcAt 2 (by decide)]
    rfl
  have ap' : a+2 < r := by omega
  let map := remask H.map H.cap (l != 1)
  apply (fact_iff_candidate endMapped).2
  refine ⟨⟨List.pairwise_map.mpr (sorted.imp (fun h => inc h)),pos,by simp [len]⟩,
    by simp [len],X a,X (a+2),?_,?_,inc ap',map,?_⟩
  · rw [List.head?_eq_getElem?,List.getElem?_map,srcAt 0 (by decide)]
    rfl
  · rw [List.length_map,List.getElem?_map,capAt]
    rfl
  · refine ⟨?_,?_,?_⟩
    · intro x hx
      exact (remask_val ..).trans (H.fixed x hx)
    · intro i x y ix iy
      have ib : i < 3 := by
        have bound := (List.getElem?_eq_some_iff.mp iy).1
        simp only [List.length_map,len] at bound
        omega
      have eq1 := srcAt i ib
      have eq2 := dstAt i
      rw [List.getElem?_map,eq1] at ix
      rw [List.getElem?_map, Nat.add_comm i l,eq2] at iy
      have eqMap : (map.fn x).val = (H.map.fn x).val := remask_val ..
      change (map.fn x).val = y
      rw [eqMap]
      interval_cases i
      · have ex : x.val = X a := Option.some.inj ix.symm
        have ey : X p = y := Option.some.inj iy
        have xx : x = ⟨X a,ex ▸ x.prop⟩ := Subtype.ext ex
        rw [xx,H.first,ey]
      · have ex : x.val = X (a+1) := Option.some.inj ix.symm
        have ey : X q = y := Option.some.inj iy
        have xx : x = ⟨X (a+1),ex ▸ x.prop⟩ := Subtype.ext ex
        rw [xx,H.second,ey]
      · have ex : x.val = X (a+2) := Option.some.inj ix.symm
        have ey : X r = y := Option.some.inj iy
        have xx : x = ⟨X (a+2),le_rfl⟩ := Subtype.ext ex
        rw [xx,H.cap,ey]
    · exact (remask_val ..).trans H.cap


theorem firstBase_of_windows {X : ℕ → Ω} {N : ℕ}
    (inc : StrictMono X) (W : ∀ i ≤ N, Strip X i 1 (i+2) true) :
    Fact [X 0,X 1,X 2] 1 := by
  let G := clipWindow inc (W 0 (Nat.zero_le N)) (r := 1) (by decide) (by decide)
  let f := remask G.map G.cap false
  apply (fact_iff_candidate (show ([X 0,X 1,X 2] : List Ω).getLast? = some (X 2) by rfl)).2
  refine ⟨⟨?_,by decide,by simp⟩,by simp,X 0,X 1,rfl,rfl,inc (by decide),f,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    have ib : i < 3 := by simpa using hi
    have jb : j < 3 := by simpa using hj
    interval_cases i <;> interval_cases j <;> first | contradiction | exact inc (by decide)
  · refine ⟨?_,?_,?_⟩
    · intro x hx
      exact (remask_val ..).trans (G.fixed _ hx)
    · intro i x y ix iy
      have ib := (List.getElem?_eq_some_iff.mp iy).1
      simp only [List.length_cons,List.length_nil] at ib
      have i2 : i < 2 := by omega
      have eqMap : (f.fn x).val = (G.map.fn x).val := remask_val ..
      change (f.fn x).val = y
      rw [eqMap]
      interval_cases i
      · have ex : x.val = X 0 := Option.some.inj ix.symm
        have ey : X 1 = y := Option.some.inj iy
        have xx : x = ⟨X 0,ex ▸ x.prop⟩ := Subtype.ext ex
        rw [xx,G.moves _ (by decide) _ (by decide),ey]
      · have ex : x.val = X 1 := Option.some.inj ix.symm
        have ey : X 2 = y := Option.some.inj iy
        have xx : x = ⟨X 1,le_rfl⟩ := Subtype.ext ex
        rw [xx,G.cap,ey]
    · exact (remask_val ..).trans G.cap

theorem secondBase_of_windows {X : ℕ → Ω} {N : ℕ}
    (inc : StrictMono X) (W : ∀ i ≤ N, Strip X i 1 (i+2) true) (N3 : 3 ≤ N) :
    Fact [X 0,X 1,X 2,X 3] 1 :=
  fact_of_three_windows inc W (xs := [0,1,2,3]) (a := 0) (p := 1) (q := 2) (r := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) N3

/-- Separate three-pin windows give a full certificate, including the
root and two padded rows, of **every** literal depth-first forest. -/
theorem full_forest_of_windows {X : ℕ → Ω} (inc : StrictMono X) (f : LogicUnity.TrackA.F)
    (W : ∀ i ≤ (pat f).length+1, Strip X i 1 (i+2) true) :
    Cert system (pat f) X := by
  have N3 : 3 ≤ (pat f).length+1 := by simp [pat,base]
  refine ⟨fun i j ij _ => inc ij,?_⟩
  intro r hr
  rw [pat] at hr
  rcases List.mem_append.mp hr with hb | he
  · simp only [base,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact firstBase_of_windows inc W
    · exact secondBase_of_windows inc W N3
  · obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem he
    obtain ⟨p,pj,pr,shape⟩ :=
      ReflectionCertificates.ForestOrbit.enc_at f (p := 0) (i := 3) (by decide)
        (Or.inl rfl) le_rfl k hk
    rw [shape]
    let j := 3+k
    have j3 : 3 ≤ j := by dsimp [j]; omega
    have jb : j+1 ≤ (pat f).length+1 := by
      simp only [pat,base,List.length_append,List.length_cons,List.length_nil]
      dsimp [j]
      omega
    rcases pr with root | positive
    · subst p
      change Fact ([0,1,2,j,j+1].map X) 2
      refine fact_of_three_windows inc W (a := 0) (p := 2) (q := j) (r := j+1)
        ?_ (by decide) rfl rfl rfl (by decide) (by omega) (by omega) jb
      simp [List.pairwise_cons]; omega
    · have nzero : p ≠ 0 := by omega
      simp only [nodeRow, if_neg nzero]
      change Fact ([0,1,2,p,j,j+1].map X) 3
      refine fact_of_three_windows inc W (a := 0) (p := p) (q := j) (r := j+1)
        ?_ (by decide) rfl rfl rfl (by omega) (by exact pj) (by omega) jb
      simp [List.pairwise_cons]; omega

theorem full_twoLeaf_of_windows {X : ℕ → Ω} (inc : StrictMono X)
    (W : ∀ i ≤ 6, Strip X i 1 (i+2) true) :
    Cert system ReflectionCertificates.Converse.twoLeaf X := by
  rw [← ReflectionCertificates.Converse.twoLeaf_eq]
  exact full_forest_of_windows inc _ W

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.cert_of_finite_orbit
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ranked_of_finite_orbit

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.general_i1_of_diagram_orbits
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.full_twoLeaf_of_finite_orbit

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.fact_of_three_windows
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.full_forest_of_windows
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.full_twoLeaf_of_windows

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoStrideOrbit.ranked
