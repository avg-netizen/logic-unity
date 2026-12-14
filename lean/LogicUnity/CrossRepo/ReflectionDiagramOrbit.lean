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

private theorem interval_fact {X : ℕ → Ω} {B : ℕ} (O : FiniteOrbit X B)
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
    O.ordered _ _ (by omega) bd, f,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    have ji : j < n+1 := by simpa using hj
    simp only [interval, List.getElem_map, List.getElem_range', Nat.one_mul]
    exact O.ordered _ _ (by omega) (by omega)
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

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.cert_of_finite_orbit
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ranked_of_finite_orbit

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.general_i1_of_diagram_orbits
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.full_twoLeaf_of_finite_orbit
