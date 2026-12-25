import TorValue
import Alexander313.Carlson.ComputablePointedComparison

/-!
# A program that finds the diagram of a name

* `codeOf`: the pattern of a pointed pattern, with its points numbered in their order. `codeOf_best`: the names of the points are its least copy.
* `Code.name`: the point number i of a code as a pointed pattern. `name_iota`: its name is the value in the least copy.
* `locate n p`: cut the pattern of p at its marks (`extract`), then compare the name of p with the name of the point with the same number in the plan,
  with the comparison program `PointedPattern.compare` of the library.
* `locate_some`, `locate_iff`: **`locate n p` gives a plan and a point with the same name iff the name of p is moved by some h.** So it is decided whether a name moves.
* `locate_moved`: if the name moves, no comparison is needed: the plan is `extract n (codeOf p)` and the point has the same number.
* `act_on_names`: the rule computes the new name.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open Alexander313.Carlson Alexander313.Carlson.Finite Ordinal
open Chain

namespace Twr

/-- Two least copies of one pattern are equal. -/
theorem Code.Best.unique {c : Code} {f g : ℕ → Ordinal.{0}} (F : c.Best f) (G : c.Best g) {u : ℕ} (hu : u < c.size) : f u = g u := by
  have cov {g : ℕ → Ordinal.{0}} (G : c.Best g) : c.str.CoveringR g :=
    ⟨G.iso.2.1,fun x hx y hy => (G.iso.2.2 x hx y hy).1.mp,fun x hx y hy => (G.iso.2.2 x hx y hy).2.mp⟩
  exact le_antisymm (F.least g (cov G) u hu) (G.least f (cov F) u hu)

/-! ### From pointed patterns to codes -/

/-- The points in their order. -/
def points (P : RationalPresentation) : List ℚ := P.U.sort (· ≤ ·)

/-- The point number i. -/
def pointAt (P : RationalPresentation) (i : ℕ) : ℚ := (points P).getD i 0

/-- The pattern as a code. -/
def codeOf (P : RationalPresentation) : Code where
  size := (points P).length
  one := Plan.pairs (points P).length fun i j => decide ((pointAt P i,pointAt P j) ∈ P.r₁)
  two := Plan.pairs (points P).length fun i j => decide ((pointAt P i,pointAt P j) ∈ P.r₂)

/-- The number of a point. -/
def numberOf (p : PointedPattern) : ℕ := (points p.seed.1).idxOf p.point

theorem pointAt_get {P : RationalPresentation} {i : ℕ} (h : i < (points P).length) : pointAt P i = (points P)[i] := by
  rw [pointAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]; rfl

theorem number_lt (p : PointedPattern) : numberOf p < (codeOf p.seed.1).size ∧ pointAt p.seed.1 (numberOf p) = p.point := by
  have h : numberOf p < (points p.seed.1).length := List.idxOf_lt_length_iff.mpr ((Finset.mem_sort _).mpr p.mem)
  exact ⟨h,(pointAt_get h).trans (List.getElem_idxOf h)⟩

theorem codeOf_iso (P : RationalPresentation) : (codeOf P).str.IsIso P.toStr (pointAt P) := by
  have srt : (points P).Pairwise (· < ·) := (Finset.sortedLT_sort P.U).pairwise
  refine ⟨?_,fun i hi j hj l => ?_,fun i hi j hj => ?_⟩
  · ext q
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      rw [pointAt_get (Finset.mem_range.mp hi)]
      exact (Finset.mem_sort _).mp (List.getElem_mem _)
    · intro hq
      obtain ⟨i,hi,e⟩ := List.getElem_of_mem ((Finset.mem_sort (s := P.U) (· ≤ ·)).mpr hq)
      exact ⟨i,Finset.mem_range.mpr hi,(pointAt_get hi).trans e⟩
  · have hi := Finset.mem_range.mp hi
    have hj := Finset.mem_range.mp hj
    rw [pointAt_get hi,pointAt_get hj]
    exact List.pairwise_iff_getElem.mp srt i j hi hj l
  · have hi := Finset.mem_range.mp hi
    have hj := Finset.mem_range.mp hj
    exact ⟨Plan.mem_pairs.trans ⟨fun h => of_decide_eq_true h.2.2,fun h => ⟨hi,hj,decide_eq_true h⟩⟩,
      Plan.mem_pairs.trans ⟨fun h => of_decide_eq_true h.2.2,fun h => ⟨hi,hj,decide_eq_true h⟩⟩⟩

/-- Least copies along an isomorphism. -/
theorem best_of_iso {c : Code} {P : Str ℚ} {f : ℕ → ℚ} (e : c.str.IsIso P f) {g : ℚ → Ordinal.{0}}
    (iso : P.IsIso (Str.ofOrdinals (P.U.image g)) g) (least : ∀ k, P.CoveringR k → ∀ q ∈ P.U, g q ≤ k q) :
    c.Best fun i => g (f i) := by
  classical
  have mP {i : ℕ} (hi : i ∈ c.str.U) : f i ∈ P.U := e.1 ▸ Finset.mem_image_of_mem f hi
  refine ⟨⟨rfl,fun x hx y hy l => iso.2.1 _ (mP hx) _ (mP hy) (e.2.1 x hx y hy l),fun x hx y hy =>
    ⟨(e.2.2 x hx y hy).1.trans (iso.2.2 _ (mP hx) _ (mP hy)).1,(e.2.2 x hx y hy).2.trans (iso.2.2 _ (mP hx) _ (mP hy)).2⟩⟩,fun k hk u hu => ?_⟩
  have hu := Finset.mem_range.mpr hu
  have inj : Set.InjOn f c.str.U := by
    intro x hx y hy k
    rcases lt_trichotomy x y with t|t|t
    · exact absurd k (e.2.1 x hx y hy t).ne
    · exact t
    · exact absurd k (e.2.1 y hy x hx t).ne'
  let b : ℚ → ℕ := Function.invFunOn f c.str.U
  have bf {i : ℕ} (hi : i ∈ c.str.U) : b (f i) = i := inj (Function.invFunOn_mem ⟨i,hi,rfl⟩) hi (Function.invFunOn_eq ⟨i,hi,rfl⟩)
  have cov : P.CoveringR fun q => k (b q) := by
    refine ⟨?_,?_,?_⟩ <;> intro p hp q hq r <;> rw [← e.1] at hp hq <;> obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp <;>
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq <;> beta_reduce <;> rw [bf hx,bf hy]
    · exact hk.1 x hx y hy ((e.lt_iff hx hy).mp r)
    · exact hk.2.1 x hx y hy ((e.2.2 x hx y hy).1.mpr r)
    · exact hk.2.2 x hx y hy ((e.2.2 x hx y hy).2.mpr r)
  have := least _ cov _ (mP hu)
  beta_reduce at this
  rwa [bf hu] at this

/-- The names of the points of a pattern. -/
noncomputable def labels (p : PointedPattern) (i : ℕ) : Ordinal.{0} := (coreRealization p.seed).label (pointAt p.seed.1 i)

theorem codeOf_best (p : PointedPattern) : (codeOf p.seed.1).Best (labels p) :=
  best_of_iso (codeOf_iso p.seed.1) (coreRealization p.seed).seed_isIso fun _ h _ m => (coreRealization p.seed).seed_minimal h m

theorem labels_number (p : PointedPattern) : labels p (numberOf p) = p.iota := by
  rw [labels,(number_lt p).2]; rfl

/-! ### From codes to pointed patterns -/

/-- A code as a pattern over ℚ. -/
def Code.present (c : Code) : RationalPresentation where
  U := (Finset.range c.size).image Nat.cast
  r₁ := (c.one.map fun x => ((x.1 : ℚ),(x.2 : ℚ))).toFinset
  r₂ := (c.two.map fun x => ((x.1 : ℚ),(x.2 : ℚ))).toFinset

theorem present_iso (c : Code) : c.str.IsIso c.present.toStr Nat.cast := by
  have key (l : List (ℕ × ℕ)) (i j : ℕ) : (i,j) ∈ l ↔ ((i : ℚ),(j : ℚ)) ∈ (l.map fun x => ((x.1 : ℚ),(x.2 : ℚ))).toFinset := by
    rw [List.mem_toFinset,List.mem_map]
    constructor
    · intro h; exact ⟨_,h,rfl⟩
    · rintro ⟨⟨a,b⟩,h,e⟩
      simp only [Prod.mk.injEq,Nat.cast_inj] at e
      obtain ⟨rfl,rfl⟩ := e; exact h
  exact ⟨rfl,fun _ _ _ _ l => Nat.cast_lt.mpr l,fun i _ j _ => ⟨key _ i j,key _ i j⟩⟩

/-- The point number i of a code, as a pointed pattern. -/
def Code.name (c : Code) (h : c.str.IsPattern) (i : ℕ) (hi : i < c.size) : PointedPattern :=
  ⟨⟨c.present,(present_iso c).isPattern h⟩,(i : ℚ),Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)⟩

theorem name_iota {c : Code} (h : c.str.IsPattern) {i : ℕ} (hi : i < c.size) {g : ℕ → Ordinal.{0}} (G : c.Best g) :
    (c.name h i hi).iota = g i :=
  Code.Best.unique (best_of_iso (present_iso c) (coreRealization ⟨c.present,(present_iso c).isPattern h⟩).seed_isIso
    fun _ h' _ m => (coreRealization ⟨c.present,(present_iso c).isPattern h⟩).seed_minimal h' m) G hi

theorem copy_best {n : ℕ} {C : Plan} (g : C.ok n = true) : (C.render n).Best (C.copy n) :=
  ⟨(Plan.copy_least g).2.1,(Plan.copy_least g).2.2⟩

/-- The point number i of a plan, as a pointed pattern. -/
def Plan.name (n : ℕ) (C : Plan) (g : C.ok n = true) (i : ℕ) (hi : i < (C.render n).size) : PointedPattern :=
  (C.render n).name (Plan.copy_least g).1 i hi

theorem plan_iota {n : ℕ} {C : Plan} (g : C.ok n = true) {i : ℕ} (hi : i < (C.render n).size) : (C.name n g i hi).iota = C.copy n i :=
  name_iota _ hi (copy_best g)

/-! ### The program -/

/-- The point is a mark or stands behind one. -/
def Dot.moves : Dot → Bool
  | .mark _ => true
  | .inner _ _ => true
  | _ => false

theorem moves_iff {n : ℕ} {C : Plan} (g : C.ok n = true) {a : Dot} (ha : a ∈ C.dots n) :
    a.moves = true ↔ InBlock n (val id (C.read n) (a.spot n)) := by
  have m := dots_mem_of g ha
  cases a with
  | low i =>
    refine iff_of_false Bool.false_ne_true fun h => absurd h.ge (not_le.mpr ?_)
    exact Piece.lab_block (in_low.mp m)
  | mark k => exact iff_of_true rfl ⟨k,0,block_pos n,(add_zero _).symm⟩
  | inner k i => exact iff_of_true rfl ⟨k,_,one_add_block (Piece.lab_block (in_inner.mp m).2),rfl⟩
  | tail i =>
    refine iff_of_false Bool.false_ne_true fun h => ?_
    obtain ⟨k,l⟩ := h.lt
    exact absurd l (lt_asymm (post_ends k _))

/-- **The program**: a plan and the number of a point in it, for a pointed pattern whose name moves. -/
def locate (n : ℕ) (p : PointedPattern) : Option (Plan × ℕ) :=
  match extract n (codeOf p.seed.1) with
  | Option.none => Option.none
  | some C =>
    if h : C.ok n = true ∧ numberOf p < (C.render n).size then
      if (C.dot n (numberOf p)).moves && (p.compare (C.name n h.1 (numberOf p) h.2)).eq then some (C,numberOf p) else Option.none
    else Option.none

theorem locate_some {n : ℕ} {p : PointedPattern} {C : Plan} {i : ℕ} (h : locate n p = some (C,i)) :
    extract n (codeOf p.seed.1) = some C ∧ i = numberOf p ∧ C.ok n = true ∧ i < (C.render n).size ∧ C.copy n i = p.iota ∧ InBlock n p.iota := by
  rw [locate] at h
  split at h
  · exact absurd h (by simp)
  rename_i D hD
  split_ifs at h with a b
  · simp only [Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    rw [Bool.and_eq_true] at b
    have e := (PointedPattern.compare_correct _ _).1.mp b.2
    rw [plan_iota] at e
    exact ⟨hD,rfl,a.1,a.2,e.symm,e ▸ (moves_iff a.1 (Plan.dot_mem a.2)).mp b.1⟩

/-- If the name moves, the plan is `extract n (codeOf p)`, and the point keeps its number. -/
theorem locate_moved {n : ℕ} {p : PointedPattern} (h : InBlock n p.iota) :
    ∃ C, extract n (codeOf p.seed.1) = some C ∧ locate n p = some (C,numberOf p) := by
  obtain ⟨C,e,ok,l,v⟩ := extract_correct (codeOf_best p) (number_lt p).1 (by rwa [labels_number])
  rw [labels_number] at v
  refine ⟨C,e,?_⟩
  rw [locate,e]
  have a : C.ok n = true ∧ numberOf p < (C.render n).size := ⟨ok,l⟩
  have b : ((C.dot n (numberOf p)).moves && (p.compare (C.name n ok (numberOf p) l)).eq) = true := by
    rw [Bool.and_eq_true]
    refine ⟨(moves_iff ok (Plan.dot_mem l)).mpr ?_,(PointedPattern.compare_correct _ _).1.mpr ?_⟩
    · have : InBlock n (C.copy n (numberOf p)) := v ▸ h
      exact this
    · rw [plan_iota]; exact v.symm
  simp only [dif_pos a,if_pos b]

/-- **The program decides whether a name is moved**: by some strictly increasing map of the marks, or by the omission of 0, which is the same. -/
theorem locate_iff (H : Leveled) (n : ℕ) (p : PointedPattern) :
    ((locate n p).isSome = true ↔ ∃ h : ℕ → ℕ, StrictMono h ∧ shove n h p.iota ≠ p.iota) ∧
      ((locate n p).isSome = true ↔ ((towered n H).skip 0 p).iota ≠ p.iota) := by
  have a : (locate n p).isSome = true ↔ InBlock n p.iota := by
    constructor
    · intro h
      obtain ⟨⟨C,i⟩,e⟩ := Option.isSome_iff_exists.mp h
      exact (locate_some e).2.2.2.2.2
    · intro h
      obtain ⟨C,-,e⟩ := locate_moved h
      rw [e]; rfl
  refine ⟨a.trans inBlock_iff,a.trans ⟨?_,fun h => ?_⟩⟩
  · rintro ⟨k,ρ,l,e⟩
    rw [towered_moves n H l e,e]
    exact ((in_block k l).trans_le (((post_mono n).monotone (slot_zero (H := H) k)).trans le_self_add)).ne'
  · rw [towered_skip] at h
    exact inBlock_of_moved h

/-- **The action on names, by the program.** The name of p moves; C is its plan and i its point. For h : ℕ ↪o ℕ that sends the marks of C below l, the
new name is the name of the point `place` of the plan `run`. -/
theorem act_on_names {n : ℕ} {p : PointedPattern} {C : Plan} {i : ℕ} (e : locate n p = some (C,i)) (h : ℕ ↪o ℕ) {l : ℕ}
    (hl : ∀ k < C.blocks.length, h k < l) :
    ∃ (g : (C.run (C.list h) l).ok n = true) (hi : C.place n h l i < ((C.run (C.list h) l).render n).size),
      ((C.run (C.list h) l).name n g (C.place n h l i) hi).iota = shove n h p.iota := by
  obtain ⟨-,-,ok,hi,v,-⟩ := locate_some e
  obtain ⟨g,-,q⟩ := Plan.program ok hl
  obtain ⟨a,b,-⟩ := q i hi
  exact ⟨g,a,by rw [plan_iota,b,v]⟩

/-! ### Examples -/

/-- For n = 0. The pattern: x ≤₁ everything, y behind it, then z ≤₂ e. Point 0 is the mark, point 1 stands behind it, the points 2 ≤₂ 3 are the end. -/
example : extract 0 ⟨4,[(0,0),(0,1),(0,2),(0,3),(1,1),(2,2),(2,3),(3,3)],[(0,0),(1,1),(2,2),(2,3),(3,3)]⟩ =
    some ⟨⟨0,[],[]⟩,[⟨1,[(0,0)],[(0,0)]⟩]⟩ := by decide

/-- For n = 1: two marks 0 and 3, the pair 1 ≤₂ 2 behind the first, and the chain 4 ≤₂ 5 ≤₂ 6 at the end. -/
example : extract 1 ⟨7,[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,1),(1,2),(2,2),(3,3),(3,4),(3,5),(3,6),(4,4),(4,5),(4,6),(5,5),(5,6),(6,6)],
    [(0,0),(1,1),(1,2),(2,2),(3,3),(4,4),(4,5),(4,6),(5,5),(5,6),(6,6)]⟩ = some ⟨⟨0,[],[]⟩,[duo,⟨0,[],[]⟩]⟩ := by decide

end Twr

end LogicUnity.CrossRepo.MainTrack
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.locate_iff
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.locate_moved
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.act_on_names
