import TwrAction

/-!
# A program for the rule

* `Code`: a finite pattern as data: the number of points and two lists of pairs. `Code.ok n`: the test "pattern without a chain of n+2 points
  in the relation R₂" (`ok_iff`).
* `Plan`: a diagram as data: a code `low` and a list of codes, one for each mark. `Plan.run hs l`: **the program of the rule**: hs is the list of
  the new numbers of the marks, l the new number of marks. `run_read`: it computes `Tower.map`.
* `Plan.render n`: the finite pattern of the diagram, again as a code. `render_iso`: it is `pict`.
* `Plan.place`: the new number of each point.
* `program`: **the output is a pattern, both relations are kept by `place`, and the least copies move by `shove n h`.**
* `code_value`: every ordinal below C that is moved by some h is a value in the least copy of the output for some plan.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open Alexander313.Carlson Ordinal

open Chain

namespace Twr

/-- A finite pattern as data; the points are 0, …, size−1. -/
structure Code where
  size : ℕ
  one : List (ℕ × ℕ)
  two : List (ℕ × ℕ)
  deriving DecidableEq, Repr

def Code.str (c : Code) : Str ℕ := ⟨Finset.range c.size,fun x y => (x,y) ∈ c.one,fun x y => (x,y) ∈ c.two⟩

def Code.empty : Code := ⟨0,[],[]⟩

/-- The laws of a pattern. -/
def Code.laws (c : Code) : Bool :=
  let U := Finset.range c.size
  decide (∀ x ∈ U, ∀ y ∈ U, (x,y) ∈ c.one → x ≤ y) && decide (∀ x ∈ U, ∀ y ∈ U, (x,y) ∈ c.two → (x,y) ∈ c.one) &&
  decide (∀ x ∈ U, (x,x) ∈ c.one) && decide (∀ x ∈ U, (x,x) ∈ c.two) &&
  decide (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, (x,y) ∈ c.one → (y,z) ∈ c.one → (x,z) ∈ c.one) &&
  decide (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, (x,y) ∈ c.two → (y,z) ∈ c.two → (x,z) ∈ c.two) &&
  decide (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≤ y → y ≤ z → (x,z) ∈ c.one → (x,y) ∈ c.one) &&
  decide (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≤ y → y ≤ z → (x,z) ∈ c.two → (y,z) ∈ c.one → (x,y) ∈ c.two)

/-- The test for a piece. -/
def Code.ok (n : ℕ) (c : Code) : Bool :=
  c.laws && decide (∀ Y ∈ (Finset.range c.size).powerset, (∀ x ∈ Y, ∀ y ∈ Y, x ≤ y → (x,y) ∈ c.two) → Y.card ≤ n + 1)

theorem laws_iff_pattern (c : Code) : c.laws = true ↔ c.str.IsPattern := by
  simp only [Code.laws,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨h.le₁,h.sub₂⟩,h.refl₁⟩,h.refl₂⟩,h.trans₁⟩,h.trans₂⟩,h.convex₁⟩,h.respect₂⟩

theorem ok_iff (n : ℕ) (c : Code) : c.ok n = true ↔ c.str.IsPattern ∧ Low (n+1) c.str := by
  rw [Code.ok,Bool.and_eq_true,laws_iff_pattern,decide_eq_true_eq]
  exact and_congr_right fun _ => ⟨fun h Y hY => h Y (Finset.mem_powerset.mpr hY),fun h Y hY => h Y (Finset.mem_powerset.mp hY)⟩

theorem cast_iso (c : Code) : c.str.IsIso (c.str.map (Nat.cast : ℕ → ℚ)) Nat.cast :=
  Str.map_isIso _ _ fun _ _ _ _ l => Nat.cast_lt.mpr l

/-- Low patterns go to low patterns under isomorphisms. -/
theorem Low.iso {α β : Type*} [LinearOrder α] [LinearOrder β] {P : Str α} {Q : Str β} {f : α → β} (e : P.IsIso Q f) {h : ℕ}
    (l : Low h P) : Low h Q := by
  classical
  intro Y hY line
  let Z := P.U.filter fun x => f x ∈ Y
  have s : Z ⊆ P.U := Finset.filter_subset _ _
  have eq : Z.image f = Y := by
    ext y
    constructor
    · intro m; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp m; exact (Finset.mem_filter.mp hx).2
    · intro m
      have := hY m
      rw [← e.1] at this
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp this
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,m⟩)
  rw [← eq]
  refine Finset.card_image_le.trans (l Z s fun x hx y hy k => (e.2.2 x (s hx) y (s hy)).2.mpr
    (line _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2 ?_))
  rcases k.lt_or_eq with k|rfl
  · exact (e.2.1 x (s hx) y (s hy) k).le
  · exact le_rfl

/-- The piece of a code; the empty piece, if the test fails. -/
noncomputable def Code.piece (n : ℕ) (c : Code) : Piece n :=
  if h : c.ok n = true then ⟨c.str.map Nat.cast,(cast_iso c).isPattern ((ok_iff n c).mp h).1,((ok_iff n c).mp h).2.iso (cast_iso c)⟩
  else bare n

theorem piece_P {n : ℕ} {c : Code} (h : c.ok n = true) : (c.piece n).P = c.str.map Nat.cast := by rw [Code.piece,dif_pos h]

theorem piece_iso {n : ℕ} {c : Code} (h : c.ok n = true) : c.str.IsIso (c.piece n).P Nat.cast := piece_P h ▸ cast_iso c

theorem piece_empty (n : ℕ) : Code.empty.piece n = bare n := by
  rw [Code.piece]
  split_ifs with h
  · refine Piece.ext ?_
    simp [Str.map,Code.str,Code.empty,bare]
  · rfl

/-- A diagram as data. -/
structure Plan where
  low : Code
  blocks : List Code
  deriving DecidableEq, Repr

namespace Plan

/-- The block of a mark. -/
def cell (C : Plan) (k : ℕ) : Code := C.blocks.getD k .empty

/-- The diagram. -/
noncomputable def read (n : ℕ) (C : Plan) : Tower n ℕ := ⟨C.low.piece n,fun k => (C.cell k).piece n⟩

/-- **The program of the rule.** hs: the new numbers of the marks; l: the new number of marks. -/
def run (hs : List ℕ) (l : ℕ) (C : Plan) : Plan := ⟨C.low,(List.range l).map fun y => C.blocks.getD (hs.idxOf y) .empty⟩

/-- The values of h on the marks of C. -/
def list (h : ℕ → ℕ) (C : Plan) : List ℕ := (List.range C.blocks.length).map h

variable {n l : ℕ} {C : Plan} {h : ℕ ↪o ℕ}

theorem cell_off {k : ℕ} (hk : C.blocks.length ≤ k) : C.cell k = .empty := by
  rw [Plan.cell,List.getD_eq_getElem?_getD,List.getElem?_eq_none hk]; rfl

theorem run_cell {y : ℕ} (hy : y < l) (hs : List ℕ) : (C.run hs l).cell y = C.cell (hs.idxOf y) := by
  simp [Plan.cell,run,List.getD_eq_getElem?_getD,hy]

theorem run_off {y : ℕ} (hy : l ≤ y) (hs : List ℕ) : (C.run hs l).cell y = .empty := cell_off (by simpa [run] using hy)

theorem run_mark (hl : ∀ k < C.blocks.length, h k < l) (k : ℕ) : (C.run (C.list h) l).cell (h k) = C.cell k := by
  rcases lt_or_ge k C.blocks.length with t|t
  · rw [run_cell (hl k t)]
    have nd : (C.list h).Nodup := List.nodup_range.map h.injective
    have len : k < (C.list h).length := by simpa [list] using t
    have e : (C.list h)[k] = h k := by simp [list]
    have := nd.idxOf_getElem k len
    rw [e] at this
    rw [this]
  · rw [cell_off t]
    rcases lt_or_ge (h k) l with u|u
    · rw [run_cell u]
      refine cell_off ?_
      have : h k ∉ C.list h := by
        intro m
        obtain ⟨j,hj,e⟩ := List.mem_map.mp m
        have := h.injective e
        have := List.mem_range.mp hj
        omega
      rw [List.idxOf_eq_length this]
      simp [list]
    · exact run_off u _

theorem run_new {y : ℕ} (hy : ∀ k, h k ≠ y) : (C.run (C.list h) l).cell y = .empty := by
  rcases lt_or_ge y l with u|u
  · rw [run_cell u]
    refine cell_off ?_
    have : y ∉ C.list h := by
      intro m
      obtain ⟨j,-,e⟩ := List.mem_map.mp m
      exact hy j e
    rw [List.idxOf_eq_length this]
    simp [list]
  · exact run_off u _

/-- **The program computes the rule.** -/
theorem run_read (hl : ∀ k < C.blocks.length, h k < l) : (C.run (C.list h) l).read n = (C.read n).map h := by
  refine Tower.ext rfl (funext fun y => ?_)
  by_cases e : ∃ k, h k = y
  · obtain ⟨k,rfl⟩ := e
    rw [Tower.map_block]
    change ((C.run _ l).cell (h k)).piece n = _
    rw [run_mark hl]; rfl
  · push Not at e
    rw [Tower.map_off h _ e]
    change ((C.run _ l).cell y).piece n = _
    rw [run_new e,piece_empty]

end Plan

/-! ### The finite pattern of a diagram, as data -/

/-- Names of the points of a diagram. -/
inductive Dot where
  | low (i : ℕ)
  | mark (k : ℕ)
  | inner (k i : ℕ)
  | tail (i : ℕ)
  deriving DecidableEq, Repr

def Dot.spot (n : ℕ) : Dot → Spot n ℕ
  | .low i => .low i
  | .mark k => .mark k
  | .inner k i => .inner k i
  | .tail i => .tail (Fin.ofNat (n+2) i)

/-- The move of the points. -/
def Dot.move (h : ℕ → ℕ) : Dot → Dot
  | .low i => .low i
  | .mark k => .mark (h k)
  | .inner k i => .inner (h k) i
  | .tail i => .tail i

theorem spot_move (n : ℕ) (h : ℕ → ℕ) (a : Dot) : (a.move h).spot n = (a.spot n).map h := by cases a <;> rfl

namespace Plan

/-- The points in their order. -/
def dots (n : ℕ) (C : Plan) : List Dot :=
  (List.range C.low.size).map .low ++ ((List.range C.blocks.length).flatMap (fun k =>
    .mark k :: (List.range (C.cell k).size).map (.inner k)) ++ (List.range (n+2)).map .tail)

def one (C : Plan) : Dot → Dot → Bool
  | .low i, .low j => decide ((i,j) ∈ C.low.one)
  | .mark k, .mark m => decide (k ≤ m)
  | .mark k, .inner m _ => decide (k ≤ m)
  | .mark _, .tail _ => true
  | .inner k i, .inner m j => decide (k = m ∧ (i,j) ∈ (C.cell k).one)
  | .tail i, .tail j => decide (i ≤ j)
  | _, _ => false

def two (C : Plan) : Dot → Dot → Bool
  | .low i, .low j => decide ((i,j) ∈ C.low.two)
  | .mark k, .mark m => decide (k = m)
  | .inner k i, .inner m j => decide (k = m ∧ (i,j) ∈ (C.cell k).two)
  | .tail i, .tail j => decide (i ≤ j)
  | _, _ => false

/-- The point with the number i. -/
def dot (n : ℕ) (C : Plan) (i : ℕ) : Dot := (C.dots n).getD i (.tail 0)

/-- All pairs of numbers below m with a property. -/
def pairs (m : ℕ) (p : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i => ((List.range m).filter (p i)).map fun j => (i,j)

/-- **The finite pattern of the diagram, as a code.** -/
def render (n : ℕ) (C : Plan) : Code where
  size := (C.dots n).length
  one := pairs (C.dots n).length fun i j => C.one (C.dot n i) (C.dot n j)
  two := pairs (C.dots n).length fun i j => C.two (C.dot n i) (C.dot n j)

/-- The new number of the point i. -/
def place (n : ℕ) (h : ℕ → ℕ) (l : ℕ) (C : Plan) (i : ℕ) : ℕ := ((C.run (C.list h) l).dots n).idxOf ((C.dot n i).move h)

/-- The test for a diagram. -/
def ok (n : ℕ) (C : Plan) : Bool := C.low.ok n && C.blocks.all (Code.ok n)

variable {n l : ℕ} {C : Plan} {h : ℕ ↪o ℕ}

theorem mem_pairs {m : ℕ} {p : ℕ → ℕ → Bool} {i j : ℕ} : (i,j) ∈ pairs m p ↔ i < m ∧ j < m ∧ p i j = true := by
  simp only [pairs,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,b,⟨hb,t⟩,rfl,rfl⟩; exact ⟨ha,hb,t⟩
  · rintro ⟨a,b,t⟩; exact ⟨i,a,j,⟨b,t⟩,rfl,rfl⟩

theorem empty_ok (n : ℕ) : Code.empty.ok n = true := by
  refine (ok_iff n _).mpr ⟨by constructor <;> simp [Code.str,Code.empty],fun Y hY _ => ?_⟩
  have : Y = ∅ := by simpa [Code.str,Code.empty] using hY
  simp [this]

theorem ok_low (g : C.ok n = true) : C.low.ok n = true := (Bool.and_eq_true _ _ ▸ g : _ ∧ _).1

theorem ok_cell (g : C.ok n = true) (k : ℕ) : (C.cell k).ok n = true := by
  rcases lt_or_ge k C.blocks.length with t|t
  · have := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ g : _ ∧ _).2 C.blocks[k] (List.getElem_mem t)
    rwa [Plan.cell,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem t]
  · rw [cell_off t]; exact empty_ok n

theorem run_ok (g : C.ok n = true) (hs : List ℕ) (l : ℕ) : (C.run hs l).ok n = true := by
  rw [ok,Bool.and_eq_true]
  refine ⟨ok_low (C := C) g,List.all_eq_true.mpr fun c hc => ?_⟩
  obtain ⟨y,-,rfl⟩ := List.mem_map.mp hc
  exact ok_cell g _

theorem mem_dots {a : Dot} : a ∈ C.dots n ↔ match a with
    | .low i => i < C.low.size
    | .mark k => k < C.blocks.length
    | .inner k i => k < C.blocks.length ∧ i < (C.cell k).size
    | .tail i => i < n + 2 := by
  cases a <;> simp [dots]

/-- The points come in their order. -/
theorem dots_sorted (n : ℕ) (C : Plan) : (C.dots n).Pairwise fun a b => a.spot n < b.spot n := by
  have r (m : ℕ) : (List.range m).Pairwise (· < ·) := List.pairwise_lt_range
  rw [dots,List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · rw [List.pairwise_map]
    exact (r _).imp fun l => by simpa [Dot.spot] using l
  · rw [List.pairwise_append]
    refine ⟨?_,?_,?_⟩
    · rw [List.pairwise_flatMap]
      refine ⟨fun k _ => ?_,(r _).imp fun l => ?_⟩
      · rw [List.pairwise_cons,List.pairwise_map]
        refine ⟨fun a ha => ?_,(r _).imp fun l => by simpa [Dot.spot] using l⟩
        obtain ⟨i,-,rfl⟩ := List.mem_map.mp ha
        simp [Dot.spot]
      · intro a ha b hb
        rcases List.mem_cons.mp ha with rfl|ha <;> rcases List.mem_cons.mp hb with rfl|hb
        · simpa [Dot.spot] using l
        · obtain ⟨i,-,rfl⟩ := List.mem_map.mp hb; simpa [Dot.spot] using l.le
        · obtain ⟨i,-,rfl⟩ := List.mem_map.mp ha; simpa [Dot.spot] using l
        · obtain ⟨i,-,rfl⟩ := List.mem_map.mp ha
          obtain ⟨j,-,rfl⟩ := List.mem_map.mp hb
          simp only [Dot.spot,Spot.inner_inner]; exact Or.inl l
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb l => ?_) (r (n+2))
      simp only [Dot.spot,Spot.tail_tail,Fin.lt_def,Fin.val_ofNat]
      rwa [Nat.mod_eq_of_lt (List.mem_range.mp ha),Nat.mod_eq_of_lt (List.mem_range.mp hb)]
    · intro a ha b hb
      obtain ⟨k,-,ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨j,-,rfl⟩ := List.mem_map.mp hb
      rcases List.mem_cons.mp ha with rfl|ha
      · simp [Dot.spot]
      · obtain ⟨i,-,rfl⟩ := List.mem_map.mp ha; simp [Dot.spot]
  · intro a ha b hb
    obtain ⟨i,-,rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hb with hb|hb
    · obtain ⟨k,-,hb⟩ := List.mem_flatMap.mp hb
      rcases List.mem_cons.mp hb with rfl|hb
      · simp [Dot.spot]
      · obtain ⟨i,-,rfl⟩ := List.mem_map.mp hb; simp [Dot.spot]
    · obtain ⟨j,-,rfl⟩ := List.mem_map.mp hb; simp [Dot.spot]

theorem piece_mem {c : Code} (g : c.ok n = true) {q : ℚ} : q ∈ (c.piece n).P.U ↔ ∃ i < c.size, (i : ℚ) = q := by
  rw [← (piece_iso g).1,Finset.mem_image]
  exact ⟨fun ⟨i,m,e⟩ => ⟨i,Finset.mem_range.mp m,e⟩,fun ⟨i,m,e⟩ => ⟨i,Finset.mem_range.mpr m,e⟩⟩

theorem piece_rel {c : Code} (g : c.ok n = true) {i j : ℕ} (hi : i < c.size) (hj : j < c.size) :
    ((i,j) ∈ c.one ↔ (c.piece n).P.r₁ i j) ∧ ((i,j) ∈ c.two ↔ (c.piece n).P.r₂ i j) :=
  (piece_iso g).2.2 i (Finset.mem_range.mpr hi) j (Finset.mem_range.mpr hj)

theorem dots_mem (g : C.ok n = true) {b : Spot n ℕ} :
    b ∈ (pict (C.read n) (Finset.range C.blocks.length)).U ↔ ∃ a ∈ C.dots n, a.spot n = b := by
  constructor
  · intro m
    cases b with
    | low q => obtain ⟨i,hi,rfl⟩ := (piece_mem (ok_low g)).mp (in_low.mp m); exact ⟨.low i,mem_dots.mpr hi,rfl⟩
    | mark k => exact ⟨.mark k,mem_dots.mpr (Finset.mem_range.mp (in_mark.mp m)),rfl⟩
    | inner k q =>
      obtain ⟨hk,hq⟩ := in_inner.mp m
      obtain ⟨i,hi,rfl⟩ := (piece_mem (ok_cell g k)).mp hq
      exact ⟨.inner k i,mem_dots.mpr ⟨Finset.mem_range.mp hk,hi⟩,rfl⟩
    | tail i =>
      refine ⟨.tail i,mem_dots.mpr i.2,?_⟩
      rw [Dot.spot]
      exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt i.2))
  · rintro ⟨a,ha,rfl⟩
    have ha := mem_dots.mp ha
    cases a with
    | low i => exact in_low.mpr ((piece_mem (ok_low g)).mpr ⟨i,ha,rfl⟩)
    | mark k => exact in_mark.mpr (Finset.mem_range.mpr ha)
    | inner k i => exact in_inner.mpr ⟨Finset.mem_range.mpr ha.1,(piece_mem (ok_cell g k)).mpr ⟨i,ha.2,rfl⟩⟩
    | tail i => exact in_tail

theorem dots_rel (g : C.ok n = true) {a b : Dot} (ha : a ∈ C.dots n) (hb : b ∈ C.dots n) :
    (C.one a b = true ↔ (C.read n).one (a.spot n) (b.spot n)) ∧ (C.two a b = true ↔ (C.read n).two (a.spot n) (b.spot n)) := by
  replace ha := mem_dots.mp ha
  replace hb := mem_dots.mp hb
  cases a <;> cases b <;> simp only [Plan.one,Plan.two,Dot.spot,Tower.one,Tower.two,decide_eq_true_eq,Bool.false_eq_true,and_self] at ha hb ⊢
  case low.low => exact piece_rel (ok_low g) ha hb
  case inner.inner =>
    constructor
    · refine and_congr_right ?_
      rintro rfl; exact (piece_rel (ok_cell g _) ha.2 hb.2).1
    · refine and_congr_right ?_
      rintro rfl; exact (piece_rel (ok_cell g _) ha.2 hb.2).2
  case tail.tail =>
    rw [Fin.le_def,Fin.val_ofNat,Fin.val_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]

theorem dot_get {i : ℕ} (hi : i < (C.dots n).length) : C.dot n i = (C.dots n)[i] := by
  rw [dot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]; rfl

theorem dot_mem {i : ℕ} (hi : i < (C.dots n).length) : C.dot n i ∈ C.dots n := dot_get hi ▸ List.getElem_mem hi

/-- **The code is the pattern of the diagram.** -/
theorem render_iso (g : C.ok n = true) : (C.render n).str.IsIso (pict (C.read n) (Finset.range C.blocks.length))
    fun i => (C.dot n i).spot n := by
  refine ⟨?_,?_,?_⟩
  · ext b
    rw [Finset.mem_image,dots_mem g]
    constructor
    · rintro ⟨i,hi,e⟩; exact ⟨_,dot_mem (Finset.mem_range.mp hi),e⟩
    · rintro ⟨a,ha,e⟩
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
      exact ⟨i,Finset.mem_range.mpr hi,by rw [dot_get hi]; exact e⟩
  · intro i hi j hj l
    have hi := Finset.mem_range.mp hi
    have hj := Finset.mem_range.mp hj
    change (C.dot n i).spot n < (C.dot n j).spot n
    rw [dot_get hi,dot_get hj]
    exact List.pairwise_iff_getElem.mp (dots_sorted n C) i j hi hj l
  · intro i hi j hj
    have hi := Finset.mem_range.mp hi
    have hj := Finset.mem_range.mp hj
    have := dots_rel g (dot_mem hi) (dot_mem hj)
    constructor
    · refine Iff.trans ?_ this.1
      exact mem_pairs.trans ⟨fun h => h.2.2,fun h => ⟨hi,hj,h⟩⟩
    · refine Iff.trans ?_ this.2
      exact mem_pairs.trans ⟨fun h => h.2.2,fun h => ⟨hi,hj,h⟩⟩

theorem place_lt (hl : ∀ k < C.blocks.length, h k < l) {i : ℕ} (hi : i < (C.dots n).length) :
    C.place n h l i < ((C.run (C.list h) l).dots n).length ∧
      (C.run (C.list h) l).dot n (C.place n h l i) = (C.dot n i).move h := by
  have m : (C.dot n i).move h ∈ (C.run (C.list h) l).dots n := by
    have t := mem_dots.mp (dot_mem hi)
    have len : (C.run (C.list h) l).blocks.length = l := by simp [run]
    rw [mem_dots]
    generalize C.dot n i = a at t
    cases a with
    | low i => exact t
    | mark k => exact len.symm ▸ hl k t
    | inner k i => exact ⟨len.symm ▸ hl k t.1,by rw [run_mark hl]; exact t.2⟩
    | tail i => exact t
  have k := List.idxOf_lt_length_iff.mpr m
  exact ⟨k,(dot_get k).trans (List.getElem_idxOf k)⟩

/-- The value of the point i. -/
noncomputable def copy (n : ℕ) (C : Plan) (i : ℕ) : Ordinal.{0} := val id (C.read n) ((C.dot n i).spot n)

/-- The values are the least copy of the code. -/
theorem copy_least (g : C.ok n = true) : (C.render n).str.IsPattern ∧
    (C.render n).str.IsIso (Str.ofOrdinals ((C.render n).str.U.image (C.copy n))) (C.copy n) ∧
    ∀ c, (C.render n).str.CoveringR c → ∀ i < (C.render n).size, C.copy n i ≤ c i := by
  classical
  have e := render_iso g
  have p := pict_iso (n := n) (D := C.read n) (g := id) (S := Finset.range C.blocks.length) fun _ _ _ _ l => l
  have eU {i} (hi : i ∈ (C.render n).str.U) := e.1 ▸ Finset.mem_image_of_mem (fun i => (C.dot n i).spot n) hi
  refine ⟨isPattern_of_iso e (pict_isPattern _ _).1,⟨rfl,fun i hi j hj l => p.2.1 _ (eU hi) _ (eU hj) (e.2.1 i hi j hj l),
    fun i hi j hj => ⟨(e.2.2 i hi j hj).1.trans (p.2.2 _ (eU hi) _ (eU hj)).1,
      (e.2.2 i hi j hj).2.trans (p.2.2 _ (eU hi) _ (eU hj)).2⟩⟩,fun c hc i hi => ?_⟩
  let f : ℕ → Spot n ℕ := fun i => (C.dot n i).spot n
  have inj : Set.InjOn f (C.render n).str.U := by
    intro x hx y hy k
    rcases lt_trichotomy x y with t|t|t
    · exact absurd k (e.2.1 x hx y hy t).ne
    · exact t
    · exact absurd k (e.2.1 y hy x hx t).ne'
  let b : Spot n ℕ → ℕ := Function.invFunOn f (C.render n).str.U
  have bf {i} (hi : i ∈ (C.render n).str.U) : b (f i) = i :=
    inj (Function.invFunOn_mem ⟨i,hi,rfl⟩) hi (Function.invFunOn_eq ⟨i,hi,rfl⟩)
  have pre {x} (hx : x ∈ (pict (C.read n) (Finset.range C.blocks.length)).U) : ∃ i ∈ (C.render n).str.U, f i = x :=
    Finset.mem_image.mp (e.1.symm ▸ hx)
  have cov : (pict (C.read n) (Finset.range C.blocks.length)).CoveringR fun x => c (b x) := by
    refine ⟨?_,?_,?_⟩ <;> intro x hx y hy r <;> obtain ⟨i,hi,rfl⟩ := pre hx <;> obtain ⟨j,hj,rfl⟩ := pre hy <;>
      beta_reduce <;> rw [bf hi,bf hj]
    · exact hc.1 i hi j hj ((e.lt_iff hi hj).mp r)
    · exact hc.2.1 i hi j hj ((e.2.2 i hi j hj).1.mpr r)
    · exact hc.2.2 i hi j hj ((e.2.2 i hi j hj).2.mpr r)
  have hi' := Finset.mem_range.mpr hi
  have := pict_least cov (eU hi')
  rwa [show c (b _) = c i from congrArg c (bf hi')] at this

/-- **The program is correct.** C is a diagram that passes the test, h a strictly increasing map that sends the numbers of its marks below l. The new
diagram passes the test. The codes of both patterns are patterns, with `copy` as least copy. The new numbers of the points keep order and both relations,
and the value of each point moves by `shove n h`. -/
theorem program (g : C.ok n = true) (hl : ∀ k < C.blocks.length, h k < l) :
    let C' := C.run (C.list h) l
    C'.ok n = true ∧
    (∀ E : Plan, E.ok n = true → (E.render n).str.IsPattern ∧
      (E.render n).str.IsIso (Str.ofOrdinals ((E.render n).str.U.image (E.copy n))) (E.copy n) ∧
      ∀ c, (E.render n).str.CoveringR c → ∀ i < (E.render n).size, E.copy n i ≤ c i) ∧
    ∀ i < (C.render n).size, C.place n h l i < (C'.render n).size ∧ C'.copy n (C.place n h l i) = shove n h (C.copy n i) ∧
      ∀ j < (C.render n).size, (i < j → C.place n h l i < C.place n h l j) ∧
        ((i,j) ∈ (C.render n).one ↔ (C.place n h l i,C.place n h l j) ∈ (C'.render n).one) ∧
        ((i,j) ∈ (C.render n).two ↔ (C.place n h l i,C.place n h l j) ∈ (C'.render n).two) := by
  intro C'
  have g' : C'.ok n = true := run_ok g _ _
  have e := render_iso g
  have e' := render_iso g'
  have R : C'.read n = (C.read n).map h := run_read hl
  have sp {i} (hi : i < (C.dots n).length) : (C'.dot n (C.place n h l i)).spot n = ((C.dot n i).spot n).map h := by
    rw [(place_lt hl hi).2,spot_move]
  refine ⟨g',fun _ => copy_least,fun i hi => ⟨(place_lt hl hi).1,?_,fun j hj => ?_⟩⟩
  · rw [copy,sp hi,R]
    exact val_move h ((dots_mem g).mpr ⟨_,dot_mem hi,rfl⟩)
  · have mi := Finset.mem_range.mpr hi
    have mj := Finset.mem_range.mpr hj
    have mi' : C.place n h l i ∈ (C'.render n).str.U := Finset.mem_range.mpr (place_lt hl hi).1
    have mj' : C.place n h l j ∈ (C'.render n).str.U := Finset.mem_range.mpr (place_lt hl hj).1
    have r := e.2.2 i mi j mj
    have r' := e'.2.2 _ mi' _ mj'
    have s := rel_map h (C.read n) ((C.dot n i).spot n) ((C.dot n j).spot n)
    refine ⟨fun k => (e'.lt_iff mi' mj').mp ?_,r.1.trans (Iff.trans ?_ r'.1.symm),r.2.trans (Iff.trans ?_ r'.2.symm)⟩
    · rw [sp hi,sp hj]; exact (Spot.map_lt h _ _).mpr (e.2.1 i mi j mj k)
    · beta_reduce; rw [sp hi,sp hj,R]; exact s.1.symm
    · beta_reduce; rw [sp hi,sp hj,R]; exact s.2.symm

end Plan

/-! ### Every moved point is the value of a plan -/

/-- Every piece has a code. -/
theorem piece_code {n : ℕ} (A : Piece n) : ∃ (c : Code) (f : ℕ → ℚ), c.ok n = true ∧ c.str.IsIso A.P f := by
  classical
  let m := A.P.U.card
  let e := A.P.U.orderEmbOfFin rfl
  let f : ℕ → ℚ := fun i => if t : i < m then e ⟨i,t⟩ else 0
  have fe {i} (t : i < m) : f i = e ⟨i,t⟩ := dif_pos t
  let c : Code := ⟨m,Plan.pairs m fun i j => decide (A.P.r₁ (f i) (f j)),Plan.pairs m fun i j => decide (A.P.r₂ (f i) (f j))⟩
  have iso : c.str.IsIso A.P f := by
    refine ⟨?_,fun i hi j hj l => ?_,fun i hi j hj => ?_⟩
    · ext q
      rw [Finset.mem_image]
      constructor
      · rintro ⟨i,hi,rfl⟩; rw [fe (Finset.mem_range.mp hi)]; exact Finset.orderEmbOfFin_mem _ _ _
      · intro hq
        have : q ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hq
        obtain ⟨i,rfl⟩ := this
        exact ⟨i,Finset.mem_range.mpr i.2,fe i.2⟩
    · rw [fe (Finset.mem_range.mp hi),fe (Finset.mem_range.mp hj)]
      exact e.strictMono (Fin.mk_lt_mk.mpr l)
    · have hi := Finset.mem_range.mp hi
      have hj := Finset.mem_range.mp hj
      exact ⟨Plan.mem_pairs.trans ⟨fun h => of_decide_eq_true h.2.2,fun h => ⟨hi,hj,decide_eq_true h⟩⟩,
        Plan.mem_pairs.trans ⟨fun h => of_decide_eq_true h.2.2,fun h => ⟨hi,hj,decide_eq_true h⟩⟩⟩
  refine ⟨c,f,(ok_iff n c).mpr ⟨isPattern_of_iso iso A.pat,fun Y hY line => ?_⟩,iso⟩
  rw [← Finset.card_image_of_injOn (f := f) (s := Y) (by
    intro x hx y hy k
    rcases lt_trichotomy x y with t|t|t
    · exact absurd k (iso.2.1 x (hY hx) y (hY hy) t).ne
    · exact t
    · exact absurd k (iso.2.1 y (hY hy) x (hY hx) t).ne')]
  refine A.low _ (fun q hq => ?_) fun p hp q hq l => ?_
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    exact iso.1 ▸ Finset.mem_image_of_mem f (hY hx)
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
    refine (iso.2.2 x (hY hx) y (hY hy)).2.mp (line x hx y hy ?_)
    by_contra t
    exact absurd (iso.2.1 y (hY hy) x (hY hx) (not_le.mp t)) (not_lt.mpr l)

/-- Isomorphic pieces have the same least copy. -/
theorem lab_code {n : ℕ} {A : Piece n} {c : Code} {f : ℕ → ℚ} (g : c.ok n = true) (iso : c.str.IsIso A.P f) {i : ℕ}
    (hi : i < c.size) : (c.piece n).lab i = A.lab (f i) := by
  classical
  have e := piece_iso g
  have hi' : i ∈ c.str.U := Finset.mem_range.mpr hi
  have mA {j} (hj : j ∈ c.str.U) : f j ∈ A.P.U := iso.1 ▸ Finset.mem_image_of_mem f hj
  have mc {j : ℕ} (hj : j ∈ c.str.U) : (j : ℚ) ∈ (c.piece n).P.U := e.1 ▸ Finset.mem_image_of_mem _ hj
  apply le_antisymm
  · let k : ℚ → Ordinal.{0} := fun q => A.lab (f q.num.toNat)
    have ke (j : ℕ) : k j = A.lab (f j) := by simp [k]
    rw [← ke]
    refine (c.piece n).lab_least ⟨?_,?_,?_⟩ (mc hi') <;> intro p hp q hq r <;> rw [← e.1] at hp hq <;>
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp <;> obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq <;> rw [ke,ke]
    · exact Piece.lab_lt (mA hx) (mA hy) (iso.2.1 x hx y hy (Nat.cast_lt.mp r))
    · exact (Piece.lab_one (mA hx) (mA hy)).mp ((iso.2.2 x hx y hy).1.mp ((e.2.2 x hx y hy).1.mpr r))
    · exact (Piece.lab_two (mA hx) (mA hy)).mp ((iso.2.2 x hx y hy).2.mp ((e.2.2 x hx y hy).2.mpr r))
  · have inj : Set.InjOn f c.str.U := by
      intro x hx y hy k
      rcases lt_trichotomy x y with t|t|t
      · exact absurd k (iso.2.1 x hx y hy t).ne
      · exact t
      · exact absurd k (iso.2.1 y hy x hx t).ne'
    let k : ℚ → Ordinal.{0} := fun q => (c.piece n).lab ((Function.invFunOn f c.str.U q : ℕ) : ℚ)
    have ke {j} (hj : j ∈ c.str.U) : k (f j) = (c.piece n).lab j :=
      congrArg (fun m : ℕ => (c.piece n).lab m) (inj (Function.invFunOn_mem ⟨j,hj,rfl⟩) hj (Function.invFunOn_eq ⟨j,hj,rfl⟩))
    rw [← ke hi']
    refine A.lab_least ⟨?_,?_,?_⟩ (mA hi') <;> intro p hp q hq r <;> rw [← iso.1] at hp hq <;>
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp <;> obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq <;> rw [ke hx,ke hy]
    · exact Piece.lab_lt (mc hx) (mc hy) (Nat.cast_lt.mpr ((iso.lt_iff hx hy).mp r))
    · exact (Piece.lab_one (mc hx) (mc hy)).mp ((e.2.2 x hx y hy).1.mp ((iso.2.2 x hx y hy).1.mpr r))
    · exact (Piece.lab_two (mc hx) (mc hy)).mp ((e.2.2 x hx y hy).2.mp ((iso.2.2 x hx y hy).2.mpr r))

/-- **Every point that some h moves is the value of a point of a plan**, so the program describes the action on all of them. (That such a plan can be computed
from another name of the point is not claimed.) -/
theorem code_value {n : ℕ} {h : ℕ → ℕ} {x : Ordinal.{0}} (m : shove n h x ≠ x) :
    ∃ C : Plan, C.ok n = true ∧ ∃ i < (C.render n).size, C.copy n i = x := by
  have fin {C : Plan} (g : C.ok n = true) {a : Dot} (ha : a ∈ C.dots n) (e : val id (C.read n) (a.spot n) = x) :
      ∃ C : Plan, C.ok n = true ∧ ∃ i < (C.render n).size, C.copy n i = x := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
    exact ⟨C,g,i,hi,by rw [Plan.copy,Plan.dot_get hi]; exact e⟩
  have E := Plan.empty_ok n
  rcases spots (n := n) x with l|⟨k,ρ,l,rfl⟩|l
  · exact (m (go_low (h := h) (post_mono n) (by rwa [post_zero]))).elim
  · rcases zero_or ρ with p|rfl
    · obtain ⟨A,q,hq,t⟩ := low_value (lt_of_le_of_lt (Ordinal.sub_le_self ρ 1) l)
      obtain ⟨c,f,g,iso⟩ := piece_code A
      rw [← iso.1] at hq
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
      have hi := Finset.mem_range.mp hi
      have ce : (⟨.empty,List.replicate (k+1) c⟩ : Plan).cell k = c := by simp [Plan.cell,List.getD_eq_getElem?_getD]
      refine fin (C := ⟨.empty,List.replicate (k+1) c⟩) (a := .inner k i) ?_ (Plan.mem_dots.mpr ⟨by simp,by rw [ce]; exact hi⟩) ?_
      · rw [Plan.ok,Bool.and_eq_true]
        exact ⟨E,List.all_eq_true.mpr fun d hd => by rw [List.eq_of_mem_replicate hd]; exact g⟩
      · change post n k + (1 + ((Plan.cell _ k).piece n).lab i) = _
        rw [ce,lab_code g iso hi,t,add_split (one_le_of p)]
    · refine fin (C := ⟨.empty,List.replicate (k+1) .empty⟩) (a := .mark k) ?_ (Plan.mem_dots.mpr (by simp)) (add_zero _).symm
      rw [Plan.ok,Bool.and_eq_true]
      exact ⟨E,List.all_eq_true.mpr fun d hd => by rw [List.eq_of_mem_replicate hd]; exact E⟩
  · exact (m (go_high (h := h) (post_mono n) l)).elim

/-! ### An example -/

/-- The pair 0 ≤₂ 1. -/
def duo : Code := ⟨2,[(0,0),(0,1),(1,1)],[(0,0),(0,1),(1,1)]⟩

example : duo.ok 0 = false ∧ duo.ok 1 = true := by decide

/-- One mark with the pair behind it. The omission of 0 moves mark 0 to mark 1; the new mark 0 has nothing behind it. The points: mark, pair, end chain;
the pair 1 ≤₂ 2 becomes the pair 2 ≤₂ 3. -/
example : (Plan.mk .empty [duo]).run [1] 2 = ⟨.empty,[.empty,duo]⟩ ∧
    ((Plan.mk .empty [duo]).render 1).two = [(0,0),(1,1),(1,2),(2,2),(3,3),(3,4),(3,5),(4,4),(4,5),(5,5)] ∧
    ((Plan.mk .empty [.empty,duo]).render 1).two = [(0,0),(1,1),(2,2),(2,3),(3,3),(4,4),(4,5),(4,6),(5,5),(5,6),(6,6)] ∧
    (List.range 6).map ((Plan.mk .empty [duo]).place 1 Nat.succ 2) = [1,2,3,4,5,6] := by decide

end Twr

end LogicUnity.CrossRepo.MainTrack
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.Plan.program
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.code_value
