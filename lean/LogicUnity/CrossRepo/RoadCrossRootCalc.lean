import LogicUnity.CrossRepo.RoadCrossRootMixed

/-!
# CROSS-ROOT: the cone law for position and coefficient blocks, and the first Mixed rank above `C`

Round 1 left open whether the rebased tape of `seed_free_base` is the child of an accepted
chain name. It is, at every chain root and for every base step `T` with `Jumps T F`.

* `InPlace`: descent of a linked block by prefixes, transient calls, and limit calls at a
  pointer above the root. `InPlace.under`: such a descent is a descent of every tape that
  carries the block as a layer (position block or coefficient block).
* `close_child`, `self_step`, `frame_step`, `coeff_step`: the four literal calls. A closing
  row doubles its segment; the reading row of `movePosition` writes the base block as the
  position; an initial node in the position doubles the position frame; the reading row
  after a position frame writes the base block as the coefficient.
* `cone_inscribe`: from `U ++ movePosition T (slot U)` the cone reaches
  `U ++ inscribe (atBlock V) W T (slot U)` whenever the initial node over `V` and the block
  `W` are in-place descendants of `U`.
* `seed_inplace`: the first chain root minus its last row descends in place to the initial
  node over the seed block. Only the first row of the base step is used.
* `first_named`: the tape `rebased T factorRows` is the child of an accepted name of root 0
  denoting the rank of `move seed seed d kids []`. `stage_named`: the same at root `n`.
* `trans`, `cmpFirst`: the translation and the comparison on the tapes `firstTape T n`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P Q N U V W D B X : Pat} {a b z : O} {p i m pivot : ℕ}
variable {t : Row × ℕ}

/-- The children of a closing row are the doubled sequences. -/
theorem close_step (h : Block (U++V) a) (l : 0 < V.length) (m : ℕ) :
    E (stem ++ closeAt U V) m = some (stem ++ sequence U V (2^m)) := by
  have v : Solid (Above.leaf++U++V) a := by rw [List.append_assoc]; exact h.powered
  have s : 3 < point (Above.leaf++U) := point_gt (by simp [Above.leaf])
  have split : base++((Above.leaf++U)++V)=(base++(Above.leaf++U))++V := (List.append_assoc ..).symm
  have f : (base++(Above.leaf++U)).length+1=point (Above.leaf++U) := rfl
  have bd := valid_suffix_bounds v.ok split f
  have call : E (base++push ((Above.leaf++U)++V) (point (Above.leaf++U))) m =
      some (base++repeats (Above.leaf++U) V (2^m)) := by
    rw [Above.push,← List.append_assoc base,split]
    simpa only [repeats,layout_copies _ _ l bd,List.append_assoc] using
      (E_suffix f s.le l bd (point ((Above.leaf++U)++V)) m)
  rw [Above.push,List.append_assoc Above.leaf U V,as_point,as_point] at call
  simpa only [closeAt,Product.sequence,repeats,stem,as_point,List.append_assoc] using call

/-- A reading row is one transient call; its child is the base block copied at the pointer. -/
theorem read_M (v : Valid (stem++U)) (w : Valid (stem++(U++D))) (l : 0<U.length)
    (y : slot U < p) (e : p < slot (U++D)) (u : Root (lay (p-3) (U++D) U)) :
    Raw.case (stem++(U++D)++[readAt (slot U) p (slot (U++D))])=.M ∧
      M (stem++(U++D)++[readAt (slot U) p (slot (U++D))]) = some (lay (p-3) (U++D) U) := by
  have cp := copy_readAt v w l y e
  have g : Raw.case (stem++(U++D)++[readAt (slot U) p (slot (U++D))])=.M := by
    have z : (stem++(U++D)++[readAt (slot U) p (slot (U++D))]).length≠2 := by simp; omega
    rw [Raw.case,if_neg z,cp,if_neg (by simp)]
    rw [kind_concat (by simp; omega)]
    simp [readAt]
  exact ⟨g,M_of_triv cp (fun r j z=>by simpa using u.stable [] r j z)⟩

theorem read_step (v : Valid (stem++U)) (w : Valid (stem++(U++D))) (l : 0<U.length)
    (y : slot U < p) (e : p < slot (U++D)) (u : Root (lay (p-3) (U++D) U)) :
    rawStep (stem++(U++D)++[readAt (slot U) p (slot (U++D))]) 0 = some (lay (p-3) (U++D) U) := by
  obtain ⟨g,mm⟩ := read_M v w l y e u
  simp only [rawStep,g,↓reduceIte]
  exact mm

/-- A transient call on a linked block is the same call under any layer. -/
theorem lay_m (h : Block B a) (k : Block (D++[t]) b) (hi : Upper t)
    (e : M (stem++(D++[t])) = some (stem++W)) :
    rawStep (lay pivot B (D++[t])) 0 = some (lay pivot B W) ∧
      rawStep (stem++(D++[t])) 0 = some (stem++W) ∧ Linked W := by
  obtain ⟨g0,g,r⟩ := upper_calls (pivot:=pivot) h k hi
  obtain ⟨W',eq,j,lk⟩ := r _ e
  obtain rfl := List.append_cancel_left eq
  exact ⟨by simp [rawStep,g,j],by simp [rawStep,g0,e],lk⟩

/-- A limit call at a pointer above the root of a linked block is the same call under any layer. -/
theorem lay_e (h : Block B a) (v : Valid (stem++D)) (s : Linked D) (lo : 4 ≤ p)
    (fit : p < slot D) (e : E (stem++(D++[nodeRow p (slot D)])) (m+1) = some (stem++W)) :
    rawStep (lay pivot B (D++[nodeRow p (slot D)])) m = some (lay pivot B W) ∧
      rawStep (stem++(D++[nodeRow p (slot D)])) m = some (stem++W) ∧ Linked W := by
  have big : 4 ≤ slot D := by rw [slot_eq]; omega
  have r := later_calls (pivot:=pivot) h v s lo (by simpa [slot] using fit) big (m+1)
  obtain ⟨W',eq,j,lk⟩ := r _ e
  obtain rfl := List.append_cancel_left eq
  obtain ⟨g0,g⟩ := node_tags (pivot:=pivot) (U:=B) (D:=D) (by omega : 3 ≤ p) big
  exact ⟨by simp [rawStep,g,j],by simp [rawStep,g0,e],lk⟩

theorem reach_pre (h : Root N) (pre : U <+: N) (two : 2 ≤ U.length) : Reaches N U := by
  have e := RawStablePrefixAccess.complete_prefix_reached h.valid h.stable h.ranked two
    pre.length_le
  rwa [← List.prefix_iff_eq_take.mp pre] at e

theorem reach_walk (w : Reaches P Q) : ∃ xs, walk rawStep P xs = some Q := by
  induction w with
  | refl => exact ⟨[],rfl⟩
  | tail _ step ih =>
    obtain ⟨xs,e⟩ := ih
    obtain ⟨i,f⟩ := step
    exact ⟨i::xs,by simp [walk,f,e]⟩

theorem lay_mono (h : V <+: W) : lay pivot B V <+: lay pivot B W := by
  obtain ⟨Y,rfl⟩ := h
  exact ⟨relabel pivot B.length Y,by simp [lay,relabel]⟩

theorem lay_len (pivot : ℕ) (B V : Pat) : (lay pivot B V).length = 3 + B.length + V.length := by
  simp [lay,relabel]
  omega

/-- A linked block descends in place: by prefixes, by transient calls, and by limit calls at a
pointer above its root. Calls at an initial node `D ++ [nodeRow 3 _]` are excluded. -/
inductive InPlace : Pat → Pat → Prop
  | refl (V : Pat) : InPlace V V
  | pre {V W X : Pat} : W <+: V → InPlace W X → InPlace V X
  | upper {D W X : Pat} {t : Row × ℕ} : Upper t → M (stem++(D++[t])) = some (stem++W) →
      InPlace W X → InPlace (D++[t]) X
  | node {D W X : Pat} {p m : ℕ} : 4 ≤ p → p < slot D →
      E (stem++(D++[nodeRow p (slot D)])) (m+1) = some (stem++W) → InPlace W X →
      InPlace (D++[nodeRow p (slot D)]) X

/-- In-place descent of a block is a descent of every tape that carries the block as a layer. -/
theorem InPlace.under (h : Block B a) (d : InPlace V X) :
    ∀ {b : O}, Block V b → Root (lay pivot B V) →
      Reaches (lay pivot B V) (lay pivot B X) ∧ ∃ c, Block X c := by
  induction d with
  | refl V => exact fun {b} k _ => ⟨Reaches.refl _,b,k⟩
  | @pre V W X pw d ih =>
    intro b k r
    obtain ⟨Y,rfl⟩ := pw
    have rw := k.root.reached (reach_pre k.root
      ((List.prefix_append_right_inj _).mpr (List.prefix_append W Y)) (by rw [stem_len]; omega))
    obtain ⟨c,rc⟩ := rw.ranked
    have r1 := reach_pre r (lay_mono (pivot:=pivot) (B:=B) (List.prefix_append W Y))
      (by rw [lay_len]; omega)
    obtain ⟨r2,out⟩ := ih ⟨(Linked.cat.mp k.linked).1,rw,rc⟩ (r.reached r1)
    exact ⟨r1.trans r2,out⟩
  | @upper D W X t hi e d ih =>
    intro b k r
    obtain ⟨st,s0,lk⟩ := lay_m (pivot:=pivot) h k hi e
    have rw := k.root.child s0
    obtain ⟨c,rc⟩ := rw.ranked
    have r1 : Reaches (lay pivot B (D++[t])) (lay pivot B W) := Reaches.call ⟨0,st⟩
    obtain ⟨r2,out⟩ := ih ⟨lk,rw,rc⟩ (r.reached r1)
    exact ⟨r1.trans r2,out⟩
  | @node D W X p m lo fit e d ih =>
    intro b k r
    obtain ⟨_,kD,_⟩ := k.prefix
    obtain ⟨st,s0,lk⟩ := lay_e (pivot:=pivot) h kD.root.valid kD.linked lo fit e
    have rw := k.root.child s0
    obtain ⟨c,rc⟩ := rw.ranked
    have r1 : Reaches (lay pivot B (D++[nodeRow p (slot D)])) (lay pivot B W) := Reaches.call ⟨m,st⟩
    obtain ⟨r2,out⟩ := ih ⟨lk,rw,rc⟩ (r.reached r1)
    exact ⟨r1.trans r2,out⟩

theorem close_child (h : Block (U++V) a) (l : 0 < V.length) (m : ℕ) :
    rawStep (stem ++ closeAt U V) m = some (stem ++ Product.sequence U V (2^(m+1))) := by
  have big : 4 ≤ slot (U++V) := by rw [slot_eq]; omega
  have lo : 3 ≤ slot U := by rw [slot_eq]; omega
  obtain ⟨c,_⟩ := node_tags (pivot:=0) (U:=[]) (D:=U++V) (p:=slot U) (i:=slot (U++V)) lo big
  have c' : Raw.case (stem ++ closeAt U V) = .limit := c
  simp only [rawStep,c']
  exact close_step h l (m+1)

/-- A position frame over a block is a layer over the frame of the unit position. -/
theorem pos_lay (T : ℕ → Pat) (U V : Pat) :
    stem ++ (U ++ Product.attach (atBlock V) T (slot U)) =
      lay (slot (U++Product.attach pairAt T (slot U))-3)
        (U++Product.attach (atBlock []) T (slot U)) V := by
  unfold atBlock
  rw [extend_layer,as_layer]

/-- A coefficient is a layer over the tape with the bare position frame. -/
theorem coef_lay (A : ℕ → ℕ → Pat) (T : ℕ → Pat) (U V : Pat) :
    stem ++ (U ++ inscribe A V T (slot U)) =
      lay (slot (U++T (slot U))-3) (U++Product.attach A T (slot U)) V := by
  rw [inscribe_layer,as_layer]

/-- The reading row of `movePosition` writes the base block as the position. -/
theorem self_step (g : Jumps T F) (h : Block U z) (e : (ω:O)^z=z) (l : 0<U.length) :
    rawStep (stem ++ (U ++ movePosition T (slot U))) 0 =
      some (stem ++ (U ++ Product.attach (atBlock U) T (slot U))) := by
  have g4 := slot_gt l
  have p : slot U < slot (U++Product.attach pairAt T (slot U)) := by
    rw [slot_add]
    exact Nat.lt_add_of_pos_right ((pair_frame.attach g.toSegment).pos g4)
  have q : slot (U++Product.attach pairAt T (slot U)) <
      slot (U++Product.attach (atBlock []) T (slot U)) := by
    rw [atBlock,extend_open,slot_add (_++_)]
    exact Nat.lt_add_of_pos_right (show 0<2 by decide)
  have b := (unit.position.atOne g).step h e l
  have w := (h.position.atOne g).step h e l
  have u : Root (lay (slot (U++Product.attach pairAt T (slot U))-3)
      (U++Product.attach (atBlock []) T (slot U)) U) := by
    rw [← pos_lay]
    exact w.root
  have st := read_step h.root.valid b.root.valid l p q u
  have eq : stem ++ (U ++ movePosition T (slot U)) =
      stem++(U++Product.attach (atBlock []) T (slot U))++
        [readAt (slot U) (slot (U++Product.attach pairAt T (slot U)))
          (slot (U++Product.attach (atBlock []) T (slot U)))] := by
    rw [movePosition,slot_add,slot_add]
    simp only [List.append_assoc]
  rw [eq,st,pos_lay]

/-- At an initial node the position frame is doubled. -/
theorem frame_step (g : Jumps T F) (h : Block U z) (e : (ω:O)^z=z) (l : 0<U.length)
    (k : Block V a) :
    rawStep (stem ++ (U ++ Product.attach (atBlock (V++[nodeRow 3 (slot V)])) T (slot U))) 0 =
      some (stem ++ (U ++ Product.attach (extendBy V (atBlock V)) T (slot U))) := by
  have hb := (k.position.atOne g).step h e l
  unfold atBlock at hb ⊢
  rw [extend_open] at hb
  have len : 0 < (Product.placed (arityPair (slot U) (slot (U++T (slot U)))) V
      (slot (U++Product.attach pairAt T (slot U)))).length := by
    rw [Product.placed,List.length_append]
    exact Nat.add_pos_left (show 0<2 by decide) _
  have st := close_child hb len 0
  rw [extend_open,placed_first (arityPair (slot U) (slot (U++T (slot U)))) _ _
    (show 0<2 by decide),st,extend_iter pair_frame g.toSegment l V (2^(0+1))]
  rfl

theorem reader_prefix (A : ℕ → ℕ → Pat) (T : ℕ → Pat) (X : Pat) (j : ℕ) :
    Product.withReader A T j <+: Product.attach (extendBy X A) T j := by
  unfold Product.withReader Product.attach extendBy Product.placed arityPair
  simp only [List.append_assoc]
  refine (List.prefix_append_right_inj _).mpr ((List.prefix_append_right_inj _).mpr ?_)
  rw [List.length_append,← Nat.add_assoc]
  exact ⟨_,rfl⟩

/-- The reading row after a position frame writes the base block as the coefficient. -/
theorem coeff_M (g : Jumps T F) (h : Block U z) (e : (ω:O)^z=z) (l : 0<U.length)
    (k : Block V a) :
    Upper (readAt (slot U) (slot (U++T (slot U)))
        (slot (U++Product.attach (atBlock V) T (slot U)))) ∧
      M (stem++(U++Product.attach (atBlock V) T (slot U))++
        [readAt (slot U) (slot (U++T (slot U)))
          (slot (U++Product.attach (atBlock V) T (slot U)))]) =
        some (lay (slot (U++T (slot U))-3) (U++Product.attach (atBlock V) T (slot U)) U) ∧
      rawStep (stem++(U++Product.attach (atBlock V) T (slot U))++
        [readAt (slot U) (slot (U++T (slot U)))
          (slot (U++Product.attach (atBlock V) T (slot U)))]) 0 =
        some (lay (slot (U++T (slot U))-3) (U++Product.attach (atBlock V) T (slot U)) U) := by
  have g4 := slot_gt l
  have t := k.position
  have p : slot U < slot (U++T (slot U)) := by
    rw [slot_add]
    exact Nat.lt_add_of_pos_right (g.pos g4)
  have q : slot (U++T (slot U)) < slot (U++Product.attach (atBlock V) T (slot U)) := by
    rw [slot_add,slot_add,Product.attach,List.length_append,←Nat.add_assoc]
    exact Nat.lt_add_of_pos_right (t.pos _ _)
  have b := (t.atOne g).step h e l
  have w := (t.coefficient h g).step h e l
  have u : Root (lay (slot (U++T (slot U))-3) (U++Product.attach (atBlock V) T (slot U)) U) := by
    rw [← coef_lay]
    exact w.root
  exact ⟨readAt_upper g4 p q,(read_M h.root.valid b.root.valid l p q u).2,
    read_step h.root.valid b.root.valid l p q u⟩

theorem reader_eq (A : ℕ → ℕ → Pat) (T : ℕ → Pat) (U : Pat) :
    U ++ Product.withReader A T (slot U) = U++Product.attach A T (slot U)++
      [readAt (slot U) (slot (U++T (slot U))) (slot (U++Product.attach A T (slot U)))] := by
  rw [Product.withReader,slot_add,slot_add]
  simp only [List.append_assoc]

theorem coeff_step (g : Jumps T F) (h : Block U z) (e : (ω:O)^z=z) (l : 0<U.length)
    (k : Block V a) :
    rawStep (stem ++ (U ++ Product.withReader (atBlock V) T (slot U))) 0 =
      some (stem ++ (U ++ inscribe (atBlock V) U T (slot U))) := by
  rw [reader_eq,← List.append_assoc,(coeff_M g h e l k).2.2,coef_lay]

/-- From the self-position tape the cone reaches the doubled position frame of every block
whose initial node is an in-place descendant of the base. -/
theorem frames_reached (g : Jumps T F) (hU : Block U z) (e : (ω:O)^z=z) (l : 0<U.length)
    (hV : Block V a) (dV : InPlace U (V++[nodeRow 3 (slot V)])) :
    Reaches (stem ++ (U ++ movePosition T (slot U)))
      (stem ++ (U ++ Product.attach (extendBy V (atBlock V)) T (slot U))) := by
  have r0 : Root (stem ++ (U ++ movePosition T (slot U))) := (g.self_position hU e l).root
  have a1 : Reaches (stem ++ (U ++ movePosition T (slot U)))
      (stem ++ (U ++ Product.attach (atBlock U) T (slot U))) :=
    Reaches.call ⟨0,self_step g hU e l⟩
  have r1 := r0.reached a1
  have hB := (unit.position.atOne g).step hU e l
  have a2 : Reaches (stem ++ (U ++ Product.attach (atBlock U) T (slot U)))
      (stem ++ (U ++ Product.attach (atBlock (V++[nodeRow 3 (slot V)])) T (slot U))) := by
    rw [pos_lay T U U,pos_lay T U (V++[nodeRow 3 (slot V)])]
    exact (InPlace.under hB dV hU (by rw [← pos_lay]; exact r1)).1
  have a3 : Reaches (stem ++ (U ++ Product.attach (atBlock (V++[nodeRow 3 (slot V)])) T (slot U)))
      (stem ++ (U ++ Product.attach (extendBy V (atBlock V)) T (slot U))) :=
    Reaches.call ⟨0,frame_step g hU e l hV⟩
  exact a1.trans (a2.trans a3)

/-- **The cone law.** From the self-position tape over a base block `U`, the cone reaches the
tape with position block `V` and coefficient block `W` over `U`, for every `V` whose
initial node and every `W` that are in-place descendants of `U`. -/
theorem cone_inscribe (g : Jumps T F) (hU : Block U z) (e : (ω:O)^z=z) (l : 0<U.length)
    (hV : Block V a) (dV : InPlace U (V++[nodeRow 3 (slot V)])) (dW : InPlace U W) :
    Reaches (stem ++ (U ++ movePosition T (slot U)))
        (stem ++ (U ++ inscribe (atBlock V) W T (slot U))) ∧ ∃ b, Block W b := by
  have r0 : Root (stem ++ (U ++ movePosition T (slot U))) := (g.self_position hU e l).root
  have a3 := frames_reached g hU e l hV dV
  have r3 := r0.reached a3
  have a4 : Reaches (stem ++ (U ++ Product.attach (extendBy V (atBlock V)) T (slot U)))
      (stem ++ (U ++ Product.withReader (atBlock V) T (slot U))) :=
    reach_pre r3 ((List.prefix_append_right_inj stem).mpr ((List.prefix_append_right_inj U).mpr
      (reader_prefix (atBlock V) T V (slot U)))) (by rw [stem_len]; omega)
  have r4 := r3.reached a4
  have a5 : Reaches (stem ++ (U ++ Product.withReader (atBlock V) T (slot U)))
      (stem ++ (U ++ inscribe (atBlock V) U T (slot U))) :=
    Reaches.call ⟨0,coeff_step g hU e l hV⟩
  have r5 := r4.reached a5
  have hB' := (hV.position.atOne g).step hU e l
  have a6 := InPlace.under (pivot:=slot (U++T (slot U))-3) hB' dW hU
    (by rw [← coef_lay]; exact r5)
  rw [← coef_lay,← coef_lay] at a6
  exact ⟨a3.trans (a4.trans (a5.trans a6.1)),a6.2⟩

/-! ## The first chain root -/

theorem root_child (g : Jumps T F) :
    rawStep (family T 0) 0 = some (stem ++ (bRows T 0 ++ movePosition T (slot (bRows T 0)))) := by
  have s := g.toSegment.movePosition
  have l0 : 0 < factorRows.length := by decide
  have l : 0 < (movePosition T (slot factorRows)).length := s.pos (slot_gt l0)
  have st : rawStep (stem ++ closeAt factorRows (movePosition T (slot factorRows))) 0 =
      some (stem ++ Product.sequence factorRows (movePosition T (slot factorRows)) (2^(0+1))) :=
    close_child (bBlock g 0) l 0
  have eq : family T 0 = stem ++ closeAt factorRows (movePosition T (slot factorRows)) := by
    rw [← cap_eq]
    rfl
  have one : Product.sequence factorRows (movePosition T (slot factorRows)) 1 = bRows T 0 := by
    simp only [Product.sequence,copies_one]
    rfl
  rw [eq,st,show 2^(0+1) = 1+1 from rfl,s.repeat_step l0 1,one]

def x2 : Pat := factorRows ++ [nodeRow 4 9,([4,9,10,11],1),([4,9,10,11,12],2),([10,11,12,13],1)]

theorem stub_call : M (stem ++ (factorRows ++ [stub (slot factorRows)])) =
    some (stem ++ (x2 ++ [nodeRow 11 (slot x2)])) := by decide

theorem copy_call : E (stem ++ (x2 ++ [nodeRow 11 (slot x2)])) (0+1) =
    some (stem ++ ((factorRows ++ [nodeRow 4 (slot factorRows)]) ++
      [([4,9,10,11],1),([4,9,10,11,12],2),([10,11,12,13],1),([4,9,10,13,14],2),
        ([10,13,14,15],1)])) := by decide

theorem root_call : E (stem ++ (factorRows ++ [nodeRow 4 (slot factorRows)])) (0+1) =
    some (stem ++ ((factorRows ++ [nodeRow 3 (slot factorRows)]) ++
      [([3,9,10,11],1),([3,9,10,11,12],2),([10,11,12,13],1),nodeRow 11 13])) := by decide

/-- The seed block, followed by any base step, descends in place to the initial node over
the seed block. Only the first row of the step is used, and every `Segment` starts with it. -/
theorem seed_inplace (s : Segment T) :
    InPlace (bRows T 0) (factorRows ++ [nodeRow 3 (slot factorRows)]) := by
  obtain ⟨R,hR⟩ := s.head (slot factorRows) (by decide)
  have pre : factorRows ++ [stub (slot factorRows)] <+: bRows T 0 := by
    refine (List.prefix_append_right_inj _).mpr ?_
    change [stub (slot factorRows)] <+: movePosition T (slot factorRows)
    unfold movePosition Product.attach
    rw [hR]
    exact ⟨_,rfl⟩
  exact .pre pre (.upper (stub_form (by decide)) stub_call
    (.node (by decide) (by decide) copy_call (.pre (List.prefix_append _ _)
      (.node (by decide) (by decide) root_call (.pre (List.prefix_append _ _) (.refl _))))))

/-- The tape with position block the seed, coefficient block `W`, over the first chain root
minus its last row. -/
def rebased (T : ℕ → Pat) (W : Pat) : Pat :=
  stem ++ (bRows T 0 ++ inscribe (atBlock factorRows) W T (slot (bRows T 0)))

theorem base_eps (g : Jumps T F) :
    (ω:O)^(nextOf (firstLevel (stage F 0) coreBound) coreBound) =
      nextOf (firstLevel (stage F 0) coreBound) coreBound := by
  have j := factor_block.position.atOne (support g 0)
  obtain ⟨x,ex⟩ := (next_spec j.normal coreBound).1.2
  rw [← ex]
  exact j.eps x

theorem base_pos (T : ℕ → Pat) : 0 < (bRows T 0).length := by
  rw [bRows,List.length_append]
  exact Nat.lt_of_lt_of_le (show 0 < factorRows.length by decide) (Nat.le_add_right _ _)

/-- Every such tape whose coefficient block is an in-place descendant of the base is in the
cone of the first chain root. -/
theorem rebased_reached (g : Jumps T F) (dW : InPlace (bRows T 0) W) :
    Reaches (family T 0) (rebased T W) := by
  have a0 : Reaches (family T 0) (stem ++ (bRows T 0 ++ movePosition T (slot (bRows T 0)))) :=
    Reaches.call ⟨0,root_child g⟩
  exact a0.trans (cone_inscribe g (bBlock g 0) (base_eps g) (base_pos T) factor_block
    (seed_inplace g.toSegment) dW).1

theorem rebased_rank (g : Jumps T F) (hW : Block W b) :
    HasRankRaw (rebased T W)
      (nextOf (level coreBound F b) (nextOf (firstLevel F coreBound) coreBound)) :=
  ((linked_level factor_block hW g).step (bBlock g 0) (base_eps g) (base_pos T)).rank

theorem rebased_mono {W' : Pat} (pre : W <+: W') : rebased T W <+: rebased T W' := by
  unfold rebased
  rw [coef_lay,coef_lay]
  exact lay_mono pre

theorem located_at (g : Jumps T F) {n k : ℕ} {xs : List ℕ}
    (w : walk rawStep (family T n) xs = some N) (two : 2 ≤ k) (lt : k < N.length) :
    ∃ c, nameChild T (n,c) = some (N.take k) := by
  have hN := root_walk (rootAt g n).1 w
  have hU := hN.reached
    (RawStablePrefixAccess.complete_prefix_reached hN.valid hN.stable hN.ranked two lt.le)
  obtain ⟨x,ra⟩ := hN.ranked
  obtain ⟨y,rb⟩ := hU.ranked
  obtain ⟨ys,e⟩ := prefix_named ra hN rb (List.take_prefix k N)
    (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
  refine ⟨number (xs++ys),?_⟩
  rw [nameChild]
  dsimp only
  rw [path_number,childAt_append w]
  exact e

/-- Proper prefixes of in-place descendants of the base are coefficient blocks of named tapes. -/
theorem rebased_named (g : Jumps T F) {W' : Pat} (dW : InPlace (bRows T 0) W')
    (pre : W <+: W') (lt : W.length < W'.length) :
    ∃ c, nameChild T (0,c) = some (rebased T W) := by
  obtain ⟨xs,w⟩ := reach_walk (rebased_reached g dW)
  have p := rebased_mono (T:=T) pre
  have big : (rebased T W).length < (rebased T W').length := by
    unfold rebased
    rw [coef_lay,coef_lay,lay_len,lay_len]
    omega
  have two : 2 ≤ (rebased T W).length := by
    unfold rebased
    rw [coef_lay,lay_len]
    omega
  obtain ⟨c,k⟩ := located_at g w two big
  exact ⟨c,by rw [k,← List.prefix_iff_eq_take.mp p]⟩

theorem seed_named (g : Jumps T F) : ∃ c, nameChild T (0,c) = some (rebased T factorRows) := by
  have lt : factorRows.length < (bRows T 0).length := by
    have l : 0 < (movePosition T (slot factorRows)).length :=
      g.toSegment.movePosition.pos (slot_gt (by decide))
    change _ < (factorRows ++ movePosition T (slot factorRows)).length
    rw [List.length_append]
    omega
  exact rebased_named g (.refl _) (List.prefix_append _ _) lt

/-- **First deliverable.** The first Mixed rank above `C` has an accepted name in the first
chain root: the name of the tape `rebased T factorRows`. -/
theorem first_named (g : Jumps T F) {d : ℕ} {kids : Fin d → Mixed}
    (lv : (Mixed.move .seed .seed d kids []).legal) :
    ∃ c, nameChild T (0,c) = some (rebased T factorRows) ∧ accepts T (0,c) = true ∧
      denotes T (0,c) ((Mixed.move .seed .seed d kids []).rank F) := by
  obtain ⟨c,e⟩ := seed_named g
  obtain ⟨acc,_,x,rx,nx,_⟩ := nameChild_sound g e
  rw [hasRankRaw_unique rx (seed_free_base g lv).rank] at nx
  exact ⟨c,e,acc,nx⟩

/-! ## Every chain root: the first Mixed tape of each stage -/

/-- The source of the first Mixed tape above the seed. Its tape does not depend on the
children, since the index word is empty. -/
def first : Mixed := .move .seed .seed 0 Fin.elim0 []

theorem first_legal : first.legal := (Mixed.ok_iff _).mp (by decide)

/-- The Mixed tape `move seed seed` with empty index word, at the `n`-th base. -/
def firstTape (T : ℕ → Pat) (n : ℕ) : Pat :=
  stem ++ (factorRows ++ inscribe (atBlock factorRows) factorRows (lifted T n) (slot factorRows))

theorem firstTape_eq (T : ℕ → Pat) (n : ℕ) : firstTape T n = first.tape (lifted T n) := by
  unfold firstTape first Mixed.tape
  rw [Mixed.rows]
  unfold Diagram.following Diagram.baseStep indexed
  rw [build_zero]
  rfl

theorem firstTape_rank (g : Jumps T F) (n : ℕ) :
    HasRankRaw (firstTape T n) (first.rank (stage F n)) := by
  rw [firstTape_eq]
  exact (Mixed.literal (support g n) first first_legal).2

theorem stage_rank (g : Jumps T F) (n : ℕ) :
    HasRankRaw (rebased (lifted T n) factorRows) (first.rank (stage F n)) :=
  (seed_free_base (support g n) first_legal).rank

/-- At every chain root `n`: the rebased tape over the `n`-th base is the child of an
accepted name of that root, denoting the rank of the Mixed tape `firstTape T n`. -/
theorem stage_named (g : Jumps T F) (n : ℕ) :
    ∃ c, nameChild T (n,c) = some (rebased (lifted T n) factorRows) ∧ accepts T (n,c) = true ∧
      denotes T (n,c) (first.rank (stage F n)) := by
  obtain ⟨c,e⟩ := seed_named (support g n)
  have e' : nameChild T (n,c) = some (rebased (lifted T n) factorRows) := e
  obtain ⟨acc,_,x,rx,nx,_⟩ := nameChild_sound g e'
  rw [hasRankRaw_unique rx (stage_rank g n)] at nx
  exact ⟨c,e',acc,nx⟩

/-- Input: a tape alone. If it is the first Mixed tape of some stage below `fuel`, search for
the name of the rebased tape of that stage. -/
def trans (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option (ℕ × ℕ) :=
  ((List.range fuel).find? fun n => decide (P = firstTape T n)).bind fun n =>
    literal T fuel (rebased (lifted T n) factorRows)

variable {fuel : ℕ} {i : ℕ × ℕ}

theorem trans_sound (g : Jumps T F) (h : trans T fuel P = some i) :
    accepts T i = true ∧ ∃ x, HasRankRaw P x ∧ denotes T i x ∧ x < height F := by
  obtain ⟨n,f,s⟩ := Option.bind_eq_some_iff.mp h
  have eq : P = firstTape T n :=
    of_decide_eq_true (List.find?_some (p:=fun n => decide (P = firstTape T n)) f)
  obtain ⟨acc,_,x,rx,nx,lt⟩ := literal_sound g s
  rw [hasRankRaw_unique rx (stage_rank g n)] at nx lt
  exact ⟨acc,_,eq ▸ firstTape_rank g n,nx,lt⟩

theorem trans_halts (g : Jumps T F) (n : ℕ) : ∃ fuel i, trans T fuel (firstTape T n) = some i := by
  have some' : ((List.range (n+1)).find? fun m =>
      decide (firstTape T n = firstTape T m)).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨n,List.mem_range.mpr (Nat.lt_succ_self n),by simp⟩
  obtain ⟨m,fm⟩ := Option.isSome_iff_exists.mp some'
  obtain ⟨c,e,_⟩ := stage_named g m
  obtain ⟨f0,j,s⟩ := literal_halts_iff.mpr ⟨(m,c),e⟩
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (le_max_right f0 (n+1))
  refine ⟨max f0 (n+1),j,?_⟩
  rw [trans,hd,List.range_add,List.find?_append,fm]
  rw [← hd]
  exact literal_mono (le_max_left _ _) s

/-- The comparison of the rank of the input tape with the ordinal of a chain name. -/
def cmpFirst (T : ℕ → Pat) (fuel : ℕ) (P : Pat) (i : ℕ × ℕ) : Option Ordering :=
  (trans T fuel P).map fun j => cmpName T i j

theorem cmpFirst_spec (g : Jumps T F) {o : Ordering} (h : cmpFirst T fuel P i = some o)
    {x y : O} (r : HasRankRaw P x) (m : denotes T i y) : o.Compares y x := by
  obtain ⟨j,t,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_,x',rx,nx,_⟩ := trans_sound g t
  rw [← hasRankRaw_unique r rx] at nx
  exact cmpName_spec g nx i y m

theorem cmpFirst_halts (g : Jumps T F) (n : ℕ) (i : ℕ × ℕ) :
    ∃ fuel o, cmpFirst T fuel (firstTape T n) i = some o := by
  obtain ⟨fuel,j,t⟩ := trans_halts g n
  exact ⟨fuel,_,by rw [cmpFirst,t]; rfl⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.close_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.read_M
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.read_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.lay_m
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.lay_e
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.reach_pre
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.reach_walk
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.InPlace.under
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.close_child
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pos_lay
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.coef_lay
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.self_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.frame_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.reader_prefix
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.coeff_M
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.coeff_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.frames_reached
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.cone_inscribe
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.root_child
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.stub_call
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.copy_call
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.root_call
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.seed_inplace
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.rebased_reached
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.rebased_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.rebased_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.located_at
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.rebased_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.seed_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.first_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.firstTape_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.firstTape_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.stage_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.stage_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.trans_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.trans_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.cmpFirst_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.cmpFirst_halts
