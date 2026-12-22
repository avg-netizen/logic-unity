import LogicUnity.CrossRepo.RoadCrossRootMixed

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
theorem read_step (v : Valid (stem++U)) (w : Valid (stem++(U++D))) (l : 0<U.length)
    (y : slot U < p) (e : p < slot (U++D)) (u : Root (lay (p-3) (U++D) U)) :
    rawStep (stem++(U++D)++[readAt (slot U) p (slot (U++D))]) 0 = some (lay (p-3) (U++D) U) := by
  have g4 := slot_gt l
  have cp := copy_readAt v w l y e
  have t := readAt_upper g4 y e
  have g : Raw.case (stem++(U++D)++[readAt (slot U) p (slot (U++D))])=.M := by
    have z : (stem++(U++D)++[readAt (slot U) p (slot (U++D))]).length≠2 := by simp; omega
    rw [Raw.case,if_neg z,cp,if_neg (by simp)]
    rw [kind_concat (by simp; omega)]
    simp [readAt]
  have mm := M_of_triv cp (fun r j z=>by simpa using u.stable [] r j z)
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
theorem coeff_step (g : Jumps T F) (h : Block U z) (e : (ω:O)^z=z) (l : 0<U.length)
    (k : Block V a) :
    rawStep (stem ++ (U ++ Product.withReader (atBlock V) T (slot U))) 0 =
      some (stem ++ (U ++ inscribe (atBlock V) U T (slot U))) := by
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
  have st := read_step h.root.valid b.root.valid l p q u
  have eq : stem ++ (U ++ Product.withReader (atBlock V) T (slot U)) =
      stem++(U++Product.attach (atBlock V) T (slot U))++
        [readAt (slot U) (slot (U++T (slot U)))
          (slot (U++Product.attach (atBlock V) T (slot U)))] := by
    rw [Product.withReader,slot_add,slot_add]
    simp only [List.append_assoc]
  rw [eq,st,coef_lay]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
