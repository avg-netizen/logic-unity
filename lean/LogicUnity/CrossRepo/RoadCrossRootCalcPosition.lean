import LogicUnity.CrossRepo.RoadCrossRootCalcTower

/-!
# CROSS-ROOT: positions other than the seed

* `image_initial`: for an image `U ++ inscribe (atBlock V) W T (slot U)`, the same tape with
  the initial node over `W` as coefficient descends in place to the initial node over the
  image. With `cone_inscribe` this makes the image available as a position block.
* `second_named`: `move (move seed seed) seed` (empty index words) has an accepted name in
  the first chain root, for every base step.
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
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P Q N U V W D B X : Pat} {a b z : O} {p i m pivot : ℕ}
variable {t : Row × ℕ}

/-! ## The second base -/

/-- The first chain root minus its last row, followed by one more self-position segment. -/
def base2 (T : ℕ → Pat) : Pat := bRows T 0 ++ movePosition T (slot (bRows T 0))

noncomputable def rank1 (F : O → O) : O := nextOf (level coreBound F 1) coreBound
noncomputable def rank2 (F : O → O) : O := nextOf (level (rank1 F) F 1) (rank1 F)

theorem base2_block (g : Jumps T F) : Block (base2 T) (rank2 F) :=
  g.self_position (bBlock g 0) (base_eps g) (base_pos T)

theorem rank2_eps (g : Jumps T F) : (ω:O)^(rank2 F) = rank2 F := by
  obtain ⟨x,ex⟩ := (next_spec (level_normal g.normal g.eps (rank1 F) 1) (rank1 F)).1.2
  unfold rank2
  rw [← ex]
  exact (g.eps.atLevel g.normal _ _) x

theorem base2_len (T : ℕ → Pat) : 0 < (base2 T).length := by
  rw [base2,List.length_append]
  exact Nat.lt_of_lt_of_le (base_pos T) (Nat.le_add_right _ _)

theorem base2_reached (g : Jumps T F) :
    Reaches (family T 0) (stem ++ (base2 T ++ movePosition T (slot (base2 T)))) := by
  have s := g.toSegment.movePosition
  have l0 : 0 < factorRows.length := by decide
  have l : 0 < (movePosition T (slot factorRows)).length := s.pos (slot_gt l0)
  have st : rawStep (stem ++ closeAt factorRows (movePosition T (slot factorRows))) 1 =
      some (stem ++ Product.sequence factorRows (movePosition T (slot factorRows)) (2^(1+1))) :=
    close_child (bBlock g 0) l 1
  have eq : family T 0 = stem ++ closeAt factorRows (movePosition T (slot factorRows)) := by
    rw [← cap_eq]
    rfl
  have one : Product.sequence factorRows (movePosition T (slot factorRows)) 1 = bRows T 0 := by
    simp only [Product.sequence,copies_one]
    rfl
  have two : Product.sequence factorRows (movePosition T (slot factorRows)) 2 = base2 T := by
    rw [show 2 = 1+1 from rfl,s.repeat_step l0 1,one]
    rfl
  have three : Product.sequence factorRows (movePosition T (slot factorRows)) 3 =
      base2 T ++ movePosition T (slot (base2 T)) := by
    rw [show 3 = 2+1 from rfl,s.repeat_step l0 2,two]
  have r0 : Root (stem ++ closeAt factorRows (movePosition T (slot factorRows))) :=
    eq ▸ (rootAt g 0).1
  have a1 : Reaches (stem ++ closeAt factorRows (movePosition T (slot factorRows)))
      (stem ++ Product.sequence factorRows (movePosition T (slot factorRows)) (2^(1+1))) :=
    Reaches.call ⟨1,st⟩
  have r1 := r0.reached a1
  rw [eq,← three]
  exact a1.trans (reach_pre r1 ((List.prefix_append_right_inj stem).mpr
    (sequence_mono (by decide : 3 ≤ 2^(1+1)))) (by rw [stem_len]; omega))

/-- Over the second base: position block `V`, coefficient block a proper prefix of an in-place
descendant, is the child of an accepted name of the first root. -/
theorem position_named (g : Jumps T F) (hV : Block V a)
    (dV : InPlace (base2 T) (V++[nodeRow 3 (slot V)])) {W' : Pat} (dW : InPlace (base2 T) W')
    (pre : W <+: W') (lt : W.length < W'.length) :
    ∃ c, nameChild T (0,c) =
      some (stem ++ (base2 T ++ inscribe (atBlock V) W T (slot (base2 T)))) := by
  obtain ⟨xs,w⟩ := reach_walk ((base2_reached g).trans
    (cone_inscribe g (base2_block g) (rank2_eps g) (base2_len T) hV dV dW).1)
  have p : stem ++ (base2 T ++ inscribe (atBlock V) W T (slot (base2 T))) <+:
      stem ++ (base2 T ++ inscribe (atBlock V) W' T (slot (base2 T))) := by
    rw [coef_lay,coef_lay]
    exact lay_mono pre
  obtain ⟨c,k⟩ := located_at g w
    (k:=(stem ++ (base2 T ++ inscribe (atBlock V) W T (slot (base2 T)))).length)
    (by rw [stem_len]; omega) (by rw [coef_lay,coef_lay,lay_len,lay_len]; omega)
  exact ⟨c,by rw [k,← List.prefix_iff_eq_take.mp p]⟩

/-! ## The test case `move (move seed seed) seed` -/

/-- The rows of the image of `move seed seed`. -/
def sRows (T : ℕ → Pat) : Pat :=
  bRows T 0 ++ inscribe (atBlock factorRows) factorRows T (slot (bRows T 0))

def second : Mixed := .move first .seed 0 Fin.elim0 []

theorem second_legal : second.legal := ⟨first_legal,trivial,fun i => i.elim0,first_legal.2.2.2⟩

theorem sRows_block (g : Jumps T F) : Block (sRows T) (first.rank F) := seed_free_base g first_legal

theorem first_rank (g : Jumps T F) :
    first.rank F = nextOf (level coreBound F coreBound) coreBound := by
  rw [first,move_rank g first_legal,seed_rank g]

theorem second_rank (g : Jumps T F) :
    second.rank F = nextOf (level (first.rank F) F coreBound) (first.rank F) := by
  rw [second,move_rank g second_legal,seed_rank g]

theorem rank1_lt (g : Jumps T F) : rank1 F < first.rank F := (tower_block g 0).2

theorem rank_window (g : Jumps T F) :
    first.rank F ≤ rank2 F ∧ rank2 F < second.rank F := by
  have v := g.normal
  have e := g.eps
  have n1 := level_normal v e (rank1 F) 1
  have s2 := next_spec n1 (rank1 F)
  have c1 : coreBound < rank1 F := (next_spec (level_normal v e coreBound 1) coreBound).1.1
  have c2 : coreBound < rank2 F := c1.trans s2.1.1
  constructor
  · rw [first_rank g]
    refine (next_spec (level_normal v e coreBound coreBound) coreBound).2 ⟨c2,rank2 F,?_⟩
    exact prior_fixed v e c1 s2.1.2 c2
  · rw [second_rank g]
    have sr := next_spec (level_normal v e (first.rank F) coreBound) (first.rank F)
    have mem : nextOf (level (first.rank F) F coreBound) (first.rank F) ∈
        Set.range (firstLevel F (first.rank F)) :=
      thin v e le_rfl strong.le (zero_lt_one.trans strong) sr.1.2
    have big : rank1 F < nextOf (level (first.rank F) F coreBound) (first.rank F) :=
      (rank1_lt g).trans sr.1.1
    have fixed := prior_fixed v e (b:=1) (rank1_lt g) mem
      (strong.trans (c1.trans big))
    obtain ⟨u,hu⟩ := sr.1.2
    have eps : (ω:O)^(nextOf (level (first.rank F) F coreBound) (first.rank F)) =
        nextOf (level (first.rank F) F coreBound) (first.rank F) := by
      rw [← hu]
      exact (e.atLevel v _ _) u
    have lt := (eps_limit eps).add_one_lt big
    have le : rank2 F ≤ level (rank1 F) F 1 (rank1 F+1) :=
      s2.2 ⟨(lt_add_one _).trans_le n1.strictMono.le_apply,_,rfl⟩
    exact le.trans_lt ((n1.strictMono lt).trans_eq fixed)

/-- The image of `move (move seed seed) seed`: position block the image of `move seed seed`,
coefficient block the seed, over the second base. -/
def secondImage (T : ℕ → Pat) : Pat :=
  stem ++ (base2 T ++ inscribe (atBlock (sRows T)) factorRows T (slot (base2 T)))

theorem secondImage_rank (g : Jumps T F) : HasRankRaw (secondImage T) (second.rank F) := by
  rw [second_rank g]
  exact (free_base g (sRows_block g) factor_block (base2_block g) (rank2_eps g) (base2_len T)
    (rank_window g).1 (second_rank g ▸ (rank_window g).2)).rank

/-- The name of `move (move seed seed) seed`, given the one reachability statement: the
initial node over the image of `move seed seed` is an in-place descendant of the second base. -/
theorem second_named_of (g : Jumps T F)
    (dV : InPlace (base2 T) (sRows T ++ [nodeRow 3 (slot (sRows T))])) :
    ∃ c, nameChild T (0,c) = some (secondImage T) ∧ accepts T (0,c) = true ∧
      denotes T (0,c) (second.rank F) := by
  have lt : factorRows.length < (base2 T).length := by
    have := base_pos T
    rw [base2,List.length_append]
    change factorRows.length < (factorRows ++ movePosition T (slot factorRows)).length + _
    rw [List.length_append]
    have l : 0 < (movePosition T (slot factorRows)).length :=
      g.toSegment.movePosition.pos (slot_gt (by decide))
    omega
  have pre : factorRows <+: base2 T :=
    (List.prefix_append factorRows _).trans (List.prefix_append (bRows T 0) _)
  obtain ⟨c,e⟩ := position_named g (sRows_block g) dV (.refl _) pre lt
  obtain ⟨acc,_,x,rx,nx,_⟩ := nameChild_sound g e
  rw [hasRankRaw_unique rx (secondImage_rank g)] at nx
  exact ⟨c,e,acc,nx⟩

/-! ## In-place forms of the literal calls -/

theorem inplace_close (h : Block (U++V) a) (l : 0 < V.length) (hl : 0 < U.length) (m : ℕ)
    (d : InPlace (Product.sequence U V (2^(m+1))) X) : InPlace (closeAt U V) X := by
  have g4 := slot_gt hl
  have lt : slot U < slot (U++V) := by rw [slot_add]; omega
  exact .node (D:=U++V) (p:=slot U) (by omega) lt (close_step h l (m+1)) d

theorem inplace_stub (h : Block U a) (n : 0 < U.length) (d : InPlace (layer 1 U U) X) :
    InPlace (U ++ [stub (slot U)]) X := by
  have k := h.opow h n
  have step := M_of_triv (diagonal_copy h.root.valid n)
    (fun r m z=>by simpa using k.root.stable [] r m z)
  refine .upper (stub_form (slot_gt n)) ?_ d
  rw [← List.append_assoc]
  exact step

theorem inplace_back (h : Block U a) (w : Block (U++D) b) (l : 0<U.length) (n : 0<D.length)
    (d : InPlace (layer (slot U-3) (U++D) U) X) :
    InPlace ((U++D)++[back (slot U) (slot (U++D))]) X := by
  have st : Stable (lay (slot U-3) (U++D) U) :=
    lay_stable h.root.valid h.root.stable h.linked w.root.stable
  have step := M_of_triv (copy_back h.root.valid w.root.valid l n)
    (fun r m z=>by simpa using st [] r m z)
  have e : slot U < slot (U++D) := by rw [slot_add]; omega
  refine .upper (back_upper (slot_gt l) e) ?_ d
  rw [as_layer,← List.append_assoc]
  exact step

/-- The limit call at pointer 4 copies the block at the root: its child has the initial node
over the block as a prefix. -/
theorem inplace_root (h : Block (nodeRow 3 4 :: V) a)
    (d : InPlace ((nodeRow 3 4 :: V) ++ [nodeRow 3 (slot (nodeRow 3 4 :: V))]) X) :
    InPlace ((nodeRow 3 4 :: V) ++ [nodeRow 4 (slot (nodeRow 3 4 :: V))]) X := by
  have bd := valid_suffix_bounds (B:=nodeRow 3 4 :: V) (U:=stem) h.root.valid rfl
    (show stem.length+1=4 from rfl)
  have l : 0 < (nodeRow 3 4 :: V).length := by simp
  have e := E_suffix (U:=stem) (B:=nodeRow 3 4 :: V) (show stem.length+1 = 4 from rfl)
    (by decide) l bd (slot (nodeRow 3 4 :: V)) 1
  rw [layout_copies] at e
  have c2 : RawTransientClosure.copies 4 (nodeRow 3 4 :: V) (2^1) = (nodeRow 3 4 :: V) ++
      (nodeRow 3 4 :: V).map (mapRow (sh 4 (nodeRow 3 4 :: V).length)) := by
    change RawTransientClosure.copies 4 (nodeRow 3 4 :: V) (1+1) = _
    rw [RawTransientClosure.copies,copies_one,Nat.mul_one]
  rw [c2,List.append_assoc] at e
  refine .node (D:=nodeRow 3 4 :: V) (p:=4) le_rfl (by rw [slot_eq]; omega) e (.pre ?_ d)
  refine (List.prefix_append_right_inj _).mpr ?_
  rw [List.map_cons,slot_eq]
  have row : mapRow (sh 4 (nodeRow 3 4 :: V).length) (nodeRow 3 4) =
      nodeRow 3 (4+(nodeRow 3 4 :: V).length) := by
    simp [mapRow,nodeRow,sh]
    omega
  rw [row]
  exact ⟨_,rfl⟩

theorem layer_root (U : Pat) (hp : pivot ≤ U.length) :
    layer pivot U [nodeRow 3 4] = U ++ [nodeRow (3+pivot) (slot U)] := by
  simp [layer,relabel,mapRow,nodeRow,jump,sh,slot_eq,Nat.min_eq_left hp]
  omega

theorem back_prefix (Vp Wc : Pat) (T' : ℕ → Pat) (U : Pat) :
    (U ++ T' (slot U)) ++ [back (slot U) (slot (U ++ T' (slot U)))] <+:
      U ++ inscribe (atBlock Vp) Wc T' (slot U) := by
  rw [slot_add]
  unfold inscribe Product.attach writeAt Product.placed atBlock extendBy pairAt
  simp only [List.append_assoc]
  exact (List.prefix_append_right_inj _).mpr ((List.prefix_append_right_inj _).mpr ⟨_,rfl⟩)

theorem pos_layer (T : ℕ → Pat) (U V : Pat) :
    U ++ Product.attach (atBlock V) T (slot U) =
      layer (slot (U++Product.attach pairAt T (slot U))-3)
        (U++Product.attach (atBlock []) T (slot U)) V := by
  unfold atBlock
  rw [extend_layer]

/-! ## The initial node over an inscribed image -/

/-- Position block `V`, coefficient block `W`, over the base `U`. -/
def img (T : ℕ → Pat) (U V W : Pat) : Pat := U ++ inscribe (atBlock V) W T (slot U)

/-- **The initial node over an image.** If the coefficient block of an image is replaced by
its initial node, the result descends in place to the initial node over the image itself:
through the doubled inscription, the index reading row, the closing row over the inscribed
step, a fresh base step after the image, and the copy at the root. -/
theorem image_initial (g : Jumps T F) {U' : Pat} {s : O} (hU : Block (nodeRow 3 4 :: U') z)
    (hV : Block V a) (hS : Block (img T (nodeRow 3 4 :: U') V W) s) :
    InPlace (img T (nodeRow 3 4 :: U') V (W ++ [nodeRow 3 (slot W)]))
      (img T (nodeRow 3 4 :: U') V W ++ [nodeRow 3 (slot (img T (nodeRow 3 4 :: U') V W))]) := by
  generalize hUe : nodeRow 3 4 :: U' = U at hU hS ⊢
  have l : 0 < U.length := by rw [← hUe]; simp
  have g4 := slot_gt l
  have fr := hV.position.toFrames
  have segL : Segment (inscribe (atBlock V) W T) := (fr.write _).attach g.toSegment
  have lL : 0 < (inscribe (atBlock V) W T (slot U)).length := segL.pos g4
  have lS : 0 < (img T U V W).length := by
    rw [img,List.length_append]
    omega
  obtain ⟨V',hV'⟩ : ∃ V', img T U V W = nodeRow 3 4 :: V' := by
    rw [← hUe]
    exact ⟨_,rfl⟩
  have d15 : InPlace (img T U V W ++ [nodeRow 4 (slot (img T U V W))])
      (img T U V W ++ [nodeRow 3 (slot (img T U V W))]) := by
    rw [hV']
    exact inplace_root (hV' ▸ hS) (.refl _)
  have d14 : InPlace (layer 1 (img T U V W) (img T U V W))
      (img T U V W ++ [nodeRow 3 (slot (img T U V W))]) := by
    refine .pre ?_ d15
    rw [show (4:ℕ) = 3+1 from rfl,← layer_root (img T U V W) (by omega : 1 ≤ (img T U V W).length)]
    exact layer_mono ⟨_,hV'.symm⟩
  have d13 := inplace_stub hS lS d14
  have one : Product.sequence U (inscribe (atBlock V) W T (slot U)) 1 = img T U V W := by
    simp only [Product.sequence,copies_one]
    rfl
  obtain ⟨R,hR⟩ := segL.head (slot (img T U V W)) (slot_gt lS)
  have d12 : InPlace (Product.sequence U (inscribe (atBlock V) W T (slot U)) (2^(0+1)))
      (img T U V W ++ [nodeRow 3 (slot (img T U V W))]) := by
    refine .pre ?_ d13
    rw [show 2^(0+1) = 1+1 from rfl,segL.repeat_step l 1,one,hR]
    exact (List.prefix_append_right_inj _).mpr ⟨R,rfl⟩
  have d11 := inplace_close hS lL l 0 d12
  have d10 : InPlace (layer (slot U-3) (img T U V W) U)
      (img T U V W ++ [nodeRow 3 (slot (img T U V W))]) := by
    refine .pre ?_ d11
    have hp : slot U-3 ≤ (img T U V W).length := by
      rw [slot_eq,img,List.length_append]
      omega
    have eq : closeAt U (inscribe (atBlock V) W T (slot U))
        = layer (slot U-3) (img T U V W) [nodeRow 3 4] := by
      rw [layer_root (img T U V W) hp,show 3+(slot U-3) = slot U by omega]
      rfl
    rw [eq]
    exact layer_mono ⟨U',hUe⟩
  have d9 := inplace_back hU hS l lL d10
  have d8 : InPlace (U ++ inscribe (atBlock V) W (inscribe (atBlock V) W T) (slot U))
      (img T U V W ++ [nodeRow 3 (slot (img T U V W))]) := .pre (back_prefix _ _ _ _) d9
  have hb : Block (U ++ T (slot U) ++ Product.placed (atBlock V (slot U)) W
      (slot (U ++ T (slot U)))) s := by
    rw [← inscribe_open]
    exact hS
  have lp : 0 < (Product.placed (atBlock V (slot U)) W (slot (U ++ T (slot U)))).length := by
    rw [Product.placed,List.length_append]
    exact Nat.add_pos_left (fr.pos _ _) _
  have lT : 0 < (U ++ T (slot U)).length := by
    rw [List.length_append]
    omega
  rw [img,inscribe_open,placed_first _ _ _ (fr.pos _ _)]
  refine inplace_close hb lp lT 0 ?_
  rw [inscribe_iter fr g.toSegment l W (2^(0+1))]
  exact d8

/-! ## The recursion: initial nodes over images, one base later -/

/-- Below the reading tape at position `V` over `U`: the initial node over the image with
any coefficient `W` whose own initial node is in place below `U`. -/
theorem reader_initial (g : Jumps T F) {U' : Pat} {s : O} (hU : Block (nodeRow 3 4 :: U') z)
    (e : (ω:O)^z=z) (hV : Block V a)
    (dW : InPlace (nodeRow 3 4 :: U') (W ++ [nodeRow 3 (slot W)]))
    (hS : Block (img T (nodeRow 3 4 :: U') V W) s) :
    InPlace ((nodeRow 3 4 :: U') ++ Product.withReader (atBlock V) T (slot (nodeRow 3 4 :: U')))
      (img T (nodeRow 3 4 :: U') V W ++ [nodeRow 3 (slot (img T (nodeRow 3 4 :: U') V W))]) := by
  have d7 := image_initial g hU hV hS
  have l : 0 < (nodeRow 3 4 :: U').length := by simp
  generalize nodeRow 3 4 :: U' = U at hU hS dW d7 l ⊢
  have hBc := (hV.position.atOne g).step hU e l
  obtain ⟨up,mm,_⟩ := coeff_M g hU e l hV
  have d6 : InPlace (layer (slot (U++T (slot U))-3) (U++Product.attach (atBlock V) T (slot U)) U)
      (img T U V W ++ [nodeRow 3 (slot (img T U V W))]) := by
    refine (InPlace.layered hBc dW hU).trans ?_
    rw [← inscribe_layer]
    exact d7
  rw [reader_eq]
  refine .upper up ?_ d6
  rw [as_layer,← List.append_assoc]
  exact mm

/-- **The recursion.** If the initial nodes over `V` and over `W` are in place below a base
`U`, then the initial node over the image `img T U V W` is in place below the next
self-position base `U ++ movePosition T (slot U)`. -/
theorem next_initial (g : Jumps T F) {U' : Pat} {s : O} (hU : Block (nodeRow 3 4 :: U') z)
    (e : (ω:O)^z=z) (hV : Block V a)
    (dV : InPlace (nodeRow 3 4 :: U') (V ++ [nodeRow 3 (slot V)]))
    (dW : InPlace (nodeRow 3 4 :: U') (W ++ [nodeRow 3 (slot W)]))
    (hS : Block (img T (nodeRow 3 4 :: U') V W) s) :
    InPlace ((nodeRow 3 4 :: U') ++ movePosition T (slot (nodeRow 3 4 :: U')))
      (img T (nodeRow 3 4 :: U') V W ++ [nodeRow 3 (slot (img T (nodeRow 3 4 :: U') V W))]) := by
  have d5 := reader_initial g hU e hV dW hS
  have l : 0 < (nodeRow 3 4 :: U').length := by simp
  generalize nodeRow 3 4 :: U' = U at hU hS dV d5 l ⊢
  have g4 := slot_gt l
  have hBc := (hV.position.atOne g).step hU e l
  have d4 : InPlace (U ++ Product.attach (extendBy V (atBlock V)) T (slot U))
      (img T U V W ++ [nodeRow 3 (slot (img T U V W))]) :=
    .pre ((List.prefix_append_right_inj _).mpr (reader_prefix _ T _ _)) d5
  have d3 : InPlace (U ++ Product.attach (atBlock (V ++ [nodeRow 3 (slot V)])) T (slot U))
      (img T U V W ++ [nodeRow 3 (slot (img T U V W))]) := by
    have hb := hBc
    unfold atBlock at hb ⊢
    rw [extend_open] at hb
    have lp : 0 < (Product.placed (arityPair (slot U) (slot (U++T (slot U)))) V
        (slot (U++Product.attach pairAt T (slot U)))).length := by
      rw [Product.placed,List.length_append]
      exact Nat.add_pos_left (show 0<2 by decide) _
    have lT : 0 < (U++Product.attach pairAt T (slot U)).length := by
      rw [List.length_append]
      omega
    rw [extend_open,placed_first (arityPair (slot U) (slot (U++T (slot U)))) _ _
      (show 0<2 by decide)]
    refine inplace_close hb lp lT 0 ?_
    rw [extend_iter pair_frame g.toSegment l V (2^(0+1))]
    exact d4
  have hBp := (unit.position.atOne g).step hU e l
  have d2 : InPlace (layer (slot (U++Product.attach pairAt T (slot U))-3)
      (U++Product.attach (atBlock []) T (slot U)) U)
      (img T U V W ++ [nodeRow 3 (slot (img T U V W))]) := by
    refine (InPlace.layered hBp dV hU).trans ?_
    rw [← pos_layer]
    exact d3
  have p : slot U < slot (U++Product.attach pairAt T (slot U)) := by
    rw [slot_add]
    exact Nat.lt_add_of_pos_right ((pair_frame.attach g.toSegment).pos g4)
  have q : slot (U++Product.attach pairAt T (slot U)) <
      slot (U++Product.attach (atBlock []) T (slot U)) := by
    rw [atBlock,extend_open,slot_add (_++_)]
    exact Nat.lt_add_of_pos_right (show 0<2 by decide)
  have w := (hU.position.atOne g).step hU e l
  have u : Root (lay (slot (U++Product.attach pairAt T (slot U))-3)
      (U++Product.attach (atBlock []) T (slot U)) U) := by
    rw [← pos_lay]
    exact w.root
  have mm1 := (read_M hU.root.valid hBp.root.valid l p q u).2
  have eq : U ++ movePosition T (slot U) = U++Product.attach (atBlock []) T (slot U)++
      [readAt (slot U) (slot (U++Product.attach pairAt T (slot U)))
        (slot (U++Product.attach (atBlock []) T (slot U)))] := by
    rw [movePosition,slot_add,slot_add]
    simp only [List.append_assoc]
  rw [eq]
  refine .upper (readAt_upper g4 p q) ?_ d2
  rw [as_layer,← List.append_assoc]
  exact mm1

/-- Initial nodes in place below a base stay in place below the next base. -/
theorem keep_initial (d : InPlace U X) : InPlace (U ++ movePosition T (slot U)) X :=
  .pre (List.prefix_append _ _) d

/-! ## The initial node over the image of `move seed seed` -/

theorem sRows_inplace (g : Jumps T F) :
    InPlace (base2 T) (sRows T ++ [nodeRow 3 (slot (sRows T))]) :=
  next_initial (U':=_) g (bBlock g 0) (base_eps g) factor_block (seed_inplace g.toSegment)
    (seed_inplace g.toSegment) (sRows_block g)

/-- **Test case of the positions.** `move (move seed seed) seed` has an accepted name in the
first chain root. -/
theorem second_named (g : Jumps T F) :
    ∃ c, nameChild T (0,c) = some (secondImage T) ∧ accepts T (0,c) = true ∧
      denotes T (0,c) (second.rank F) := second_named_of g (sRows_inplace g)

/-! ## Every chain root, and the translation of the test tape -/

theorem second_same (g : Jumps T F) (n : ℕ) :
    ∃ x, HasRankRaw (second.tape (lifted T n)) x ∧ HasRankRaw (secondImage (lifted T n)) x ∧
      ∃ j, nameChild T j = some (secondImage (lifted T n)) := by
  refine ⟨second.rank (stage F n),(Mixed.literal (support g n) second second_legal).2,
    secondImage_rank (support g n),?_⟩
  obtain ⟨c,e,_⟩ := second_named (support g n)
  exact ⟨(n,c),e⟩

/-- Input: a tape alone. If it is the tape of `raise^[n] (move (move seed seed) seed)` for
some `n` below `fuel`, search for the name of its image. -/
def transSecond (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option (ℕ × ℕ) :=
  ((List.range fuel).find? fun n => decide (P = second.tape (lifted T n))).bind fun n =>
    literal T fuel (secondImage (lifted T n))

theorem transSecond_sound (g : Jumps T F) {fuel : ℕ} {i : ℕ × ℕ}
    (h : transSecond T fuel P = some i) :
    accepts T i = true ∧ ∃ x, HasRankRaw P x ∧ denotes T i x ∧ x < height F := by
  obtain ⟨n,f,s⟩ := Option.bind_eq_some_iff.mp h
  have eq : P = second.tape (lifted T n) :=
    of_decide_eq_true (List.find?_some (p:=fun n => decide (P = second.tape (lifted T n))) f)
  obtain ⟨acc,_,x,rx,nx,lt⟩ := literal_sound g s
  obtain ⟨y,ry,ry',_⟩ := second_same g n
  rw [hasRankRaw_unique rx ry'] at nx lt
  exact ⟨acc,y,eq ▸ ry,nx,lt⟩

theorem transSecond_halts (g : Jumps T F) (n : ℕ) :
    ∃ fuel i, transSecond T fuel (second.tape (lifted T n)) = some i := by
  have some' : ((List.range (n+1)).find? fun m =>
      decide (second.tape (lifted T n) = second.tape (lifted T m))).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨n,List.mem_range.mpr (Nat.lt_succ_self n),by simp⟩
  obtain ⟨m,fm⟩ := Option.isSome_iff_exists.mp some'
  obtain ⟨_,_,_,j,e⟩ := second_same g m
  obtain ⟨f0,j',s⟩ := literal_halts_iff.mpr ⟨j,e⟩
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (le_max_right f0 (n+1))
  refine ⟨max f0 (n+1),j',?_⟩
  rw [transSecond,hd,List.range_add,List.find?_append,fm]
  rw [← hd]
  exact literal_mono (le_max_left _ _) s

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.base2_block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.base2_reached
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.position_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.rank_window
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.secondImage_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.second_named_of
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inplace_close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inplace_stub
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inplace_back
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inplace_root
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.layer_root
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.back_prefix
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.image_initial
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.reader_initial
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.next_initial
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.sRows_inplace
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.second_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.second_same
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transSecond_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transSecond_halts
