import LogicUnity.CrossRepo.RoadCrossRootCalc

/-!
# CROSS-ROOT: the coefficient tower over the seed position

The base of `cone_inscribe` can be advanced: the closing row of position `C + 1` repeats the
reading segment, and each copy reads the whole preceding tape as coefficient. This gives, in
every chain root, accepted names for the Mixed sources

  `towerSrc 0 = seed`,  `towerSrc (k+1) = move seed (towerSrc k) 0 _ []`

and their images under `raise`.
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

/-! ## In-place descent under a layer is in-place descent of the layered block -/

theorem layer_snoc (pivot : ℕ) (B D : Pat) (t : Row × ℕ) :
    layer pivot B (D++[t]) = layer pivot B D ++ [mapRow (jump pivot B.length) t] := by
  simp [layer,relabel]

theorem layer_mono (h : V <+: W) : layer pivot B V <+: layer pivot B W := by
  obtain ⟨Y,rfl⟩ := h
  exact ⟨relabel pivot B.length Y,by simp [layer,relabel]⟩

theorem layer_len (pivot : ℕ) (B V : Pat) : (layer pivot B V).length = B.length + V.length := by
  simp [layer,relabel]

theorem slot_layer (pivot : ℕ) (B D : Pat) : slot (layer pivot B D) = slot D + B.length := by
  rw [slot_eq,slot_eq,layer_len]
  omega

theorem InPlace.trans (d : InPlace V W) (e : InPlace W X) : InPlace V X := by
  induction d with
  | refl => exact e
  | pre p _ ih => exact .pre p (ih e)
  | upper hi m _ ih => exact .upper hi m (ih e)
  | node lo fit m _ ih => exact .node lo fit m (ih e)

theorem InPlace.layered (h : Block B a) (d : InPlace V X) :
    ∀ {b : O}, Block V b → InPlace (layer pivot B V) (layer pivot B X) := by
  induction d with
  | refl V => exact fun _ => .refl _
  | @pre V W X pw d ih =>
    intro b k
    obtain ⟨Y,rfl⟩ := pw
    have rw := k.root.reached (reach_pre k.root
      ((List.prefix_append_right_inj _).mpr (List.prefix_append W Y)) (by rw [stem_len]; omega))
    obtain ⟨c,rc⟩ := rw.ranked
    exact .pre (layer_mono (List.prefix_append W Y)) (ih ⟨(Linked.cat.mp k.linked).1,rw,rc⟩)
  | @upper D W X t hi e d ih =>
    intro b k
    obtain ⟨g0,_,r⟩ := upper_calls (pivot:=pivot) h k hi
    obtain ⟨W',eq,j,lk⟩ := r _ e
    obtain rfl := List.append_cancel_left eq
    have s0 : rawStep (stem++(D++[t])) 0 = some (stem++W) := by simp [rawStep,g0,e]
    have rw := k.root.child s0
    obtain ⟨c,rc⟩ := rw.ranked
    have hi' : Upper (mapRow (jump pivot B.length) t) := by
      refine ⟨fun x hx => ?_,by simpa [mapRow] using hi.2⟩
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact keeps _ _ (hi.1 y hy)
    have j' : M (stem ++ (layer pivot B D ++ [mapRow (jump pivot B.length) t])) =
        some (stem ++ layer pivot B W) := by
      rw [← layer_snoc,as_layer,as_layer]
      exact j
    rw [layer_snoc]
    exact .upper hi' j' (ih ⟨lk,rw,rc⟩)
  | @node D W X p m lo fit e d ih =>
    intro b k
    obtain ⟨_,kD,_⟩ := k.prefix
    have big : 4 ≤ slot D := by rw [slot_eq]; omega
    have r := later_calls (pivot:=pivot) h kD.root.valid kD.linked lo (by simpa [slot] using fit)
      big (m+1)
    obtain ⟨W',eq,j,lk⟩ := r _ e
    obtain rfl := List.append_cancel_left eq
    obtain ⟨g0,_⟩ := node_tags (pivot:=pivot) (U:=B) (D:=D) (by omega : 3 ≤ p) big
    have s0 : rawStep (stem++(D++[nodeRow p (slot D)])) m = some (stem++W) := by
      simp [rawStep,g0,e]
    have rw := k.root.child s0
    obtain ⟨c,rc⟩ := rw.ranked
    have row : layer pivot B (D++[nodeRow p (slot D)]) =
        layer pivot B D ++ [nodeRow (p+B.length) (slot (layer pivot B D))] := by
      have x := lay_node (pivot:=pivot) (U:=B) (D:=D) p (slot D) (by omega) big
      rw [raised _ _ lo,← as_layer,← as_layer,List.append_assoc] at x
      rw [List.append_cancel_left x,slot_layer]
    have j' : E (stem ++ (layer pivot B D ++ [nodeRow (p+B.length) (slot (layer pivot B D))]))
        (m+1) = some (stem ++ layer pivot B W) := by
      rw [← row,as_layer,as_layer]
      exact j
    rw [row]
    exact .node (by omega) (by rw [slot_layer]; omega) j' (ih ⟨lk,rw,rc⟩)

/-! ## Advancing the base by reading segments -/

/-- The reading segment at the seed position. -/
def rd (T : ℕ → Pat) (j : ℕ) : Pat := Product.withReader (atBlock factorRows) T j

/-- The first chain root minus its last row, followed by `k` reading segments. -/
def baseSeq (T : ℕ → Pat) (k : ℕ) : Pat :=
  Product.sequence (bRows T 0) (rd T (slot (bRows T 0))) k

/-- The coefficient blocks of the tower: each is the previous one inscribed over the next base. -/
def coefSeq (T : ℕ → Pat) : ℕ → Pat
  | 0 => factorRows
  | k+1 => baseSeq T k ++ inscribe (atBlock factorRows) (coefSeq T k) T (slot (baseSeq T k))

noncomputable def baseRank (F : O → O) (k : ℕ) : O :=
  (sliding coreBound F)^[k] (nextOf (firstLevel F coreBound) coreBound)

theorem rd_segment (g : Jumps T F) : Segment (rd T) :=
  factor_block.position.toFrames.reader g.toSegment

theorem baseSeq_succ (g : Jumps T F) (k : ℕ) :
    baseSeq T (k+1) = baseSeq T k ++ rd T (slot (baseSeq T k)) :=
  (rd_segment g).repeat_step (base_pos T) k

theorem base_block (g : Jumps T F) (k : ℕ) : Block (baseSeq T k) (baseRank F k) :=
  factor_block.position.copies g (bBlock g 0) (base_eps g) (base_pos T) k

theorem baseRank_eps (g : Jumps T F) (k : ℕ) : (ω:O)^(baseRank F k) = baseRank F k := by
  cases k with
  | zero => exact base_eps g
  | succ k =>
    rw [baseRank,Function.iterate_succ_apply']
    exact sliding_eps g.normal g.eps _ _

theorem base_len (T : ℕ → Pat) (k : ℕ) : 0 < (baseSeq T k).length := by
  unfold baseSeq Product.sequence
  rw [List.length_append]
  exact Nat.lt_of_lt_of_le (base_pos T) (Nat.le_add_right _ _)

theorem extend_prefix (A : ℕ → ℕ → Pat) (T : ℕ → Pat) (X : Pat) (j : ℕ) :
    Product.attach (extendBy [] A) T j <+: Product.attach (extendBy X A) T j := by
  unfold Product.attach extendBy Product.placed
  simp only [relabel,List.map_nil,List.append_nil]
  exact (List.prefix_append_right_inj _).mpr ((List.prefix_append_right_inj _).mpr
    (List.prefix_append _ _))

theorem sequence_mono {n n' : ℕ} (h : n ≤ n') :
    Product.sequence U V n <+: Product.sequence U V n' := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih =>
    rw [sequence_step]
    exact ih.trans (List.prefix_append _ _)

/-- Every base of the tower is in the cone of the first chain root, with the next reading
segment attached. -/
theorem base_reached (g : Jumps T F) (k : ℕ) : Reaches (family T 0) (stem ++ baseSeq T (k+1)) := by
  have hU := bBlock g 0
  have e := base_eps g
  have l := base_pos T
  have a0 : Reaches (family T 0) (stem ++ (bRows T 0 ++ movePosition T (slot (bRows T 0)))) :=
    Reaches.call ⟨0,root_child g⟩
  have a3 := a0.trans (frames_reached g hU e l factor_block (seed_inplace g.toSegment))
  have r3 := (rootAt g 0).1.reached a3
  have a4 : Reaches (stem ++ (bRows T 0 ++ Product.attach (extendBy factorRows
      (atBlock factorRows)) T (slot (bRows T 0))))
      (stem ++ closeAt (bRows T 0) (rd T (slot (bRows T 0)))) := by
    have ee : capStep (rd T) = Product.attach (extendBy [] (atBlock factorRows)) T :=
      (extend_eq (atBlock factorRows) T).symm
    rw [← cap_eq,ee]
    exact reach_pre r3 ((List.prefix_append_right_inj stem).mpr
      ((List.prefix_append_right_inj _).mpr (extend_prefix _ T _ _))) (by rw [stem_len]; omega)
  have r4 := r3.reached a4
  have hb : Block (bRows T 0 ++ rd T (slot (bRows T 0))) _ :=
    factor_block.position.read g hU e l
  have l' : 0 < (rd T (slot (bRows T 0))).length := (rd_segment g).pos (slot_gt l)
  have a5 : Reaches (stem ++ closeAt (bRows T 0) (rd T (slot (bRows T 0))))
      (stem ++ Product.sequence (bRows T 0) (rd T (slot (bRows T 0))) (2^(k+1))) :=
    Reaches.call ⟨k,close_child hb l' k⟩
  have r5 := r4.reached a5
  have a6 : Reaches (stem ++ Product.sequence (bRows T 0) (rd T (slot (bRows T 0))) (2^(k+1)))
      (stem ++ baseSeq T (k+1)) :=
    reach_pre r5 ((List.prefix_append_right_inj stem).mpr
      (sequence_mono (Nat.lt_two_pow_self (n:=k+1)).le)) (by rw [stem_len]; omega)
  exact a3.trans (a4.trans (a5.trans a6))

/-- The coefficient block of the tower is a proper prefix of an in-place descendant of its base. -/
theorem coef_inplace (g : Jumps T F) (k : ℕ) :
    ∃ W', InPlace (baseSeq T k) W' ∧ coefSeq T k <+: W' ∧ (coefSeq T k).length < W'.length := by
  induction k with
  | zero =>
    refine ⟨bRows T 0,?_,List.prefix_append _ _,?_⟩
    · rw [baseSeq,sequence_zero]
      exact .refl _
    · have l : 0 < (movePosition T (slot factorRows)).length :=
        g.toSegment.movePosition.pos (slot_gt (by decide))
      change factorRows.length < (factorRows ++ movePosition T (slot factorRows)).length
      rw [List.length_append]
      omega
  | succ k ih =>
    obtain ⟨W',d,pw,lt⟩ := ih
    have hU := base_block g k
    have e := baseRank_eps g k
    have l := base_len T k
    have hB := (factor_block.position.atOne g).step hU e l
    obtain ⟨up,mm,_⟩ := coeff_M g hU e l factor_block
    refine ⟨layer (slot (baseSeq T k++T (slot (baseSeq T k)))-3)
      (baseSeq T k++Product.attach (atBlock factorRows) T (slot (baseSeq T k))) W',?_,?_,?_⟩
    · rw [baseSeq_succ g,rd,reader_eq]
      refine .upper up ?_ (InPlace.layered hB d hU)
      rw [as_layer,← List.append_assoc]
      exact mm
    · change baseSeq T k ++ inscribe (atBlock factorRows) (coefSeq T k) T (slot (baseSeq T k)) <+: _
      rw [inscribe_layer]
      exact layer_mono pw
    · change (baseSeq T k ++ inscribe (atBlock factorRows) (coefSeq T k) T
        (slot (baseSeq T k))).length < _
      rw [inscribe_layer,layer_len,layer_len]
      omega

/-- The tape of the tower at level `k+1` is the child of an accepted name of the first root. -/
theorem tower_located (g : Jumps T F) (k : ℕ) :
    ∃ c, nameChild T (0,c) = some (stem ++ coefSeq T (k+1)) := by
  have hU := base_block g k
  have e := baseRank_eps g k
  have l := base_len T k
  have hB := (factor_block.position.atOne g).step hU e l
  obtain ⟨W',d,pw,lt⟩ := coef_inplace g k
  have a0 := base_reached g k
  rw [baseSeq_succ g] at a0
  have r0 := (rootAt g 0).1.reached a0
  have a1 : Reaches (stem ++ (baseSeq T k ++ rd T (slot (baseSeq T k))))
      (stem ++ (baseSeq T k ++ inscribe (atBlock factorRows) (baseSeq T k) T
        (slot (baseSeq T k)))) := Reaches.call ⟨0,coeff_step g hU e l factor_block⟩
  have r1 := r0.reached a1
  rw [coef_lay] at a1 r1
  obtain ⟨a2,_⟩ := InPlace.under (pivot:=slot (baseSeq T k++T (slot (baseSeq T k)))-3) hB d hU r1
  obtain ⟨xs,w⟩ := reach_walk (a0.trans (a1.trans a2))
  have eq : stem ++ coefSeq T (k+1) = lay (slot (baseSeq T k++T (slot (baseSeq T k)))-3)
      (baseSeq T k++Product.attach (atBlock factorRows) T (slot (baseSeq T k))) (coefSeq T k) := by
    rw [← coef_lay]
    rfl
  have p := lay_mono (pivot:=slot (baseSeq T k++T (slot (baseSeq T k)))-3)
    (B:=baseSeq T k++Product.attach (atBlock factorRows) T (slot (baseSeq T k))) pw
  obtain ⟨c,h⟩ := located_at g w (k:=(stem ++ coefSeq T (k+1)).length)
    (by rw [stem_len]; omega) (by rw [eq,lay_len,lay_len]; omega)
  refine ⟨c,?_⟩
  rw [h,eq,← List.prefix_iff_eq_take.mp p]

/-! ## Ranks: the tower of Mixed sources -/

/-- `seed`, `move seed seed`, `move seed (move seed seed)`, …, all with empty index word. -/
def towerSrc : ℕ → Mixed
  | 0 => .seed
  | k+1 => .move .seed (towerSrc k) 0 Fin.elim0 []

theorem tower_legal : ∀ k, (towerSrc k).legal
  | 0 => trivial
  | k+1 => ⟨trivial,tower_legal k,fun i => i.elim0,first_legal.2.2.2⟩

theorem seed_rank (g : Jumps T F) : Mixed.rank F .seed = coreBound :=
  hasRankRaw_unique (Mixed.exact g .seed trivial).block.rank factor_block.rank

/-- With a smaller coefficient, the next point above anything below a point of the larger
coefficient is still below that point. -/
theorem next_below (v : IsNormal F) (e : EpsilonRange F) {π c r y x : O} (h : c < r)
    (hx : x < nextOf (level π F r) y) : nextOf (level π F c) x < nextOf (level π F r) y := by
  have sp := next_spec (level_normal v e π r) y
  obtain ⟨u,hu⟩ := sp.1.2
  have fixed : level π F c (nextOf (level π F r) y) = nextOf (level π F r) y := by
    rw [← hu]
    exact level_smaller v e π h u
  have eps : (ω:O)^(nextOf (level π F r) y) = nextOf (level π F r) y := by
    rw [← hu]
    exact (e.atLevel v π r) u
  have nH := level_normal v e π c
  have lt : x + 1 < nextOf (level π F r) y := (eps_limit eps).add_one_lt hx
  have le : nextOf (level π F c) x ≤ level π F c (x+1) :=
    (next_spec nH x).2 ⟨(lt_add_one x).trans_le nH.strictMono.le_apply,_,rfl⟩
  exact le.trans_lt ((nH.strictMono lt).trans_eq fixed)

theorem base_ge (g : Jumps T F) (k : ℕ) : coreBound ≤ baseRank F k := by
  induction k with
  | zero => exact (next_spec (level_normal g.normal g.eps coreBound 1) coreBound).1.1.le
  | succ k ih =>
    rw [baseRank,Function.iterate_succ_apply']
    exact ih.trans (sliding_up g.normal g.eps _ _).le

theorem tower_rank (g : Jumps T F) (k : ℕ) : (towerSrc (k+1)).rank F =
    nextOf (level coreBound F ((towerSrc k).rank F)) coreBound := by
  rw [show towerSrc (k+1) = .move .seed (towerSrc k) 0 Fin.elim0 [] from rfl,
    move_rank g (tower_legal (k+1)),seed_rank g]

/-- The coefficient block of level `k` has the rank of the Mixed source of level `k`, and
the base of level `k` lies below the rank of the next source. -/
theorem tower_block (g : Jumps T F) (k : ℕ) :
    Block (coefSeq T k) ((towerSrc k).rank F) ∧ baseRank F k < (towerSrc (k+1)).rank F := by
  induction k with
  | zero =>
    refine ⟨(Mixed.exact g .seed trivial).block,?_⟩
    rw [tower_rank g 0,show (towerSrc 0).rank F = Mixed.rank F .seed from rfl,seed_rank g]
    exact next_below g.normal g.eps strong
      (next_spec (level_normal g.normal g.eps coreBound coreBound) coreBound).1.1
  | succ k ih =>
    obtain ⟨hW,lt⟩ := ih
    have mr := tower_rank g k
    have blk : Block (coefSeq T (k+1)) ((towerSrc (k+1)).rank F) := by
      rw [mr]
      exact free_base g factor_block hW (base_block g k) (baseRank_eps g k) (base_len T k)
        (base_ge g k) (mr ▸ lt)
    refine ⟨blk,?_⟩
    rw [tower_rank g (k+1),baseRank,Function.iterate_succ_apply']
    have ge := reach_coeff g.normal g.eps (next_spec (level_normal g.normal g.eps coreBound
      ((towerSrc (k+1)).rank F)) coreBound).1.2
    exact next_below g.normal g.eps lt (lt.trans_le ge)

/-- **The coefficient tower.** Every source `move seed (move seed (… seed))` with empty index
words has an accepted name in the first chain root. -/
theorem tower_named (g : Jumps T F) (k : ℕ) :
    ∃ c, nameChild T (0,c) = some (stem ++ coefSeq T (k+1)) ∧ accepts T (0,c) = true ∧
      denotes T (0,c) ((towerSrc (k+1)).rank F) := by
  obtain ⟨c,e⟩ := tower_located g k
  obtain ⟨acc,_,x,rx,nx,_⟩ := nameChild_sound g e
  rw [hasRankRaw_unique rx (tower_block g (k+1)).1.rank] at nx
  exact ⟨c,e,acc,nx⟩

/-! ## Every chain root, and the translation -/

theorem raise_rows (u : Mixed) : ∀ (n : ℕ) (T : ℕ → Pat),
    (Mixed.raise^[n] u).rows T = u.rows (lifted T n)
  | 0, _ => rfl
  | n+1, T => by
    rw [Function.iterate_succ_apply',Mixed.rows,raise_rows u n (largeRows T),lifted_shift]

theorem raise_rank (u : Mixed) : ∀ (n : ℕ) (F : O → O),
    (Mixed.raise^[n] u).rank F = u.rank (stage F n)
  | 0, _ => rfl
  | n+1, F => by
    rw [Function.iterate_succ_apply',Mixed.rank_raise,raise_rank u n (largeOn F)]
    rfl

/-- The Mixed tape of the tower source of level `c.2+1` at the `c.1`-th base: the tape of
`raise^[c.1] (towerSrc (c.2+1))`. -/
def towerTape (T : ℕ → Pat) (c : ℕ) : Pat :=
  (towerSrc (c.unpair.2+1)).tape (lifted T c.unpair.1)

/-- Its image in the cone of the `c.1`-th chain root. -/
def towerImage (T : ℕ → Pat) (c : ℕ) : Pat :=
  stem ++ coefSeq (lifted T c.unpair.1) (c.unpair.2+1)

theorem towerTape_eq (T : ℕ → Pat) (n k : ℕ) :
    towerTape T (Nat.pair n k) = (Mixed.raise^[n] (towerSrc (k+1))).tape T := by
  unfold towerTape Mixed.tape
  rw [Nat.unpair_pair,raise_rows]

theorem tower_same (g : Jumps T F) (c : ℕ) :
    ∃ x, HasRankRaw (towerTape T c) x ∧ HasRankRaw (towerImage T c) x ∧
      ∃ j, nameChild T j = some (towerImage T c) := by
  refine ⟨(towerSrc (c.unpair.2+1)).rank (stage F c.unpair.1),
    (Mixed.literal (support g c.unpair.1) _ (tower_legal _)).2,
    (tower_block (support g c.unpair.1) (c.unpair.2+1)).1.rank,?_⟩
  obtain ⟨d,e⟩ := tower_located (support g c.unpair.1) c.unpair.2
  exact ⟨(c.unpair.1,d),e⟩

/-- Input: a tape alone. If it is a tower tape with code below `fuel`, search for the name of
its image. -/
def transTower (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option (ℕ × ℕ) :=
  ((List.range fuel).find? fun c => decide (P = towerTape T c)).bind fun c =>
    literal T fuel (towerImage T c)

variable {fuel : ℕ} {i : ℕ × ℕ}

theorem transTower_sound (g : Jumps T F) (h : transTower T fuel P = some i) :
    accepts T i = true ∧ ∃ x, HasRankRaw P x ∧ denotes T i x ∧ x < height F := by
  obtain ⟨c,f,s⟩ := Option.bind_eq_some_iff.mp h
  have eq : P = towerTape T c :=
    of_decide_eq_true (List.find?_some (p:=fun c => decide (P = towerTape T c)) f)
  obtain ⟨acc,_,x,rx,nx,lt⟩ := literal_sound g s
  obtain ⟨y,ry,ry',_⟩ := tower_same g c
  rw [hasRankRaw_unique rx ry'] at nx lt
  exact ⟨acc,y,eq ▸ ry,nx,lt⟩

theorem transTower_halts (g : Jumps T F) (c : ℕ) :
    ∃ fuel i, transTower T fuel (towerTape T c) = some i := by
  have some' : ((List.range (c+1)).find? fun m =>
      decide (towerTape T c = towerTape T m)).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨c,List.mem_range.mpr (Nat.lt_succ_self c),by simp⟩
  obtain ⟨m,fm⟩ := Option.isSome_iff_exists.mp some'
  obtain ⟨_,_,_,j,e⟩ := tower_same g m
  obtain ⟨f0,j',s⟩ := literal_halts_iff.mpr ⟨j,e⟩
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (le_max_right f0 (c+1))
  refine ⟨max f0 (c+1),j',?_⟩
  rw [transTower,hd,List.range_add,List.find?_append,fm]
  rw [← hd]
  exact literal_mono (le_max_left _ _) s

/-- The comparison of the rank of a tower tape with the ordinal of a chain name. -/
def cmpTower (T : ℕ → Pat) (fuel : ℕ) (P : Pat) (i : ℕ × ℕ) : Option Ordering :=
  (transTower T fuel P).map fun j => cmpName T i j

theorem cmpTower_spec (g : Jumps T F) {o : Ordering} (h : cmpTower T fuel P i = some o)
    {x y : O} (r : HasRankRaw P x) (m : denotes T i y) : o.Compares y x := by
  obtain ⟨j,t,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_,x',rx,nx,_⟩ := transTower_sound g t
  rw [← hasRankRaw_unique r rx] at nx
  exact cmpName_spec g nx i y m

theorem cmpTower_halts (g : Jumps T F) (c : ℕ) (i : ℕ × ℕ) :
    ∃ fuel o, cmpTower T fuel (towerTape T c) i = some o := by
  obtain ⟨fuel,j,t⟩ := transTower_halts g c
  exact ⟨fuel,_,by rw [cmpTower,t]; rfl⟩

/-- The translation of tower tapes compares them among themselves by the chain comparison. -/
theorem transTower_compare (g : Jumps T F) {fuel' : ℕ} {j : ℕ × ℕ} {x y : O}
    (h : transTower T fuel P = some i) (k : transTower T fuel' Q = some j)
    (r : HasRankRaw P x) (t : HasRankRaw Q y) : ltName T i j = true ↔ x < y := by
  obtain ⟨_,x',rx,nx,_⟩ := transTower_sound g h
  obtain ⟨_,y',ry,ny,_⟩ := transTower_sound g k
  rw [hasRankRaw_unique r rx,hasRankRaw_unique t ry]
  exact comparison g nx ny

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.InPlace.trans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.InPlace.layered
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.base_block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.base_reached
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.coef_inplace
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.tower_located
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.next_below
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.tower_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.tower_block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.tower_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.raise_rows
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.raise_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.towerTape_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.tower_same
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transTower_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transTower_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.cmpTower_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.cmpTower_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transTower_compare
