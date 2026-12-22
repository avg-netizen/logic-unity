import LogicUnity.CrossRepo.RoadCrossRootCalcTower

/-!
# CROSS-ROOT: a position other than the seed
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

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
