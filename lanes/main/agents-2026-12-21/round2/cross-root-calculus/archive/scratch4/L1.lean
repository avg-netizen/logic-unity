import LogicUnity.CrossRepo.RoadCrossRootCalcPosition

/-!
# CROSS-ROOT: one translation on the position-led sources

* `pb T n`, `pb_reached`: every self-position base and its reachability from the first root.
* `img_block`: the rank of a family member, in general.
* `window_lo`, `window_top`: the comparison of Mixed ranks with the ranks `zr F n` of the
  self-position bases that the recursion needs.
* `Src`: sources built from the seed by `move` with empty index words and no children.
  `Src.lv`: the level, defined when at every move the position is at least as deep as the
  coefficient. `Src.spec`: for such a source the image has the Mixed rank, lies between two
  consecutive base ranks, and has its initial node in place below the base of its level.
* `transLed`: one translation, tape alone as input, sound on every input and halting on the
  tape of every position-led source. `transAll` adds the coefficient towers.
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

/-! ## (a) Every self-position base -/

/-- The seed block followed by `n+1` self-position segments. -/
def pb (T : ℕ → Pat) (n : ℕ) : Pat :=
  Product.sequence factorRows (movePosition T (slot factorRows)) (n+1)

noncomputable def zr (F : O → O) (n : ℕ) : O := (Decreasing.ascend (firstLevel F))^[n] coreBound

theorem zr_succ (F : O → O) (n : ℕ) :
    zr F (n+1) = nextOf (level (zr F n) F 1) (zr F n) := by
  rw [zr,Function.iterate_succ_apply']
  rfl

theorem zr_lt (g : Jumps T F) (n : ℕ) : zr F n < zr F (n+1) := by
  rw [zr_succ]
  exact (next_spec (level_normal g.normal g.eps _ 1) _).1.1

theorem zr_mono (g : Jumps T F) {n k : ℕ} (h : n ≤ k) : zr F n ≤ zr F k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (zr_lt g _).le

theorem zr_eps (g : Jumps T F) (n : ℕ) : (ω:O)^(zr F n) = zr F n := by
  cases n with
  | zero => exact core_power
  | succ n =>
    obtain ⟨x,ex⟩ := (next_spec (level_normal g.normal g.eps (zr F n) 1) (zr F n)).1.2
    rw [zr_succ,← ex]
    exact (g.eps.atLevel g.normal _ _) x

theorem pb_block (g : Jumps T F) (n : ℕ) : Block (pb T n) (zr F (n+1)) :=
  g.axis_copies factor_block core_power (by decide) (n+1)

theorem pb_len (T : ℕ → Pat) (n : ℕ) : 0 < (pb T n).length := by
  unfold pb Product.sequence
  rw [List.length_append]
  exact Nat.lt_of_lt_of_le (show 0 < factorRows.length by decide) (Nat.le_add_right _ _)

theorem pb_zero (T : ℕ → Pat) : pb T 0 = bRows T 0 := by
  simp only [pb,Product.sequence,copies_one]
  rfl

theorem pb_succ (g : Jumps T F) (n : ℕ) :
    pb T (n+1) = pb T n ++ movePosition T (slot (pb T n)) :=
  g.toSegment.movePosition.repeat_step (by decide) (n+1)

theorem pb_root (T : ℕ → Pat) (n : ℕ) : ∃ U', pb T n = nodeRow 3 4 :: U' := ⟨_,rfl⟩

theorem pb_keep (g : Jumps T F) {n k : ℕ} (h : n ≤ k) (d : InPlace (pb T n) X) :
    InPlace (pb T k) X := by
  induction h with
  | refl => exact d
  | step _ ih =>
    rw [pb_succ g]
    exact keep_initial ih

theorem pb_reached (g : Jumps T F) (n : ℕ) :
    Reaches (family T 0) (stem ++ (pb T n ++ movePosition T (slot (pb T n)))) := by
  have s := g.toSegment.movePosition
  have l : 0 < (movePosition T (slot factorRows)).length := s.pos (slot_gt (by decide))
  have st : rawStep (stem ++ closeAt factorRows (movePosition T (slot factorRows))) n =
      some (stem ++ Product.sequence factorRows (movePosition T (slot factorRows)) (2^(n+1))) :=
    close_child (bBlock g 0) l n
  have eq : family T 0 = stem ++ closeAt factorRows (movePosition T (slot factorRows)) := by
    rw [← cap_eq]
    rfl
  have r0 : Root (stem ++ closeAt factorRows (movePosition T (slot factorRows))) :=
    eq ▸ (rootAt g 0).1
  have a1 : Reaches (stem ++ closeAt factorRows (movePosition T (slot factorRows)))
      (stem ++ Product.sequence factorRows (movePosition T (slot factorRows)) (2^(n+1))) :=
    Reaches.call ⟨n,st⟩
  rw [eq,← pb_succ g]
  exact a1.trans (reach_pre (r0.reached a1) ((List.prefix_append_right_inj stem).mpr
    (sequence_mono (Nat.lt_two_pow_self (n:=n+1)))) (by rw [stem_len]; omega))

/-- Over any self-position base: position block with in-place initial node, coefficient block
a proper prefix of an in-place descendant. -/
theorem pb_named (g : Jumps T F) (n : ℕ) (hV : Block V a)
    (dV : InPlace (pb T n) (V++[nodeRow 3 (slot V)])) {W' : Pat} (dW : InPlace (pb T n) W')
    (pre : W <+: W') (lt : W.length < W'.length) :
    ∃ c, nameChild T (0,c) = some (stem ++ img T (pb T n) V W) := by
  obtain ⟨xs,w⟩ := reach_walk ((pb_reached g n).trans
    (cone_inscribe g (pb_block g n) (zr_eps g (n+1)) (pb_len T n) hV dV dW).1)
  have p : stem ++ img T (pb T n) V W <+: stem ++ img T (pb T n) V W' := by
    unfold img
    rw [coef_lay,coef_lay]
    exact lay_mono pre
  obtain ⟨c,k⟩ := located_at g w (k:=(stem ++ img T (pb T n) V W).length)
    (by rw [stem_len]; omega) (by unfold img; rw [coef_lay,coef_lay,lay_len,lay_len]; omega)
  exact ⟨c,by rw [k,← List.prefix_iff_eq_take.mp p]⟩

/-! ## (b) The rank of a family member -/

theorem img_block (g : Jumps T F) (hU : Block U z) (e : (ω:O)^z=z) (l : 0<U.length)
    (hV : Block V a) (hW : Block W b) : Block (img T U V W) (nextOf (level a F b) z) :=
  (linked_level hV hW g).step hU e l

/-! ## (c) The window -/

theorem next_eps (v : IsNormal F) (e : EpsilonRange F) (π c y : O) :
    (ω:O)^(nextOf (level π F c) y) = nextOf (level π F c) y := by
  obtain ⟨u,hu⟩ := (next_spec (level_normal v e π c) y).1.2
  rw [← hu]
  exact (e.atLevel v π c) u

/-- A base below the position: the next base is below the rank of the move. -/
theorem window_lo (v : IsNormal F) (e : EpsilonRange F) {x c d : O} (h : x ≤ c) (hd : 1 < d) :
    nextOf (level x F 1) x < nextOf (level c F d) c := by
  have sr := next_spec (level_normal v e c d) c
  rcases h.eq_or_lt with rfl|h1
  · exact next_below v e hd sr.1.1
  have eps := next_eps v e c d c
  have mem : nextOf (level c F d) c ∈ Set.range (firstLevel F c) :=
    thin v e le_rfl hd.le (zero_lt_one.trans hd) sr.1.2
  have big : x < nextOf (level c F d) c := h1.trans sr.1.1
  have fixed := prior_fixed v e (b:=1) h1 mem (one_lt_omega0.trans_le (epsilon_ge eps))
  have n1 := level_normal v e x 1
  have le : nextOf (level x F 1) x ≤ level x F 1 (x+1) :=
    (next_spec n1 x).2 ⟨(lt_add_one _).trans_le n1.strictMono.le_apply,_,rfl⟩
  exact le.trans_lt ((n1.strictMono ((eps_limit eps).add_one_lt big)).trans_eq fixed)

/-- Position below a base and coefficient below the next base: the move is below the next base. -/
theorem window_top (v : IsNormal F) (e : EpsilonRange F) {x c d : O} (hc : c < x)
    (hd : d < nextOf (level x F 1) x) : nextOf (level c F d) c < nextOf (level x F 1) x := by
  have s2 := next_spec (level_normal v e x 1) x
  have eps := next_eps v e x 1 x
  have fixed := prior_fixed v e hc s2.1.2 hd
  have nG := level_normal v e c d
  have le : nextOf (level c F d) c ≤ level c F d (c+1) :=
    (next_spec nG c).2 ⟨(lt_add_one _).trans_le nG.strictMono.le_apply,_,rfl⟩
  exact le.trans_lt ((nG.strictMono ((eps_limit eps).add_one_lt (hc.trans s2.1.1))).trans_eq fixed)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
