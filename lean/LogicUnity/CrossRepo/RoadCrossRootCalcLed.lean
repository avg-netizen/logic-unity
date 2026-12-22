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
  change Product.sequence factorRows (movePosition T (slot factorRows)) 1 = bRows T 0
  simp only [Product.sequence,copies_one]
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
  exact ⟨c,by rw [k]; exact congrArg some (List.prefix_iff_eq_take.mp p).symm⟩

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

/-! ## The position-led sources -/

/-- Sources built from the seed by `move` with empty index word and no children. -/
inductive Src where
  | seed
  | mv (p q : Src)
  deriving DecidableEq

namespace Src

def term : Src → Mixed
  | .seed => .seed
  | .mv p q => .move p.term q.term 0 Fin.elim0 []

/-- The level: defined when at every move the position is at least as deep as the coefficient. -/
def lv : Src → Option ℕ
  | .seed => some 0
  | .mv p q =>
    match p.lv, q.lv with
    | some n, some k => if k ≤ n then some (n+1) else none
    | _, _ => none

/-- The image: position block and coefficient block are the images of the parts, over the
self-position base at the level of the position. -/
def im (T : ℕ → Pat) : Src → Pat
  | .seed => factorRows
  | .mv p q => img T (pb T (p.lv.getD 0)) (p.im T) (q.im T)

theorem legal : ∀ s : Src, s.term.legal
  | .seed => trivial
  | .mv p q => ⟨p.legal,q.legal,fun i => i.elim0,first_legal.2.2.2⟩

theorem lv_mv {p q : Src} {n : ℕ} (h : (Src.mv p q).lv = some n) :
    ∃ np nq, p.lv = some np ∧ q.lv = some nq ∧ nq ≤ np ∧ n = np+1 := by
  rw [lv] at h
  cases hp : p.lv with
  | none => simp [hp] at h
  | some np =>
    cases hq : q.lv with
    | none => simp [hp,hq] at h
    | some nq =>
      simp only [hp,hq] at h
      by_cases c : nq ≤ np
      · rw [if_pos c] at h
        exact ⟨np,nq,rfl,rfl,c,(Option.some.inj h).symm⟩
      · rw [if_neg c] at h
        cases h

/-- **The recursion on a position-led source.** The image is a block of the Mixed rank; the
rank lies between the base ranks of its level; the initial node over the image is in place
below the base of its level. -/
theorem spec (g : Jumps T F) : ∀ (s : Src) (n : ℕ), s.lv = some n →
    Block (s.im T) (s.term.rank F) ∧ zr F n ≤ s.term.rank F ∧ s.term.rank F < zr F (n+1) ∧
      InPlace (pb T n) (s.im T ++ [nodeRow 3 (slot (s.im T))])
  | .seed, n, h => by
    obtain rfl : 0 = n := Option.some.inj h
    refine ⟨(Mixed.exact g .seed trivial).block,(seed_rank g).ge,?_,?_⟩
    · rw [show Src.seed.term = Mixed.seed from rfl,seed_rank g]
      exact zr_lt g 0
    · rw [pb_zero]
      exact seed_inplace g.toSegment
  | .mv p q, n, h => by
    obtain ⟨np,nq,hp,hq,le,rfl⟩ := lv_mv h
    obtain ⟨bp,lop,hip,dp⟩ := spec g p np hp
    obtain ⟨bq,loq,hiq,dq⟩ := spec g q nq hq
    have v := g.normal
    have e := g.eps
    have hU := pb_block (T:=T) g np
    have eU := zr_eps g (np+1)
    have lU := pb_len T np
    have mr : (Src.mv p q).term.rank F =
        nextOf (level (p.term.rank F) F (q.term.rank F)) (p.term.rank F) :=
      move_rank g (Src.legal (.mv p q))
    have one : 1 < q.term.rank F :=
      strong.trans_le ((zr_mono g (Nat.zero_le nq)).trans loq)
    have hi : zr F (np+1) < nextOf (level (p.term.rank F) F (q.term.rank F)) (p.term.rank F) := by
      rw [zr_succ]
      exact window_lo v e lop one
    have ime : (Src.mv p q).im T = img T (pb T np) (p.im T) (q.im T) := by
      rw [im,hp]
      rfl
    have blk : Block (img T (pb T np) (p.im T) (q.im T))
        (nextOf (level (p.term.rank F) F (q.term.rank F)) (p.term.rank F)) :=
      free_base g bp bq hU eU lU hip.le hi
    have top : nextOf (level (p.term.rank F) F (q.term.rank F)) (p.term.rank F) <
        zr F (np+1+1) := by
      rw [zr_succ F (np+1)]
      refine window_top v e hip ?_
      rw [← zr_succ]
      exact (hiq.trans_le (zr_mono g (Nat.succ_le_succ le))).trans (zr_lt g _)
    obtain ⟨U',hU'⟩ := pb_root T np
    have nx : InPlace (pb T np ++ movePosition T (slot (pb T np)))
        (img T (pb T np) (p.im T) (q.im T) ++
          [nodeRow 3 (slot (img T (pb T np) (p.im T) (q.im T)))]) := by
      have dq' := pb_keep g le dq
      rw [hU'] at hU dp dq' blk ⊢
      exact next_initial g hU eU bp dp dq' blk
    rw [ime,mr]
    refine ⟨blk,hi.le,top,?_⟩
    rw [pb_succ g]
    exact nx

/-- The image of a position-led source is the child of an accepted name of the first root. -/
theorem named (g : Jumps T F) : ∀ (s : Src) (n : ℕ), s.lv = some n →
    ∃ i, nameChild T i = some (stem ++ s.im T)
  | .seed, _, _ => seed_located g
  | .mv p q, n, h => by
    obtain ⟨np,nq,hp,hq,le,rfl⟩ := lv_mv h
    obtain ⟨bp,_,_,dp⟩ := spec g p np hp
    obtain ⟨_,_,_,dq⟩ := spec g q nq hq
    obtain ⟨c,k⟩ := pb_named g np bp dp (pb_keep g le dq) (List.prefix_append (q.im T) _)
      (by rw [List.length_append]; exact Nat.lt_succ_self _)
    refine ⟨(0,c),?_⟩
    rw [k,im,hp]
    rfl

theorem tape_rank (g : Jumps T F) (s : Src) : HasRankRaw (s.term.tape T) (s.term.rank F) :=
  (Mixed.literal g s.term s.legal).2

/-! ### Enumeration -/

def code : Src → ℕ
  | .seed => 0
  | .mv p q => Nat.pair p.code q.code + 1

def ofNat : ℕ → ℕ → Src
  | 0, _ => .seed
  | _+1, 0 => .seed
  | f+1, c+1 => .mv (ofNat f c.unpair.1) (ofNat f c.unpair.2)

theorem ofNat_code : ∀ (s : Src) (f : ℕ), s.code ≤ f → ofNat f s.code = s
  | .seed, f, _ => by cases f <;> rfl
  | .mv p q, f, h => by
    obtain ⟨f',rfl⟩ : ∃ f', f = f'+1 := ⟨f-1,by rw [code] at h; omega⟩
    have hc : Nat.pair p.code q.code ≤ f' := by rw [code] at h; omega
    have hp : p.code ≤ f' := (Nat.left_le_pair p.code q.code).trans hc
    have hq : q.code ≤ f' := (Nat.right_le_pair p.code q.code).trans hc
    rw [code,ofNat,Nat.unpair_pair,ofNat_code p f' hp,ofNat_code q f' hq]

end Src

/-! ## (d) One translation -/

/-- Input: a tape alone. Search the position-led sources for one with this tape, then search
for the name of its image. -/
def transLed (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option (ℕ × ℕ) :=
  ((List.range fuel).find? fun c =>
      (Src.ofNat c c).lv.isSome && decide (P = (Src.ofNat c c).term.tape T)).bind fun c =>
    literal T fuel (stem ++ (Src.ofNat c c).im T)

variable {fuel : ℕ} {i : ℕ × ℕ}

theorem transLed_sound (g : Jumps T F) (h : transLed T fuel P = some i) :
    accepts T i = true ∧ ∃ x, HasRankRaw P x ∧ denotes T i x ∧ x < height F := by
  obtain ⟨c,f,s⟩ := Option.bind_eq_some_iff.mp h
  have t := List.find?_some (p:=fun c => (Src.ofNat c c).lv.isSome &&
    decide (P = (Src.ofNat c c).term.tape T)) f
  simp only [Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp t.1
  obtain ⟨acc,_,x,rx,nx,lt⟩ := literal_sound g s
  have ri := (Src.spec g (Src.ofNat c c) n hn).1.rank
  rw [hasRankRaw_unique rx ri] at nx lt
  exact ⟨acc,_,t.2 ▸ Src.tape_rank g _,nx,lt⟩

/-- Halting on the tape of every position-led source. -/
theorem transLed_halts (g : Jumps T F) (s : Src) {n : ℕ} (h : s.lv = some n) :
    ∃ fuel i, transLed T fuel (s.term.tape T) = some i := by
  have some' : ((List.range (s.code+1)).find? fun c => (Src.ofNat c c).lv.isSome &&
      decide (s.term.tape T = (Src.ofNat c c).term.tape T)).isSome = true := by
    rw [List.find?_isSome]
    refine ⟨s.code,List.mem_range.mpr (Nat.lt_succ_self _),?_⟩
    rw [Src.ofNat_code s _ le_rfl,h]
    simp
  obtain ⟨k,fk⟩ := Option.isSome_iff_exists.mp some'
  have t := List.find?_some (p:=fun c => (Src.ofNat c c).lv.isSome &&
    decide (s.term.tape T = (Src.ofNat c c).term.tape T)) fk
  simp only [Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨n',hn'⟩ := Option.isSome_iff_exists.mp t.1
  obtain ⟨j,e⟩ := Src.named g (Src.ofNat k k) n' hn'
  obtain ⟨f0,j',lit⟩ := literal_halts_iff.mpr ⟨j,e⟩
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (le_max_right f0 (s.code+1))
  refine ⟨max f0 (s.code+1),j',?_⟩
  rw [transLed,hd,List.range_add,List.find?_append,fk]
  rw [← hd]
  exact literal_mono (le_max_left _ _) lit

/-- The position-led sources and the coefficient towers together. -/
def transAll (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option (ℕ × ℕ) :=
  (transLed T fuel P).orElse fun _ => transTower T fuel P

theorem transAll_sound (g : Jumps T F) (h : transAll T fuel P = some i) :
    accepts T i = true ∧ ∃ x, HasRankRaw P x ∧ denotes T i x ∧ x < height F := by
  unfold transAll at h
  cases k : transLed T fuel P with
  | some j =>
    rw [k] at h
    exact transLed_sound g ((Option.some.inj h) ▸ k)
  | none =>
    rw [k] at h
    exact transTower_sound g h

theorem transAll_halts_of (h : ∃ fuel i, transLed T fuel P = some i ∨ transTower T fuel P = some i) :
    ∃ fuel i, transAll T fuel P = some i := by
  obtain ⟨fuel,i,h⟩ := h
  unfold transAll
  cases k : transLed T fuel P with
  | some j => exact ⟨fuel,j,by rw [k]; rfl⟩
  | none =>
    rcases h with h|h
    · rw [k] at h
      cases h
    · exact ⟨fuel,i,by rw [k]; exact h⟩

/-- The comparison of the rank of a translated tape with the ordinal of a chain name. -/
theorem transAll_cmp (g : Jumps T F) (h : transAll T fuel P = some i) {x y : O} {j : ℕ × ℕ}
    (r : HasRankRaw P x) (k : denotes T j y) : (cmpName T j i).Compares y x := by
  obtain ⟨_,x',rx,nx,_⟩ := transAll_sound g h
  rw [← hasRankRaw_unique r rx] at nx
  exact cmpName_spec g nx j y k

theorem transAll_halts_led (g : Jumps T F) (s : Src) {n : ℕ} (h : s.lv = some n) :
    ∃ fuel i, transAll T fuel (s.term.tape T) = some i := by
  obtain ⟨f,i,e⟩ := transLed_halts g s h
  exact transAll_halts_of ⟨f,i,.inl e⟩

theorem transAll_halts_tower (g : Jumps T F) (c : ℕ) :
    ∃ fuel i, transAll T fuel (towerTape T c) = some i := by
  obtain ⟨f,i,e⟩ := transTower_halts g c
  exact transAll_halts_of ⟨f,i,.inr e⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pb_block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pb_reached
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pb_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.img_block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.window_lo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.window_top
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Src.legal
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Src.spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Src.named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Src.ofNat_code
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transLed_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transLed_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transAll_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transAll_halts_led
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transAll_halts_tower
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transAll_cmp
