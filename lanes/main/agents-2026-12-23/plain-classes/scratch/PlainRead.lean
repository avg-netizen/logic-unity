import LogicUnity.CrossRepo.RoadCrossRootPlainTrees
import LogicUnity.CrossRepo.RoadCrossRootPlainLeaves

/-! # The two other kinds of leaves of section 2 of the exposition

* `Written n U`: the blocks that the older program `describe` reads, by three rules on rows (`written_iff`).
* `Computed n h r U`: the blocks of the terms `Src`, by four rules on rows (`computed_iff`). -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain

open LogicUnity.TrackA
open scoped Ordinal
open Ordinal
open BOPath.Above.Product (epsStep epsilon_jump atBlock inscribe slot factorRows level Jumps linked_level)
open BOPath.Above.Words (lower)
open RawPointerWords (Allowed)
open PointerCover.Stack (Mixed lifted support body width addr emit body_snoc body_len)
open PointerCover.Stack.Mixed.Normal (describe)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {U V W P Q X : Tape} {i j k n h : ℕ} {ss : List ℕ}

/-- The block of C: its five rows after the stem. -/
def cBlock : Tape := [([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3)]

mutual
/-- **The written blocks of level n**: the block of C; every written block of level n+1; and P, a jump with the number n, the position P and the
coefficient Q, and then a list of items, with P and Q written blocks of level n. -/
inductive Written : ℕ → Tape → Prop
  | start (n : ℕ) : Written n cBlock
  | up {n : ℕ} {U : Tape} : Written (n+1) U → Written n U
  | step {n : ℕ} {P Q W : Tape} {ss : List ℕ} : Written n P → Written n Q →
      Items n P Q (next (P ++ jump n P Q (next P))) W ss → Written n (P ++ jump n P Q (next P) ++ W)
/-- **Lists of items from the row number j on**, with the list of the row numbers at which the items start. An item is the same jump again, with a
written block of level n placed over its start, or one row that points to the start of an earlier item. -/
inductive Items : ℕ → Tape → Tape → ℕ → Tape → List ℕ → Prop
  | nil (n : ℕ) (P Q : Tape) (j : ℕ) : Items n P Q j [] []
  | letter {n : ℕ} {P Q : Tape} {j : ℕ} {W X : Tape} {ss : List ℕ} : Items n P Q j W ss → Written n X →
      Items n P Q j (W ++ (jump n P Q (j+W.length) ++ place (j+W.length) (j+W.length+(jump n P Q (j+W.length)).length) X)) ((j+W.length) :: ss)
  | point {n : ℕ} {P Q : Tape} {j p : ℕ} {W : Tape} {ss : List ℕ} : Items n P Q j W ss → p ∈ ss →
      Items n P Q j (W ++ [link p (j+W.length)]) ((j+W.length) :: ss)
end

theorem next_gt (U : Tape) : 3 < next U := by rw [next_eq,BOPath.Above.Product.slot_eq]; omega

/-- The rows of a jump, for blocks in place of trees. -/
theorem jump_eq (h : 3 < j) (n : ℕ) (P Q : Tape) : inscribe (atBlock P) Q (lifted epsStep n) j = jump n P Q j := by
  have e := jumpRows_eq (j:=j) (by omega) n
  have l := jumpRows_pos j n
  rw [jump]
  unfold BOPath.Above.Product.inscribe BOPath.Above.Product.attach BOPath.Above.Product.writeAt
  rw [← e]
  generalize jumpRows j n = J at l ⊢
  generalize hk : j + J.length = k
  have hk : 3 < k := by omega
  rw [placed_eq _ _ hk (by simp [BOPath.Above.Product.atBlock,BOPath.Above.Product.extendBy,BOPath.Above.Product.pairAt])]
  unfold BOPath.Above.Product.atBlock BOPath.Above.Product.extendBy
  rw [placed_eq _ _ (by simp [BOPath.Above.Product.pairAt]; omega) (by simp [BOPath.Above.Product.arityPair])]
  simp [BOPath.Above.Product.pairAt,BOPath.Above.Product.arityPair,BOPath.Above.Product.back,BOPath.Above.Product.readAt,
    link_eq (show 0 < j by omega),place,Nat.add_comm,Nat.add_left_comm]

theorem jump_pos (j n : ℕ) (P Q : Tape) : 0 < (jump n P Q j).length := by
  have := jumpRows_pos j n
  simp only [jump,List.length_append]; omega

abbrev st (n : ℕ) : ℕ → Tape := lifted epsStep n

/-! ## Items and words -/

/-- The letters of the library for the items after a base with the next row number j. -/
def lets (S : ℕ → Tape) (j d : ℕ) (K : ℕ → Tape) (p : ℕ) : Tape :=
  BOPath.Above.Product.placed S (PointerCover.Stack.Diagram.fill [] (fun i : Fin d => K i) p) j

variable {S : ℕ → Tape} {d p : ℕ} {K : ℕ → Tape} {w : List ℕ}

theorem emit_letter (sg : BOPath.Above.Product.Segment S) (hS : ∀ i > 3, S i = jump n P Q i) (h : 4 < j) (l : p < d) :
    emit j (lets S j d K) d w p = jump n P Q (j+width (lets S j d K) d w) ++
      place (j+width (lets S j d K) d w) (j+width (lets S j d K) d w+(jump n P Q (j+width (lets S j d K) d w)).length) (K p) := by
  rw [emit,if_pos l]
  generalize width _ _ _ = m
  have e : lets S j d K p = BOPath.Above.Product.placed S (K p) j := by rw [lets,PointerCover.Stack.Diagram.fill,dif_pos l]
  rw [e,(sg.placed (K p)).shift j h j h le_rfl m,placed_eq _ _ (by omega) (by rw [hS _ (by omega)]; exact jump_pos _ _ _ _),hS _ (by omega)]

theorem emit_point (h : 0 < j) (l : ¬ p < d) :
    emit j (lets S j d K) d w p = [link (addr j (lets S j d K) d w p) (j+width (lets S j d K) d w)] := by
  rw [emit,if_neg l,link_eq]
  unfold addr; omega

/-- From words to items. -/
theorem word_items (sg : BOPath.Above.Product.Segment S) (hS : ∀ i > 3, S i = jump n P Q i) (h : 4 < j)
    (hK : ∀ i < d, Written n (K i)) (w : List ℕ) : Allowed (lower d w) →
    ∃ ss, Items n P Q j (body j (lets S j d K) d w) ss ∧ ∀ i < w.length, j+width (lets S j d K) d (w.take i) ∈ ss := by
  induction w using List.reverseRecOn with
  | nil => exact fun _ => ⟨[],.nil _ _ _ _,fun i l => absurd l (Nat.not_lt_zero _)⟩
  | append_singleton w p ih =>
    intro a
    have a' : Allowed (lower d w) := by
      intro i l
      have := a i (by simp only [lower,List.length_map,List.length_append] at l ⊢; omega)
      have l' : i < (List.map (BOPath.Above.Words.low d) w).length := l
      simpa only [lower,List.map_append,List.getElem_append_left l'] using this
    obtain ⟨ss,I,m⟩ := ih a'
    have more : ∀ i < (w++[p]).length, j+width (lets S j d K) d ((w++[p]).take i) ∈ ((j+(body j (lets S j d K) d w).length) :: ss) := by
      intro i l
      rw [List.length_append,List.length_singleton] at l
      rcases (Nat.lt_succ_iff_lt_or_eq.mp l) with q|rfl
      · rw [List.take_append_of_le_length q.le]; exact List.mem_cons_of_mem _ (m i q)
      · rw [List.take_left,body_len]; exact List.mem_cons_self
    refine ⟨_,?_,more⟩
    rw [body_snoc]
    by_cases l : p < d
    · rw [emit_letter sg hS h l,← body_len (o:=j)]
      exact I.letter (hK p l)
    · rw [emit_point (by omega) l,← body_len (o:=j)]
      refine I.point (m _ ?_)
      have := a w.length (by simp [lower])
      simp only [lower,List.map_append,List.map_cons,List.map_nil,BOPath.Above.Words.low,if_neg l] at this
      rw [List.getElem_append_right (by simp)] at this
      simp at this
      omega

/-- From items to words: with enough letters, item i is the letter i or a pointer to an earlier place. -/
def code (d : ℕ) (c : ℕ → Option ℕ) (i : ℕ) : ℕ := match c i with | none => i | some p => d+p

/-- What the list of items `W` with the starts `ss` comes from: N items; item i is the letter `K i` or a pointer to the item `c i`. -/
structure Fits (S : ℕ → Tape) (R : Mixed → Tape) (j N : ℕ) (K : ℕ → Mixed) (c : ℕ → Option ℕ) (W : Tape) (ss : List ℕ) : Prop where
  legal : ∀ i, (K i).legal
  less : ∀ i < N, ∀ p, c i = some p → p < i
  rows : ∀ (K' : ℕ → Mixed) (c' : ℕ → Option ℕ), (∀ i < N, K' i = K i ∧ c' i = c i) → ∀ d ≥ N,
      body j (lets S j d fun i => R (K' i)) d ((List.range N).map (code d c')) = W
  starts : ∀ s ∈ ss, ∃ i < N, ∀ (K' : ℕ → Mixed) (c' : ℕ → Option ℕ), (∀ i < N, K' i = K i ∧ c' i = c i) → ∀ d ≥ N,
      s = j+width (lets S j d fun i => R (K' i)) d ((List.range i).map (code d c'))

variable {R : Mixed → Tape} {N : ℕ} {M : ℕ → Mixed} {c : ℕ → Option ℕ}

theorem Fits.nil : Fits S R j 0 (fun _ => .seed) (fun _ => none) [] [] :=
  ⟨fun _ => trivial,fun _ l => absurd l (Nat.not_lt_zero _),fun _ _ _ _ _ => rfl,fun _ h => absurd h List.not_mem_nil⟩

/-- One item more. -/
theorem Fits.snoc {q : Mixed} {o : Option ℕ} {Y : Tape} (I : Fits S R j N M c W ss) (hq : q.legal) (ho : ∀ p, o = some p → p < N)
    (hY : ∀ (K' : ℕ → Mixed) (c' : ℕ → Option ℕ), (∀ i < N, K' i = M i ∧ c' i = c i) → K' N = q → c' N = o → ∀ d ≥ N+1,
      width (lets S j d fun i => R (K' i)) d ((List.range N).map (code d c')) = W.length →
      emit j (lets S j d fun i => R (K' i)) d ((List.range N).map (code d c')) (code d c' N) = Y) :
    Fits S R j (N+1) (Function.update M N q) (Function.update c N o) (W ++ Y) ((j+W.length) :: ss) := by
  have low : ∀ (K' : ℕ → Mixed) (c' : ℕ → Option ℕ), (∀ i < N+1, K' i = Function.update M N q i ∧ c' i = Function.update c N o i) →
      (∀ i < N, K' i = M i ∧ c' i = c i) ∧ K' N = q ∧ c' N = o := by
    intro K' c' g
    refine ⟨fun i m => ?_,?_⟩
    · have := g i (by omega)
      rwa [Function.update_of_ne (by omega),Function.update_of_ne (by omega)] at this
    · have := g N (by omega)
      rwa [Function.update_self,Function.update_self] at this
  have wl : ∀ (K' : ℕ → Mixed) (c' : ℕ → Option ℕ), (∀ i < N, K' i = M i ∧ c' i = c i) → ∀ d ≥ N,
      width (lets S j d fun i => R (K' i)) d ((List.range N).map (code d c')) = W.length := by
    intro K' c' g d l
    rw [← body_len (o:=j),I.rows K' c' g d l]
  constructor
  · intro i
    by_cases e : i = N
    · subst e; rw [Function.update_self]; exact hq
    · rw [Function.update_of_ne e]; exact I.legal i
  · intro i l p e
    by_cases f : i = N
    · subst f; rw [Function.update_self] at e; exact ho p e
    · rw [Function.update_of_ne f] at e; exact I.less i (by omega) p e
  · intro K' c' g d l
    obtain ⟨g,g1,g2⟩ := low K' c' g
    rw [List.range_succ,List.map_append,List.map_singleton,body_snoc,I.rows K' c' g d (by omega),
      hY K' c' g g1 g2 d l (wl K' c' g d (by omega))]
  · intro s hs
    rcases List.mem_cons.mp hs with rfl|hs
    · exact ⟨N,by omega,fun K' c' g d l => by rw [wl K' c' (low K' c' g).1 d (by omega)]⟩
    · obtain ⟨i,li,e⟩ := I.starts s hs
      exact ⟨i,by omega,fun K' c' g d l => e K' c' (low K' c' g).1 d (by omega)⟩

theorem Fits.letter (sg : BOPath.Above.Product.Segment S) (hS : ∀ i > 3, S i = jump n P Q i) (h : 4 < j)
    {q : Mixed} (hq : q.legal) (I : Fits S R j N M c W ss) : Fits S R j (N+1) (Function.update M N q) (Function.update c N none)
      (W ++ (jump n P Q (j+W.length) ++ place (j+W.length) (j+W.length+(jump n P Q (j+W.length)).length) (R q))) ((j+W.length) :: ss) :=
  I.snoc hq (fun _ e => by cases e) fun K' c' g g1 g2 d l wl => by
    rw [show code d c' N = N by rw [code,g2],emit_letter sg hS h (by omega),wl,g1]

theorem Fits.point (h : 4 < j) (I : Fits S R j N M c W ss) (hp : p ∈ ss) :
    ∃ o, Fits S R j (N+1) (Function.update M N .seed) (Function.update c N o) (W ++ [link p (j+W.length)]) ((j+W.length) :: ss) := by
  obtain ⟨a,la,ea⟩ := I.starts p hp
  refine ⟨some a,I.snoc trivial (fun _ e => by cases e; exact la) fun K' c' g g1 g2 d l wl => ?_⟩
  rw [show code d c' N = d+a by rw [code,g2],emit_point (by omega) (by omega),wl,addr,Nat.add_sub_cancel_left,
    ← List.map_take,List.take_range,min_eq_left la.le,← ea K' c' g d (by omega)]

/-! ## Written blocks -/

/-- The jump of a move is a jump of the library. -/
theorem jumps_at {p q : Mixed} (hp : p.legal) (hq : q.legal) (n : ℕ) :
    BOPath.Above.Product.Segment (inscribe (atBlock (p.rows (st n))) (q.rows (st n)) (st n)) :=
  (linked_level (Mixed.exact (support epsilon_jump n) p hp).block (Mixed.exact (support epsilon_jump n) q hq).block (support epsilon_jump n)).toSegment

theorem lifted_up (n : ℕ) : BOPath.Above.Product.largeRows (st n) = st (n+1) := (LogicUnity.CrossRepo.RoadCrossRoot.lifted_succ epsStep n).symm

theorem written_of (p : Mixed) : ∀ n, p.legal → Written n (p.rows (st n)) := by
  induction p with
  | seed => exact fun n _ => .start n
  | raise t ih => intro n l; rw [Mixed.rows,lifted_up]; exact .up (ih (n+1) l)
  | move p q d kids w a b k =>
    rintro n ⟨lp,lq,lk,lw⟩
    have hS : ∀ i > 3, inscribe (atBlock (p.rows (st n))) (q.rows (st n)) (st n) i = jump n (p.rows (st n)) (q.rows (st n)) i :=
      fun i h => jump_eq h n _ _
    let K : ℕ → Tape := fun i => if h : i < d then (kids ⟨i,h⟩).rows (st n) else []
    have hK : ∀ i < d, Written n (K i) := by
      intro i l; simp only [K,dif_pos l]; exact k ⟨i,l⟩ n (lk _)
    have hs := next_gt (p.rows (st n))
    have hj : 4 < next (p.rows (st n) ++ jump n (p.rows (st n)) (q.rows (st n)) (next (p.rows (st n)))) := by
      have := jump_pos (next (p.rows (st n))) n (p.rows (st n)) (q.rows (st n))
      rw [next_eq,BOPath.Above.Product.slot_eq,List.length_append]; omega
    obtain ⟨ss,I,_⟩ := word_items (jumps_at lp lq n) hS hj hK w lw
    have e := Written.step (a n lp) (b n lq) I
    rw [Mixed.rows,PointerCover.Stack.Diagram.following,PointerCover.Stack.Diagram.baseStep]
    rw [PointerCover.Stack.indexed,PointerCover.Stack.build,← next_eq,hS _ hs,← next_eq]
    have f : (fun i : Fin d => K i) = fun i => (kids i).rows (st n) := by funext i; simp only [K,dif_pos i.2]
    unfold lets at e
    rw [f] at e
    exact e

theorem written_block : Written n U → ∃ p : Mixed, p.legal ∧ p.rows (st n) = U := by
  intro h
  refine Written.rec (motive_1 := fun n U _ => ∃ p : Mixed, p.legal ∧ p.rows (st n) = U)
    (motive_2 := fun n P Q j W ss _ => ∀ p q : Mixed, p.legal → q.legal → p.rows (st n) = P → q.rows (st n) = Q → 4 < j →
      ∃ N M c, Fits (inscribe (atBlock P) Q (st n)) (fun p => p.rows (st n)) j N M c W ss)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · exact fun n => ⟨.seed,trivial,rfl⟩
  · rintro n U _ ⟨p,l,e⟩
    exact ⟨.raise p,l,by rw [Mixed.rows,lifted_up,e]⟩
  · rintro n P Q W ss _ _ _ ⟨p,lp,rfl⟩ ⟨q,lq,rfl⟩ I
    have hs := next_gt (p.rows (st n))
    have hj : 4 < next (p.rows (st n) ++ jump n (p.rows (st n)) (q.rows (st n)) (next (p.rows (st n)))) := by
      have := jump_pos (next (p.rows (st n))) n (p.rows (st n)) (q.rows (st n))
      rw [next_eq,BOPath.Above.Product.slot_eq,List.length_append]; omega
    obtain ⟨N,M,c,I⟩ := I p q lp lq rfl rfl hj
    refine ⟨.move p q N (fun i => M i) ((List.range N).map (code N c)),⟨lp,lq,fun i => I.legal i,?_⟩,?_⟩
    · intro i l
      have l' : i < N := by simpa [lower] using l
      simp only [lower,List.getElem_map,List.getElem_range,BOPath.Above.Words.low,code]
      cases e : c i with
      | none => exact .inl (if_pos l')
      | some a =>
        have := I.less i l' a e
        refine .inr ?_
        dsimp only
        rw [if_neg (by omega)]; omega
    · rw [Mixed.rows,PointerCover.Stack.Diagram.following,PointerCover.Stack.Diagram.baseStep]
      rw [PointerCover.Stack.indexed,PointerCover.Stack.build,← next_eq,jump_eq hs,← next_eq]
      congr 1
      exact I.rows M c (fun _ _ => ⟨rfl,rfl⟩) N le_rfl
  · exact fun n P Q j p q _ _ _ _ _ => ⟨_,_,_,Fits.nil⟩
  · rintro n P Q j W X ss _ _ I ⟨r,lr,rfl⟩ p q lp lq rfl rfl hj
    obtain ⟨N,M,c,I⟩ := I p q lp lq rfl rfl hj
    exact ⟨_,_,_,I.letter (jumps_at lp lq n) (fun i h => jump_eq h n _ _) hj lr⟩
  · rintro n P Q j a W ss _ ha I p q lp lq e1 e2 hj
    obtain ⟨N,M,c,I⟩ := I p q lp lq e1 e2 hj
    obtain ⟨o,I⟩ := I.point hj ha
    exact ⟨_,_,_,I⟩

/-- **The blocks that `describe` reads are the written blocks of level 0.** -/
theorem written_iff : Written 0 U ↔ (describe (epsStep 5) (stem ++ U)).isSome = true := by
  rw [stem_eq,describe,Option.isSome_map,Mixed.Parse.decode_spec epsilon_jump.toSegment]
  constructor
  · intro h
    obtain ⟨p,l,e⟩ := written_block h
    exact ⟨p,l,congrArg _ e⟩
  · rintro ⟨p,l,e⟩
    rw [← List.append_cancel_left (show _ ++ p.rows (st 0) = _ from e)]
    exact written_of p 0 l

/-! ## Computed blocks -/

/-- `J_1` without its last row. -/
def five (j : ℕ) : Tape := (jumpRows j 1).dropLast

/-- The block of C, followed by n+1 times `J_1` without its last row. -/
def selfs : ℕ → Tape
  | 0 => cBlock ++ five (next cBlock)
  | n+1 => selfs n ++ five (next (selfs n))

/-- The ε-jump, then the four rows of a jump, then P placed over k+2, then the row `(3,4,j,k,m,m+1)/3`, m its own row number and k = j+2. -/
def reading (P : Tape) (j : ℕ) : Tape :=
  epsJump j ++ [([3,4,j,j+2,j+3],2),link j (j+3),([3,4,j,j+2,j+4,j+5],3),link j (j+5)] ++ place (j+4) (j+6) P ++
    [([3,4,j,j+2,j+6+P.length,j+6+P.length+1],3)]

/-- `selfs n`, followed by h readings of P. -/
def below (P : Tape) (n : ℕ) : ℕ → Tape
  | 0 => selfs n
  | h+1 => below P n h ++ reading P (next (below P n h))

/-- The block with the position P and the coefficient Q over `below P n h`. -/
def overBlock (P Q : Tape) (n h : ℕ) : Tape := below P n h ++ jump 0 P Q (next (below P n h))

/-- **The computed blocks**, with a level, a height and, except for the block of C, a position. -/
inductive Computed : ℕ → ℕ → Option Tape → Tape → Prop
  | start : Computed 0 0 none cBlock
  /-- The level of the coefficient is at most that of the position. -/
  | low {n h k i : ℕ} {r s : Option Tape} {P Q : Tape} : Computed n h r P → Computed k i s Q → k ≤ n →
      Computed (n+1) 0 (some P) (overBlock P Q n 0)
  /-- The coefficient is one level deeper, and its position P' has the rank of P. -/
  | same {n h i : ℕ} {r : Option Tape} {P P' Q : Tape} {x : O} : Computed n h r P → Computed (n+1) i (some P') Q →
      PlainRank (stem ++ P) x → PlainRank (stem ++ P') x → Computed (n+1) (i+1) (some P) (overBlock P Q n (i+1))
  /-- The coefficient is one level deeper, and its position P' has a smaller rank than P. -/
  | less {n h i : ℕ} {r : Option Tape} {P P' Q : Tape} {x z : O} : Computed n h r P → Computed (n+1) i (some P') Q →
      PlainRank (stem ++ P) x → PlainRank (stem ++ P') z → z < x → Computed (n+1) 1 (some P) (overBlock P Q n 1)

theorem five_eq (h : 3 < j) : five j = BOPath.Above.Product.movePosition epsStep j := by
  have e := jumpRows_eq (j:=j) (by omega) 1
  rw [five,e]
  change (BOPath.Above.Product.movePosition epsStep j ++ [_]).dropLast = _
  rw [List.dropLast_concat]

theorem selfs_eq (n : ℕ) : selfs n = pb epsStep n := by
  induction n with
  | zero =>
    rw [selfs,five_eq (next_gt _),next_eq]
    exact ((epsilon_jump.toSegment.movePosition.repeat_step (U:=factorRows) (by decide) 0).trans
      (by rw [BOPath.Above.Product.sequence_zero]; rfl)).symm
  | succ n ih => rw [selfs,five_eq (next_gt _),next_eq,ih,pb_succ epsilon_jump]

theorem reading_eq (h : 3 < j) (P : Tape) : reading P j = BOPath.Above.Product.withReader (atBlock P) epsStep j := by
  have e : epsStep j = epsJump j := (jumpRows_eq (j:=j) (by omega) 0).symm
  unfold BOPath.Above.Product.withReader BOPath.Above.Product.attach BOPath.Above.Product.atBlock BOPath.Above.Product.extendBy
  rw [e,placed_eq _ _ (by simp [epsJump]; omega) (by simp [BOPath.Above.Product.arityPair])]
  simp [reading,epsJump,BOPath.Above.Product.pairAt,BOPath.Above.Product.arityPair,BOPath.Above.Product.back,BOPath.Above.Product.readAt,
    link_eq (show 0 < j by omega),place,Nat.add_comm,Nat.add_left_comm]

theorem below_eq {x : O} (hP : BOPath.Above.Product.Block P x) (n h : ℕ) : below P n h = seqB epsStep P n h := by
  induction h with
  | zero => rw [below,seqB_zero,selfs_eq]
  | succ h ih => rw [below,ih,reading_eq (next_gt _),next_eq,seqB_succ epsilon_jump hP]

theorem overBlock_eq {x : O} (hP : BOPath.Above.Product.Block P x) (n h : ℕ) (Q : Tape) :
    overBlock P Q n h = img epsStep (seqB epsStep P n h) P Q := by
  rw [overBlock,below_eq hP,img,next_eq,← jump_eq (by rw [← next_eq]; exact next_gt _)]; rfl

theorem src_rank {p : Src} (l : p.lv4.isSome = true) {x : O} : PlainRank (stem ++ Src.im4 epsStep p) x ↔ x = p.term.rank εF := by
  have b := (src_base l).1
  rw [stem_eq,plainRank_iff (valid_iff.mpr b.root.valid)]
  exact ⟨fun h => Raw.hasRankRaw_unique h b.rank,fun h => h ▸ b.rank⟩

/-- The tape of the position of a term. -/
def posOf : Src → Option Tape
  | .seed => none
  | .mv p _ => some (Src.im4 epsStep p)

theorem computed_of : ∀ (p : Src) {n : ℕ}, p.lv4 = some n → Computed n p.ht4 (posOf p) (Src.im4 epsStep p)
  | .seed, n, h => by
    obtain rfl := Option.some.inj h
    exact .start
  | .mv p q, m, h => by
    obtain ⟨n,k,hp,hq,rfl,c⟩ := Src.lv4_mv h
    have lp : p.lv4.isSome = true := by rw [hp]; rfl
    have lq : q.lv4.isSome = true := by rw [hq]; rfl
    have cp := computed_of p hp
    have cq := computed_of q hq
    rw [Src.im4_mv _ hp,← overBlock_eq (src_base lp).1]
    rcases c with c|⟨c,rfl,s⟩|⟨c,rfl,s,t⟩
    · rw [Src.ht4_led hp hq c]; exact .low cp cq c
    · rw [Src.ht4_same hp hq c s]
      cases q with
      | seed => cases s
      | mv a b =>
        obtain ⟨_,_,ha,_⟩ := Src.lv4_mv hq
        have la : a.lv4.isSome = true := by rw [ha]; rfl
        exact .same cp cq ((src_rank lp).mpr rfl) ((src_rank la).mpr ((Mixed.exactEq_iff epsilon_jump _ _).mp s))
    · rw [Src.ht4_less hp hq c s]
      cases q with
      | seed => cases t
      | mv a b =>
        obtain ⟨_,_,ha,_⟩ := Src.lv4_mv hq
        have la : a.lv4.isSome = true := by rw [ha]; rfl
        exact .less cp cq ((src_rank lp).mpr rfl) ((src_rank la).mpr rfl) ((Mixed.exactLt_iff epsilon_jump _ _).mp t)

theorem of_computed {r : Option Tape} (c : Computed n h r U) :
    ∃ p : Src, p.lv4 = some n ∧ p.ht4 = h ∧ posOf p = r ∧ Src.im4 epsStep p = U := by
  have pos : ∀ {q : Src} {m : ℕ} {V : Tape}, q.lv4 = some m → posOf q = some V → ∃ a b, q = .mv a b ∧ a.lv4.isSome = true ∧ Src.im4 epsStep a = V := by
    intro q m V l e
    cases q with
    | seed => cases e
    | mv a b =>
      obtain ⟨_,_,ha,_⟩ := Src.lv4_mv l
      exact ⟨a,b,rfl,by rw [ha]; rfl,Option.some.inj e⟩
  induction c with
  | start => exact ⟨.seed,rfl,rfl,rfl,rfl⟩
  | low _ _ c ih1 ih2 =>
    obtain ⟨p,hp,_,_,rfl⟩ := ih1
    obtain ⟨q,hq,_,_,rfl⟩ := ih2
    have lp : p.lv4.isSome = true := by rw [hp]; rfl
    have t := Src.ht4_led hp hq c
    exact ⟨.mv p q,by rw [Src.lv4,hp,hq]; exact if_pos c,t,rfl,by rw [Src.im4_mv _ hp,t,overBlock_eq (src_base lp).1]⟩
  | same _ _ r1 r2 ih1 ih2 =>
    obtain ⟨p,hp,_,_,rfl⟩ := ih1
    obtain ⟨q,hq,hh,e,rfl⟩ := ih2
    have lp : p.lv4.isSome = true := by rw [hp]; rfl
    obtain ⟨a,b,rfl,la,rfl⟩ := pos hq e
    have s : Src.sameR p (.mv a b) = true :=
      (Mixed.exactEq_iff epsilon_jump _ _).mpr (((src_rank lp).mp r1).symm.trans ((src_rank la).mp r2))
    have t := Src.ht4_same hp hq (by omega) s
    rw [hh] at t
    exact ⟨.mv p _,by rw [Src.lv4,hp,hq]; exact (if_neg (by omega)).trans (if_pos ⟨rfl,.inl s⟩),t,rfl,
      by rw [Src.im4_mv _ hp,t,overBlock_eq (src_base lp).1]⟩
  | less _ _ r1 r2 lt ih1 ih2 =>
    obtain ⟨p,hp,_,_,rfl⟩ := ih1
    obtain ⟨q,hq,_,e,rfl⟩ := ih2
    have lp : p.lv4.isSome = true := by rw [hp]; rfl
    obtain ⟨a,b,rfl,la,rfl⟩ := pos hq e
    obtain rfl := (src_rank lp).mp r1
    obtain rfl := (src_rank la).mp r2
    have s : Src.lessR p (.mv a b) = true := (Mixed.exactLt_iff epsilon_jump _ _).mpr lt
    have s' : ¬ Src.sameR p (.mv a b) = true := fun f => lt.ne ((Mixed.exactEq_iff epsilon_jump _ _).mp f).symm
    have t := Src.ht4_less hp hq (by omega) s'
    exact ⟨.mv p _,by rw [Src.lv4,hp,hq]; exact (if_neg (by omega)).trans (if_pos ⟨rfl,.inr s⟩),t,rfl,
      by rw [Src.im4_mv _ hp,t,overBlock_eq (src_base lp).1]⟩

/-- **The blocks of the leaves that come from terms `Src` are the computed blocks.** -/
theorem computed_iff : (∃ n h r, Computed n h r U) ↔ ∃ p : Src, (Tr.src p).rows = U ∧ (Tr.src p).desc.isSome = true := by
  have key : ∀ p : Src, (Tr.src p).desc.isSome = true ↔ p.lv4.isSome = true := by
    intro p; rw [Tr.desc]; split <;> simp_all
  constructor
  · rintro ⟨n,h,r,c⟩
    obtain ⟨p,l,_,_,e⟩ := of_computed c
    exact ⟨p,by rw [Tr.rows]; exact e,(key p).mpr (by rw [l]; rfl)⟩
  · rintro ⟨p,e,l⟩
    obtain ⟨n,l⟩ := Option.isSome_iff_exists.mp ((key p).mp l)
    rw [Tr.rows] at e
    exact ⟨_,_,_,e ▸ computed_of p l⟩

/-- **The rank of a computed block with a position.** The block has a position P with a rank p and a coefficient Q with a rank q, and its own rank is
the least value greater than p of the function `F_0[p,q]`. -/
theorem computed_rank (c : Computed n h (some P) U) : ∃ (Q : Tape) (m i : ℕ) (s : Option Tape) (p q : O), Computed m i s Q ∧
    U = overBlock P Q (n-1) h ∧ PlainRank (stem ++ P) p ∧ PlainRank (stem ++ Q) q ∧
    ∀ x, PlainRank (stem ++ U) x ↔ IsLeast {y | p < y ∧ y ∈ Set.range (level p εF q)} x := by
  obtain ⟨t,l,e,r,rfl⟩ := of_computed c
  cases t with
  | seed => cases r
  | mv a b =>
    obtain ⟨m,k,ha,hb,rfl,_⟩ := Src.lv4_mv l
    have la : a.lv4.isSome = true := by rw [ha]; rfl
    have lb : b.lv4.isSome = true := by rw [hb]; rfl
    obtain rfl := Option.some.inj r
    refine ⟨_,_,_,_,_,_,computed_of b hb,?_,(src_rank la).mpr rfl,(src_rank lb).mpr rfl,fun x => ?_⟩
    · rw [Src.im4_mv _ ha,e,Nat.add_sub_cancel,overBlock_eq (src_base la).1]
    · rw [src_rank (by rw [l]; rfl),Src.term_rank epsilon_jump]
      have sp := BOPath.Above.Product.next_spec (BOPath.Above.Product.level_normal epsilon_jump.normal epsilon_jump.eps (a.term.rank εF) (b.term.rank εF)) (a.term.rank εF)
      exact ⟨fun e => e ▸ sp,fun h => h.unique sp⟩

/-- **The leaves**: assembled blocks whose rank is an epsilon number, written blocks of level 0, and computed blocks. -/
theorem leaves_iff : ((∃ n, (Tr.leaf U n).desc.isSome = true) ∨ ∃ p : Src, (Tr.src p).rows = U ∧ (Tr.src p).desc.isSome = true) ↔
    (∃ x, Assembled U x ∧ ω^x = x) ∨ Written 0 U ∨ ∃ n h r, Computed n h r U := by
  rw [computed_iff,written_iff]
  have : (∃ n, (Tr.leaf U n).desc.isSome = true) ↔ _ := leaf_iff (U:=U)
  rw [this,or_assoc]
  exact or_left_comm

end LogicUnity.CrossRepo.RoadCrossRoot.Plain
open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#print axioms written_iff
open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#print axioms computed_iff
open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#print axioms leaves_iff
open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#print axioms computed_rank
