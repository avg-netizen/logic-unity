import LogicUnity.CrossRepo.RoadCrossRootLimitMissed

/-!
# CROSS-ROOT: the closing-row rule as a limit program

* `base_close`: over any epsilon base the closing row of an inscribed step has rank
  `level a F b (offset (level a F b) z + ω)`; `any_close`: this is `sectionAfter F a b ω`
  whenever the base lies between the position and some finite point.
* `reader_close`, `self_close`: the closing rows of a reading segment and of the
  self-position step.
* `twin_inplace`, `twinSeq`, `reached_of_inplace`: the chain twin and its finite sequences
  are endpoints of walks from the first chain root.
* `closeCode`: the program; `Closing`: its class; `closeCode_law`: soundness on every limit
  target and stabilization on the class; `limitLaw_of_rest`: what remains for `LimitLaw`.
* `missed_solved`: the program names the rank of the tape that `transFirst` misses.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}

/-! ## Any base below a finite point -/

/-- Over a base of epsilon rank z, a jumping step advances along z followed by the points of
its function from the next point on. -/
theorem tail_advances {L : ℕ → Pat} {G : O → O} (j : Jumps L G) (e : (ω:O)^z = z) {c : O}
    (hn : nextOf G z = G c) : Advances L (pre z (fun ξ => G (c + ξ))) := by
  have hH : IsNormal (fun ξ => G (c + ξ)) := j.normal.comp (isNormal_add_right c)
  have lt : z < (fun ξ => G (c + ξ)) 0 := by
    change z < G (c + 0)
    rw [add_zero,← hn]
    exact (next_spec j.normal z).1.1
  refine ⟨j.toSegment,pre_normal hH lt,?_⟩
  intro U' a' hb l'
  rcases eq_or_ne a' 0 with rfl|hne
  · rw [pre_zero] at hb
    have s := j.step hb e l'
    rw [zero_add,show (1:O) = 1 + 0 from (add_zero 1).symm,pre_add]
    change Block _ (G (c + 0))
    rw [add_zero,← hn]
    exact s
  · obtain ⟨η,rfl⟩ := one_add_form hne
    rw [pre_add] at hb
    have s := j.advances.step hb l'
    rw [add_assoc,pre_add]
    change Block _ (G (c + (η + 1)))
    rw [← add_assoc]
    exact s

/-- **The closing row over any epsilon base**, in or out of the window: its rank is the
ω-th point after the first point above the base. -/
theorem base_close (g : Jumps T F) (hV : Block V a) (hW : Block W b) (hU : Block U z)
    (e : (ω:O)^z = z) (l : 0 < U.length) :
    Block (closeAt U (inscribe (atBlock V) W T (slot U)))
      (level a F b (offset (level a F b) z + ω)) := by
  have j := linked_level hV hW g
  have adv := tail_advances j e (offset_next j.normal z).symm
  have hU0 : Block U (pre z (fun ξ => level a F b (offset (level a F b) z + ξ)) 0) := by
    rw [pre_zero]
    exact hU
  have cl := advances_close adv hU0 l
  rw [zero_add,pre_absorb _ _ (Ordinal.one_add_omega0)] at cl
  exact cl

/-- The closing row of a reading segment over a self-position base. -/
theorem reader_close (g : Jumps T F) (hV : Block V a) (n : ℕ) :
    Block (closeAt (pb T n) (Product.withReader (atBlock V) T (slot (pb T n))))
      (⨆ m : ℕ, rB F a n (2^(m+1))) := by
  have h1 := seqB_block g hV n 1
  rw [seqB_succ g hV,seqB_zero] at h1
  exact Block.close h1
    ((hV.position.toFrames.reader g.toSegment).pos (slot_gt (pb_len T n)))
    fun m => seqB_block g hV n (2^(m+1))

/-- The closing row of the self-position step. -/
theorem self_close (g : Jumps T F) (n : ℕ) :
    Block (closeAt (pb T n) (movePosition T (slot (pb T n))))
      (⨆ m : ℕ, zr F (n + 2^(m+1) + 1)) := by
  have sg := g.toSegment.movePosition
  have e : ∀ k, Product.sequence (pb T n) (movePosition T (slot (pb T n))) k = pb T (n+k) := by
    intro k
    induction k with
    | zero => exact sequence_zero _ _
    | succ k ih =>
      rw [sg.repeat_step (pb_len T n) k,ih,← add_assoc]
      exact (sg.repeat_step (show 0 < factorRows.length by decide) (n+k+1)).symm
  have h1 := pb_block g (n+1)
  rw [← e 1,sg.repeat_step (pb_len T n) 0,sequence_zero] at h1
  exact Block.close h1 (sg.pos (slot_gt (pb_len T n))) fun m => by
    rw [e]
    exact pb_block g _

/-- **The closing row over any base below a finite point.** -/
theorem any_close (g : Jumps T F) (hV : Block V a) (hW : Block W b) (hU : Block U z)
    (e : (ω:O)^z = z) (l : 0 < U.length) (lo : a ≤ z) (t : ℕ)
    (hz : z < sectionAfter F a b t) :
    Block (closeAt U (inscribe (atBlock V) W T (slot U))) (sectionAfter F a b ω) := by
  have j := linked_level hV hW g
  have nG := j.normal
  have pz := next_spec nG z
  have pa := next_spec nG a
  obtain ⟨c,hc⟩ := pz.1.2
  have off := offset_next nG a
  have c1 : offset (level a F b) a ≤ c := by
    have x : nextOf (level a F b) a ≤ level a F b c :=
      pa.2 ⟨lo.trans_lt (hc ▸ pz.1.1),c,rfl⟩
    rw [← off] at x
    exact nG.strictMono.le_iff_le.mp x
  have c2 : c ≤ offset (level a F b) a + t := by
    have x : nextOf (level a F b) z ≤ level a F b (offset (level a F b) a + t) :=
      pz.2 ⟨hz,_,rfl⟩
    rw [← hc] at x
    exact nG.strictMono.le_iff_le.mp x
  have adv := tail_advances j e hc.symm
  have hU0 : Block U (pre z (fun ξ => level a F b (c + ξ)) 0) := by
    rw [pre_zero]
    exact hU
  have cl := advances_close adv hU0 l
  rw [zero_add,pre_absorb _ _ (Ordinal.one_add_omega0)] at cl
  have small : c - offset (level a F b) a < ω :=
    ((Ordinal.sub_le).mpr c2).trans_lt (Ordinal.natCast_lt_omega0 t)
  have eq : c + ω = offset (level a F b) a + ω := by
    conv_lhs => rw [← Ordinal.add_sub_cancel_of_le c1]
    rw [add_assoc,Ordinal.add_omega0 small]
  change Block _ (level a F b (c + ω)) at cl
  rw [eq] at cl
  exact cl

/-! ## The chain twin and its finite sequences are chain endpoints -/

/-- A block in place below a self-position base is the endpoint of a walk from the first
chain root. -/
theorem reached_of_inplace (g : Jumps T F) (n : ℕ) (d : InPlace (pb T n) X) :
    Reaches (family T 0) (stem ++ X) := by
  have a0 := pb_reached g n
  have r0 := (rootAt g 0).1.reached a0
  have a1 : Reaches (stem ++ (pb T n ++ movePosition T (slot (pb T n)))) (stem ++ pb T n) :=
    reach_pre r0 ((List.prefix_append_right_inj stem).mpr (List.prefix_append _ _))
      (by rw [stem_len]; omega)
  have r1 := r0.reached a1
  obtain ⟨a2,_⟩ := InPlace.under (pivot:=0) unit d (pb_block g n) (by rw [lay_nil]; exact r1)
  rw [lay_nil,lay_nil] at a2
  exact a0.trans (a1.trans a2)

theorem twin_inplace (g : Jumps T F) {n j : ℕ} (hV : Block V a)
    (dV : InPlace (pb T n) (V ++ [nodeRow 3 (slot V)])) (hW : Block W b)
    (dW : InPlace (seqB T V n j) (W ++ [nodeRow 3 (slot W)])) (ha : a < zr F (n+1))
    (hi : rB F a n j < nextOf (level a F b) a) :
    InPlace (pb T (n+1)) (closeAt (seqB T V n j)
      (inscribe (atBlock V) W T (slot (seqB T V n j)))) := by
  have hB := seqB_block g hV n j
  have eB := rB_eps g a n j
  have lB := seqB_len T V n j
  have lo := ha.le.trans (rB_ge g a n j)
  have hS : Block (img T (seqB T V n j) V W) (nextOf (level a F b) a) :=
    free_base g hV hW hB eB lB lo hi
  have hBc := (hV.position.atOne g).step hB eB lB
  obtain ⟨up,mm,_⟩ := coeff_M g hB eB lB hV
  have one : [nodeRow 3 4] <+: seqB T V n j := ⟨_,rfl⟩
  have c5 := InPlace.layered (pivot:=slot (seqB T V n j) - 3) hS
    (InPlace.pre one (.refl _)) hB
  have c4 := index_inplace g hB lB hV hS
  have c3 : InPlace (layer (slot (seqB T V n j++T (slot (seqB T V n j)))-3)
      (seqB T V n j++Product.attach (atBlock V) T (slot (seqB T V n j))) (seqB T V n j))
      (layer (slot (seqB T V n j) - 3) (img T (seqB T V n j) V W) [nodeRow 3 4]) := by
    refine (InPlace.layered hBc dW hB).trans ?_
    rw [← inscribe_layer]
    exact c4.trans c5
  have c2 : InPlace (seqB T V n (j+1))
      (layer (slot (seqB T V n j) - 3) (img T (seqB T V n j) V W) [nodeRow 3 4]) := by
    rw [seqB_succ g hV,reader_eq]
    refine .upper up ?_ c3
    rw [as_layer,← List.append_assoc]
    exact mm
  have d := (seqB_inplace g hV n dV j).trans c2
  have lL : 0 < (inscribe (atBlock V) W T (slot (seqB T V n j))).length :=
    ((hV.position.toFrames.write _).attach g.toSegment).pos (slot_gt lB)
  have hp : slot (seqB T V n j) - 3 ≤ (img T (seqB T V n j) V W).length := by
    rw [slot_eq,img,List.length_append]
    omega
  have eq : layer (slot (seqB T V n j) - 3) (img T (seqB T V n j) V W) [nodeRow 3 4] =
      closeAt (seqB T V n j) (inscribe (atBlock V) W T (slot (seqB T V n j))) := by
    rw [layer_root (img T (seqB T V n j) V W) hp,
      show 3+(slot (seqB T V n j)-3) = slot (seqB T V n j) by have := slot_gt lB; omega]
    rfl
  rwa [eq] at d

/-- The chain twin's sequence with `t+1` steps: in place, with rank the `t`-th point. -/
theorem twinSeq (g : Jumps T F) {n j : ℕ} (hV : Block V a)
    (dV : InPlace (pb T n) (V ++ [nodeRow 3 (slot V)])) (hW : Block W b)
    (dW : InPlace (seqB T V n j) (W ++ [nodeRow 3 (slot W)])) (ha : a < zr F (n+1))
    (hi : rB F a n j < nextOf (level a F b) a) (t : ℕ) :
    InPlace (pb T (n+1)) (Product.sequence (seqB T V n j)
        (inscribe (atBlock V) W T (slot (seqB T V n j))) (t+1)) ∧
      Block (Product.sequence (seqB T V n j)
        (inscribe (atBlock V) W T (slot (seqB T V n j))) (t+1)) (sectionAfter F a b t) := by
  have hB := seqB_block g hV n j
  have eB := rB_eps g a n j
  have lB := seqB_len T V n j
  have lo := ha.le.trans (rB_ge g a n j)
  have hS : Block (img T (seqB T V n j) V W) (nextOf (level a F b) a) :=
    free_base g hV hW hB eB lB lo hi
  have lL : 0 < (inscribe (atBlock V) W T (slot (seqB T V n j))).length :=
    ((hV.position.toFrames.write _).attach g.toSegment).pos (slot_gt lB)
  refine ⟨(twin_inplace g hV dV hW dW ha hi).trans (inplace_close hS lL lB t
    (.pre (sequence_mono (Nat.lt_two_pow_self (n:=t+1)).le) (.refl _))),?_⟩
  have s := free_seq g hV hW hB eB lB lo hi (t+1)
  have ct : ((t+1 : ℕ) : O) = 1 + (t : O) := by
    norm_cast
    omega
  rwa [ct,pre_add] at s

/-! ## The rule as a limit program -/

section rule

/-- Position block `V`, coefficient block `W`: the closing row of the inscribed step over `U`. -/
def closingTape (U V W : Pat) : Pat :=
  stem ++ closeAt U (inscribe (atBlock V) W epsStep (slot U))

/-- The chain twin over the self-position base of level `m`, and its finite sequences. -/
def twinT (V W : Pat) (m : ℕ) : Pat := closingTape (seqB epsStep V m 0) V W

def twinS (V W : Pat) (m t : ℕ) : Pat :=
  stem ++ Product.sequence (seqB epsStep V m 0)
    (inscribe (atBlock V) W epsStep (slot (seqB epsStep V m 0))) (t+1)

/-- The rows before the pointer of the last row. -/
def baseOf (P : Pat) : Pat :=
  (P.drop 3).take ((P.getLast?.map fun r => r.1.getD 3 0).getD 0 - 4)

theorem baseOf_closing (U V W : Pat) : baseOf (closingTape U V W) = U := by
  unfold baseOf closingTape closeAt
  rw [← List.append_assoc,List.getLast?_concat]
  have e : ((nodeRow (slot U) (slot (U ++ inscribe (atBlock V) W epsStep (slot U)))).1.getD 3 0)
      = slot U := by
    rw [slot_eq U]
    simp [nodeRow]
  simp only [Option.map_some,Option.getD_some,e]
  rw [slot_eq,Nat.add_sub_cancel_left,List.append_assoc,
    List.drop_left' (show stem.length = 3 from rfl),List.append_assoc,List.take_left' rfl]

/-- One attempt: sources `p`, `q` of levels `m`, `k` and a number `t` of steps. -/
def closeTry (P : Pat) (n : ℕ) (p q : Src) (m k t : ℕ) : Option Address :=
  if k ≤ m ∧ P = closingTape (baseOf P) (Src.im4 epsStep p) (Src.im4 epsStep q) ∧
      recognized epsStep (stem ++ baseOf P) = true then
    (transFirst n (stem ++ baseOf P)).bind fun iz =>
    (transFirst n (stem ++ Src.im4 epsStep p)).bind fun ia =>
    (transFirst n (twinS (Src.im4 epsStep p) (Src.im4 epsStep q) m t)).bind fun it =>
      if ltName epsStep iz ia = false ∧ ltName epsStep iz it = true then
        transFirst n (twinT (Src.im4 epsStep p) (Src.im4 epsStep q) m)
      else none
  else none

def closeBody (P : Pat) (n c : ℕ) : Option Address :=
  (Src.ofNat c.unpair.1 c.unpair.1).lv4.bind fun m =>
  (Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1).lv4.bind fun k =>
    closeTry P n (Src.ofNat c.unpair.1 c.unpair.1)
      (Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1) m k c.unpair.2.unpair.2

def firstSome {α : Type} (f : ℕ → Option α) : ℕ → Option α
  | 0 => none
  | k+1 => (firstSome f k).orElse fun _ => f k

theorem firstSome_some {α : Type} {f : ℕ → Option α} {x : α} :
    ∀ {n : ℕ}, firstSome f n = some x → ∃ c, f c = some x
  | 0, h => by cases h
  | k+1, h => by
    rw [firstSome] at h
    cases e : firstSome f k with
    | some y =>
      rw [e] at h
      exact firstSome_some (e.trans h)
    | none =>
      rw [e] at h
      exact ⟨k,h⟩

theorem firstSome_hits {α : Type} {f : ℕ → Option α} {c : ℕ} (h : (f c).isSome = true) :
    ∀ {n : ℕ}, c < n → (firstSome f n).isSome = true
  | 0, l => by omega
  | k+1, l => by
    rw [firstSome]
    cases e : firstSome f k with
    | some y => rfl
    | none =>
      have ck : c = k := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp l with x|x
        · have y := firstSome_hits h x
          rw [e] at y
          cases y
        · exact x
      subst ck
      exact h

/-- **The limit program**: it ignores the table. -/
def closeCode : LimitCode := fun P n _ => firstSome (closeBody P n) n

end rule

/-! ## Data of the chain twin from two sources -/

theorem mixed_base {U : Pat} (h : recognized epsStep (stem ++ U) = true) :
    ∃ z, Block U z ∧ (ω:O)^z = z ∧ 0 < U.length := by
  obtain ⟨u,l⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨p,du,_⟩ := Option.map_eq_some_iff.mp l
  obtain ⟨lp,tp⟩ := Mixed.Parse.decoded epsilon_jump.toSegment du
  have ex := Mixed.exact epsilon_jump p lp
  have e : p.rows epsStep = U := List.append_cancel_left tp
  exact ⟨_,e ▸ ex.block,ex.eps,e ▸ ex.len⟩

theorem led_data {p q : Src} {m k : ℕ} (hp : p.lv4 = some m) (hq : q.lv4 = some k)
    (c : k ≤ m) :
    Block (Src.im4 epsStep p) (p.term.rank (fun a => ε_ a)) ∧
      InPlace (pb epsStep m) (Src.im4 epsStep p ++ [nodeRow 3 (slot (Src.im4 epsStep p))]) ∧
      Block (Src.im4 epsStep q) (q.term.rank (fun a => ε_ a)) ∧
      InPlace (seqB epsStep (Src.im4 epsStep p) m 0)
        (Src.im4 epsStep q ++ [nodeRow 3 (slot (Src.im4 epsStep q))]) ∧
      p.term.rank (fun a => ε_ a) < zr (fun a => ε_ a) (m+1) ∧
      rB (fun a => ε_ a) (p.term.rank (fun a => ε_ a)) m 0 <
        nextOf (level (p.term.rank (fun a => ε_ a)) (fun a => ε_ a)
          (q.term.rank (fun a => ε_ a))) (p.term.rank (fun a => ε_ a)) := by
  have g := epsilon_jump
  obtain ⟨bp,lop,hip,dp,_⟩ := Src.spec4 g p m hp
  obtain ⟨bq,loq,_,dq,_⟩ := Src.spec4 g q k hq
  have one : 1 < q.term.rank (fun a => ε_ a) :=
    strong.trans_le ((zr_mono g (Nat.zero_le k)).trans loq)
  refine ⟨bp,dp,bq,?_,hip,?_⟩
  · rw [seqB_zero]
    exact pb_keep g c dq
  · change zr (fun a => ε_ a) (m+1) < _
    rw [zr_succ]
    exact window_lo g.normal g.eps lop one

theorem twin_facts {p q : Src} {m k : ℕ} (hp : p.lv4 = some m) (hq : q.lv4 = some k)
    (c : k ≤ m) (t : ℕ) :
    HasRankRaw (twinT (Src.im4 epsStep p) (Src.im4 epsStep q) m)
        (sectionAfter (fun a => ε_ a) (p.term.rank (fun a => ε_ a))
          (q.term.rank (fun a => ε_ a)) ω) ∧
      Reaches (family epsStep 0) (twinT (Src.im4 epsStep p) (Src.im4 epsStep q) m) ∧
      HasRankRaw (twinS (Src.im4 epsStep p) (Src.im4 epsStep q) m t)
        (sectionAfter (fun a => ε_ a) (p.term.rank (fun a => ε_ a))
          (q.term.rank (fun a => ε_ a)) t) ∧
      Reaches (family epsStep 0) (twinS (Src.im4 epsStep p) (Src.im4 epsStep q) m t) ∧
      Reaches (family epsStep 0) (stem ++ Src.im4 epsStep p) := by
  have g := epsilon_jump
  obtain ⟨hV,dV,hW,dW,ha,hi⟩ := led_data hp hq c
  have hB := seqB_block g hV m 0
  have lo : p.term.rank (fun a => ε_ a) ≤
      rB (fun a => ε_ a) (p.term.rank (fun a => ε_ a)) m 0 :=
    ha.le.trans (rB_ge g (p.term.rank (fun a => ε_ a)) m 0)
  obtain ⟨sI,sB⟩ := twinSeq g hV dV hW dW ha hi t
  exact ⟨(free_close g hV hW hB (rB_eps g _ m 0) (seqB_len _ _ m 0) lo hi).rank,
    reached_of_inplace g (m+1) (twin_inplace g hV dV hW dW ha hi),sB.rank,
    reached_of_inplace g (m+1) sI,
    reached_of_inplace g m (dV.trans (.pre (List.prefix_append _ _) (.refl _)))⟩

/-- Soundness of one attempt, on every valid ranked input. -/
theorem closeTry_sound {p q : Src} {m k t n : ℕ} {P : Pat} {i : Address} {x : O}
    (hp : p.lv4 = some m) (hq : q.lv4 = some k) (tg : Target P x)
    (h : closeTry P n p q m k t = some i) : denotes epsStep i x := by
  have g := epsilon_jump
  unfold closeTry at h
  by_cases c : k ≤ m ∧ P = closingTape (baseOf P) (Src.im4 epsStep p) (Src.im4 epsStep q) ∧
      recognized epsStep (stem ++ baseOf P) = true
  swap
  · rw [if_neg c] at h
    cases h
  rw [if_pos c] at h
  obtain ⟨km,eP,rec⟩ := c
  obtain ⟨iz,hz,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ia,hia,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨it,hit,h⟩ := Option.bind_eq_some_iff.mp h
  by_cases d : ltName epsStep iz ia = false ∧ ltName epsStep iz it = true
  swap
  · rw [if_neg d] at h
    cases h
  rw [if_pos d] at h
  obtain ⟨hV,dV,hW,dW,ha,hi⟩ := led_data hp hq km
  obtain ⟨rT,_,rS,_,_⟩ := twin_facts hp hq km t
  obtain ⟨z,hU,eU,lU⟩ := mixed_base rec
  obtain ⟨_,_,z',rz,fz,_⟩ := transFirst_sound hz
  obtain ⟨_,_,a',ra,fa,_⟩ := transFirst_sound hia
  obtain ⟨_,_,y',ry,fy,_⟩ := transFirst_sound hit
  obtain ⟨_,_,w,rw',fw,_⟩ := transFirst_sound h
  obtain rfl := hasRankRaw_unique hU.rank rz
  obtain rfl := hasRankRaw_unique hV.rank ra
  obtain rfl := hasRankRaw_unique rS ry
  obtain rfl := hasRankRaw_unique rT rw'
  have lo : p.term.rank (fun a => ε_ a) ≤ z := le_of_not_gt fun lt => by
    have x := (comparison g fz.1 fa.1).mpr lt
    rw [d.1] at x
    cases x
  have hz' := (comparison g fz.1 fy.1).mp d.2
  have blk := any_close g hV hW hU eU lU lo t hz'
  have rP : HasRankRaw (closingTape (baseOf P) (Src.im4 epsStep p) (Src.im4 epsStep q))
      (sectionAfter (fun a => ε_ a) (p.term.rank (fun a => ε_ a))
        (q.term.rank (fun a => ε_ a)) ω) := blk.rank
  rw [← eP] at rP
  rw [hasRankRaw_unique tg.2.1 rP]
  exact fw.1

/-- The class: a closing row of the inscribed step of two sources, the coefficient at most
as deep as the position, over a base that is the row part of a recognized Mixed tape whose
rank lies between the rank of the position and some finite point. -/
def Closing (P : Pat) : Prop :=
  ∃ (U : Pat) (p q : Src) (m k t : ℕ) (z : O), p.lv4 = some m ∧ q.lv4 = some k ∧ k ≤ m ∧
    P = closingTape U (Src.im4 epsStep p) (Src.im4 epsStep q) ∧
    recognized epsStep (stem ++ U) = true ∧ HasRankRaw (stem ++ U) z ∧
    p.term.rank (fun a => ε_ a) ≤ z ∧
    z < sectionAfter (fun a => ε_ a) (p.term.rank (fun a => ε_ a))
      (q.term.rank (fun a => ε_ a)) t

/-- A limit law on a class of parents: sound on every valid ranked limit below the height,
and eventually successful on the class. -/
structure LimitLawOn (K : Pat → Prop) (f : LimitCode) : Prop where
  safe : ∀ ⦃P x⦄, Target P x → Raw.case P=.limit →
    ∀ ⦃n s i⦄, TrueTable P s → f P n s=some i → denotes epsStep i x
  solves : ∀ ⦃P x⦄, Target P x → Raw.case P=.limit → K P →
    ∃ k, ∀ n≥k, ∀ s, TrueTable P s → Filled s k → (f P n s).isSome=true

theorem closeCode_safe {P : Pat} {x : O} (tg : Target P x) {n : ℕ} {s : Answers}
    {i : Address} (h : closeCode P n s = some i) : denotes epsStep i x := by
  obtain ⟨c,hc⟩ := firstSome_some h
  unfold closeBody at hc
  obtain ⟨m,hm,hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨k,hk,hc⟩ := Option.bind_eq_some_iff.mp hc
  exact closeTry_sound hm hk tg hc

theorem closeCode_solves {P : Pat} (K : Closing P) :
    ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, (closeCode P n s).isSome = true := by
  obtain ⟨U,p,q,m,k,t,z,hp,hq,km,eP,rec,rz,lo,hz⟩ := K
  have g := epsilon_jump
  obtain ⟨hV,dV,hW,dW,ha,hi⟩ := led_data hp hq km
  obtain ⟨rT,aT,rS,aS,aV⟩ := twin_facts hp hq km t
  obtain ⟨n1,iz,h1⟩ := transFirst_domain.mpr (CompositeInput.old (Covered.mixed rec))
  obtain ⟨n2,ia,h2⟩ := transFirst_domain.mpr (CompositeInput.old (Covered.path aV))
  obtain ⟨n3,it,h3⟩ := transFirst_domain.mpr (CompositeInput.old (Covered.path aS))
  obtain ⟨n4,iw,h4⟩ := transFirst_domain.mpr (CompositeInput.old (Covered.path aT))
  obtain ⟨_,_,z',rz',fz,_⟩ := transFirst_sound h1
  obtain ⟨_,_,a',ra,fa,_⟩ := transFirst_sound h2
  obtain ⟨_,_,y',ry,fy,_⟩ := transFirst_sound h3
  obtain rfl := hasRankRaw_unique rz rz'
  obtain rfl := hasRankRaw_unique hV.rank ra
  obtain rfl := hasRankRaw_unique rS ry
  have cmp1 : ltName epsStep iz ia = false := by
    cases e : ltName epsStep iz ia with
    | false => rfl
    | true => exact absurd ((comparison g fz.1 fa.1).mp e) (not_lt.mpr lo)
  have cmp2 : ltName epsStep iz it = true := (comparison g fz.1 fy.1).mpr hz
  have bU : baseOf P = U := by rw [eP,baseOf_closing]
  refine ⟨max (max n1 n2) (max (max n3 n4) (Nat.pair p.code (Nat.pair q.code t)+1)),
    fun n hn s => ?_⟩
  have l1 : n1 ≤ n := by omega
  have l2 : n2 ≤ n := by omega
  have l3 : n3 ≤ n := by omega
  have l4 : n4 ≤ n := by omega
  refine firstSome_hits (c:=Nat.pair p.code (Nat.pair q.code t)) ?_ (by omega)
  unfold closeBody
  simp only [Nat.unpair_pair]
  rw [Src.ofNat_code p _ le_rfl,Src.ofNat_code q _ le_rfl,hp,hq]
  change (closeTry P n p q m k t).isSome = true
  unfold closeTry
  rw [bU,if_pos ⟨km,eP,rec⟩,transFirst_mono l1 h1,transFirst_mono l2 h2,
    transFirst_mono l3 h3]
  change (if ltName epsStep iz ia = false ∧ ltName epsStep iz it = true then
    transFirst n (twinT (Src.im4 epsStep p) (Src.im4 epsStep q) m) else none).isSome = true
  rw [if_pos ⟨cmp1,cmp2⟩,transFirst_mono l4 h4]
  rfl

/-- **The rule is a limit law on the class.** -/
theorem closeCode_law : LimitLawOn Closing closeCode :=
  ⟨fun _ _ tg _ _ _ _ _ h => closeCode_safe tg h,
    fun _ _ _ _ K => by
      obtain ⟨k,h⟩ := closeCode_solves K
      exact ⟨k,fun n hn s _ _ => h n hn s⟩⟩

/-- A limit law in the sense of the local criterion is a law on the complement of the
composite inputs. -/
theorem limitLaw_iff {f : LimitCode} :
    LimitLaw f ↔ LimitLawOn (fun P => ¬ CompositeInput P) f :=
  ⟨fun h => ⟨h.safe,h.solves⟩,fun h => ⟨h.safe,h.solves⟩⟩

theorem LimitLawOn.mono {K K' : Pat → Prop} {f : LimitCode} (h : LimitLawOn K f)
    (l : ∀ P, K' P → K P) : LimitLawOn K' f :=
  ⟨h.safe,fun _ _ tg c k => h.solves tg c (l _ k)⟩

/-- Try the first program, then the second. -/
def orCode (f f' : LimitCode) : LimitCode := fun P n s => (f P n s).orElse fun _ => f' P n s

/-- Laws on two classes combine to a law on their union. -/
theorem LimitLawOn.or {K K' : Pat → Prop} {f f' : LimitCode} (h : LimitLawOn K f)
    (h' : LimitLawOn K' f') : LimitLawOn (fun P => K P ∨ K' P) (orCode f f') := by
  constructor
  · intro P x tg c n s i tt e
    unfold orCode at e
    cases e1 : f P n s with
    | some i1 =>
      rw [e1] at e
      exact h.safe tg c tt (e1.trans e)
    | none =>
      rw [e1] at e
      exact h'.safe tg c tt e
  · intro P x tg c k
    rcases k with k|k
    · obtain ⟨k₀,w⟩ := h.solves tg c k
      refine ⟨k₀,fun n hn s tt fl => ?_⟩
      obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (w n hn s tt fl)
      unfold orCode
      rw [e]
      rfl
    · obtain ⟨k₀,w⟩ := h'.solves tg c k
      refine ⟨k₀,fun n hn s tt fl => ?_⟩
      unfold orCode
      cases e1 : f P n s with
      | some i1 => rfl
      | none => exact w n hn s tt fl

/-- **What remains for the full limit law**: a law on the limit targets that are neither
composite inputs nor closing rows of the class. -/
theorem limitLaw_of_rest {f : LimitCode}
    (h : LimitLawOn (fun P => ¬ CompositeInput P ∧ ¬ Closing P) f) :
    LimitLaw (orCode closeCode f) := by
  refine limitLaw_iff.mpr ((closeCode_law.or h).mono fun P n => ?_)
  by_cases c : Closing P
  · exact .inl c
  · exact .inr ⟨n,c⟩

/-- The tape that `transFirst` misses is in the class. -/
theorem missed_closing : Closing M0 := by
  have g := epsilon_jump
  have j := linked_level factor_block factor_block g
  have sr : Src.seed.term.rank (fun a => ε_ a) = coreBound := seed_rank g
  refine ⟨mRows epsStep,.seed,.seed,0,0,1,first.rank (fun a => ε_ a),rfl,rfl,le_rfl,rfl,?_,?_,?_,?_⟩
  · rw [mRows_tape]
    exact Option.isSome_iff_exists.mpr ⟨_,Mixed.Normal.describe_out g first_legal⟩
  · rw [mRows_tape]
    exact (Mixed.literal g first first_legal).2
  · rw [sr,first_rank g]
    exact (next_spec j.normal coreBound).1.1.le
  · rw [sr,first_rank g,← offset_next j.normal coreBound]
    have h := (section_normal g.normal g.eps coreBound coreBound).strictMono
      (show (0:O) < ((1:ℕ):O) by norm_num)
    change level coreBound _ coreBound (offset (level coreBound _ coreBound) coreBound + 0) < _ at h
    rwa [add_zero] at h

/-- **The new rule names the rank of the tape that `transFirst` misses.** -/
theorem missed_solved : ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, ∃ i x, closeCode M0 n s = some i ∧
    HasRankRaw M0 x ∧ denotes epsStep i x := by
  obtain ⟨x,tg⟩ := missed_target
  obtain ⟨k₀,h⟩ := closeCode_solves missed_closing
  refine ⟨k₀,fun n hn s => ?_⟩
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (h n hn s)
  exact ⟨i,x,e,tg.2.1,closeCode_safe tg e⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.closeTry_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.closeCode_solves
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.closeCode_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.missed_closing
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.missed_solved
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.base_close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.reader_close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.self_close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limitLaw_of_rest
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.LimitLawOn.or
