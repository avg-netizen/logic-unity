import LogicUnity.CrossRepo.RoadCrossRootTailLaws
/-!
# CROSS-ROOT: tails of rows (h,j,·,·)/1, 2: the class `OrdG`

`St a b`: `a` is a block or a word of the new class and `b` a block or a word of `OrdE` that stands for it.
The rules are those of `OrdE` (a word after a block; self-power, product, power; words one after the other; one or two closing rows; back over a call by rule 5) and

* back over a call by rule 2 (the last row cannot be copied and is dropped);
* behind a row `(b,c,j,j+1)/1` in place `j`: a tail with first entry `b` anywhere behind it, or one with first entry `c` directly behind it. In a block (`dead`, `idle`) and in a word (`idleW`). The stand-in stays;
* a row `(0,1,2,3,j,j+1)/3` and a tail with first entry `h`, `4 ≤ h < j` (`sq`, `sqR`). The stand-in is a product with the block `fac (code y)`.

**`St.good`**: in every pair of blocks both have one rank. `OrdG`: the tapes over these blocks. `toG`: it contains `OrdE`. `ordG_ranks`: its ranks are those of `OrdE`.
A word carries a place `g` from which on it may stand, since a tail may point to a row before the word.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open RawFrozenSuffixCopy RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Joint
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
namespace Tail
open StandIns
open OutsideFour (sh_up sh_low lift_node_low lift_stub shift_relabel Law lim Lim cat cap lap In BlkE OrdE lims_mono sp cap_len kk)
variable {U V W A B P Q : Pat} {T T' S S' : ℕ → Pat} {F F' : O → O} {a x y m k m' k' : O} {b c h i j n p g g' : ℕ} {s : Bool}

/-! ## Words from a place on -/

/-- `T` appends rows. After a word of rank `x > 1` in a place from `g` on it gives the rank `F x`. -/
structure WL (g : ℕ) (T : ℕ → Pat) (F : O → O) : Prop where
  low : 4 < g
  shift : ∀ j c, g ≤ c → c ≤ j → ∀ d, liftAt c d (T j) = T (j+d)
  pos : ∀ j, g ≤ j → 0 < (T j).length
  act : ∀ ⦃U x⦄, Weak U x → 1 < x → g ≤ slot U → Weak (U ++ T (slot U)) (F x)
  infl : ∀ x, 1 < x → x ≤ F x

theorem Weak.nonempty (H : Weak U x) (l : 1 < x) : 0 < U.length := by
  rcases Nat.eq_zero_or_pos U.length with e|q
  · obtain rfl := List.length_eq_zero_iff.mp e
    rw [hasRankRaw_unique H.rank StandIns.stem_rank] at l; exact absurd l (lt_irrefl _)
  · exact q

theorem WL.stub : WL 5 (fun j => [BOGainMultiplication.stub j]) sp where
  low := by norm_num
  shift j c h l d := lift_stub (by omega) l d
  pos _ _ := by simp
  act U x H g _ := H.diagonal g (Weak.nonempty H g)
  infl x h := (bigger h).le
theorem WL.mul (h : Weak V y) (l : 0 < V.length) : WL 5 (fun j => relabel 0 (j-4) V) (fun x => x*y) where
  low := by norm_num
  shift j c h l d := shift_relabel (by omega) V j (by omega) c (by omega) l d
  pos _ _ := by simpa [relabel] using l
  act U x H _ _ := by
    have e : U ++ relabel 0 (slot U-4) V = product U V := by rw [← layer_mul,layer,slot_eq]; congr 2; omega
    rw [e]; exact H.mul h
  infl x _ := le_mul_left x h.pos
theorem WL.pow (h : Weak V y) (l : 0 < V.length) : WL 5 (fun j => relabel 1 (j-4) V) (fun x => x^y) where
  low := by norm_num
  shift j c h l d := shift_relabel le_rfl V j (by omega) c (by omega) l d
  pos _ _ := by simpa [relabel] using l
  act U x H g _ := by
    have e : U ++ relabel 1 (slot U-4) V = layer 1 U V := by rw [layer,slot_eq]; congr 2; omega
    rw [e]; exact H.opow g (Weak.nonempty H g) h
  infl x _ := left_le_opow x h.pos

theorem WL.len (s : WL g T F) (h : g ≤ j) (d : ℕ) : (T (j+d)).length = (T j).length := by rw [← s.shift j j h le_rfl d,Above.lift_len]
theorem WL.cat (h : WL g T F) (h' : WL g' T' F') : WL (max g g') (cat T T') (F' ∘ F) where
  low := by have := h.low; omega
  shift j c gc cj d := by
    unfold OutsideFour.cat
    rw [h.len (by omega) d,lift_append,h.shift j c (by omega) cj d,h'.shift _ c (by omega) (by omega) d]
    congr 2; omega
  pos j l := by unfold OutsideFour.cat; rw [List.length_append]; have := h.pos j (by omega); omega
  act U x H big l := by
    have a := h'.act (h.act H big (by omega)) (big.trans_le (h.infl x big)) (by rw [slot_add]; omega)
    unfold OutsideFour.cat
    rwa [slot_add,List.append_assoc] at a
  infl x hx := (h.infl x hx).trans (h'.infl _ (hx.trans_le (h.infl x hx)))

theorem WL.big (s : WL g T F) (l : 1 < x) : ∀ n, 1 < F^[n] x
  | 0 => l
  | n+1 => by rw [Function.iterate_succ_apply']; exact (s.big l n).trans_le (s.infl _ (s.big l n))
theorem WL.mono (s : WL g T F) (l : 1 < x) : Monotone fun n => F^[n] x :=
  monotone_nat_of_le_succ fun n => by rw [Function.iterate_succ_apply']; exact s.infl _ (s.big l n)
theorem WL.close (s : WL g T F) (H : Weak U x) (l : 1 < x) (gl : g ≤ slot U) : Weak (closeAt U (T (slot U))) (lim F x) := by
  have it : ∀ n, Weak (sequence U (T (slot U)) n) (F^[n] x) := fun n => by
    induction n with
    | zero => rw [sequence_zero]; exact H
    | succ n ih =>
      rw [sequence_step,s.shift _ _ gl le_rfl,← sequence_slot,Function.iterate_succ_apply']
      exact s.act ih (s.big l n) (by rw [sequence_slot]; omega)
  have a := Weak.close (s.act H l gl) (s.pos _ gl) (g:=fun n => F^[2^(n+1)] x) fun n => it _
  rwa [show (⨆ n : ℕ, F^[2^(n+1)] x) = lim F x from sup_sub (g:=fun n => F^[n] x) (s.mono l) (fun n => 2^(n+1)) two_big] at a
theorem WL.cap (s : WL g T F) : WL g (cap T) (lim F) where
  low := s.low
  shift j c gc cj d := by
    have := s.low
    unfold OutsideFour.cap
    rw [s.len (by omega) d,lift_append,s.shift j c gc cj d]
    refine congrArg _ ?_
    rw [show j+d+(T j).length = j+(T j).length+d by omega]
    exact OutsideFour.lift_node (by omega) cj (by omega) d
  pos j _ := by unfold OutsideFour.cap; simp
  act U x H l gl := by rw [OutsideFour.cap_at]; exact s.close H l gl
  infl x _ := Ordinal.le_iSup (fun n : ℕ => F^[n] x) 0
theorem WL.caps (s : WL g T F) : ∀ n, WL g (OutsideFour.cap^[n] T) (lim^[n] F)
  | 0 => s
  | n+1 => by rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact (s.caps n).cap
theorem WL.lap (s : WL g T F) : WL g (lap T) (Lim F) where
  low := s.low
  shift j c gc cj d := by
    have := s.low
    unfold OutsideFour.lap
    rw [s.len (by omega) d,lift_append,lift_append,s.shift j c gc cj d,OutsideFour.lift_node (by omega) cj (by omega) d,OutsideFour.lift_node (by omega) (by omega) (by omega) d,
      show j+d+(T j).length = j+(T j).length+d by omega,show j+(T j).length+1+d = j+(T j).length+d+1 by omega]
  pos j _ := by unfold OutsideFour.lap; simp
  act U x H l gl := by
    have p := s.pos _ gl
    have a := Weak.close (U:=U ++ T (slot U)) (V:=[nodeRow (slot U) (slot U + (T (slot U)).length)])
      (g:=fun n => (lim^[2^(n+1)] F) x) (a:=lim F x)
      (by rw [List.append_assoc]; exact s.cap.act H l gl) (by simp)
      (fun n => by rw [OutsideFour.lap_seq (Weak.nonempty H l) p]; exact (s.caps _).act H l gl)
    rw [show (⨆ n : ℕ, (lim^[2^(n+1)] F) x) = Lim F x from sup_sub (lims_mono F x) (fun n => 2^(n+1)) two_big] at a
    have r : closeAt (U ++ T (slot U)) [nodeRow (slot U) (slot U + (T (slot U)).length)] = U ++ OutsideFour.lap T (slot U) := by
      unfold closeAt OutsideFour.lap
      simp only [slot_add,List.append_assoc,List.length_append,List.length_singleton,← Nat.add_assoc]
    rwa [r] at a
  infl x h := (s.infl x h).trans (Ordinal.le_iSup (fun n : ℕ => (lim^[n] F) x) 0)

/-! ## Tails in words -/

/-- Entry `s` (the first or the second) of row `p`. -/
def ent (V : Pat) (p : ℕ) (s : Bool) : ℕ := ((V.getD p ([],0)).1).getD (if s then 1 else 0) 0
/-- Row `p` of a word after place `j` is `(b,c,j+p,j+p+1)/1`; for the second entry it is the last one. -/
def Spot (V : Pat) (p : ℕ) (s : Bool) (j : ℕ) : Prop :=
  p < V.length ∧ V.getD p ([],0) = four (ent V p false) (ent V p true) (j+p) ∧ 3 ≤ ent V p false ∧ ent V p false < ent V p true ∧ ent V p true < j+p ∧ (s = true → p+1 = V.length)
instance : Decidable (Spot V p s j) := by unfold Spot; infer_instance
/-- The word with a tail that points to its row `p`. -/
def addI (T : ℕ → Pat) (y : Tl) (p : ℕ) (s : Bool) (j : ℕ) : Pat := T j ++ y.rows (ent (T j) p s) (j+p) (j+(T j).length)
/-- The word, one factor `ω`, and a tail with the first entry `j+p`. -/
def addS (T : ℕ → Pat) (y : Tl) (p : ℕ) (j : ℕ) : Pat := T j ++ [nodeRow 3 (j+(T j).length)] ++ y.rows (j+p) (j+(T j).length) (j+(T j).length+1)
def sqT (y : Tl) (h j : ℕ) : Pat := [nodeRow 3 j] ++ y.rows h j (j+1)

theorem getD_lift (c d : ℕ) (V : Pat) (l : p < V.length) : (liftAt c d V).getD p ([],0) = mapRow (sh c d) (V.getD p ([],0)) := by
  simp [liftAt,List.getD_eq_getElem?_getD,l]
theorem ent_lift (c d : ℕ) (V : Pat) (l : p < V.length) (q : Spot V p s j) (s' : Bool) : ent (liftAt c d V) p s' = sh c d (ent V p s') := by
  unfold ent
  rw [getD_lift c d V l,q.2.1]
  cases s' <;> simp [mapRow,four]

theorem WL.idle (t : WL g T F) (z : Tl) (ok : ∀ j, g ≤ j → Spot (T j) p s j) : WL g (addI T z p s) F where
  low := t.low
  shift j c gc cj d := by
    have := t.low
    have q := ok j (by omega)
    unfold addI
    rw [lift_append,t.shift j c gc cj d,lift_rows (by omega) d z _ (by omega),← ent_lift c d (T j) q.1 q s,t.shift j c gc cj d,t.len (by omega) d,sh_up (by omega)]
    rw [show j+(T j).length+d = j+d+(T j).length by omega,show j+p+d = j+d+p by omega]
  pos j l := by unfold addI; rw [List.length_append]; have := t.pos j l; omega
  act U x H l gl := by
    have := t.low
    obtain ⟨q1,q2,b3,bc,cj,q6⟩ := ok _ gl
    have R := t.act H l gl
    have D : T (slot U) = (T (slot U)).take p ++ [four (ent (T (slot U)) p false) (ent (T (slot U)) p true) (slot U+p)] ++ (T (slot U)).drop (p+1) := by
      rw [← q2,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem q1,Option.getD_some,List.append_assoc,List.singleton_append,List.getElem_cons_drop,List.take_append_drop]
    generalize hb : ent (T (slot U)) p false = b at *
    generalize hc : ent (T (slot U)) p true = c at *
    have sA : slot (U ++ (T (slot U)).take p) = slot U+p := by rw [slot_add,List.length_take]; omega
    have e : U ++ T (slot U) = (U ++ (T (slot U)).take p) ++ [four b c (slot (U ++ (T (slot U)).take p))] ++ (T (slot U)).drop (p+1) := by
      rw [sA]; conv_lhs => rw [D]
      simp only [List.append_assoc]
    have sl : slot U + (T (slot U)).length = slot (U ++ T (slot U)) := by rw [slot_add]
    unfold addI
    rw [← List.append_assoc,sl,← sA]
    cases s with
    | false =>
      rw [hb,e]; rw [e] at R
      exact dead_tail z R b3 bc (by omega)
    | true =>
      have n : (T (slot U)).drop (p+1) = [] := List.drop_eq_nil_of_le (by rw [q6 rfl])
      rw [n,List.append_nil] at e
      rw [hc,e]; rw [e] at R
      have := idle_tail z R b3 bc (by omega)
      rwa [show ∀ t : Row×ℕ, slot (U ++ (T (slot U)).take p ++ [t]) = slot (U ++ (T (slot U)).take p)+1 from fun t => by rw [slot_add _ [t]]; rfl]
  infl := t.infl

theorem lift_first (gc : 4 < c) (cj : c ≤ j) (d : ℕ) : liftAt c d [nodeRow 3 j] = [nodeRow 3 (j+d)] := lift_node_low gc (by norm_num) (by omega) cj d
theorem act_pos (y : Tl) : 0 < act (fun m => m*m) y ω := (square_fac y).2.2.positive
theorem WL.sq (z : Tl) (h4 : 4 ≤ h) : WL (h+1) (sqT z h) (fun x => x*Tail.act (fun m => m*m) z ω) where
  low := by omega
  shift j c gc cj d := by
    unfold sqT
    rw [lift_append,lift_first (by omega) cj d,lift_rows (by omega) d z _ (by omega),sh_low (by omega),sh_up cj]
    congr 2; omega
  pos j _ := by simp [sqT]
  act U x H _ gl := by unfold sqT; rw [← List.append_assoc]; exact square_tail z H h4 (by omega)
  infl x _ := le_mul_left x (act_pos z)
theorem WL.sqR (t : WL g T F) (z : Tl) (ok : ∀ j, g ≤ j → p < (T j).length) : WL g (addS T z p) (fun x => F x*Tail.act (fun m => m*m) z ω) where
  low := t.low
  shift j c gc cj d := by
    have := t.low
    unfold addS
    rw [lift_append,lift_append,t.shift j c gc cj d,lift_first (by omega) (by omega) d,lift_rows (by omega) d z _ (by omega),sh_up (by omega),sh_up (by omega),t.len (by omega) d]
    rw [show j+(T j).length+d = j+d+(T j).length by omega,show j+(T j).length+1+d = j+d+(T j).length+1 by omega,show j+p+d = j+d+p by omega]
  pos j l := by unfold addS; simp only [List.length_append]; have := t.pos j l; omega
  act U x H l gl := by
    have := t.low
    have R := t.act H l gl
    have sl : slot U + (T (slot U)).length = slot (U ++ T (slot U)) := by rw [slot_add]
    have := square_tail z R (h:=slot U+p) (by omega) (by have := ok _ gl; omega)
    unfold addS
    rw [sl]; simpa only [List.append_assoc] using this
  infl x l := (t.infl x l).trans (le_mul_left _ (act_pos z))

/-! ## The class -/

/-- Rule 2 leads from the tape over `U` to the tape over `W`. -/
structure Drop (U W : Pat) : Prop where
  linked : Linked U
  valid : Valid (stem++U)
  stable : Stable (stem++U)
  isDel : Raw.case (stem++U) = .del
  step : U.length ≠ 0 ∧ W = U.dropLast

inductive Ob | bl (U : Pat) | wo (g : ℕ) (T : ℕ → Pat)
open OutsideFour (Obj)

/-- **The pairs**: a block or a word of the class, and what stands for it in `OrdE`. -/
inductive St : Ob → Obj → Prop
  | leaf {U : Pat} (h : Wide.BlkA U) : St (.bl U) (.bl U)
  | app {U V : Pat} {T S : ℕ → Pat} {g : ℕ} (u : St (.bl U) (.bl V)) (t : St (.wo g T) (.wo S)) (l : 0 < V.length) (gl : g ≤ slot U) : St (.bl (U ++ T (slot U))) (.bl (V ++ S (slot V)))
  | back {U V W : Pat} (s : OutsideFour.Back U W) (w : St (.bl W) (.bl V)) : St (.bl U) (.bl V)
  | drop {U V W : Pat} (s : Drop U W) (w : St (.bl W) (.bl V)) : St (.bl U) (.bl V)
  | dead {A W V : Pat} {b c : ℕ} (u : St (.bl (A++[four b c (slot A)]++W)) (.bl V)) (b3 : 3 ≤ b) (bc : b < c) (cj : c < slot A) (y : Tl) :
      St (.bl (A++[four b c (slot A)]++W++y.rows b (slot A) (slot (A++[four b c (slot A)]++W)))) (.bl V)
  | idle {A V : Pat} {b c : ℕ} (u : St (.bl (A++[four b c (slot A)])) (.bl V)) (b3 : 3 ≤ b) (bc : b < c) (cj : c < slot A) (y : Tl) :
      St (.bl (A++[four b c (slot A)]++y.rows c (slot A) (slot A+1))) (.bl V)
  | self : St (.wo 5 fun j => [BOGainMultiplication.stub j]) (.wo fun j => [BOGainMultiplication.stub j])
  | mul {U V : Pat} (v : St (.bl U) (.bl V)) (l : 0 < V.length) : St (.wo 5 fun j => relabel 0 (j-4) U) (.wo fun j => relabel 0 (j-4) V)
  | pow {U V : Pat} (v : St (.bl U) (.bl V)) (l : 0 < V.length) : St (.wo 5 fun j => relabel 1 (j-4) U) (.wo fun j => relabel 1 (j-4) V)
  | cat {T T' S S' : ℕ → Pat} {g g' : ℕ} (t : St (.wo g T) (.wo S)) (t' : St (.wo g' T') (.wo S')) : St (.wo (max g g') (cat T T')) (.wo (cat S S'))
  | cap {T S : ℕ → Pat} {g : ℕ} (t : St (.wo g T) (.wo S)) : St (.wo g (cap T)) (.wo (cap S))
  | lap {T S : ℕ → Pat} {g : ℕ} (t : St (.wo g T) (.wo S)) : St (.wo g (lap T)) (.wo (lap S))
  | idleW {T S : ℕ → Pat} {g : ℕ} (t : St (.wo g T) (.wo S)) (y : Tl) (p : ℕ) (s : Bool) (ok : ∀ j, g ≤ j → Spot (T j) p s j) : St (.wo g (addI T y p s)) (.wo S)
  | sq (y : Tl) (h : ℕ) (h4 : 4 ≤ h) : St (.wo (h+1) (sqT y h)) (.wo fun j => relabel 0 (j-4) (fac (code y)))
  | sqR {T S : ℕ → Pat} {g : ℕ} (t : St (.wo g T) (.wo S)) (y : Tl) (p : ℕ) (ok : ∀ j, g ≤ j → p < (T j).length) :
      St (.wo g (addS T y p)) (.wo (cat S fun j => relabel 0 (j-4) (fac (code y))))

def Gd : Ob → Obj → Prop
  | .bl U, .bl V => BlkE V ∧ ∃ x, Weak U x ∧ Block V x
  | .wo g T, .wo S => In Wide.BlkA (.wo S) ∧ ∃ F m k, WL g T F ∧ Law S F m k
  | _, _ => False

theorem weak_back (s : OutsideFour.Back U W) (w : Weak W x) : Weak U x := ⟨s.linked,s.valid,s.stable,.trans s.isM s.step w.rank⟩
theorem weak_drop (s : Drop U W) (w : Weak W x) : Weak U x := by
  refine ⟨s.linked,s.valid,s.stable,.del s.isDel ?_⟩
  have : (stem++U).dropLast = stem++W := by rw [s.step.2,List.dropLast_append_of_ne_nil]; exact fun e => s.step.1 (by rw [e]; rfl)
  rw [this]; exact w.rank

/-- **In every pair both have one rank.** -/
theorem St.good {o : Ob} {o' : Obj} (h : St o o') : Gd o o' := by
  induction h with
  | leaf h =>
    obtain ⟨x,b,_⟩ := Wide.BlkA.block h
    exact ⟨.leaf h,x,of_block b,b⟩
  | app _ _ l gl u t =>
    obtain ⟨e,x,H,b⟩ := u
    obtain ⟨e',F,m,k,w,s⟩ := t
    exact ⟨.app e e' l,F x,w.act H (b.large l) gl,s.act b l⟩
  | back s _ w => obtain ⟨e,x,H,b⟩ := w; exact ⟨e,x,weak_back s H,b⟩
  | drop s _ w => obtain ⟨e,x,H,b⟩ := w; exact ⟨e,x,weak_drop s H,b⟩
  | dead _ b3 bc cj y u => obtain ⟨e,x,H,b⟩ := u; exact ⟨e,x,dead_tail y H b3 bc cj,b⟩
  | idle _ b3 bc cj y u => obtain ⟨e,x,H,b⟩ := u; exact ⟨e,x,idle_tail y H b3 bc cj,b⟩
  | self => exact ⟨.self,_,_,_,WL.stub,Law.stub⟩
  | mul _ l v => obtain ⟨e,x,H,b⟩ := v; exact ⟨.mul e l,_,_,_,WL.mul H (Weak.nonempty H (b.large l)),Law.mul b l⟩
  | pow _ l v => obtain ⟨e,x,H,b⟩ := v; exact ⟨.pow e l,_,_,_,WL.pow H (Weak.nonempty H (b.large l)),Law.pow b l⟩
  | cat _ _ t t' =>
    obtain ⟨e,F,m,k,w,s⟩ := t
    obtain ⟨e',F',m',k',w',s'⟩ := t'
    exact ⟨.cat e e',_,_,_,w.cat w',s.cat s'⟩
  | cap _ t => obtain ⟨e,F,m,k,w,s⟩ := t; exact ⟨.cap e,_,_,_,w.cap,s.cap⟩
  | lap _ t => obtain ⟨e,F,m,k,w,s⟩ := t; exact ⟨.lap e,_,_,_,w.lap,s.lap⟩
  | idleW _ y p s ok t => obtain ⟨e,F,m,k,w,l⟩ := t; exact ⟨e,_,_,_,w.idle y ok,l⟩
  | sq y h h4 => have f := square_fac y; exact ⟨.mul f.1 f.2.1,_,_,_,WL.sq y h4,Law.mul f.2.2 f.2.1⟩
  | sqR _ y p ok t =>
    obtain ⟨e,F,m,k,w,l⟩ := t
    have f := square_fac y
    exact ⟨.cat e (.mul f.1 f.2.1),_,_,_,w.sqR y ok,l.cat (Law.mul f.2.2 f.2.1)⟩

/-- **The blocks of the class.** -/
def BlkG (U : Pat) : Prop := ∃ V, St (.bl U) (.bl V)
theorem BlkG.low (h : BlkG U) : ∃ x, Weak U x ∧ x < height εF := by
  obtain ⟨V,h⟩ := h
  obtain ⟨e,x,H,b⟩ := h.good
  obtain ⟨y,b',l⟩ := e.low
  exact ⟨x,H,hasRankRaw_unique b'.rank b.rank ▸ l⟩

/-- **`OrdE` with these blocks.** -/
abbrev OrdG (P : Pat) : Prop := JointInput (fun P => WideK P ∨ ∃ U, P = stem++U ∧ BlkG U) P
theorem BlkG.ordG (h : BlkG U) : OrdG (stem++U) := .extra h.low.choose_spec.1.valid (.inr ⟨U,rfl,h⟩)

theorem of_in {o : Obj} (h : In Wide.BlkA o) : match o with
    | .bl U => ∃ V, St (.bl U) (.bl V)
    | .wo T => ∃ S, St (.wo 5 T) (.wo S) := by
  have ne : ∀ {U V : Pat}, BlkE U → St (.bl U) (.bl V) → 0 < U.length → 0 < V.length := fun e t l => by
    obtain ⟨_,x,H,b⟩ := t.good
    obtain ⟨y,b',_⟩ := e.low
    have : 1 < x := hasRankRaw_unique b'.rank H.rank ▸ b'.large l
    exact Weak.nonempty (of_block b) this
  induction h with
  | leaf h => exact ⟨_,.leaf h⟩
  | app u _ l iu it =>
    obtain ⟨V,u'⟩ := iu
    obtain ⟨S,t'⟩ := it
    exact ⟨_,.app u' t' (ne u u' l) (slot_gt l)⟩
  | back s _ w => obtain ⟨V,w⟩ := w; exact ⟨V,.back s w⟩
  | self => exact ⟨_,.self⟩
  | mul v l iv => obtain ⟨V,v'⟩ := iv; exact ⟨_,.mul v' (ne v v' l)⟩
  | pow v l iv => obtain ⟨V,v'⟩ := iv; exact ⟨_,.pow v' (ne v v' l)⟩
  | cat _ _ t t' => obtain ⟨S,t⟩ := t; obtain ⟨S',t'⟩ := t'; exact ⟨_,.cat t t'⟩
  | cap _ t => obtain ⟨S,t⟩ := t; exact ⟨_,.cap t⟩
  | lap _ t => obtain ⟨S,t⟩ := t; exact ⟨_,.lap t⟩

/-- **`OrdE` lies in `OrdG`.** -/
theorem toG (h : OrdE P) : OrdG P := h.mono fun _ h => h.imp id fun ⟨U,e,b⟩ => ⟨U,e,of_in b⟩

/-- **Every tape of the class has a rank below the height.** -/
theorem OrdG.low (h : OrdG P) : Joint.Low P := by
  induction h with
  | mixed r => exact OrdK.low (.mixed r)
  | path r => exact OrdK.low (.path r)
  | pure v q => exact OrdK.low (.pure v q)
  | block p => exact OrdK.low (.block p)
  | extra v k =>
    rcases k with k|⟨U,rfl,h⟩
    · exact OrdK.low (.extra v k)
    · obtain ⟨x,H,l⟩ := h.low
      exact ⟨x,H.rank,l⟩
  | add hu hv s d iu iv =>
    obtain ⟨x,rx,lx⟩ := iu
    obtain ⟨y,ry,ly⟩ := iv
    exact ⟨_,add_isolated hu.valid s hv.valid d rx ry,height_add lx ly⟩
  | times u s d l iu =>
    obtain ⟨x,rx,lx⟩ := iu
    exact ⟨_,omega_pointer_rank l u.valid s d rx,height_times lx⟩
  | back q v w iq =>
    obtain ⟨x,rx,lx⟩ := iq
    refine ⟨_,unary_rank w rx,?_⟩
    split
    · exact height_add lx one_low
    · exact lx
/-- **The ranks are those of `OrdE`.** -/
theorem ordG_ranks : (∃ P, OrdG P ∧ HasRankRaw P x) ↔ x < height εF := by
  constructor
  · rintro ⟨P,h,r⟩
    obtain ⟨y,s,l⟩ := OrdG.low h
    exact hasRankRaw_unique s r ▸ l
  · intro l
    obtain ⟨P,h,r⟩ := OutsideFour.ordE_ranks.mpr l
    exact ⟨P,toG h,r⟩

end Tail
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.St.good
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.ordG_ranks
