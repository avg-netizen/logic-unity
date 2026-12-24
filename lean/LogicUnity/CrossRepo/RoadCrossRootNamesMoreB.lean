import LogicUnity.CrossRepo.RoadCrossRootNamesMore
import LogicUnity.CrossRepo.RoadCrossRootBackBlocksNames
/-!
# CROSS-ROOT: from names for `OrdC` to names for `OrdB`, and for every class that is built in the same way

The general theorem (`RoadCrossRootNamesMore`) for blocks (`BN U i`: `i` is a name of the rank of the block `U`) and tapes (`TN P i`).

* `right_joint`, **`right_ordOf`**: if a class `B` of blocks is well named, so is `OrdOf B`, the class of tapes over `B`. No hypothesis.
* `op_mul`, `op_pow`, `op_self`: under `NamesC`, products, powers and self-powers have the condition `OpOk`. **`op_same`**: an operation that keeps the rank has it with no hypothesis, if a program lists the ways back. `op_five`: rule 5.
* **`names_with`**: under `NamesC`, every further operation with `OpOk` may be added to `OrdB`, and the class still has names, right on every tape.
* **`namesB_of_namesC`**, **`namesB_iff_namesC`**: `Names OrdB ↔ NamesC`.

`NamesC` is open and is a hypothesis here. `HasNameMulPow` and part of `namesA_of_namesC` rest on `GeminiCrossRootNamesBridge` (Gemini), as said in `RoadCrossRootNamesCtoA`.
-/
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.More
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawRankCutCertificates RawIsolatedProduct
open BOPath.Above.Words
open LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.CrossRepo.RoadCrossRoot.Open
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer lay_parts)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Some')
open Joint (JointInput)
open Back (BlkX BlkB OrdB Pre Five preB next5 preB_iff next5_iff)
open LogicUnity.CrossRepo.RoadCrossRoot.CtoA (low mul_pow_of_namesC namesA_of_namesC)
open scoped Ordinal
set_option autoImplicit false
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {U V W P : Pat} {x y : O} {B K : Pat → Prop}

/-- `i` is a name of the rank of the block `U`. -/
def BN (U : Pat) (i : CutAddr) : Prop := ∃ x, Block U x ∧ Nm i x
/-- `i` is a name of the rank of the tape `P`. -/
def TN (P : Pat) (i : CutAddr) : Prop := ∃ x, HasRankRaw P x ∧ Nm i x

theorem Right.names (h : Right TN K) : Names K := by
  obtain ⟨f,c,s,d⟩ := h.named
  refine ⟨f,c,fun P x k _ r _ => ?_⟩
  obtain ⟨i,m⟩ := Part.dom_iff_mem.mp (d P k)
  obtain ⟨y,q,n⟩ := s P i m
  exact ⟨i,m,hasRankRaw_unique q r ▸ n⟩
/-- On a recursively enumerable class of valid tapes with ranks below the height, `Names` is the same as well named. -/
theorem right_names (e : REPred K) (l : ∀ P, K P → Valid P ∧ Joint.Low P) : Right TN K ↔ Names K :=
  ⟨Right.names,fun ⟨_,c,h⟩ => right_of_re e c fun P k => let ⟨x,r,b⟩ := (l P k).2; let ⟨i,m,n⟩ := h P x k (l P k).1 r b; ⟨i,m,x,r,n⟩⟩

/-! ## Tapes over blocks -/

theorem joint_low (h : ∀ P, Valid P → K P → Joint.Low P) (k : JointInput K P) : Joint.Low P := by
  induction k with
  | mixed r => exact OrdK.low (.mixed r)
  | path r => exact OrdK.low (.path r)
  | pure v q => exact OrdK.low (.pure v q)
  | block p => exact OrdK.low (.block p)
  | extra v k => exact h _ v k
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

/-- **From the leaves to the tapes over them.** -/
theorem right_joint (h : Right TN fun P => Valid P ∧ K P) : Right TN (JointInput K) := by
  obtain ⟨p,c,s,t⟩ := h
  let cl : Joint.Clause := fun f P => firstSome (fun k => p k P) f
  have cc : Computable₂ cl := RC.plain (r_Calc_firstSome (.of_computable (c.comp .snd (Computable.snd.comp .fst))) (.of_computable .fst))
  have ck : Computable₂ (Joint.nameJ cl) :=
    RC.plain (r_Joint_nameJ (.of_computable (cc.comp (Computable.fst.comp .snd) (Computable.snd.comp .snd))) (.of_computable .fst) (.of_computable .snd))
  have cs : ∀ {f P i}, cl f P = some i → TN P i := fun h => let ⟨k,h⟩ := firstSome_some h; s k _ _ h
  refine ⟨Joint.nameJ cl,ck,fun k P i e => (Joint.nameJ_sound Joint.all_closed (fun _ h => cs h) trivial e).2,fun P k => ?_⟩
  have l : Joint.Low P := joint_low (fun P v k => by
    obtain ⟨n,h⟩ := t P ⟨v,k⟩
    obtain ⟨i,h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨x,r,m⟩ := s n P i h
    exact ⟨x,r,low m⟩) k
  obtain ⟨N,h⟩ := Joint.nameJ_halts (g:=cl) (K:=fun Q => Valid Q ∧ Joint.Low Q ∧ K Q) Joint.low_closed (fun _ h => cs h)
    (fun h => let ⟨k,e⟩ := t _ ⟨h.1,h.2.2⟩; ⟨k+1,fun f m => firstSome_hits (c:=k) e (by omega)⟩) (Joint.low_leaves k l) l
  exact ⟨N,h N le_rfl⟩

/-- **The tapes over a class `B` of blocks.** -/
abbrev OrdOf (B : Pat → Prop) : Pat → Prop := JointInput fun P => WideK P ∨ ∃ U, P = stem++U ∧ B U

theorem right_wideK : Right TN fun P => Valid P ∧ WideK P := by
  refine ⟨clauseK,?_,fun _ _ _ h => clauseK_sound h,fun P k => ?_⟩
  · have h : Computable fun p : ℕ × Pat => clauseK p.1 p.2 := by comp
    exact h
  · obtain ⟨N,a⟩ := clauseK_settles k.1 k.2
    exact ⟨N,a N le_rfl⟩
theorem right_over (h : Right BN B) : Right TN fun P => ∃ U, P = stem++U ∧ B U := by
  obtain ⟨p,c,s,t⟩ := h
  have cond : Computable fun q : ℕ × Pat => decide (q.2 = stem ++ q.2.drop 3) := by comp
  have drop : Computable fun q : ℕ × Pat => q.2.drop 3 := by comp
  refine ⟨fun k P => bif decide (P = stem ++ P.drop 3) then p k (P.drop 3) else none,Computable.cond cond (c.comp .fst drop) (Computable.const none),fun k P i e => ?_,?_⟩
  · dsimp only at e
    by_cases q : P = stem ++ P.drop 3
    · rw [decide_eq_true q] at e
      obtain ⟨x,b,n⟩ := s _ _ _ e
      exact ⟨x,by rw [q]; exact b.rank,n⟩
    · rw [decide_eq_false q] at e; cases e
  · rintro _ ⟨U,rfl,b⟩
    obtain ⟨k,e⟩ := t U b
    exact ⟨k,by dsimp only; rw [show (stem++U).drop 3 = U from rfl,decide_eq_true rfl]; exact e⟩
/-- **A well named class of blocks gives a well named class of tapes.** -/
theorem right_ordOf (h : Right BN B) : Right TN (OrdOf B) :=
  right_joint ((right_wideK.or (right_over h)).mono fun _ k => k.2.imp (fun h => ⟨k.1,h⟩) id)

/-! ## The operations -/

def MulD (U : Pat) (ps : List Pat) : Prop := ∃ V W, ps = [V,W] ∧ U = product V W
def PowD (U : Pat) (ps : List Pat) : Prop := ∃ V W, ps = [V,W] ∧ V ≠ [] ∧ U = layer 1 V W
def SelfD (U : Pat) (ps : List Pat) : Prop := ∃ V, ps = [V] ∧ V ≠ [] ∧ U = Calc.ready V
def FiveD (U : Pat) (ps : List Pat) : Prop := ∃ W, ps = [W] ∧ Pre U ∧ Five U W

def z0 : CutAddr := (0,[])
theorem two_names {opN : CutAddr × CutAddr → CutAddr} (c : Computable opN) :
    Computable fun q : Pat × List CutAddr => opN ((q.2[0]?).getD z0,(q.2[1]?).getD z0) :=
  c.comp ((Computable.option_getD (Computable.list_getElem?.comp .snd (Computable.const 0)) (Computable.const z0)).pair
    (Computable.option_getD (Computable.list_getElem?.comp .snd (Computable.const 1)) (Computable.const z0)))

def cut0 (q : ℕ × Pat) : Option (List Pat) :=
  if q.2 = layer 0 (q.2.take q.1) (unlayer 0 q.1 (q.2.drop q.1)) then some [q.2.take q.1,unlayer 0 q.1 (q.2.drop q.1)] else none
def cut1 (q : ℕ × Pat) : Option (List Pat) :=
  if q.2.take q.1 ≠ [] ∧ q.2 = layer 1 (q.2.take q.1) (unlayer 1 q.1 (q.2.drop q.1)) then some [q.2.take q.1,unlayer 1 q.1 (q.2.drop q.1)] else none
def cutS (q : ℕ × Pat) : Option (List Pat) := if q.2.dropLast ≠ [] ∧ q.2 = Calc.ready q.2.dropLast then some [q.2.dropLast] else none
theorem cut0_computable : Computable cut0 := by unfold cut0; comp
theorem cut1_computable : Computable cut1 := by unfold cut1; comp
theorem cutS_computable : Computable cutS := by unfold cutS; comp

theorem op_mul (h : NamesC) : OpOk BN MulD := by
  obtain ⟨mulN,_,cm,_,hm,_⟩ := mul_pow_of_namesC h
  refine .of_parts cut0_computable (two_names cm) (fun c U ps bs e k => ?_) ?_
  · unfold cut0 at e
    dsimp only at e
    split at e
    next q =>
      cases e
      obtain _|⟨⟨x,bx,nx⟩,_|⟨⟨y,by',ny⟩,_|_⟩⟩ := k
      exact ⟨x*y,by rw [q,layer_mul]; exact bx.mul by',hm _ _ _ _ nx ny⟩
    next => cases e
  · rintro _ _ ⟨V,W,rfl,rfl⟩
    obtain ⟨a,b⟩ := lay_parts 0 V W
    exact ⟨V.length,by unfold cut0; dsimp only; rw [← layer_mul,a,b,if_pos rfl]⟩
theorem op_pow (h : NamesC) : OpOk BN PowD := by
  obtain ⟨_,powN,_,cp,_,hp⟩ := mul_pow_of_namesC h
  refine .of_parts cut1_computable (two_names cp) (fun c U ps bs e k => ?_) ?_
  · unfold cut1 at e
    dsimp only at e
    split at e
    next q =>
      cases e
      obtain _|⟨⟨x,bx,nx⟩,_|⟨⟨y,by',ny⟩,_|_⟩⟩ := k
      exact ⟨x^y,by rw [q.2]; exact bx.opow by' (List.length_pos_iff.mpr q.1),hp _ _ _ _ nx ny⟩
    next => cases e
  · rintro _ _ ⟨V,W,rfl,n,rfl⟩
    obtain ⟨a,b⟩ := lay_parts 1 V W
    exact ⟨V.length,by unfold cut1; dsimp only; rw [a,b,if_pos ⟨n,rfl⟩]⟩
theorem op_self (h : NamesC) : OpOk BN SelfD := by
  obtain ⟨_,powN,_,cp,_,hp⟩ := mul_pow_of_namesC h
  have g : Computable fun q : Pat × List CutAddr => powN ((q.2[0]?).getD z0,(q.2[0]?).getD z0) :=
    cp.comp ((Computable.option_getD (Computable.list_getElem?.comp .snd (Computable.const 0)) (Computable.const z0)).pair
      (Computable.option_getD (Computable.list_getElem?.comp .snd (Computable.const 0)) (Computable.const z0)))
  refine .of_parts cutS_computable g (fun c U ps bs e k => ?_) ?_
  · unfold cutS at e
    dsimp only at e
    split at e
    next q =>
      cases e
      obtain _|⟨⟨x,bx,nx⟩,_|_⟩ := k
      exact ⟨x^x,by rw [q.2]; exact bx.diagonal_rank (List.length_pos_iff.mpr q.1),hp _ _ _ _ nx nx⟩
    next => cases e
  · rintro _ _ ⟨V,rfl,n,rfl⟩
    have e : (Calc.ready V).dropLast = V := by simp [Calc.ready]
    exact ⟨0,by unfold cutS; dsimp only; rw [e,if_pos ⟨n,rfl⟩]⟩

/-- **Operations that keep the rank**: only a program is needed that lists the ways back. No hypothesis on names. -/
theorem op_same {E : Pat → Pat → Prop} {e : ℕ × Pat → Option Pat} (ce : Computable e) (ok : ∀ c U W x, e (c,U) = some W → Block W x → Block U x)
    (hit : ∀ U W, E U W → ∃ c, e (c,U) = some W) : OpOk BN fun U ps => ∃ W, ps = [W] ∧ E U W :=
  .of_same ce (fun c U W _ h ⟨x,b,n⟩ => ⟨x,ok c U W x h b,n⟩) hit
/-- **Rule 5.** -/
theorem op_five : OpOk BN FiveD := by
  have c : Computable fun q : ℕ × Pat => if preB q.2 = true then next5 q.2 else none := by comp
  refine op_same c (fun _ U W x h b => ?_) fun U W h => ⟨0,?_⟩
  · dsimp only at h
    split at h
    next p =>
      have p := preB_iff.mp p
      have s := next5_iff.mp h
      exact Count.block_back p.linked p.valid p.stable s.1 s.2 b
    next => cases h
  · dsimp only
    rw [if_pos (preB_iff.mpr h.1)]
    exact next5_iff.mpr h.2

/-! ## The classes -/

theorem leafA_re : REPred Wide.LeafA := by
  have h : Computable fun U : Pat => (leafCB U || (rdP U).isSome) := by comp
  exact (pred_of (p:=Wide.LeafA) h fun U => by rw [← leafAB_plain]; exact Wide.leafAB_iff).to_re
/-- **The leaves of `OrdA` are well named**, under `NamesC`. -/
theorem right_leafA (h : NamesC) : Right BN Wide.LeafA := by
  obtain ⟨f,c,n⟩ := namesA_of_namesC h
  have s : Computable fun U : Pat => stem ++ U := by comp
  refine right_of_re leafA_re (c.comp s) fun U k => ?_
  obtain ⟨x,b,l⟩ := Back.leafA_ok U k
  obtain ⟨i,m,d⟩ := n (stem++U) x (.extra b.root.valid (.inr ⟨U,rfl,.leaf k⟩)) b.root.valid b.rank l
  exact ⟨i,m,x,b,d⟩

/-- The operations of `OrdB`, with the leaves. -/
def BaseD (U : Pat) (ps : List Pat) : Prop := (((ps = [] ∧ Wide.LeafA U) ∨ MulD U ps) ∨ PowD U ps ∨ SelfD U ps) ∨ FiveD U ps
theorem op_base (h : NamesC) : OpOk BN BaseD := (((right_leafA h).leaf.or (op_mul h)).or ((op_pow h).or (op_self h))).or op_five
/-- `OrdB` with a further operation. -/
def BlkWith (D : Pat → List Pat → Prop) : Pat → Prop := Cls fun U ps => BaseD U ps ∨ D U ps

theorem blkB_with {D : Pat → List Pat → Prop} (h : BlkB U) : BlkWith D U := by
  induction h with
  | leaf h => exact .mk (ps:=[]) (.inl (.inl (.inl (.inl ⟨rfl,h⟩)))) fun _ m => by cases m
  | @mul V W _ _ u v => exact .mk (ps:=[V,W]) (.inl (.inl (.inl (.inr ⟨V,W,rfl,rfl⟩)))) (by simpa using ⟨u,v⟩)
  | @pow V W _ _ l u v => exact .mk (ps:=[V,W]) (.inl (.inl (.inr (.inl ⟨V,W,rfl,l,rfl⟩)))) (by simpa using ⟨u,v⟩)
  | @self V _ l u => exact .mk (ps:=[V]) (.inl (.inl (.inr (.inr ⟨V,rfl,l,rfl⟩)))) (fun _ m => List.mem_singleton.mp m ▸ u)
  | @five U W p s _ w => exact .mk (ps:=[W]) (.inl (.inr ⟨W,rfl,p,s⟩)) (fun _ m => List.mem_singleton.mp m ▸ w)

/-- **The general theorem for the lane**: under `NamesC`, a further operation on blocks with the condition `OpOk` may be added to those of `OrdB`; one program names the ranks of all tapes of the new class, and it is never wrong. -/
theorem names_with (h : NamesC) {D : Pat → List Pat → Prop} (d : OpOk BN D) : Right TN (OrdOf (BlkWith D)) := right_ordOf ((op_base h).or d).cls
theorem ordB_with {D : Pat → List Pat → Prop} (h : OrdB P) : OrdOf (BlkWith D) P := h.mono fun _ h => h.imp id fun ⟨U,e,b⟩ => ⟨U,e,blkB_with b⟩

theorem right_ordB (h : NamesC) : Right TN OrdB := (names_with h op_five).mono fun _ => ordB_with
/-- **Names for `OrdC` give names for `OrdB`.** -/
theorem namesB_of_namesC (h : NamesC) : Names OrdB := (right_ordB h).names
/-- **The questions for `OrdC` and `OrdB` are one question.** -/
theorem namesB_iff_namesC : Names OrdB ↔ NamesC := ⟨fun h => h.mono fun _ k => Wide.OrdA.toB (Wide.OrdC.toA k),namesB_of_namesC⟩
/-- For any further operation with the condition, too. -/
theorem names_with_iff {D : Pat → List Pat → Prop} (d : OpOk BN D) : Names (OrdOf (BlkWith D)) ↔ NamesC :=
  ⟨fun h => h.mono fun _ k => ordB_with (Wide.OrdA.toB (Wide.OrdC.toA k)),fun h => (names_with h d).names⟩
end LogicUnity.CrossRepo.RoadCrossRoot.More
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.More.names_with_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.More.namesB_iff_namesC
