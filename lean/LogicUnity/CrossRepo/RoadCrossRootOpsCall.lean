import LogicUnity.CrossRepo.RoadCrossRootOpsFundEx
import LogicUnity.CrossRepo.RoadCrossRootComposeRPlace

/-!
# CROSS-ROOT: the calls of literal blocks

The rank theorems for products and power layers (`Block.mul`, `Block.opow`) are proved in the library by comparing the steps of a block with those of the layer over another block. Here the same comparison gives the calls themselves.

* `MP V W`: `stem++W` comes from `stem++V` by copy steps. **`MP.layer`**: copy steps are the same under any block.
* `LaterRow V f`: after copy steps the last row is a limit row that points above the stem, and call `n` is a block of rank `ω^(f n)`. `FirstRow V c`: it points at the stem, over a block of rank `ω^c`.
* **`LaterRow.layer`**, `LaterRow.product`, `FirstRow.product`, **`FirstRow.power`**: the calls of products and of power layers. `ready_step`: the copy step of a tower.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.Lanes.AstraA6.BlockAmplification RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {U V W X Y D : Pat} {a b c x : O} {n p q pivot : ℕ} {f : ℕ → O} {φ : O → O}

/-! ## Copy steps before the limit -/

/-- Copy steps of `stem++V`, all rows staying in the block. -/
inductive MP : Pat → Pat → Prop
  | refl (V : Pat) : MP V V
  | step {V W X : Pat} : Raw.case (stem++V) = .M → M (stem++V) = some (stem++W) → MP W X → MP V X

theorem MP.trans (h : MP V W) (k : MP W X) : MP V X := by
  induction h with
  | refl => exact k
  | step c e _ ih => exact .step c e (ih k)

theorem MP.reaches (h : MP V W) : Reaches (stem++V) (stem++W) := by
  induction h with
  | refl => exact .refl _
  | step c e _ ih => exact (Reaches.call ⟨0,by simp [rawStep,c,e]⟩).trans ih

/-- The last row of a block with a copy step. -/
theorem m_last (k : Block V b) (c : Raw.case (stem++V) = .M) : ∃ D t, V = D++[t] ∧ Upper t := by
  rcases nil_or_last V with rfl|⟨D,t,rfl⟩
  · exact absurd c (by decide)
  have v := k.root.valid
  rw [←List.append_assoc] at v
  rcases Form.view (RawAffineTransient.rowAt_last v) (k.linked t (by simp)) with z|⟨p,lo,fit,rfl⟩
  · exact ⟨D,t,rfl,z⟩
  · rw [(node_tags (pivot:=0) (U:=[]) lo (by simp)).1] at c; cases c

theorem m_child (h : Block U a) (k : Block V b) (c : Raw.case (stem++V) = .M) (e : M (stem++V) = some (stem++W)) :
    Block W b ∧ Raw.case (stem++layer pivot U V) = .M ∧ M (stem++layer pivot U V) = some (stem++layer pivot U W) := by
  obtain ⟨D,t,rfl,hi⟩ := m_last k c
  obtain ⟨_,g,s⟩ := upper_calls (pivot:=pivot) h k hi
  obtain ⟨W',q,r,l⟩ := s _ e
  obtain rfl := List.append_cancel_left q
  obtain ⟨Q,j,rq⟩ := rank_m c k.rank
  obtain rfl := Option.some.inj (j.symm.trans e)
  refine ⟨⟨l,k.root.child (i:=0) (by simp [rawStep,c,e]),rq⟩,?_,?_⟩
  · rw [as_layer]; exact g
  · rw [as_layer,as_layer]; exact r

theorem MP.block (h : MP V W) (k : Block V b) : Block W b := by
  induction h with
  | refl => exact k
  | step c e _ ih => exact ih (m_child (pivot:=0) unit k c e).1

/-- **Copy steps are the same under any block.** -/
theorem MP.layer (h : MP V W) (u : Block U a) (k : Block V b) (pivot : ℕ) : MP (layer pivot U V) (layer pivot U W) := by
  induction h with
  | refl => exact .refl _
  | step c e _ ih =>
    obtain ⟨j,g,r⟩ := m_child (pivot:=pivot) u k c e
    exact .step g r (ih j)

/-! ## The calls -/

/-- After copy steps the last row is a limit row that points above the stem, and call `n` is a block of rank `ω^(f n)`. -/
def LaterRow (V : Pat) (f : ℕ → O) : Prop :=
  ∃ D p, MP V (D++[nodeRow p ((stem++D).length+1)]) ∧ 4 ≤ p ∧ p < (stem++D).length+1 ∧
    ∀ n, ∃ X, E (stem++(D++[nodeRow p ((stem++D).length+1)])) (n+1) = some (stem++X) ∧ Block X (ω^f n)

/-- After copy steps the last row points at the stem, over a block of rank `ω^c`. -/
def FirstRow (V : Pat) (c : O) : Prop :=
  ∃ D, MP V (D++[nodeRow 3 ((stem++D).length+1)]) ∧ Block D (ω^c)

theorem LaterRow.before (h : MP V W) (l : LaterRow W f) : LaterRow V f := by
  obtain ⟨D,p,m,r⟩ := l; exact ⟨D,p,h.trans m,r⟩
theorem FirstRow.before (h : MP V W) (l : FirstRow W c) : FirstRow V c := by
  obtain ⟨D,m,r⟩ := l; exact ⟨D,h.trans m,r⟩

theorem LaterRow.layer {g : ℕ → O} (l : LaterRow V f) (u : Block U a) (k : Block V b) (law : Law pivot U a φ) (e : ∀ n, φ (ω^f n) = ω^g n) :
    LaterRow (layer pivot U V) g := by
  obtain ⟨D,p,m,lo,fit,r⟩ := l
  have kN := m.block k
  obtain ⟨_,kD,_⟩ := kN.prefix
  have q := layer_node (pivot:=pivot) (U:=U) (D:=D) (p:=p) (by simp) (by omega)
  refine ⟨Product.layer pivot U D,jump pivot U.length p,q ▸ m.layer u k pivot,?_,?_,fun n => ?_⟩
  · rw [raised _ _ lo]; omega
  · rw [raised _ _ lo]; simp only [Product.layer,relabel,List.length_append,List.length_map] at fit ⊢; omega
  · obtain ⟨X,x,bX⟩ := r n
    obtain ⟨W,w,s,_⟩ := later_calls (pivot:=pivot) u kD.root.valid kD.linked lo fit (i:=(stem++D).length+1) (by simp) (n+1) _ x
    obtain rfl := List.append_cancel_left w
    exact ⟨Product.layer pivot U X,by rw [← q,as_layer,as_layer]; exact s,e n ▸ law.apply u bX⟩

theorem FirstRow.product (l : FirstRow V c) (u : Block U (ω^x)) (k : Block V b) : FirstRow (product U V) (x+c) := by
  obtain ⟨D,m,r⟩ := l
  have q := layer_node (pivot:=0) (U:=U) (D:=D) (p:=3) (by simp) le_rfl
  refine ⟨Product.product U D,?_,?_⟩
  · have := m.layer u k 0
    rw [q] at this
    simpa only [layer_mul,jump,if_true,Nat.zero_min,Nat.min_eq_left (Nat.zero_le _),Nat.add_zero] using this
  · rw [opow_add]; exact u.mul r

theorem LaterRow.product (l : LaterRow V f) (u : Block U (ω^x)) (k : Block V b) : LaterRow (product U V) (fun n => x + f n) := by
  rw [← layer_mul]
  exact l.layer u k (law_mul U _) (fun n => (opow_add _ _ _).symm)

/-- **A first step under a power layer** becomes `2^(n+1)` copies of the whole layer. -/
theorem FirstRow.power (l : FirstRow V c) (u : Block U (ω^x)) (k : Block V b) (pos : 0 < U.length) :
    LaterRow (layer 1 U V) (fun n => x*ω^c*((2^(n+1) : ℕ) : O)) := by
  obtain ⟨D,m,r⟩ := l
  have q := layer_node (pivot:=1) (U:=U) (D:=D) (p:=3) (by simp) le_rfl
  have j4 : jump 1 U.length 3 = 4 := by simp [jump,Nat.min_eq_left pos]
  rw [j4] at q
  have y : Block (layer 1 U D) (ω^(x*ω^c)) := by rw [opow_mul]; exact u.opow r pos
  have ypos : 0 < (Product.layer 1 U D).length := by simp only [Product.layer,List.length_append]; omega
  refine ⟨Product.layer 1 U D,4,q ▸ m.layer u k 1,le_rfl,by simp [stem,base,Above.leaf]; omega,fun n => ?_⟩
  refine ⟨copies 4 (Product.layer 1 U D) (2^(n+1)),?_,by rw [opow_mul (ω:O) (x*ω^c)]; exact y.finite _⟩
  have at4 : stem.length+1 = 4 := rfl
  have bd := valid_suffix_bounds y.root.valid rfl at4
  rw [← List.append_assoc,E_suffix at4 (by decide) ypos bd,layout_copies _ _ ypos bd]

/-- The copy step of a tower. -/
theorem ready_step (u : Block U a) (pos : 0 < U.length) : MP (Calc.ready U) (layer 1 U U) := by
  have k := u.opow u pos
  have cp := diagonal_copy u.root.valid pos
  have tag : Raw.case (stem++U++[stub (slot U)])=.M := by
    have len : (stem++U++[stub (slot U)]).length≠2 := by simp;omega
    rw [Raw.case,if_neg len,cp,if_neg (by simp)]
    exact kind_concat (q:=stem++U) (s:=[3,4,slot U,slot U+1]) (l:=1) (by simp;omega)
  have step := M_of_triv cp (fun r m z=>by simpa using k.root.stable [] r m z)
  rw [List.append_assoc] at tag step
  exact .step tag step (.refl _)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.FirstRow.power
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.LaterRow.layer
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ready_step
