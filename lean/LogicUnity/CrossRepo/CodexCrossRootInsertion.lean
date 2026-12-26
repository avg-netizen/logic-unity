import LogicUnity.CrossRepo.CodexCrossRootDerivative

/-!
# CROSS-ROOT. A total grammar test on the remaining prime tapes

The nested substitutions are not restricted to inputs in a common cone.
A successful finite split strictly decreases the size of each subproblem.
The resulting exclusion from the residual of MainQuestion is strict.
-/

namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Walk
open RoadCrossRoot (rootAt)
open RoadCrossRoot.Calc.Gen (prefix_lt)
open RoadCrossRoot.Open RoadCrossRoot.More RoadCrossRoot.Calc.Gen
open RoadCrossRoot.Compose.Tm (unlayer lay_parts)
open RoadCrossRoot.NOrdE (ix ix_lt end_ix)
open RoadCrossRoot.Comp
open RoadCrossRoot.Joint (Prime)
open RoadCrossRoot.Compose RoadCrossRoot.Compose.EpsTab
open RoadCrossRoot.Plain.PlainArith (sum_program ord3 ord3_computable)
open Alexander313.Carlson (coreBound)
open TransfiniteVeblenCodeSem (base_fix_of_sec)
open scoped Ordinal

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P U V : Pat} {x y z d π α : O} {k m n f : ℕ} {T : ℕ → Pat} {F : O → O}

variable {W : Pat} {i : ℕ}

def join (k : ℕ) (U V : Pat) : Pat :=
  if k < 2 then layer k U V else substitute U V

def piece (k i : ℕ) (W : Pat) : Pat :=
  if k < 2 then unlayer k i (W.drop i) else indexPart i W

def fit (k : ℕ) (U V : Pat) : Prop := k ≤ 2 ∧ U ≠ [] ∧ (V ≠ [] ∨ k = 2)
instance (k : ℕ) (U V : Pat) : Decidable (fit k U V) := by unfold fit; infer_instance

@[rcomp] theorem c_join : Computable fun p : ℕ × Pat × Pat => join p.1 p.2.1 p.2.2 := by
  unfold join; comp

@[rcomp] theorem c_piece : Computable fun p : ℕ × ℕ × Pat => piece p.1 p.2.1 p.2.2 := by
  unfold piece; comp

@[rcomp] theorem c_fit : Computable fun p : ℕ × Pat × Pat => decide (fit p.1 p.2.1 p.2.2) := by
  unfold fit; comp

inductive InsertionTree : Pat → Prop where
  | leaf {U : Pat} (h : Wide.LeafA U) : InsertionTree U
  | self {U : Pat} (n : U ≠ []) (h : InsertionTree U) : InsertionTree (ready U)
  | up {U : Pat} (n : U ≠ []) (h : InsertionTree U) : InsertionTree (raise U)
  | put {k : ℕ} {U V : Pat} (e : fit k U V) (u : InsertionTree U) (v : InsertionTree V) :
      InsertionTree (join k U V)

theorem InsertionTree.deriv (h : InsertionTree U) : DerivBlock U := by
  induction h with
  | leaf h => exact digit_derivative (leaf_digit h)
  | @self U n _ i =>
    exact .mk (ps:=[U]) (.inl (.inl (.inr (.inr ⟨U,rfl,n,rfl⟩)))) (RoadCrossRoot.NOrdE.one_mem i)
  | @up U n _ i =>
    exact .mk (ps:=[U]) (.inr (.inr ⟨U,rfl,decide_eq_true n,rfl⟩)) (RoadCrossRoot.NOrdE.one_mem i)
  | @put k U V a _ _ i j =>
    have m := RoadCrossRoot.NOrdE.two_mem i j
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by have := a.1; omega) with rfl|rfl|rfl
    · exact .mk (ps:=[U,V]) (.inl (.inl (.inl (.inr ⟨U,V,rfl,layer_mul⟩)))) m
    · exact .mk (ps:=[U,V]) (.inl (.inl (.inr (.inl ⟨U,V,rfl,a.2.1,rfl⟩)))) m
    · by_cases h : V = []
      · subst V
        have e : join 2 U [] = Product.advance U := by
          simp [join,substitute,Product.placed,relabel,advance_step]
        exact .mk (ps:=[U]) (.inr (.inl (.inl ⟨U,rfl,decide_eq_true a.2.1,e⟩))) (RoadCrossRoot.NOrdE.one_mem i)
      exact .mk (ps:=[U,V]) (.inr (.inl (.inr ⟨U,V,rfl,a.2.1,h,rfl⟩))) m

theorem parts (k : ℕ) (U V : Pat) :
    (join k U V).take U.length = U ∧ piece k U.length (join k U V) = V := by
  unfold join piece
  by_cases h : k < 2
  · rw [if_pos h,if_pos h]; exact lay_parts ..
  · rw [if_neg h,if_neg h]; exact substitute_parts ..

theorem parts_lt (h : fit k U V) :
    U.length < (join k U V).length ∧ V.length < (join k U V).length := by
  have l := List.length_pos_iff.mpr h.2.1
  unfold join
  split
  next e =>
    have t := List.length_pos_iff.mpr (h.2.2.resolve_right (by omega))
    simp only [layer,relabel,List.length_append,List.length_map]
    omega
  next =>
    simp only [substitute,Product.placed,epsStep,relabel,List.length_append,List.length_map,
      List.length_cons,List.length_nil]
    omega

def priorRaise (U : Pat) := U.take (U.length-4)

@[rcomp] theorem c_priorRaise : Computable priorRaise := by unfold priorRaise; comp

def readTree : ℕ → Pat → Bool
  | 0, _ => false
  | n+1, U => Wide.leafAB U ||
    (decide (U.dropLast ≠ [] ∧ U = ready U.dropLast) && readTree n U.dropLast) ||
    ((List.range U.length).any fun i => (List.range 3).any fun k =>
      decide (fit k (U.take i) (piece k i U) ∧ U = join k (U.take i) (piece k i U)) &&
      readTree n (U.take i) && readTree n (piece k i U)) ||
    (decide (priorRaise U ≠ [] ∧ U = raise (priorRaise U)) && readTree n (priorRaise U))

@[rcomp] theorem c_leafAB : Computable fun U : Pat => Wide.leafAB U := by
  have c : Computable fun U : Pat => (leafCB U || (rdP U).isSome) := by comp
  exact c.of_eq fun U => (leafAB_plain U).symm

@[rcomp] theorem c_readTree : Computable fun p : ℕ × Pat => readTree p.1 p.2 := by
  comp_rec fun p => p.1


theorem readTree_sound (t : readTree n U = true) : InsertionTree U := by
  induction n generalizing U with
  | zero => cases t
  | succ n ih =>
    rw [readTree,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true] at t
    rcases t with ((a|b)|c)|e
    · exact .leaf (Wide.leafAB_iff.mp a)
    · obtain ⟨d,h⟩ := Bool.and_eq_true_iff.mp b
      obtain ⟨l,e⟩ := of_decide_eq_true d
      exact e.symm ▸ InsertionTree.self l (ih h)
    · obtain ⟨i,_,h⟩ := List.any_eq_true.mp c
      obtain ⟨k,_,h⟩ := List.any_eq_true.mp h
      obtain ⟨q,h₂⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨p,h₁⟩ := Bool.and_eq_true_iff.mp q
      obtain ⟨f,e⟩ := of_decide_eq_true p
      exact e.symm ▸ InsertionTree.put f (ih h₁) (ih h₂)
    · obtain ⟨d,h⟩ := Bool.and_eq_true_iff.mp e
      obtain ⟨l,e⟩ := of_decide_eq_true d
      exact e.symm ▸ InsertionTree.up l (ih h)

theorem InsertionTree.read (h : InsertionTree U) (l : U.length < n) : readTree n U = true := by
  induction h generalizing n with
  | @leaf U h =>
    cases n with
    | zero => omega
    | succ n => rw [readTree,Wide.leafAB_iff.mpr h]; rfl
  | @self U u _ i =>
    cases n with
    | zero => omega
    | succ n =>
      have a : (ready U).length = U.length + 1 := by simp [RoadCrossRoot.Calc.ready]
      rw [readTree,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true]
      left
      exact .inl (.inr (by rw [show (ready U).dropLast = U by simp [RoadCrossRoot.Calc.ready],
        decide_eq_true (show U ≠ [] ∧ ready U = ready U from ⟨u,rfl⟩),i (n:=n) (by omega)]; rfl))
  | @up U u _ i =>
    cases n with
    | zero => omega
    | succ n =>
      have e : (raise U).length = U.length+4 := by simp [raise,upgrade_len,epsStep]
      have d : priorRaise (raise U) = U := by rw [priorRaise,e,Nat.add_sub_cancel,raise,List.take_left]
      rw [readTree,Bool.or_eq_true]
      right
      rw [d,decide_eq_true (show U ≠ [] ∧ raise U = raise U from ⟨u,rfl⟩),i (n:=n) (by omega)]
      rfl
  | @put k U V h _ _ i j =>
    cases n with
    | zero => omega
    | succ n =>
      have q := parts_lt h
      have m : k < 3 := Nat.lt_succ_of_le h.1
      rw [readTree,Bool.or_eq_true,Bool.or_eq_true]
      left
      refine .inr (List.any_eq_true.mpr ⟨U.length,List.mem_range.mpr q.1,
        List.any_eq_true.mpr ⟨k,List.mem_range.mpr m,?_⟩⟩)
      obtain ⟨a,b⟩ := parts k U V
      rw [a,b,decide_eq_true (show fit k U V ∧ join k U V = join k U V from ⟨h,rfl⟩),
        i (n:=n) (by omega),j (n:=n) (by omega)]
      rfl


def TreeTape (P : Pat) := ∃ U, P = stem ++ U ∧ InsertionTree U

def treeTest (P : Pat) : Bool :=
  decide (P = stem ++ P.drop 3) && readTree (P.length+1) (P.drop 3)

theorem treeTest_comp : Computable treeTest := by unfold treeTest; comp

theorem treeTest_iff : treeTest P = true ↔ TreeTape P := by
  constructor
  · intro e
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp e
    exact ⟨_,of_decide_eq_true h,readTree_sound t⟩
  · rintro ⟨U,rfl,h⟩
    have d : (stem ++ U).drop 3 = U := rfl
    rw [treeTest,d,decide_eq_true rfl,h.read (by rw [List.length_append]; omega)]
    rfl

theorem names_tree : RoadCrossRoot.Open.Names TreeTape := by
  obtain ⟨f,c,a⟩ := derivative_right.names
  refine ⟨f,c,?_⟩
  rintro _ x ⟨U,rfl,h⟩ v r l
  exact a _ _ (.extra v (.inr ⟨U,rfl,h.deriv⟩)) v r l

def Residual (P : Pat) : Prop := Prime P ∧ ¬ Tail.OrdG P ∧ ¬ TreeTape P

theorem main_iff_residual :
    RoadCrossRoot.Open.MainQuestion ↔ RoadCrossRoot.Open.Names Residual := by
  refine ⟨fun h => h.mono fun _ _ => trivial,fun h => main_iff_prime_names.mpr ?_⟩
  have test : ∃ t : Pat →. Bool, Partrec t ∧
      (∀ P, Valid P → RawMacroLeaves.Ranked P → (t P).Dom) ∧
      ∀ P, ∀ b ∈ t P, b = true ↔ TreeTape P := by
    exact ⟨fun P => Part.some (treeTest P), treeTest_comp.partrec, fun _ _ _ => trivial,
      fun P _ m => (Part.mem_some_iff.mp m).symm ▸ treeTest_iff⟩
  exact (GeminiCrossRootNamesBridge.names_union_of_test test names_tree h).mono
    fun P k => or_iff_not_imp_left.mpr fun m => ⟨k.1,k.2,m⟩

theorem residual_strict : ∃ P, Prime P ∧ ¬ Tail.OrdG P ∧ ¬ Residual P ∧
    HasRankRaw P (ε_ (ε_ (0:O))) ∧ ε_ (ε_ (0:O)) < height εF := by
  have t : TreeTape testPrime := ⟨_,rfl,InsertionTree.put (k:=2)
    (by decide : fit 2 atomRows (Product.advance atomRows))
    (.leaf (.inl (.asm atom_asm))) (.leaf (.inl (.asm first_asm)))⟩
  exact ⟨_,testPrime_prime,testPrime_out,fun h => h.2.2 t,testPrime_block.rank,testPrime_low⟩

open Nat.Partrec (Code)

/-- The residual step may call the naming algorithm on any strict literal descendant. -/
def ResidualRule : Prop :=
  ∃ F : Code × Pat →. CutAddr, Partrec F ∧ ∀ P x c, Residual P →
    HasRankRaw P x → x < height εF → Subroutine c P → ∃ i ∈ F (c,P), Nm i x

theorem main_iff_residual_rule : RoadCrossRoot.Open.MainQuestion ↔ ResidualRule := by
  refine ⟨?_,fun h => main_iff_prime_rule.mpr ?_⟩
  · rintro ⟨f,c,s⟩
    exact ⟨fun p => f p.2,c.comp Computable.snd,fun P x _ k r l _ => s P x trivial k.1.valid r l⟩
  obtain ⟨F,c,s⟩ := h
  obtain ⟨f,g,t⟩ := names_tree
  refine ⟨fun p => cond (treeTest p.2) (f p.2) (F p),
    Partrec.cond (treeTest_comp.comp .snd) (g.comp Computable.snd) c,?_⟩
  intro P x a k ng r l d
  cases e : treeTest P with
  | true => simpa only [e,cond_true] using t P x (treeTest_iff.mp e) k.valid r l
  | false =>
    have u : ¬ TreeTape P := fun w => Bool.false_ne_true (e.symm.trans (treeTest_iff.mpr w))
    simpa only [e,cond_false] using s P x a ⟨k,ng,u⟩ r l d

end LogicUnity.CrossRepo.CodexCrossRoot

