import LogicUnity.CrossRepo.CodexCrossRootEpsilon

/-!
# CROSS-ROOT. Arbitrary index substitutions over an arbitrary nonempty block

The left block need not have epsilon rank. The first step takes its rank x
to the next epsilon number. A nonempty digit block has rank at least omega,
so its contribution absorbs the first index, giving ε_(ix x + y).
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

variable {W : Pat}

noncomputable def fromAny (x : O) : O → O := pre x (fun t => ε_ (ix x + t))

theorem fromAny_adv (x : O) : Advances epsStep (fromAny x) := by
  have n : Order.IsNormal (fun t => ε_ (ix x + t)) :=
    epsilon_jump.normal.comp (isNormal_add_right (ix x))
  have l : x < ε_ (ix x + 0) := by rw [add_zero]; exact ix_lt _
  refine ⟨base_step.toSegment,pre_normal n l,?_⟩
  intro U a b h
  unfold fromAny at b ⊢
  rcases eq_or_ne a 0 with rfl|ne
  · rw [pre_zero] at b
    have q := b.jump (List.length_pos_iff.mp h)
    rw [advance_step,end_ix (omega_le b h)] at q
    rw [zero_add,show (1:O) = 1+0 from (add_zero _).symm,pre_add,add_zero]
    exact q
  obtain ⟨t,rfl⟩ := one_add_form ne
  rw [pre_add] at b
  rw [add_assoc,pre_add,← add_assoc]
  exact base_step.step b h

def substitute (U V : Pat) : Pat := U ++ Product.placed epsStep V (slot U)

theorem substitute_rank (u : Block U x) (n : U ≠ []) (v : Block V y) :
    Block (substitute U V) (ε_ (ix x + if V = [] then 0 else y)) := by
  have a := (fromAny_adv x).index v (U:=U) (a:=0)
    (by rwa [fromAny,pre_zero]) (List.length_pos_iff.mpr n)
  rw [fromAny,zero_add] at a
  by_cases h : V = []
  · subst V
    rw [hasRankRaw_unique v.rank Product.unit.rank,
      show (1:O) = 1+0 from (add_zero _).symm,pre_add] at a
    rw [if_pos rfl]
    exact a
  · rw [if_neg h]
    have d := pre_add x (fun t => ε_ (ix x+t)) y
    rw [one_add_of_omega0_le (omega_le v (List.length_pos_iff.mpr h))] at d
    rw [d] at a
    exact a


def indexPart (k : ℕ) (P : Pat) : Pat :=
  unlayer (slot (P.take k)-3) (k+2) (P.drop (k+2))

def cutIndex (q : ℕ × Pat) : Option (List Pat) :=
  let U := q.2.take q.1
  let V := indexPart q.1 q.2
  if U ≠ [] ∧ V ≠ [] ∧ q.2 = substitute U V then some [U,V] else none

@[rcomp] theorem c_substitute : Computable fun p : Pat × Pat => substitute p.1 p.2 := by
  unfold substitute
  comp

@[rcomp] theorem c_indexPart : Computable fun p : ℕ × Pat => indexPart p.1 p.2 := by
  unfold indexPart
  comp

theorem cutIndex_comp : Computable cutIndex := by
  unfold cutIndex
  comp

theorem substitute_parts (U V : Pat) :
    (substitute U V).take U.length = U ∧ indexPart U.length (substitute U V) = V := by
  have t : (substitute U V).take U.length = U := by simp [substitute]
  refine ⟨t,?_⟩
  rw [indexPart,t,substitute,place_at]
  have l : (U ++ epsStep (slot U)).length = U.length + 2 := by simp [epsStep]
  have q := (lay_parts (slot U - 3) (U ++ epsStep (slot U)) V).2
  rwa [l] at q

def Insert (W : Pat) (ps : List Pat) : Prop :=
  ∃ U V, ps = [U,V] ∧ U ≠ [] ∧ V ≠ [] ∧ W = substitute U V

theorem op_insert : OpOk BN Insert := by
  obtain ⟨J,c,h⟩ := arbitrary_jump
  refine .of_parts cutIndex_comp (two_names c) (fun k W ps bs e d => ?_) ?_
  · unfold cutIndex at e
    dsimp only at e
    split_ifs at e with z
    cases e
    obtain _|⟨⟨x,u,f⟩,_|⟨⟨y,v,g⟩,_|_⟩⟩ := d
    have r := substitute_rank u z.1 v
    rw [if_neg z.2.1,← z.2.2] at r
    exact ⟨_,r,h _ _ _ _ f g⟩
  · rintro _ _ ⟨U,V,rfl,h,g,rfl⟩
    obtain ⟨a,b⟩ := substitute_parts U V
    exact ⟨U.length,by unfold cutIndex; dsimp only; rw [a,b,if_pos ⟨h,g,rfl⟩]⟩

abbrev DigitBlock := BlkWith (fun W ps => RoadCrossRoot.NOrdE.JumpU W ps ∨ Insert W ps)
abbrev DigitClass := OrdOf DigitBlock
def Extended (P : Pat) := Tail.OrdG P ∨ DigitClass P

theorem digit_right : Right TN DigitClass :=
  names_with namesC ((RoadCrossRoot.NOrdE.op_jump nextP).or op_insert)

theorem names_extended : RoadCrossRoot.Open.Names Extended :=
  GeminiCrossRootNamesBridge.names_union_of_test ordG_test namesG digit_right.names

theorem compares_extended : GeminiCrossRootNamesBridge.ComparesOn Extended :=
  (GeminiCrossRootNamesBridge.names_iff_comparesOn
    (fun _ ⟨_,w⟩ => Or.inl (RoadCrossRoot.Joint.JointInput.path w))).mp names_extended


theorem leaf_digit (h : Wide.LeafA U) : DigitBlock U :=
  .mk (ps:=[]) (.inl (.inl (.inl (.inl ⟨rfl,h⟩)))) fun _ m => by cases m

theorem insert_digit (u : DigitBlock U) (v : DigitBlock V) (p : U ≠ []) (q : V ≠ []) :
    DigitBlock (substitute U V) :=
  .mk (ps:=[U,V]) (.inr (.inr ⟨U,V,rfl,p,q,rfl⟩)) (RoadCrossRoot.NOrdE.two_mem u v)

def testPrime : Pat := stem ++ substitute atomRows (Product.advance atomRows)

set_option maxHeartbeats 2800000 in
theorem testPrime_out : ¬ Tail.OrdG testPrime := Tail.noG (k:=11) (by decide +kernel)

theorem testPrime_block : Block (substitute atomRows (Product.advance atomRows)) (ε_ (ε_ (0:O))) := by
  have h := substitute_rank atom_block (by decide) firstEpsilon_block
  have e : ix (ω:O) = 0 :=
    le_antisymm (RoadCrossRoot.NOrdE.lt_iff.mp (omega0_lt_epsilon _)) zero_le
  rwa [e,if_neg (by decide),zero_add] at h

theorem testPrime_in : DigitClass testPrime :=
  .extra testPrime_block.root.valid (.inr ⟨_,rfl,insert_digit
    (leaf_digit (.inl (.asm atom_asm))) (leaf_digit (.inl (.asm first_asm))) (by decide) (by decide)⟩)

theorem testPrime_low : ε_ (ε_ (0:O)) < height εF :=
  Wide.height_index (Wide.height_index (omega0_pos.trans RoadCrossRoot.CtoA.om_low))

theorem testPrime_prime : Prime testPrime :=
  prime_of testPrime_block.root.valid testPrime_out (by decide) (by decide) (by decide)

theorem proper_on_prime : ∃ P, Prime P ∧ ¬ Tail.OrdG P ∧ DigitClass P ∧
    HasRankRaw P (ε_ (ε_ (0:O))) ∧ ε_ (ε_ (0:O)) < height εF :=
  ⟨testPrime,testPrime_prime,testPrime_out,testPrime_in,testPrime_block.rank,testPrime_low⟩

end LogicUnity.CrossRepo.CodexCrossRoot

