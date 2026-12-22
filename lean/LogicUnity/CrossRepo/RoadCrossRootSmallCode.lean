import LogicUnity.CrossRepo.RoadCrossRootNamed
import LogicUnity.CrossRepo.PointerCoverCompare

/-!
# A computable language of small linked blocks

A code returns literal rows and an ordinal note for the exponent
of their rank. Every input has a valid meaning.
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
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}

abbrev SmallCode := Pat × NONote

def atomRows := [nodeRow 3 4]

def smallOne : SmallCode := ([],0)
def smallOmega : SmallCode := (atomRows,NONote.ofNat 1)
def smallMul (u v : SmallCode) : SmallCode := (product u.1 v.1, u.2+v.2)
def smallPow (u v : SmallCode) : SmallCode :=
  if u.1 = [] then smallOne else
    (layer 1 u.1 v.1,u.2 * PointerCover.Stack.pow v.2)
def smallDiag (u : SmallCode) : SmallCode :=
  if u.1 = [] then smallOne else
    (ready u.1,u.2 * PointerCover.Stack.pow u.2)

def smallJoin (tag : ℕ) (u v : SmallCode) : SmallCode :=
  match tag with
  | 0 => smallOmega
  | 1 => smallMul u v
  | 2 => smallPow u v
  | _ => smallDiag u

def smallRead : ℕ → ℕ → SmallCode
  | 0,_ => smallOne
  | _+1,0 => smallOne
  | f+1,c+1 => smallJoin c.unpair.1 (smallRead f c.unpair.2.unpair.1)
      (smallRead f c.unpair.2.unpair.2)

def smallAt (c : ℕ) := smallRead c.unpair.1 c.unpair.2

def Describes (c : SmallCode) := Block c.1 ((ω:O)^c.2.repr)

theorem one_desc : Describes smallOne := by
  change Block [] ((ω:O)^ (0:O))
  rw [opow_zero];exact Product.unit

theorem omega_desc : Describes smallOmega := by
  change Block atomRows ((ω:O)^ONote.repr (ONote.ofNat 1))
  rw [ONote.repr_ofNat,Nat.cast_one,opow_one]
  have h := Product.unit.first
  rw [one_mul] at h
  exact h

theorem Describes.join {u v : SmallCode} (p : Describes u) (q : Describes v) (tag : ℕ) :
    Describes (smallJoin tag u v) := by
  obtain _|_|_|t := tag
  · exact omega_desc
  · simp only [smallJoin,Describes,smallMul,NONote.repr_add,opow_add]
    exact Block.mul p q
  · by_cases h : u.1=[]
    · simpa only [smallJoin,smallPow,if_pos h] using one_desc
    simp only [smallJoin,smallPow,if_neg h,Describes,NONote.repr_mul,repr_pow,opow_mul]
    exact Block.opow p q (List.length_pos_iff.mpr h)
  · by_cases h : u.1=[]
    · simpa only [smallJoin,smallDiag,if_pos h] using one_desc
    simp only [smallJoin,smallDiag,if_neg h,Describes,NONote.repr_mul,repr_pow,opow_mul]
    exact Block.diagonal_rank p (List.length_pos_iff.mpr h)

theorem read_desc (f c : ℕ) : Describes (smallRead f c) := by
  induction f generalizing c with
  | zero => exact one_desc
  | succ f ih =>
    cases c with
    | zero => exact one_desc
    | succ c => exact (ih _).join (ih _) _

theorem small_desc (c : ℕ) : Describes (smallAt c) := read_desc ..

def Present (c : SmallCode) := ∃ f k, smallRead f k = c

theorem Present.atCode {c : SmallCode} (h : Present c) : ∃ i, smallAt i=c := by
  obtain ⟨f,k,e⟩ := h
  exact ⟨Nat.pair f k,by rw [smallAt,Nat.unpair_pair,e]⟩

theorem Present.up (f j k : ℕ) : ∃ t, smallRead (f+j) t = smallRead f k := by
  induction f generalizing k with
  | zero =>
    exact ⟨0,by simp only [zero_add];cases j <;>rfl⟩
  | succ f ih =>
    cases k with
    | zero => exact ⟨0,by rw [Nat.succ_add];rfl⟩
    | succ k =>
      obtain ⟨u,r⟩ := ih k.unpair.2.unpair.1
      obtain ⟨v,s⟩ := ih k.unpair.2.unpair.2
      exact ⟨Nat.pair k.unpair.1 (Nat.pair u v)+1,
        by rw [Nat.succ_add,smallRead,Nat.unpair_pair,Nat.unpair_pair,r,s];rfl⟩

theorem Present.join {u v : SmallCode} (p : Present u) (q : Present v) (tag : ℕ) :
    Present (smallJoin tag u v) := by
  obtain ⟨a,i,rfl⟩ := p
  obtain ⟨b,j,rfl⟩ := q
  obtain ⟨l,hl⟩ := Present.up a b i
  obtain ⟨r,hr⟩ := Present.up b a j
  rw [Nat.add_comm b a] at hr
  exact ⟨a+b+1,Nat.pair tag (Nat.pair l r)+1,
    by rw [smallRead,Nat.unpair_pair,Nat.unpair_pair,hl,hr]⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.one_desc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.omega_desc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Describes.join
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.read_desc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.small_desc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Present.atCode
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Present.up
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Present.join
