import LogicUnity.CrossRepo.ImageCoreCrossingMissingEndpoint

/-!
# A cofinal increasing sequence of replies with exact mixed signs
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

variable {Y B : ℕ → Ω}

/-- The witnesses here are independent of any signs at d.
Every initial candidate is beaten somewhere along the sequence,
including candidates at or beyond b. -/
structure ReplyMatrix (d p : Ω) (xs : List Ω) (l : ℕ) (x q b : Ω)
    (Y B : ℕ → Ω) : Prop where
  test : InteriorRequest reg d p xs l x q
  inside : b < q
  endpoint : Answer (BelowR Fact q) (xs ++ [q]) l [x] [b]
  absent : ¬Fact (extendPair xs l x b ++ [q]) (l+1)
  roofs : StrictMono Y
  levels : ∀ n, TestLoss reg q d (Y n)
  high : ∀ z < d, ∃ n, z < Y n
  replies : StrictMono B
  bounded : ∀ n, B n < b
  full : ∀ a < b, ∃ n, a < B n
  correct : ∀ n, Reply (Y n) xs l [x] [B n]
  first : ∀ n a, Reply (Y n) xs l [x] [a] → B n ≤ a
  signs : ∀ i j, Fact (extendPair xs l x (B i) ++ [Y j]) (l+1) ↔ j ≤ i
  loses : ∀ a, Reply q xs l [x] [a] →
    ∃ n, ¬Fact (extendPair xs l x a ++ [Y n]) (l+1)

theorem ReplyLimit.sequence (u : ReplyLimit d p xs l x q f b)
    (cd : (Set.Iio d).Countable) :
    ∃ Y : ℕ → Ω, StrictMono Y ∧ (∀ n, TestLoss reg q d (Y n)) ∧
      (∀ z < d, ∃ n, z < Y n) ∧ StrictMono (f ∘ Y) := by
  obtain ⟨g,eq⟩ := cd.exists_eq_range ⟨_,u.room⟩
  let Z := {y // TestLoss reg q d y}
  have step (n : ℕ) (y : Z) : ∃ z : Z, max (g n) y.1 < z.1 ∧ f y.1 < f z.1 := by
    have l : g n < d := (show g n ∈ Set.Iio d by rw [eq];exact Set.mem_range_self _)
    obtain ⟨z,k,h,m⟩ := u.visit reg (max_lt l y.2.2.1) (u.upper _ y.2.1.le y.2.2.1)
    exact ⟨⟨z,k⟩,h,m⟩
  choose advance t using step
  obtain ⟨w,i,_,_⟩ := u.visit reg u.room (u.floor p (List.mem_of_head? u.head))
  let W : ℕ → Z := Nat.rec (motive:=fun _ => Z) ⟨w,i⟩ advance
  have m (n : ℕ) : max (g n) (W n).1 < (W (n+1)).1 ∧ f (W n).1 < f (W (n+1)).1 := t n (W n)
  refine ⟨fun n => (W n).1,strictMono_nat_of_lt_succ
    (fun n => (max_lt_iff.mp (m n).1).2),fun n => (W n).2,?_,
    strictMono_nat_of_lt_succ (fun n => (m n).2)⟩
  intro z l
  obtain ⟨n,rfl⟩ := Set.mem_range.mp (eq ▸ (show z ∈ Set.Iio d from l) : z ∈ Set.range g)
  exact ⟨n+1,(max_lt_iff.mp (m n).1).1⟩

theorem ReplyLimit.matrix (u : ReplyLimit d p xs l x q f b)
    (cd : (Set.Iio d).Countable) (k : t < d) :
    ∃ r, t < r ∧ ∃ Y B, ReplyMatrix reg d p xs l x r b Y B := by
  obtain ⟨r,_,tr,i,m,h,e⟩ := u.missing reg k
  obtain ⟨Y,l,v,g,w⟩ := m.sequence reg cd
  refine ⟨r,tr,Y,f ∘ Y,m.interior reg m.cut m.above m.room,i,h,e _ le_rfl m.room,
    l,v,g,w,fun n => m.upper _ (v n).1.le (v n).2.1,?_,
    fun n => m.reply _ (v n).1.le (v n).2.1,fun n => m.minimal _ (v n).1.le (v n).2.1,
    fun j n => (m.record reg (v j).1.le (v j).2.1 (v n).1.le (v n).2.1).trans w.le_iff_le,?_⟩
  · intro a ab
    obtain ⟨z,j,_,zd,o⟩ := m.tail reg ab m.room
    obtain ⟨n,o'⟩ := g _ zd
    exact ⟨n,o.trans_le (m.increases reg j o'.le (v n).2.1)⟩
  intro a t
  obtain ⟨z,k,r⟩ := m.gone a
  obtain ⟨n,p⟩ := g z k
  exact ⟨n,fun c => r _ p (v n).2.1 ⟨answer_smaller m.toSingleEscape.len t.1
    (fun _ j => (m.reply_below m.cut m.above t _ j).trans (v n).1),c⟩⟩

#print axioms ReplyLimit.sequence
#print axioms ReplyLimit.matrix

end LogicUnity.CrossRepo.ImageCoreCofinalLift
