import LogicUnity.CrossRepo.DotCrossRootJunkCompactRank
import LogicUnity.CrossRepo.RoadCrossRootComposeREntry
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace LogicUnity.CrossRepo.DotCrossRootJunkWord
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawNodeProjection RawLiteralReach RawCallOrder
open _root_.LogicUnity.CrossRepo.DotCrossRootJunkCompactCore hiding blocks
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Walk
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product

/-- A finite check of the no-reference-to-junk condition. -/
def safeOK (w : Word) : Bool := w.all fun p=>if 3≤p then
  match w[p-3]? with
  | none => false
  | some q => q != 1
  else true

theorem safeOK_iff (w : Word) : safeOK w=true↔Safe w := by
  rw [safeOK,List.all_eq_true]
  constructor
  · intro H p M P
    have h:=H p M
    rw [if_pos P] at h
    cases E : w[p-3]? with
    | none => rw [E] at h;contradiction
    | some q => exact ⟨q,rfl,by simpa [E] using h⟩
  · intro H p M
    split
    · rename_i P
      obtain ⟨q,E,N⟩:=H p M P
      simp [E,N]
    · rfl

def readRow (r : Row×ℕ) : ℕ := if r.1.length=3 then 1 else RawPointerWords.pointer r

def read (P : Pat) : Word := (P.drop 2).map readRow

theorem readRow_tag (p n : ℕ) (P : p=0 ∨ p=1 ∨ 3≤p) : readRow (tag p n)=p := by
  rcases P with rfl|rfl|L
  · simp [tag,readRow,nodeRow,RawPointerWords.pointer,fromEnd]
  · rfl
  · rw [tag,if_neg (by omega),readRow,if_neg (by simp [nodeRow,show p≠0 by omega])]
    exact RawPointerWords.pointer_node (.inr L)

theorem read_tape {w : Word} (A : Allowed w) : read (tape w)=w := by
  have N : read (tape w)=(rows 3 w).map readRow := by simp [read,tape,base]
  rw [N]
  apply List.ext_getElem (by simp [rows_len])
  intro j H J
  rw [List.getElem_map,rows_entry J]
  exact readRow_tag _ _ ((A j J).elim .inl (fun h=>h.elim (fun j=>.inr (.inl j)) (fun H=>.inr (.inr H.1))))

/-- Computable recognition and erasure directly on raw rows, with no
semantic rank decision or externally supplied witness. -/
def normalize (P : Pat) : Option Pat :=
  let w := read P
  if OmegaLinedSeeds.patternSyntax P && (tape w == P) && safeOK w then some (tape (compact w)) else none

theorem normalize_sound {P Q : Pat} (H : normalize P=some Q) :
    Valid P ∧ Valid Q ∧ Pure Q ∧ ∀ a : O,HasRankRaw P a↔HasRankRaw Q a := by
  unfold normalize at H
  dsimp only at H
  split at H
  · rename_i E
    obtain ⟨X,F⟩:=(Bool.and_eq_true _ _).mp E
    obtain ⟨V,S⟩:=(Bool.and_eq_true _ _).mp X
    have P0 : tape (read P)=P := beq_iff_eq.mp S
    have P1 : Valid P := valid_iff_syntax.mpr V
    have A : Allowed (read P) := valid_iff.mp (P0.symm ▸ P1)
    have B := (safeOK_iff _).mp F
    obtain rfl := Option.some.inj H
    refine ⟨P1,valid_iff.mpr (compact_allowed A B),compact_pure A B,?_⟩
    intro a
    constructor
    · intro h
      exact (normalize_iff A B a).mp (P0.symm ▸ h)
    · intro h
      exact P0 ▸ (normalize_iff A B a).mpr h
  · contradiction

theorem normalize_complete {w : Word} (A : Allowed w) (S : Safe w) :
    normalize (tape w)=some (tape (compact w)) := by
  have V := valid_iff_syntax.mp (valid_iff.mpr A)
  simp [normalize,read_tape A,V,(safeOK_iff _).mpr S]

/-- Feed normalized raw input into the existing recursive composite/AllW
translator. This is an actual executable entry point; it makes no claim
that the earlier translator names every deletion-free pure word. -/
def nameJ (fuel : ℕ) (P : Pat) : Option CutAddr :=
  (normalize P).bind (_root_.LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameR fuel)

theorem nameJ_sound {P : Pat} {fuel : ℕ} {i : CutAddr} (H : nameJ fuel P=some i) :
    ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  obtain ⟨Q,E,F⟩:=Option.bind_eq_some_iff.mp H
  obtain ⟨_,_,_,K⟩:=normalize_sound E
  obtain ⟨x,R,D⟩:=_root_.LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameR_sound F
  exact ⟨x,(K x).mpr R,D⟩

theorem nameJ_halts {w : Word} (A : Allowed w) (S : Safe w)
    (H : CompositeInput (tape (compact w)) ∨ AllW (tape (compact w))) :
    ∃ N,∀ fuel,N≤fuel→(nameJ fuel (tape w)).isSome=true := by
  obtain ⟨N,F⟩:=_root_.LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameR_halts H
  refine ⟨N,fun fuel L=>?_⟩
  rw [nameJ,normalize_complete A S,Option.bind_some]
  exact F fuel L

#print axioms normalize_sound
#print axioms normalize_complete
#print axioms nameJ_sound
#print axioms nameJ_halts
end LogicUnity.CrossRepo.DotCrossRootJunkWord
