import LogicUnity.CrossRepo.DotCrossRootJunkOrdinalCode
import LogicUnity.CrossRepo.DotCrossRootJunkClearCheck
import LogicUnity.CrossRepo.RoadCrossRootComposeREntry
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootJunkWord
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Walk
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Compose
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open scoped Ordinal

def noteFor (P : Pat) : Option NONote := (compileState P).map wordNote

theorem noteFor_sound {P : Pat} {n : NONote} (H : noteFor P=some n) :
    Valid P ∧ Clear P ∧ HasRankRaw P n.repr := by
  obtain ⟨w,E,rfl⟩:=Option.map_eq_some_iff.mp H
  obtain ⟨V,C,A,_⟩:=compileState_sound E
  have W := compileState_complete V C
  rw [E] at W
  obtain rfl:=Option.some.inj W
  exact ⟨V,C,rawNote_exact V C⟩

theorem noteFor_complete {P : Pat} (V : Valid P) (C : Clear P) : noteFor P=some (rawNote P) := by
  rw [noteFor,compileState_complete V C]
  rfl

theorem noteFor_domain (P : Pat) : (noteFor P).isSome=true↔Valid P∧Clear P := by
  constructor
  · intro H
    obtain ⟨n,E⟩:=Option.isSome_iff_exists.mp H
    exact ⟨(noteFor_sound E).1,(noteFor_sound E).2.1⟩
  · rintro ⟨V,C⟩;rw [noteFor_complete V C];rfl

def compareClear (P Q : Pat) : Option Ordering :=
  (noteFor P).bind fun a=>(noteFor Q).map fun b=>NONote.cmp a b

theorem compareClear_sound {P Q : Pat} {o : Ordering} {a b : O} (E : compareClear P Q=some o)
    (R : HasRankRaw P a) (S : HasRankRaw Q b) : o.Compares a b := by
  obtain ⟨m,H,E⟩:=Option.bind_eq_some_iff.mp E
  obtain ⟨n,J,rfl⟩:=Option.map_eq_some_iff.mp E
  obtain ⟨V,C,_⟩:=noteFor_sound H
  obtain ⟨W,D,_⟩:=noteFor_sound J
  rw [noteFor_complete V C] at H
  rw [noteFor_complete W D] at J
  obtain rfl:=Option.some.inj H
  obtain rfl:=Option.some.inj J
  exact rawNote_cmp V W C D R S

theorem compareClear_complete {P Q : Pat} (V : Valid P) (W : Valid Q) (C : Clear P) (D : Clear Q) :
    compareClear P Q=some (NONote.cmp (rawNote P) (rawNote Q)) := by rw [compareClear,noteFor_complete V C,noteFor_complete W D];rfl

def clearName (fuel : ℕ) (P : Pat) : Option CutAddr :=
  (noteFor P).bind fun n=>Tm.termName epsStep fuel (Tm.ofNote n.val)

theorem clearName_sound {P : Pat} {fuel : ℕ} {i : CutAddr} (H : clearName fuel P=some i) :
    Names P i := by
  obtain ⟨n,E,F⟩:=Option.bind_eq_some_iff.mp H
  obtain ⟨V,C,R⟩:=noteFor_sound E
  obtain ⟨N,A⟩:=Tm.ofNote_spec n.property
  have B : (Tm.ofNote n.val).val<powerLimit := by
    rw [A]
    exact small_limit (LogicUnity.CrossRepo.RnLowChains.note_repr_lt_epsilon n.val)
  have D := Tm.termName_sound epsilon_jump N B F
  rw [A] at D
  exact ⟨V,n.repr,R,D⟩

theorem clearName_halts {P : Pat} (V : Valid P) (C : Clear P) :
    ∃ N,∀ fuel,N≤fuel→(clearName fuel P).isSome=true := by
  obtain ⟨a,b⟩:=Tm.ofNote_spec (rawNote P).property
  have L : (Tm.ofNote (rawNote P).val).val<powerLimit := by
    rw [b]
    exact small_limit (wordNote_lt_epsilon (colorWord P))
  obtain ⟨N,H⟩:=Tm.termName_halts epsilon_jump a L
  refine ⟨N,fun f h=>?_⟩
  rw [clearName,noteFor_complete V C,Option.bind_some]
  exact H f h

theorem clearName_ev (P : Pat) : Ev fun f=>clearName f P :=
  .bind (.const _) fun _ n _=>termName_ev (Tm.ofNote n.val)

/-- Adds the full M-free class as an actual name-producing entry point,
without removing any prior case. -/
def nameClearOrR (fuel : ℕ) (P : Pat) : Option CutAddr :=
  (clearName fuel P).orElse fun _=>_root_.LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameR fuel P

theorem nameClearOrR_sound {P : Pat} {fuel : ℕ} {i : CutAddr} (H : nameClearOrR fuel P=some i) :
    ∃ x,HasRankRaw P x∧denotesE epsStep i x := by
  rcases Tm.orElse_cases H with H|H
  · exact (clearName_sound H).2
  · exact _root_.LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameR_sound H

theorem nameClearOrR_halts {P : Pat} (H : (Valid P∧Clear P) ∨ CompositeInput P ∨ AllW P) :
    ∃ N,∀ fuel,N≤fuel→(nameClearOrR fuel P).isSome=true := by
  rcases H with ⟨V,C⟩|D
  · obtain ⟨N,H⟩:=clearName_halts V C
    exact ⟨N,fun f h=>Tm.orElse_left (H f h)⟩
  · obtain ⟨N,H⟩:=_root_.LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameR_halts D
    exact ⟨N,fun f h=>Tm.orElse_right (H f h)⟩

#print axioms noteFor_domain
#print axioms compareClear_sound
#print axioms clearName_sound
#print axioms clearName_halts
#print axioms nameClearOrR_halts
end LogicUnity.CrossRepo.DotCrossRootJunkWord
