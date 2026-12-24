import LogicUnity.CrossRepo.RoadMixedLeastSix
import LogicUnity.CrossRepo.RoadCrossRootBasesRun
/-! read-4, second part: the shortest Mixed tape and its charts in my own words, derived from `RoadMixedLeastSix`. -/
namespace LogicUnity.CrossRepo.RoadMixedLeastSix.Read4
open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction RealizeTapeRecognition RealizeTapePointwise RoadMixedMinima
open AppDyadicCritical (Leveled)
open BOPath.Above.Product PointerCover.Stack

local notation "tw" => RealizeTapePointwise.tower
/-- The eight rows, written out. -/
def eight : Pat := [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3)]
theorem eight_eq : BOGainLimit.gainLimit = eight := by decide

/-- **The list, in my words**: over every base, each term gives a tape with at least 8 rows, and exactly the tape `eight` has 8; any other has at least 22 rows and the rows of a base step more. The quantifier is over Mixed terms, not over all valid tapes. -/
theorem list {T : ℕ → Pat} (g : Segment T) (p : Mixed) :
    8 ≤ (p.tape T).length ∧ ((p.tape T).length = 8 ↔ p.tape T = eight) ∧ (p.tape T ≠ eight → (T 5).length+22 ≤ (p.tape T).length) := by
  have h := next_rows g p
  rw [eight_eq] at h
  have e : eight.length = 8 := rfl
  by_cases c : p.tape T = eight
  · rw [c]; exact ⟨le_rfl,⟨fun _ => rfl,fun _ => rfl⟩,fun n => (n rfl).elim⟩
  · have := h c
    exact ⟨by omega,⟨fun l => by omega,fun l => (c l).elim⟩,fun _ => this⟩
/-- Over the base ε a base step has two rows, so 24. -/
example : (BOPath.Above.Product.epsStep 5).length+22 = 24 := rfl
/-- Among all valid tapes the seed is not the only one with at most 8 rows. -/
example : Valid (stem : Pat) ∧ (stem : Pat) ≠ eight := ⟨valid_iff_syntax.mpr (by decide),by decide⟩

/-- v: least t for which, at some height N of the tables, one word has critical index 4 and sends 4 to 256 and 256 to t. -/
def IsV (v : ℕ) : Prop := IsLeast {t | ∃ N w, 4 < N ∧ 256 < N ∧ t < N ∧ sigN N w = 4 ∧ actN N w 4 = 256 ∧ actN N w 256 = t} v
theorem word_iff (t : ℕ) : (∃ N w, 4 < N ∧ 256 < N ∧ t < N ∧ sigN N w = 4 ∧ actN N w 4 = 256 ∧ actN N w 256 = t) ↔ Triple 4 256 t := by
  constructor
  · rintro ⟨N,w,a,b,c,h⟩; exact (triple_iff a b c).mpr ⟨w,h⟩
  · intro h
    obtain ⟨w,k⟩ := (triple_iff (N:=t+257) (by omega) (by omega) (by omega)).mp h
    exact ⟨_,w,by omega,by omega,by omega,k⟩
theorem v_exists (H : Leveled) : ∃ v, IsV v := by
  classical
  have e := triple_exists H
  exact ⟨Nat.find e,(word_iff _).mpr (Nat.find_spec e),fun t h => Nat.find_min' e ((word_iff t).mp h)⟩
/-- No hypothesis: a lower bound for v, if there is a v. -/
theorem v_big {v : ℕ} (h : IsV v) : 2^(2^2059) ≤ v := four_far RoadStem256.triple_two_four ((word_iff v).mp h.1)

/-- **What is proved about a least chart**: IF there is one, it begins 0,1,2,4,256,v. -/
theorem begins (H : Leveled) {v : ℕ} (hv : IsV v) {ys : List ℕ} (l : Least eight ys) : ys.take 6 = [0,1,2,4,256,v] := by
  rw [← eight_eq] at l
  obtain ⟨u,e,a,m,-,-⟩ := gain_six H l
  have : u = v := le_antisymm (m v ((word_iff v).mp hv.1)) (hv.2 ((word_iff u).mpr a))
  rw [e,this]
/-- So one chart with a smaller sixth address would refute a least chart. That there is none is not proved. -/
theorem refute (H : Leveled) {v : ℕ} (hv : IsV v) {zs : List ℕ} (a : Admitted eight zs) (s : RealizeTapeRecognition.read zs 5 < v) : ¬ ∃ ys, Least eight ys := by
  rintro ⟨ys,l⟩
  have b := begins H hv l
  rw [← eight_eq] at l a
  obtain ⟨u,e,-,-,-,m⟩ := gain_six H l
  rw [e] at b
  have e : v = u := by simpa using b.symm
  exact absurd (m zs a) (not_le.mpr (e ▸ s))

/-- **The correction**: the seventh number of every chart is at least tw (C2 16), where tw n = 2^(2^n); that of `floorChart` is tw (C2 8), which is smaller. -/
theorem seventh {zs : List ℕ} (a : Admitted eight zs) : tw (C2 16) ≤ RealizeTapeRecognition.read zs 6 := by
  have len : zs.length = 10 := a.length
  rw [← eight_eq] at a
  rcases zs with _|⟨y0,_|⟨y1,_|⟨y2,_|⟨y3,_|⟨y4,_|⟨y5,_|⟨y6,_|⟨y7,_|⟨y8,_|⟨y9,_|⟨y10,ys⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  have k := (Nat.le_add_left _ _).trans (gain_seven a)
  simpa only [RealizeTapeRecognition.read,List.getD_cons_succ,List.getD_cons_zero] using k
theorem floor_first : tw (C2 0) = 2 ∧ tw (C2 (2^0)) = 4 ∧ tw (C2 (2^1)) = 256 ∧ C2 (2^2) = 2059 := by decide
theorem floor_seventh : RealizeTapeRecognition.read floorChart 6 = tw (C2 (2^3)) := by simp only [RealizeTapeRecognition.read,floorChart,List.getD_cons_succ,List.getD_cons_zero]
theorem smaller : C2 (2^3) < C2 16 := (strictMono_nat_of_lt_succ fun n => Nat.lt_add_of_pos_right (Nat.two_pow_pos _) : StrictMono C2) (by norm_num)
theorem correction : ¬ Admitted eight floorChart := by rw [← eight_eq]; exact floor_not_admitted
/-- The lower bound itself stays, and nothing here says whether a chart exists. -/
theorem still_below {zs : List ℕ} (a : Admitted eight zs) : List.Forall₂ (· ≤ ·) floorChart zs := by rw [← eight_eq] at a; exact gain_floor a
end LogicUnity.CrossRepo.RoadMixedLeastSix.Read4
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSix.Read4.list
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSix.Read4.begins
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSix.Read4.refute
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSix.Read4.seventh
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSix.Read4.correction
