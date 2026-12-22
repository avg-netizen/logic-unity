import LogicUnity.CrossRepo.PointerCoverParseCost

/-!
# A minimum-depth source for the identical raw tape
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}
variable {s v : Events} {e : Event} {kids : Fin d → Mixed} {xs : List ℕ}
variable {B D : Pat} {S : ℕ → Pat} {G : K → K} {x y : K} {r : Ordering}
open Script
variable {a b c : Four}

theorem zero_rows (p : Mixed) (h : p.grade = 0) (T : ℕ → Pat) : p.rows T = factorRows := by
  induction p generalizing T with
  | seed => rfl
  | raise p ih =>
    simp only [Mixed.grade,Mixed.shape,Four.grade] at h
    apply ih _ (largeRows T)
    unfold Mixed.grade
    split_ifs at h <;> omega
  | move => simp [Mixed.grade,Mixed.shape,Four.grade] at h

def trim : Mixed → Mixed
  | .seed => .seed
  | .raise p =>
    let q := trim p
    if q.grade = 0 then .seed else .raise q
  | .move p q d kids w => .move (trim p) (trim q) d (fun i => trim (kids i)) w

theorem trim_efficient (p : Mixed) : Efficient (trim p).shape := by
  induction p with
  | seed => exact le_rfl
  | raise p h =>
    simp only [trim]
    split
    · exact le_rfl
    · exact raise_efficient (by assumption) h
  | move p q d kids w a b c => exact move_efficient a b c w

theorem trim_rows (p : Mixed) (T : ℕ → Pat) : (trim p).rows T = p.rows T := by
  induction p generalizing T with
  | seed => rfl
  | raise p h =>
    simp only [trim]
    split
    · rename_i v
      rw [Mixed.rows,Mixed.rows,← h (largeRows T),zero_rows _ v]
    exact h _
  | move p q d kids w a b c =>
    simp only [trim,Mixed.rows,a,b,c]

theorem trim_tape (p : Mixed) (T : ℕ → Pat) : (trim p).tape T = p.tape T :=
  congrArg (stem ++ ·) (trim_rows p T)

theorem trim_legal (a : p.legal) : (trim p).legal := by
  induction p with
  | seed => trivial
  | raise p h =>
    simp only [trim]
    split
    · trivial
    · exact h a
  | move p q d kids w x y z =>
    obtain ⟨b,c,l,v⟩ := a
    exact ⟨x b,y c,fun i => z i (l i),v⟩

theorem trim_cmp (a : p.legal) : (trim p).cmp p = .eq :=
  same_tape epsilon_jump epsilon_jump (trim_legal a) a (trim_tape p _)

theorem trim_depth (a : p.legal) : (trim p).depth = p.grade - 1 := by
  rw [← grade_eq (trim_cmp a)]
  exact le_antisymm (trim_efficient p) (cost_lower (trim p))

theorem minimal (a : p.legal) (h : p.cmp q = .eq) : (trim p).depth ≤ q.depth := by
  rw [trim_depth a,grade_eq h]
  exact cost_lower q

theorem attainable (a : p.legal) (n : ℕ) (T : ℕ → Pat) :
    p.grade ≤ n+1 ↔ ∃ q : Mixed, q.legal ∧ q.tape T = p.tape T ∧ q.depth ≤ n ∧
      q.cmp p = .eq := by
  constructor
  · intro h
    exact ⟨trim p,trim_legal a,trim_tape p T,by rw [trim_depth a];omega,trim_cmp a⟩
  rintro ⟨q,_,_,h,e⟩
  rw [← grade_eq e]
  have := cost_lower q
  omega

#print axioms trim_tape
#print axioms trim_legal
#print axioms trim_cmp
#print axioms trim_depth
#print axioms minimal
#print axioms attainable

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
