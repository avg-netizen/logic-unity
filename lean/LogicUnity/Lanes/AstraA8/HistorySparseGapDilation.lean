import LogicUnity.Lanes.AstraA8.HistorySparseNames

/-! A compressed sparse test may not extend to a
total increasing map in its original archive. Give
the receiving archive room, leave its base fixed,
and begin the unit-slope tail at the padded cut. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {Γ : List ℕ} {D : Pat} {i d b x y : ℕ} {f : ℕ→ℕ}

def stretchArchive (d b x : ℕ) : ℕ :=
  if x ≤ 2 then x else if x ≤ b then 2+d*(x-2) else 2+d*(b-2)+(x-b)

theorem stretchArchive_fix (h : x ≤ 2) : stretchArchive d b x=x := if_pos h

theorem stretchArchive_affine (hb : 3 ≤ b) (a : ℕ) :
    stretchArchive d b (b+a)=stretchArchive d b b+a := by
  by_cases az : a=0
  · simp [az]
  simp [stretchArchive,show ¬b+a ≤ 2 by omega,show ¬b+a ≤ b by omega,show ¬b ≤ 2 by omega]

theorem stretchArchive_strict (hd : 0 < d) (hb : 3 ≤ b) : StrictMono (stretchArchive d b) := by
  apply strictMono_nat_of_lt_succ
  intro x
  by_cases lo : x < 2
  · rw [stretchArchive_fix (by omega),stretchArchive_fix (by omega)]
    omega
  by_cases endHere : x < b
  · have atLeft : stretchArchive d b x=2+d*(x-2) := by
      by_cases eq : x=2
      · simp [eq,stretchArchive]
      simp [stretchArchive,show ¬x ≤ 2 by omega,show x ≤ b by omega]
    have atRight : stretchArchive d b (x+1)=2+d*(x+1-2) := by
      simp [stretchArchive,show ¬x+1 ≤ 2 by omega,show x+1 ≤ b by omega]
    rw [atLeft,atRight,show x+1-2=(x-2)+1 by omega,Nat.mul_add,Nat.mul_one]
    omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ x by omega)
  rw [show b+a+1=b+(a+1) by omega,stretchArchive_affine hb,stretchArchive_affine hb]
  omega

theorem stretchArchive_old_gap (high : 3 ≤ y) (before : y ≤ b) (xy : x < y) :
    stretchArchive d b x+d ≤ stretchArchive d b y := by
  have hb : 3 ≤ b := high.trans before
  have right : stretchArchive d b y=2+d*(y-2) := by simp [stretchArchive,show ¬y ≤ 2 by omega,before]
  by_cases lo : x ≤ 2
  · rw [stretchArchive_fix lo,right]
    have p := Nat.mul_le_mul_left d (show 1 ≤ y-2 by omega)
    rw [Nat.mul_one] at p
    omega
  have left : stretchArchive d b x=2+d*(x-2) := by simp [stretchArchive,lo,xy.le.trans before]
  rw [left,right]
  have p := Nat.mul_le_mul_left d (show (x-2)+1 ≤ y-2 by omega)
  rw [Nat.mul_add,Nat.mul_one] at p
  omega

/-- Stretch an actual sparse receiving world with
factor equal to the native cut. The resulting
supported action has a total affine-tail extension
regardless of how much unused native space was
compressed by the original test. -/
theorem SparseMove.dilates (move : SparseMove Γ i D f) :
    let g := stretchArchive i (f i)
    Move (f i) g ∧ ∃ h, Move i h ∧ ∀ x, Names Γ i D x → h x=g (f x) := by
  intro g
  have ib := move.nonshrinking
  have ii := move.positive
  have fbig : 3 ≤ f i := ii.trans ib
  have gm : Move (f i) g :=
    ⟨stretchArchive_strict (by omega) fbig,fun _=>stretchArchive_fix,stretchArchive_affine fbig⟩
  refine ⟨gm,?_⟩
  have small : ∀ x, x ≤ 2 → Names Γ i D x := fun _=>Or.inl
  have tail : ∀ x, i ≤ x → Names Γ i D x := fun _ x=>.inr (.inr (.inl x))
  have base : ∀ x ≤ 2,g (f x)=x := fun x low=>by rw [move.fix x low,gm.fix x low]
  have affine : ∀ a,g (f (i+a))=g (f i)+a := fun a=>by rw [move.tail,gm.add]
  apply (move_extension_iff (f:=g∘f) small tail base affine).mpr
  intro x nx y ny xy
  change g (f x)+(y-x)≤g (f y)
  rcases eq_or_lt_of_le xy with rfl|strict
  · simp
  by_cases lo : y ≤ 2
  · rw [base x (xy.trans lo),base y lo]
    omega
  have hiY : 3 ≤ f y := by
    have gap := move.lt (small 2 le_rfl) ny (by omega : 2 < y)
    rw [move.fix _ le_rfl] at gap
    omega
  by_cases yOld : y ≤ i
  · have top : f y ≤ f i := by
      rcases eq_or_lt_of_le yOld with rfl|low
      · exact le_rfl
      exact (move.lt ny (tail i le_rfl) low).le
    have gap := stretchArchive_old_gap (d:=i) hiY top (move.lt nx ny strict)
    change g (f x)+i ≤ g (f y) at gap
    omega
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le (show i ≤ y by omega)
  rw [e,affine]
  by_cases xNew : i ≤ x
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le xNew
    rw [affine]
    omega
  have gap := stretchArchive_old_gap (d:=i) fbig le_rfl (move.lt nx (tail i le_rfl) (by omega))
  change g (f x)+i ≤ g (f i) at gap
  omega

#print axioms stretchArchive_strict
#print axioms SparseMove.dilates
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
