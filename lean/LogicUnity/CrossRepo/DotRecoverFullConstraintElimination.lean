import LogicUnity.CrossRepo.DotRecoverFullUnaryClosure
namespace LogicUnity.CrossRepo.DotRecoverFullConstraintElimination
open Function DotRecoverFullUnaryClosure
variable {α : Type*} [CompleteLinearOrder α]

/-- A finite system of monotone unary lower bounds. Every edge
from i to j demands x_j≥edge(i,j)(x_i); constants are frozen
lower bounds. Multiple requirements on one edge may be merged
by maximum. -/
structure Network (ι : Type) where
  bound : ι→α
  edge : ι→ι→α→α
  mono : ∀ i j,Monotone (edge i j)

namespace Network
variable {ι : Type} (G : Network ι (α:=α))

def Solves (x : ι→α) : Prop :=
  (∀ i,G.bound i≤x i) ∧ ∀ i j,G.edge i j (x i)≤x j

def extend (p : α) (y : ι→α) : Option ι→α
  | none => p
  | some i => y i

/-- Eliminate the distinguished variable none. Its self-loop is
absorbed in unary closure; the other paths through it become
two-edge composites with that closure in the middle. -/
noncomputable def eliminate (G : Network (Option ι) (α:=α)) : Network ι (α:=α) where
  bound i := max (G.bound (some i))
    (G.edge none (some i) (close (G.edge none none) (G.bound none)))
  edge i j x := max (G.edge (some i) (some j) x)
    (G.edge none (some j) (close (G.edge none none) (G.edge (some i) none x)))
  mono i j := (G.mono _ _).sup
    ((G.mono _ _).comp ((close_mono (G.mono none none)).comp (G.mono _ _)))

/-- Exact variable elimination, for arbitrary monotone maps on
a complete linear order. The eliminated coordinate may require
a genuinely transfinite least prefixed point, but no simultaneous
or multivariable fixed-point assumption survives. -/
theorem eliminate_iff [Fintype ι] [DecidableEq ι] (G : Network (Option ι) (α:=α)) (y : ι→α) :
    (∃ p,G.Solves (extend p y)) ↔ (eliminate G).Solves y := by
  classical
  constructor
  · rintro ⟨p,H⟩
    have P : G.edge none none p≤p := H.2 none none
    refine ⟨fun i=>max_le ?_ ?_,fun i j=>max_le ?_ ?_⟩
    · exact H.1 (some i)
    · exact ((G.mono none (some i)) (close_le (H.1 none) P)).trans (H.2 none (some i))
    · exact H.2 (some i) (some j)
    · exact ((G.mono none (some j)) (close_le (H.2 (some i) none) P)).trans (H.2 none (some j))
  · intro H
    let L := max (G.bound none) (Finset.univ.sup (fun i=>G.edge (some i) none (y i)))
    let p := close (G.edge none none) L
    have PL : L≤p := close_ge _ _
    have PF : G.edge none none p≤p := close_prefixed (G.mono none none) L
    refine ⟨p,?_ ,?_⟩
    · intro i
      cases i with
      | none => exact (le_max_left ..).trans PL
      | some i => exact (le_max_left ..).trans (H.1 i)
    · intro i j
      cases i with
      | none =>
        cases j with
        | none => exact PF
        | some j =>
          let f := G.edge none (some j) ∘ close (G.edge none none)
          have F : Monotone f := (G.mono _ _).comp (close_mono (G.mono _ _))
          apply (mono_max_sup_le f F (G.bound none) (y j) Finset.univ
            (fun i=>G.edge (some i) none (y i))).mpr
          exact ⟨(le_max_right ..).trans (H.1 j),fun i _=>(le_max_right ..).trans (H.2 i j)⟩
      | some i =>
        cases j with
        | none =>
          have K : G.edge (some i) none (y i)≤Finset.univ.sup (fun i=>G.edge (some i) none (y i)) :=
            Finset.le_sup (f:=fun j=>G.edge (some j) none (y j)) (Finset.mem_univ i)
          exact K.trans ((le_max_right ..).trans PL)
        | some j => exact (le_max_left ..).trans (H.2 i j)

end Network

/-- n additional variables and one distinguished retained
variable (the common roof / sink). -/
def Vars : ℕ→Type
  | 0 => Unit
  | n+1 => Option (Vars n)

instance varsFintype (n : ℕ) : Fintype (Vars n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n IH => exact inferInstanceAs (Fintype (Option (Vars n)))

instance varsDecidableEq (n : ℕ) : DecidableEq (Vars n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n IH => exact inferInstanceAs (DecidableEq (Option (Vars n)))

def sink : (n : ℕ)→Vars n
  | 0 => ()
  | n+1 => some (sink n)

/-- Scalar elimination result for the sink: a finite expression
in constants, maximum, composition and unary closure. -/
noncomputable def rootValue : (n : ℕ)→Network (Vars n) (α:=α)→α
  | 0,G => close (G.edge () ()) (G.bound ())
  | n+1,G => rootValue n G.eliminate

theorem rootValue_spec (n : ℕ) : ∀ G : Network (Vars n) (α:=α),∀ c,
    rootValue n G≤c ↔ ∃ x,G.Solves x ∧ x (sink n)≤c := by
  induction n with
  | zero =>
    intro G c
    constructor
    · intro L
      refine ⟨fun _=>rootValue 0 G,⟨fun i=>?_,fun i j=>?_⟩,L⟩
      · cases i;exact close_ge _ _
      · cases i;cases j;exact close_prefixed (G.mono () ()) _
    · rintro ⟨x,H,L⟩
      exact (close_le (H.1 ()) (H.2 () ())).trans L
  | succ n IH =>
    intro G c
    rw [rootValue,IH]
    constructor
    · rintro ⟨y,Y,L⟩
      obtain ⟨p,P⟩:=(Network.eliminate_iff G y).mpr Y
      exact ⟨Network.extend p y,P,L⟩
    · rintro ⟨x,X,L⟩
      let y : Vars n→α := fun i=>x (some i)
      have E : Network.extend (x none) y=x := by funext i;cases i<;>rfl
      have P : G.Solves (Network.extend (x none) y) := E.symm▸X
      exact ⟨y,(Network.eliminate_iff G y).mp ⟨x none,P⟩,L⟩

/-- A strict bound on the retained sink is exactly a strict
bound on the scalar elimination expression. -/
theorem rootValue_lt (n : ℕ) (G : Network (Vars n) (α:=α)) (c : α) :
    rootValue n G<c ↔ ∃ x,G.Solves x∧x (sink n)<c := by
  constructor
  · intro H
    obtain ⟨x,X,L⟩:=(rootValue_spec n G (rootValue n G)).mp le_rfl
    exact ⟨x,X,L.trans_lt H⟩
  · rintro ⟨x,X,L⟩
    exact ((rootValue_spec n G (x (sink n))).mpr ⟨x,X,le_rfl⟩).trans_lt L

#print axioms Network.eliminate_iff
#print axioms rootValue_spec
#print axioms rootValue_lt
end LogicUnity.CrossRepo.DotRecoverFullConstraintElimination
