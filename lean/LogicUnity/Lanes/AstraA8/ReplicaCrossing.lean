import LogicUnity.Lanes.AstraA8.PartialRepeat

/-! Reduce all partial repeats to non-affine crossings only. A repeat
or affine crossing starts a new test at a strictly smaller source. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}

def ActiveCross (p : ℕ) (H K V : Pat) (d : ℕ) (B : Pat) (t : R) :=
  Replica p H K V d ∧ InsertExit H K p d V B t ∧
  let q := mapRow (sh p d) t
  let W := placed K p d B
  3≤hd q ∧ hd q<cutLo q ∧ cutLo q<p ∧ K.length<cutHi q ∧
  Raw.case (W++[q])=.M ∧ ¬Affine (W++[q])

theorem Replica.exit (r : Replica p H K V d) (bad : ¬A (placed K p d V)) :
    ∃ B t, InsertExit H K p d V B t ∧ Failure (placed K p d B) (mapRow (sh p d) t) := by
  obtain ⟨lo,e,len,_,sub,s,a,sy⟩ := r
  have b : base<+:H++V := List.prefix_of_prefix_length_le s.1.starts sub
    (by change 2≤_;rw [List.length_append];omega)
  exact insert_exit ((List.prefix_append ..).trans sub) lo e len a
    (six_closed.pre s sub b) (acc_pre s.1 s.2.1 a b sub) sy bad

theorem Replica.active (r : Replica p H K V d) (bad : ¬A (placed K p d V)) :
    ∃ n L J D e B t, n≤p ∧ K<+:J ∧
      ActiveCross n L J D e B t ∧
      Below (placed K p d V) (placed J n e D) ∧
      Failure (placed J n e B) (mapRow (sh n e) t) := by
  induction p using Nat.strong_induction_on generalizing H K V d with
  | h p ih =>
    obtain ⟨B,t,exit,f⟩ := r.exit bad
    have low := exit.1.2.1
    have reach := exit.2.2.1
    let W := placed K p d B
    let q := mapRow (sh p d) t
    by_cases aff : hd q<3 ∨ Affine (W++[q])
    · obtain ⟨L,J,D,e,rep,pre,path,no⟩ := f.replica aff
      obtain ⟨n,H',K',V',d',B',t',l,sub,c,b,g⟩ := ih _ low rep no
      exact ⟨_,_,_,_,_,_,_,l.trans low.le,
        (List.prefix_append ..).trans (pre.trans sub),c,
        Below.chain reach (Below.chain path b),g⟩
    push Not at aff
    have hi := aff.1
    have eq : src q=cutLo q := if_neg (not_lt.mpr hi)
    have lt : hd q<cutLo q := by
      have le : hd q≤cutLo q := head_le_cut (rowAt_last f.six.1).increasing
        (rowAt_last f.six.1).step_fits
      refine lt_of_le_of_ne le ?_
      intro same
      apply aff.2
      apply (affine_snoc f.six.1).mpr
      exact ⟨hi.trans le,fun _ _ z _=>by change z<hd q ∨ cutLo q≤z;omega⟩
    have fit := bad_fit f.six.1 f.pre f.start f.fail hi
    exact ⟨p,H,K,V,d,B,t,le_rfl,List.prefix_refl _,
      ⟨r,exit,hi,lt,eq ▸ low,exit.1.2.2.1.resolve_left (not_lt.mpr hi),
        high_case f.six.1 hi fit,aff.2⟩,.self,f⟩

def CrossingTest (D : Pat → Prop) :=
  ∀ p H K V d B t, ActiveCross p H K V d B t →
    D (placed K p d V) →
    A (placed K p d B++[mapRow (sh p d) t])

theorem replicas_iff :
    CrossingTest (fun _=>True) ↔
    ∀ p H K V d, Replica p H K V d → A (placed K p d V) := by
  constructor
  · intro h p H K V d r
    by_contra bad
    obtain ⟨_,_,_,_,_,_,_,_,_,e,_,f⟩ := r.active bad
    exact f.fail (h _ _ _ _ _ _ _ e trivial)
  intro h p H K V d B t e _
  have s := e.1.2.2.2.2.2.2.2
  exact (below_rank s.1 s.2.1 (h _ _ _ _ _ e.1) e.2.1.2.2.1).2.2.1

theorem crossing_iff (P : Pat) :
    CrossingTest (Below P) ↔
    ∀ p H K V d, Replica p H K V d → Below P (placed K p d V) → A (placed K p d V) := by
  constructor
  · intro h p H K V d r b
    by_contra bad
    obtain ⟨_,_,_,_,_,_,_,_,_,e,j,f⟩ := r.active bad
    exact f.fail (h _ _ _ _ _ _ _ e (Below.chain b j))
  intro h p H K V d B t e b
  have s := e.1.2.2.2.2.2.2.2
  exact (below_rank s.1 s.2.1 (h _ _ _ _ _ e.1 b) e.2.1.2.2.1).2.2.1

#print axioms Replica.exit
#print axioms Replica.active
#print axioms replicas_iff
#print axioms crossing_iff
end LogicUnity.Lanes.AstraA8.Transform

