import LogicUnity.CrossRepo.JointPinsCardinalSingle

/-!
# Independence with a tuple of varying entries

The variables in two fixed lists of positions are taken from a tuple
and the other entries are parameters. Only the bounded portions of
the vectors enter the formulas and rows. Shattering at the iterate
along any curve gives arbitrary finite shattering on the ground.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

namespace Traces
namespace Tuple

def merge {X : Type u} (L : List ℕ) (a x : ℕ → X) (i : ℕ) :=
  if i ∈ L then a i else x i

def test {X : Type u} [LinearOrder X] [WellFoundedLT X] :
    Probe → (ℕ → X) → (ℕ → X) → (ℕ → X) → (ℕ → X) → Prop
  | .inl (φ,L), a, _, x, _ => Sat φ (merge L a x)
  | .inr (n,L,K), a, b, x, y => E n (merge L a x) (merge K b y)

def IP (Ω : Type u) [LinearOrder Ω] [WellFoundedLT Ω] : Prop :=
  ∃ P : Probe, ∀ n : ℕ, ∃ a b : Fin n → ℕ → Ω,
    ∀ w : Fin n → Bool, ∃ x y : ℕ → Ω,
      ∀ i, test P (a i) (b i) x y ↔ w i = true

theorem merge_val (L : List ℕ) (a x : ℕ → I) (t : ℕ → Ω) :
    FactLogic.vals (merge L a x) t =
      merge L (FactLogic.vals a t) (FactLogic.vals x t) := by
  funext i
  by_cases k : i ∈ L <;> simp only [FactLogic.vals,merge,k,if_false,if_true]

theorem test_ae (P : Probe) (a b x y : ℕ → I) :
    AE M {t | test P a b x y ↔ test P (FactLogic.vals a t) (FactLogic.vals b t)
      (FactLogic.vals x t) (FactLogic.vals y t)} := by
  rcases P with ⟨φ,L⟩|⟨n,L,K⟩
  · simpa only [fmTest,test,merge_val] using ae_fm φ (merge L a x)
  simpa only [rowTest,test,merge_val] using ae_row n (merge L a x) (merge K b y)

def family (P : Probe) (a b : Ω → ℕ → I) : Set (Set Ω) :=
  {S | ∃ x y : ℕ → I, S = {z | test P (a z) (b z) x y}}

theorem transfer {P : Probe} {a b : Ω → ℕ → I} {H : Set Ω}
    (m : H ∈ M.U) (d : Shatters (family P a b) H) : IP Ω := by
  classical
  refine ⟨P,fun n => ?_⟩
  obtain ⟨c⟩ := nonempty_of_normalMeasure M
  obtain ⟨L,e,k,l,_⟩ := M.exists_list m n c
  let v (i : Fin n) := L.getD i c
  have u (w : Fin n → Bool) :
      ∃ x y : ℕ → I, ∀ i, test P (a (v i)) (b (v i)) x y ↔ w i = true := by
    obtain ⟨S,⟨x,y,rfl⟩,t⟩ := d L k l (List.ofFn w) (by simp [e])
    refine ⟨x,y,fun i => ?_⟩
    let S := {z | test P (a z) (b z) x y}
    have g : bit S (v i) = w i := by
      have j : i.val < L.length := i.isLt.trans_eq e.symm
      have q := congrArg (fun R : List Bool => R.getD i false) t
      simpa [S,v,List.getD_eq_getElem?_getD,j,i.isLt] using q
    exact (bit_eq S _).symm.trans (by rw [g])
  choose x y z using u
  let W (p : (Fin n → Bool) × Fin n) :=
    {t | test P (a (v p.2)) (b (v p.2)) (x p.1) (y p.1) ↔
      test P (FactLogic.vals (a (v p.2)) t) (FactLogic.vals (b (v p.2)) t)
        (FactLogic.vals (x p.1) t) (FactLogic.vals (y p.1) t)}
  obtain ⟨t,r⟩ := (AE.list (M:=M) Finset.univ.toList W
    (fun _ _ => test_ae _ _ _ _ _)).nonempty
  exact ⟨fun i => FactLogic.vals (a (v i)) t,fun i => FactLogic.vals (b (v i)) t,
    fun w => ⟨FactLogic.vals (x w) t,FactLogic.vals (y w) t,fun i =>
      (Iff.symm (r (w,i) (by simp))).trans (z w i)⟩⟩

theorem homogeneous (P : Probe) (a b : Ω → ℕ → I) (h : ¬ IP Ω) :
    ∃ H ∈ M.U, Uniform M (family P a b) H := by
  obtain ⟨H,m,v⟩ := ramsey M (family P a b)
  exact ⟨H,m,v.resolve_left fun d => h (transfer m d)⟩

end Tuple
end Traces

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Tuple.test_ae
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Tuple.transfer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Tuple.homogeneous
