import LogicUnity.TrackA.RawRank3
import LogicUnity.CrossRepo.RawStableCopy

namespace LogicUnity.CrossRepo.DotRankTransientMoveCopy

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawStableCopy
open U3

/-- Move the roots below q and start at the first address after P.
A genuine tail move uses q equal to the first tail row and P equal
to the old pattern followed by the six tail rows. -/
def moved (P : Pat) (q : ℕ) (x : U3) : Pat :=
  P ++ enc3 x q 0 0 (P.length + 1)

/-- The copied transient action is independent of every row of the
prefix. At a transient Top term the final rewrite occurs at least two
nodes deep, so the copied block begins after the whole prefix. -/
theorem copied_moved {x : U3} (TopX : Top x) (StepX : steps3 x ≠ 0)
    (P : Pat) (q : ℕ) (H : 2 ≤ P.length) :
    copied (moved P q x) = some (moved P q (M3 x)) := by
  cases TopX with
  | nil => exact absurd rfl StepX
  | @child init k hi hk =>
    cases hk with
    | nil => exact absurd rfl StepX
    | @child mid z hm hz =>
      let i := P.length + 1
      let a := i + size3 init
      let c := a + 1 + size3 mid
      let Y := P ++ enc3 init q 0 0 i ++ [nodeRow q a] ++ enc3 mid a q 0 (a+1)
      have E (z' : U3) : moved P q (.child init (.child mid z')) =
          (Y ++ [nodeRow a c]) ++ enc3 z' c a 0 (c+1) := by
        simp [moved, i,a,c,Y,enc3,List.append_assoc]
      have Ha : 3 ≤ a := by dsimp [a,i]; omega
      have Hc : a < c := by dsimp [c]; omega
      have Hlen : Y.length + 1 = c := by
        simp only [Y,c,a,i,List.length_append,List.length_singleton,length_enc3]
        omega
      have M : M3 (.child init (.child mid z)) = .child init (.child mid (M3 z)) := rfl
      rw [M,E z,E (M3 z)]
      exact (copied_enc3 z).1 hz StepX Y c a Hlen Ha Hc

/-- On a stable prefix, every completion in the original deterministic
M sweep is inert. The old rows use stability; the new rows use the
general N/C/T local completion proof, not a list of tested examples. -/
theorem M_moved {x : U3} (TopX : Top x) (StepX : steps3 x ≠ 0)
    (R : Pat) (q : ℕ) (Q : q < (base ++ R).length + 1) (S : Stable (base ++ R)) :
    M (moved (base ++ R) q x) = some (moved (base ++ R) q (M3 x)) := by
  have L : 2 ≤ (base ++ R).length := by simp [base]
  apply M_of_triv (copied_moved TopX StepX _ q L)
  intro r hr hs
  rw [moved,List.mem_append] at hr
  rcases hr with H | H
  · exact S _ r H hs
  have T := (triv_enc3 (M3 x)).1 ((ok_M3 x).1 TopX.ok) R [] q 0
    ((base ++ R).length + 1) rfl Q r H hs
  simpa only [moved,List.append_nil] using T

theorem case_moved {x : U3} (TopX : Top x) (StepX : steps3 x ≠ 0)
    (P : Pat) (q : ℕ) (H : 2 ≤ P.length) :
    Raw.case (moved P q x) = .M := by
  have CM := copied_moved TopX StepX P q H
  cases TopX with
  | nil => exact absurd rfl StepX
  | @child init k hi hk =>
    cases hk with
    | nil => exact absurd rfl StepX
    | @child mid z hm hz =>
      let i := P.length + 1
      let a := i + size3 init
      let c := a + 1 + size3 mid
      have Ha : a ≠ 0 := by dsimp [a,i]; omega
      have Hc : c ≠ 0 := by dsimp [c]; omega
      obtain ⟨X,s,l,E,N⟩ := (enc3_last_trans z).1 hz StepX c a (c+1) Hc Ha (by omega)
      have Whole : moved P q (.child init (.child mid z)) =
          (P ++ enc3 init q 0 0 i ++ [nodeRow q a] ++ enc3 mid a q 0 (a+1) ++
            [nodeRow a c] ++ X) ++ [(s,l)] := by
        simp [moved, i,a,c,enc3,List.append_assoc] at E ⊢
        rw [E]
      have Big : (moved P q (.child init (.child mid z))).length ≠ 2 := by
        simp only [moved,List.length_append,length_enc3,size3]
        omega
      rw [Raw.case,if_neg Big,CM,if_neg (by simp),kind,if_neg Big,Whole,List.getLast?_concat]
      simp [N]

#print axioms copied_moved
#print axioms M_moved
#print axioms case_moved
end LogicUnity.CrossRepo.DotRankTransientMoveCopy
