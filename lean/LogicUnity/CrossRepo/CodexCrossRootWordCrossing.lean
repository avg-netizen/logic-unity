import LogicUnity.CrossRepo.CodexCrossRootWordRule

/-!
# CROSS-ROOT. Crossings in the part left to name

A high pointer has target at least 5. The obstruction below permits
touching as well as interleaving intervals. Double closures do have a
rule, so the obstruction is necessary and is not claimed sufficient.
-/
namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy RawAffineTransient
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Calc.Gen
open RoadCrossRoot.Open RoadCrossRoot.More RoadCrossRoot.Comp
open RoadCrossRoot.NOrdE (ix ix_lt end_ix)
open RoadCrossRoot.Joint (Prime)
open RoadCrossRoot.Compose (advance_step)
open RoadCrossRoot.Plain.PlainArith (sum_program ord3 ord3_computable)
open StandIns
open RawMacroLeaves (Ranked)
open BOGainMultiplication (stub)
open Nat.Partrec (Code)
open scoped Ordinal

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P Q U V W D Z : Pat} {x y z a b d : O} {k m n p : ℕ} {T : ℕ → Pat}
    {F : O → O} {i j : CutAddr} {c : Code}

namespace Words
open RoadCrossRoot.Compose.Tm (unlayer lay_parts)
open Back (Pre)
open RoadCrossRoot.NOrdE (SC Tools SL OS OkL)
open OutsideFour (cat cap lap lim Lim sp)
variable {A B J X Y : Pat} {r s t : List (ℕ × Pat)} {g h : ℕ}

variable {a' : Row × ℕ}

def OpenRow (g j : ℕ) (a' : Row × ℕ) : Prop :=
  a' = stub j ∨ ∃ p, 3 ≤ p ∧ p < j ∧ (p ≤ 4 ∨ g ≤ p) ∧ a' = nodeRow p j

def OpenRows (g : ℕ) (V : Pat) : Prop :=
  ∀ X Y a, V = X++[a]++Y → OpenRow g (g+X.length) a

def Crossing (V : Pat) : Prop :=
  ∃ q p i j, nodeRow q i ∈ V ∧ nodeRow p j ∈ V ∧ 4 < q ∧ q < p ∧ p ≤ i ∧ i < j

theorem OpenRows.left (o : OpenRows g (U++V)) : OpenRows g U := by
  intro X Y a e
  exact o X (Y++V) a (by rw [e,List.append_assoc (X++[a])])

theorem nocross_left (o : ¬ Crossing (U++V)) : ¬ Crossing U := by
  rintro ⟨q,p,i,j,a,b,h⟩
  exact o ⟨q,p,i,j,List.mem_append_left _ a,List.mem_append_left _ b,h⟩

theorem nocross_right (o : ¬ Crossing (U++V)) : ¬ Crossing V := by
  rintro ⟨q,p,i,j,a,b,h⟩
  exact o ⟨q,p,i,j,List.mem_append_right _ a,List.mem_append_right _ b,h⟩

theorem cut_inside (o : OpenRows g (U++V))
    (nc : ¬ Crossing ((U++V)++[nodeRow (g+U.length) (g+(U++V).length)])) :
    OpenRows (g+U.length) V := by
  intro X Y a e
  have k := o (U++X) Y a (by simp only [e,List.append_assoc])
  rw [List.length_append,←Nat.add_assoc] at k
  rcases k with k|⟨q,h,l,w,rfl⟩
  · exact .inl k
  refine .inr ⟨q,h,l,?_,rfl⟩
  by_contra d
  have r : 4 < q ∧ q < g+U.length := by omega
  refine nc ⟨q,g+U.length,g+U.length+X.length,g+(U++V).length,
    ?_,?_,r.1,r.2,by omega,?_⟩
  · apply List.mem_append_left
    apply List.mem_append_right
    rw [e]; simp
  · simp
  rw [e,List.length_append,List.length_append,List.length_append,List.length_singleton]
  omega

theorem low_node (l : 4 < g) (h : p ≤ 1) :
    ReadsW g [nodeRow (3+p) g] [(p+1,atomRows)] := by
  have b := ReadsW.coef g p h (Back.Pre.of atom_block) (by decide)
  have e : relabel p (g-4) atomRows = [nodeRow (3+p) g] := by
    simp [relabel,atomRows,mapRow,nodeRow,jump,sh,
      Nat.min_eq_left (show p ≤ g-4 by omega),show 4+(g-4)=g by omega,
      show 5+(g-4)=g+1 by omega]
  rwa [e] at b

theorem word_concat (a : OpenRows g U → ¬ Crossing U → U ≠ [] → ∃ r, ReadsW g U r)
    (o : OpenRows g U) (n : ¬ Crossing U) (v : ReadsW (g+U.length) V s) :
    ∃ r, ReadsW g (U++V) r := by
  by_cases e : U = []
  · subst U; exact ⟨s,by simpa using v⟩
  obtain ⟨r,d⟩ := a o n e
  exact ⟨_,d.cat v⟩

theorem open_read (g : ℕ) (V : Pat) (h : 4 < g) (o : OpenRows g V)
    (n : ¬ Crossing V) (l : V ≠ []) : ∃ s, ReadsW g V s := by
  induction V using WellFounded.induction (measure List.length).wf generalizing g with
  | h V ih =>
    rcases List.eq_nil_or_concat V with rfl|⟨U,a,rfl⟩
    · exact (l rfl).elim
    rw [List.concat_eq_append] at o n ih ⊢
    have k := o U [] a (by simp)
    have b : U.length < (U++[a]).length := by simp
    have j := ih U b g h
    have d := o.left
    have z := nocross_left n
    rcases k with rfl|⟨p,p3,pj,p0,rfl⟩
    · exact word_concat j d z (.self _)
    rcases p0 with m|m
    · have r := low_node (g:=g+U.length) (by omega) (p:=p-3) (by omega)
      rw [show 3+(p-3)=p by omega] at r
      exact word_concat j d z r
    let A := U.take (p-g)
    let W := U.drop (p-g)
    have e : U = A++W := (List.take_append_drop _ _).symm
    have f : g+A.length = p := by simp only [A,List.length_take]; omega
    have w : 0 < W.length := by simp only [W,List.length_drop]; omega
    have ab : A.length < (U++[nodeRow p (g+U.length)]).length := by simp only [List.length_append,List.length_singleton]; omega
    have wb : W.length < (U++[nodeRow p (g+U.length)]).length := by simp only [W,List.length_drop,List.length_append,List.length_singleton]; omega
    have ia := ih A ab g h
    have iw := ih W wb (g+A.length) (by omega)
    rw [e] at d z n ⊢
    rw [←f] at n ⊢
    have t := cut_inside d n
    obtain ⟨r,rw⟩ := iw t (nocross_right z) (List.length_pos_iff.mp w)
    rw [List.append_assoc,List.length_append,←Nat.add_assoc]
    exact word_concat ia d.left (nocross_left z) rw.cap

end Words
end LogicUnity.CrossRepo.CodexCrossRoot
