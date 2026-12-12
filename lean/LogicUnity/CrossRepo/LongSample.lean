import LogicUnity.CrossRepo.LongPartner
import Proofs.N61.FiniteScaleAnchors

/-! Bounded signed diagrams for the canonical long partners. -/
namespace LogicUnity.CrossRepo

open Ordinal OriginalProblems.Patterns Proofs.N61 LogicUnity.Lanes.OpusA
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

/-- Retain the entire range of a forced sample when passing to a signed diagram. -/
private theorem forced_enumeration {S : Finset O} {n : ℕ} (H : Forces R n S) :
    ∃ f : Fin S.card → O, SignedMinimal R n true (signedDiagram R n true f) f ∧
      Set.range f = (S : Set O) := by
  let f : Fin S.card → O := S.orderEmbOfFin rfl
  have hf : StrictMono f := (S.orderEmbOfFin rfl).strictMono
  have ran : Set.range f = (S : Set O) := S.range_orderEmbOfFin rfl
  refine ⟨f,⟨⟨hf,fun _ => ran.symm ▸ H.1,rfl⟩,?_⟩,ran⟩
  intro q hq le
  let g := Function.extend f q (fun _ => (0 : O))
  have gf (i) : g (f i) = q i := hf.injective.extend_apply _ _ _
  have index {a : O} (ha : a ∈ S) : ∃ i, f i = a := show a ∈ Set.range f by rwa [ran]
  obtain ⟨row,aux⟩ := signedDiagram_exact.mp hq.2.2
  obtain ⟨zero,add⟩ := aux rfl
  have copy : AddCopy R n S g := by
    refine ⟨?_,?_,?_,?_⟩
    · intro a ha b hb ab
      obtain ⟨i,rfl⟩ := index ha
      obtain ⟨j,rfl⟩ := index hb
      rw [gf,gf]
      exact hq.1 (hf.lt_iff_lt.mp ab)
    · intro a ha
      obtain ⟨i,rfl⟩ := index ha
      rw [gf]
      exact (zero i).symm
    · intro a ha b hb c hc
      obtain ⟨i,rfl⟩ := index ha
      obtain ⟨j,rfl⟩ := index hb
      obtain ⟨l,rfl⟩ := index hc
      rw [gf,gf,gf]
      exact (add i j l).mpr
    · intro k hk a ha b hb
      obtain ⟨i,rfl⟩ := index ha
      obtain ⟨j,rfl⟩ := index hb
      rw [gf,gf]
      exact (row ⟨k,Nat.lt_succ_of_le hk⟩ i j).mpr
  exact le.antisymm (fun i => (H.2 g copy _ (S.orderEmbOfFin_mem rfl i)).trans_eq (gf i))

private theorem multiples (x : O) (k : ℕ) :
    (mulSample x {0} k).card ≤ k+2 ∧
    ∀ j : ℕ, j ≤ k+1 → x*(j:O) ∈ mulSample x {0} k := by
  induction k with
  | zero =>
    rw [mulSample]
    refine ⟨(Finset.card_insert_le _ _).trans (by simp),?_⟩
    intro j hj
    interval_cases j <;> simp
  | succ k ih =>
    refine ⟨(Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih.1 1),?_⟩
    intro j hj
    rcases eq_or_lt_of_le hj with rfl|lt
    · exact mulSample_last _ _ _
    · exact Finset.mem_insert_of_mem (ih.2 j (Nat.le_of_lt_succ lt))

/-- The base, partner, common endpoint and every partial sum appear together
in a single minimal signed diagram with at most k+5 coordinates. -/
theorem longMinimum_signedSample (hR : presents (· ≤ 1) true R) (k : ℕ) :
    let x := longMinimum (k+1)
    let y := x ^ (x ^ ((k+1:ℕ):O))
    let t := x * ((k+2:ℕ):O)
    ∃ m ≤ k+5, ∃ d : SignedDiagram 1 m, ∃ f : Fin m → O,
      SignedMinimal R 1 true d f ∧ x ∈ Set.range f ∧ y ∈ Set.range f ∧
      y+t ∈ Set.range f ∧ ∀ j : ℕ, j ≤ k+2 → x*(j:O) ∈ Set.range f := by
  intro x y t
  obtain ⟨⟨px,xy,rx,ry⟩,_,least⟩ := longMinimum_realization hR k
  have pt : 0 < t := mul_pos px (by exact_mod_cast (show 0 < k+2 by omega))
  have px' := principal_of_reach hR le_rfl rx (xy.trans_le le_self_add)
  have py := principal_of_reach hR le_rfl ry (lt_add_of_pos_right y pt)
  let M := mulSample x {0} (k+1)
  let S := insert (y+t) (insert y M)
  have inc : M ⊆ S := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have mx : x ∈ S := inc (mulSample_first _ _ _)
  have my : y ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have mt : t ∈ M := mulSample_last _ _ _
  have me : y+t ∈ S := Finset.mem_insert_self _ _
  have closed : AddClosed (M : Set O) :=
    mulSample_closed (addClosed_insert_principal (S:=∅) (by simp [AddClosed]) isPrincipal_zero) px' _
  have forced : Forces R 1 S := by
    refine ⟨addClosed_insert_sum (addClosed_insert_principal closed py)
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem mt),?_⟩
    intro g cp
    have mult := mulSample_copy (k+1) (cp.restrict inc)
    have endpoint : g y + g x*((k+2:ℕ):O) = g (y+t) := by
      rw [←mult (k+2) (by omega) le_rfl]
      exact cp.add _ my _ (inc mt) _ me rfl
    have a := cp.row 1 le_rfl _ mx _ me rx
    have b := cp.row 1 le_rfl _ my _ me ry
    rw [←endpoint] at a b
    have gx := pos_of_ne_zero (fun h => px.ne' ((cp.zero _ mx).mpr h))
    obtain ⟨lx,ly,le⟩ := least (g x) (g y) ⟨gx,cp.mono mx my xy,a,b⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact le.trans_eq endpoint
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact ly
    rcases mulSample_mem _ _ hz with hz|⟨j,rfl,pj,hj⟩
    · rw [Finset.mem_singleton.mp hz]
      exact zero_le
    · exact (mul_le_mul_left lx _).trans_eq (mult j pj hj).symm
  obtain ⟨f,hf,ran⟩ := forced_enumeration forced
  obtain ⟨size,all⟩ := multiples x (k+1)
  have card : S.card ≤ k+5 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right size 1)) 1)
  refine ⟨_,card,_,f,hf,?_⟩
  rw [ran]
  exact ⟨mx,my,me,fun j hj => inc (all j hj)⟩

end LogicUnity.CrossRepo
