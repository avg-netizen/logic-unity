import LogicUnity.Lanes.AstraA6.OlderBlockStem

/-! Every replacement dictated by the mixed-block return strictly
reduces a finite ordinal word measure, regardless of the new copies. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification
open scoped Ordinal

noncomputable def pairWordMeasure : List ℕ→Ordinal.{0}
  | []=>0
  | r::w=>(ω:Ordinal.{0})^(r:Ordinal.{0})+pairWordMeasure w

theorem pairWordMeasure_append (a b : List ℕ) :
    pairWordMeasure (a++b)=pairWordMeasure a+pairWordMeasure b := by
  induction a with
  | nil=>simp [pairWordMeasure]
  | cons r a ih=>simp only [List.cons_append,pairWordMeasure,ih,add_assoc]

theorem pairWordMeasure_lt_band (r : ℕ) (w : List ℕ) (small : ∀ x∈w,x<r) :
    pairWordMeasure w<(ω:Ordinal.{0})^(r:Ordinal.{0}) := by
  induction w with
  | nil=>exact opow_pos _ omega0_pos
  | cons x xs ih=>
    have p : IsPrincipal (·+·) ((ω:Ordinal.{0})^(r:Ordinal.{0})) := isPrincipal_add_omega0_opow _
    have xp := (isNormal_opow one_lt_omega0).strictMono
      (show (x:Ordinal.{0})<(r:Ordinal.{0}) by exact_mod_cast small x (by simp))
    have sp := ih (fun y hy=>small y (List.mem_cons_of_mem _ hy))
    exact p xp sp

theorem pairWordMeasure_replacement_lt (w tail : List ℕ) (r : ℕ)
    (small : ∀ x∈tail,x<r) :
    pairWordMeasure (w++tail)<pairWordMeasure (w++[r]) := by
  rw [pairWordMeasure_append,pairWordMeasure_append]
  have R : pairWordMeasure [r]=(ω:Ordinal.{0})^(r:Ordinal.{0}) := by simp [pairWordMeasure]
  rw [R]
  exact (isNormal_add_right _).strictMono (pairWordMeasure_lt_band r tail small)

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.pairWordMeasure_replacement_lt
