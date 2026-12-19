import LogicUnity.CrossRepo.JointPinsPairSupport

/-!
# Ordered pairs of earlier values above each ground point

Two uses of diagonal intersection bound arbitrary families indexed by
an initial square. This permits well-founded selection in lexicographic
order. The values can all be required to lie in one given large set.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
namespace PairSlots
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ} {i n a b : ℕ}
variable {g : Ω → Ω → Ω → Ω} {t : ℕ → Ω}
local notation "s" => seed (M:=M)


theorem bounded_inter (M : NormalMeasure Ω) (z : Ω)
    (F : Set.Iio z → Set Ω) (h : ∀ i, F i ∈ M.U) :
    {x | ∀ i, x ∈ F i} ∈ M.U := by
  let G (a : Ω) := if l : a < z then F ⟨a,l⟩ else Set.univ
  have l : ∀ i, G i ∈ M.U := by
    intro i
    unfold G
    split
    · exact h _
    exact Filter.univ_mem
  apply Filter.mem_of_superset (M.U.inter_mem (M.tail z) (M.diag _ l))
  rintro x ⟨zx,k⟩ i
  have u := k i.val (i.property.trans zx)
  have l : i.val < z := i.property
  simpa only [G,dif_pos l] using u

abbrev Square (z : Ω) := Set.Iio z ×ₗ Set.Iio z

theorem square_inter (M : NormalMeasure Ω) (z : Ω)
    (F : Square z → Set Ω) (h : ∀ i, F i ∈ M.U) :
    {x | ∀ i, x ∈ F i} ∈ M.U := by
  have l := bounded_inter M z (fun a => {x | ∀ b, x ∈ F (toLex (a,b))})
    (fun a => bounded_inter M z (fun b => F (toLex (a,b))) (fun _ => h _))
  exact Filter.mem_of_superset l fun _ t i => t (ofLex i).1 (ofLex i).2

theorem select (M : NormalMeasure Ω) (z : Ω) {D : Set Ω} (h : D ∈ M.U)
    (i : Square z) (f : ∀ j : Square z, j < i → Ω) :
    ∃ r ∈ D, z < r ∧ ∀ j, ∀ l : j < i, f j l < r := by
  classical
  let F (j : Square z) := if l : j < i then Set.Ioi (f j l) else Set.univ
  have hF : ∀ j, F j ∈ M.U := by
    intro j
    unfold F
    split
    · exact M.tail _
    exact Filter.univ_mem
  obtain ⟨x,u,v⟩ := M.U.nonempty_of_mem (M.U.inter_mem h (M.U.inter_mem (M.tail z)
    (square_inter M z F hF)))
  refine ⟨x,u,v.1,fun j l => ?_⟩
  simpa only [F,dif_pos l,Set.mem_Ioi] using v.2 j

theorem layout (M : NormalMeasure Ω) {D : Set Ω} (h : D ∈ M.U) (z : Ω) :
    ∃ f : Square z → Ω, StrictMono f ∧ ∀ i, f i ∈ D ∧ z < f i := by
  let F (i : Square z) (f : ∀ j, j < i → Ω) := (select M z h i f).choose
  let w : WellFounded ((· < ·) : Square z → Square z → Prop) := wellFounded_lt
  let u : Square z → Ω := w.fix F
  have N (i) : u i = F i (fun j _ => u j) := w.fix_eq F i
  refine ⟨u,?_,?_⟩
  · intro i j l
    rw [N j]
    exact (select M z h j (fun t _ => u t)).choose_spec.2.2 _ l
  intro i
  have x := (select M z h i (fun t _ => u t)).choose_spec
  rw [N i]
  exact ⟨x.1,x.2.1⟩

structure Ground (g : Ω → Ω → Ω → Ω) (D : Set Ω) : Prop where
  mem : ∀ {z a b}, a < z → b < z → g z a b ∈ D
  high : ∀ {z a b}, a < z → b < z → z < g z a b
  lex : ∀ {z a b c d}, a < z → b < z → c < z → d < z →
    (a < c ∨ a = c ∧ b < d) → g z a b < g z c d

theorem ground (M : NormalMeasure Ω) {D : Set Ω} (h : D ∈ M.U) :
    ∃ g, Ground g D := by
  choose f r e using layout M h
  let g (z a b : Ω) := if l : a < z ∧ b < z then
    f z (toLex (⟨a,l.1⟩,⟨b,l.2⟩)) else z
  refine ⟨g,fun {z a b} u v => ?_, fun {z a b} u v => ?_,
    fun {z a b c d} u v m n l => ?_⟩
  · rw [show g z a b = f z (toLex (⟨a,u⟩,⟨b,v⟩)) from dif_pos ⟨u,v⟩]
    exact (e _ _).1
  · rw [show g z a b = f z (toLex (⟨a,u⟩,⟨b,v⟩)) from dif_pos ⟨u,v⟩]
    exact (e _ _).2
  unfold g
  rw [dif_pos (And.intro u v),dif_pos (And.intro m n)]
  apply r
  rw [Prod.Lex.lt_iff]
  rcases l with l|⟨rfl,l⟩
  · exact Or.inl l
  exact Or.inr ⟨rfl,l⟩

def ClosedAt (g : Ω → Ω → Ω → Ω) (w : Ω) :=
  ∀ z < w, ∀ a < w, ∀ b < w, g z a b < w

theorem closed_mem (M : NormalMeasure Ω) (g : Ω → Ω → Ω → Ω) :
    {w | ClosedAt g w} ∈ M.U :=
  M.diag (fun z => {w | ∀ a < w, ∀ b < w, g z a b < w})
    (fun z => M.diag (fun a => {w | ∀ b < w, g z a b < w})
      (fun a => M.diag (fun b => Set.Ioi (g z a b)) (fun _ => M.tail _)))


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.bounded_inter
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.square_inter
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.layout
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.ground
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.closed_mem
