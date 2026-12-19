import LogicUnity.CrossRepo.ImageCoreUniformNegatives

/-!
# Separating two sources of a gap between the least positive and signed cores

An internal loss concerns only the signs on the high points. All
tests involving any low point are allowed to be positive only.
If a gap persists without such a loss, a suitable low completion
request necessarily has escaping answers.
-/

namespace LogicUnity.CrossRepo.ImageCoreBlocks

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse ImageCorePosCollapseAndTruncation

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t z : Ω} {xs ys zs us : List Ω} {m n i j l : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}
local notation "P" => posStageOneI reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg


local notation "D" => leastPosCoreI reg

def Adds (G : Finset Ω) (f : Ω → Ω) :=
  ∃ xs l, (∀ x ∈ xs, x ∈ G) ∧ l+2 ≤ xs.length ∧ ShapedFacts.Shape xs l ∧
    ¬ Fact xs l ∧ Fact (xs.map f) l

def HighLoss (d : Ω) (F G : Finset Ω) :=
  (∀ x ∈ F, x < d) ∧ (∀ y ∈ G, d ≤ y) ∧
    ∀ f, PosCopy d (F ∪ G) f → (∀ x ∈ F ∪ G, f x < d) → Adds G f

theorem no_add_iff (k : PosCopy d F f) : ¬Adds F f ↔ Copy d F f := by
  constructor
  · intro h
    refine ⟨k.1,k.2.1,fun xs l m => ⟨k.2.2 _ _ m,?_⟩⟩
    intro e
    have a := (shape_map_iff_of_strictMonoOn k.1 m).mpr (fact_shape e)
    rcases lt_or_ge xs.length (l+2) with s|s
    · exact (fact_iff_shape_of_len_lt s).mpr a
    exact of_not_not fun v => h ⟨xs,l,m,s,a,v,e⟩
  rintro q ⟨xs,l,m,_,_,v,e⟩
  exact v ((q.2.2 _ _ m).mpr e)

theorem HighLoss.impossible (k : HighLoss d F G) (u : CoreI d) : False := by
  obtain ⟨f,v,w⟩ := u (F ∪ G)
  have g := copy_mono_subset v (Finset.subset_union_right (s₁:=F) (s₂:=G))
  exact (no_add_iff (posCopy_of_copy g)).mpr g (k.2.2 _ (posCopy_of_copy v) w)

theorem HighLoss.missing (v : PosCoreI d) (k : HighLoss d F G) :
    ∃ xs l, (∀ x ∈ xs, x ∈ G) ∧ l+2 ≤ xs.length ∧ ShapedFacts.Shape xs l ∧ ¬ Fact xs l := by
  obtain ⟨f,m,w⟩ := v (F ∪ G)
  obtain ⟨xs,l,g,r,t,b,_⟩ := k.2.2 _ m w
  exact ⟨xs,l,g,r,t,b⟩

theorem positive_type (low : ∀ x ∈ F, x < d) (k : PosCopy d G f)
    (s : F ⊆ G) (i : z ∈ G) :
    ∀ xs l, (∀ x ∈ xs, x ∈ F) → Fact (xs ++ [z]) l → Fact (xs ++ [f z]) l := by
  intro xs l v h
  have m : xs.map f = xs := (List.map_congr_left (g:=id)
    (fun _ j => k.2.1 _ (s (v _ j)) (low _ (v _ j)))).trans (List.map_id _)
  have b := k.2.2 (xs ++ [z]) l (by
    intro x j
    rcases List.mem_append.mp j with r|r
    · exact s (v _ r)
    rw [List.mem_singleton.mp r]
    exact i) h
  rwa [List.map_append,m,List.map_singleton] at b

theorem in_class_of_avoiding (h : ∀ F G : Finset Ω, ¬HighLoss D F G)
    (F G : Finset Ω) (low : ∀ x ∈ F, x < D) (high : ∀ y ∈ G, D ≤ y)
    (t : ∀ x ∈ F, ¬ EscapeAt D x) (b : Ω) (e : b < D) :
    ∃ g, Copy (botI reg) G g ∧
      ∀ y ∈ G, b < g y ∧ g y < D ∧ TerminalType F (g y) = TerminalType F D := by
  classical
  obtain ⟨r,s,z,w⟩ := no_escape_tail (leastPosCoreI_posCoreI reg) e low t
  let L := insert r F
  have l : ∀ y ∈ L, y < D := by
    intro y i
    exact (Finset.mem_insert.mp i).elim (fun j => j.trans_lt s) (low _)
  have m : ¬ ∀ f, PosCopy D (L ∪ G) f → (∀ x ∈ L ∪ G, f x < D) → Adds G f :=
    fun a => h L G ⟨l,high,a⟩
  push Not at m
  obtain ⟨g,k,i,a⟩ := m
  have u : G ⊆ L ∪ G := Finset.subset_union_right
  have f := (no_add_iff (ImageCorePosStageOne.posCopy_mono_subset k u)).mp a
  have j : r ∈ L ∪ G := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  refine ⟨g,⟨f.1,fun x o v => f.2.1 _ o (v.trans_le (botI_le reg _)),f.2.2⟩,?_⟩
  intro y o
  have d : r < g y := (k.2.1 _ j s).symm.trans_lt (k.1 _ j _ (u o) (s.trans_le (high _ o)))
  refine ⟨z.trans_lt d,i _ (u o),?_⟩
  funext xs n
  apply propext
  apply and_congr_right
  intro v
  refine ⟨w _ d (i _ (u o)) _ _ v,?_⟩
  have r' : F ⊆ L ∪ G := (Finset.subset_insert _ _).trans Finset.subset_union_left
  exact fun e' => positive_type low k r' (u o) _ _ v
    ((least_terminal reg (high _ o) (fun _ b => low _ (v _ b))).mpr e')

theorem signed_or_loss (u : ∀ x < D, ¬EscapeAt D x) :
    D < C ↔ ∃ F G, HighLoss D F G := by
  constructor
  · intro h
    by_contra! a
    exact h.ne ((least_eq_signed reg).mpr (fun F G l t =>
      in_class_of_avoiding reg a F G l t (fun _ i => u _ (l _ i))))
  rintro ⟨F,G,k⟩
  exact (leastPosCoreI_le_leastCoreI reg).lt_of_ne (fun t =>
    k.impossible (t.symm ▸ (leastCoreI_spec reg).2.2.1))

theorem signed_gap (h : D < C) :
    (∃ F G, HighLoss D F G) ∨
      ((∃ n, positive reg n = D) ∧ ∃ p < D, EscapeAt D p) := by
  by_cases t : ∀ p < D, ¬EscapeAt D p
  · exact .inl ((signed_or_loss reg t).mp h)
  push Not at t
  obtain ⟨p,v,g⟩ := t
  exact .inr ⟨escape_stabilizes reg v g,p,v,g⟩


end LogicUnity.CrossRepo.ImageCoreBlocks

#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.no_add_iff
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.HighLoss.impossible
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.HighLoss.missing
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.positive_type
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.in_class_of_avoiding
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.signed_or_loss
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.signed_gap
