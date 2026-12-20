import LogicUnity.CrossRepo.ImageCoreCofinalLiftWidthRanks

/-!
# Replacing the last possible offset by the rank of its vertex

Keep offsets through n unchanged and move the next offset to the
rank assigned to the containing block. If the earlier offsets are
already filled by all reaching heads, this changes a width test
that depends on the pair of vertices into a comparison of two
independent vertex weights.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


structure TopOffsets (G : Finset Ω) (i j : Ω → ℕ) (n : ℕ) : Prop where
  bound : ∀ x ∈ G, i x ≤ n+1
  fix : ∀ x ∈ G, i x ≤ n → j x = i x
  late : ∀ x ∈ G, n < i x → n < j x

def Filled (G : Finset Ω) (B : Ω → Ω) (i : Ω → ℕ) (n : ℕ) :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, B x = x → B y = y → B z = y →
    Desc x y → y < z → i z ≤ n → Fact [x,y,z] 1

variable {reg : Reg Ω} {w i j : Ω → ℕ} {B : Ω → Ω}

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem TopOffsets.small (h : TopOffsets G i j n) (u : x ∈ G) (v : j x ≤ n) :
    j x = i x := h.fix _ u (le_of_not_gt (fun e => v.not_gt (h.late _ u e)))

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem TopOffsets.zero (h : TopOffsets G i j n) (u : x ∈ G) : j x = 0 ↔ i x = 0 :=
  ⟨fun e => (h.small u (e.le.trans (Nat.zero_le _))).symm.trans e,
   fun e => (h.fix _ u (e.le.trans (Nat.zero_le _))).trans e⟩

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem TopOffsets.strict (h : TopOffsets G i j n) (u : x ∈ G) (v : y ∈ G) (l : i x < i y) :
    j x < j y := by
  have q := h.bound _ v
  rw [h.fix _ u (by omega)]
  rcases le_or_gt (i y) n with e|e
  · rwa [h.fix _ v e]
  exact (Nat.le_of_lt_succ (l.trans_le q)).trans_lt (h.late _ v e)

theorem FreeRuns.filled_one (s : FreeRuns reg G B i) (t : Generated reg d G)
    (sep : Separates d Set.univ) : Filled G B i 1 := by
  intro x u y v z l _ ey ez p r m
  have e := (s.run_eq _ l).symm
  rw [ez] at e
  have h : 0 < i z := (run_strict reg y).lt_iff_lt.mp (r.trans_eq e)
  rw [e,show i z = 1 by omega]
  exact (pin_of_blank sep (t.high _ u) p.1 (cov_step reg _) p.2
    ((t.blank v).mp ((s.base v).mpr ey))).at_succ (cov_step reg _)

theorem FreeRuns.top_table (s : FreeRuns reg G B i) (bound : ∀ z ∈ G, i z ≤ n+1)
    (fill : Filled G B i n) (k : NestedWidth reg (G.image B) n) :
    ∃ j w, TopOffsets G i j n ∧ RunTable G B j w := by
  obtain ⟨r,h⟩ := k.ranks
  let j z := if i z ≤ n then i z else r (B z)
  have pos (z) (l : z ∈ G) := h.pos _ (Finset.mem_image_of_mem B l)
  have adj : TopOffsets G i j n :=
    ⟨bound,fun _ _ l => if_pos l,fun z q l => (pos z q).trans_eq (show j z = r (B z) from if_neg l.not_ge).symm⟩
  refine ⟨j,fun x => r x - 1,adj,?_,?_⟩
  · intro x u
    change j x ≤ (r (B x) - 1) + 1
    have := pos _ u
    unfold j;split <;> omega
  intro x u y v z l xy yz
  change Fact [x,y,z] 1 ↔ B x = x ∧ B y = y ∧ Desc x y ∧ B z = y ∧ j z ≤ (r x - 1) + 1
  have test (ex : B x = x) (ey : B y = y) (ez : B z = y) (d : Desc x y) :
      Fact [x,y,z] 1 ↔ j z ≤ (r x - 1) + 1 := by
    have ux : x ∈ G.image B := Finset.mem_image.mpr ⟨_,u,ex⟩
    have vy : y ∈ G.image B := Finset.mem_image.mpr ⟨_,v,ey⟩
    have p := h.pos _ ux
    rcases le_or_gt (i z) n with e|e
    · rw [adj.fix _ l e]
      exact iff_of_true (fill _ u _ v _ l ex ey ez d yz e) (by omega)
    have o := (s.run_eq _ l).symm
    have q := bound _ l
    rw [ez,show i z = n+1 by omega] at o
    have tr : Fact [x,y,z] 1 ↔ Width reg n x y := by rw [width_iff,← o]
    rw [tr,show j z = r (B z) from if_neg e.not_ge,ez]
    constructor
    · intro w
      have := h.down _ ux _ vy d w
      omega
    intro l
    by_contra w
    have := h.up _ ux _ vy d w
    omega
  constructor
  · intro p
    have pin : Pin x y := ⟨_,p⟩
    have ex := (s.base u).mp (s.finite.free u pin)
    obtain ⟨ey,ez⟩ := s.starts _ u _ v _ l p
    exact ⟨ex,ey,⟨xy,pin.reach⟩,ez,(test ex ey ez ⟨xy,pin.reach⟩).mp p⟩
  rintro ⟨ex,ey,d,ez,p⟩
  exact (test ex ey ez d).mpr p


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FreeRuns.filled_one
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FreeRuns.top_table
