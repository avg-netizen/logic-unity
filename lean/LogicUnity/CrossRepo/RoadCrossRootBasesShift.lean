import LogicUnity.CrossRepo.RoadCrossRootBasesName
/-!
# Moving between supported bases

* The heights: every supported base has at least the height of the epsilon base, and taking derivatives
  or going up the chain does not change the height. So the rank of every composite input has a name at
  every supported base.
* The bases `lifted T j` on the chain of `T`: their names are literally the names over `T` with
  root at least `j`. So names go both ways by a program, and both composite translators may be used at
  both bases.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Order (IsNormal)
open TransfiniteVeblenCodeSem (FixAll diag_normal)
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Tm
variable {S T : ℕ → Pat} {F G : O → O} {Ss Rs : List (ℕ → Pat)}
variable {P Q : Pat} {x y : O} {i k : CutAddr} {n m j fuel : ℕ}

/-! ## Heights -/

theorem large_range (g : Jumps T F) (k : Jumps S G) (h : F ≤ G) :
    Set.range (largeOn G) ⊆ Set.range (largeOn F) := by
  intro z hz
  have r := (large_mem k.normal k.eps).mp hz
  apply (large_mem g.normal g.eps).mpr
  refine ⟨le_antisymm ((h z).trans_eq r.1) g.normal.strictMono.le_apply,?_⟩
  intro q l
  have sub := thin_base q g.normal g.eps k.normal k.eps h z (zero_le.trans_lt l)
  have m := compare_ranges (level_normal g.normal g.eps q z)
    (level_normal k.normal k.eps q z) sub
  exact le_antisymm ((m 0).trans_eq (r.2 q l))
    (diag_normal q g.normal (g.eps.pos 0)).strictMono.le_apply

theorem stage_le (g : Jumps T F) (k : Jumps S G) (h : F ≤ G) : ∀ n, stage F n ≤ stage G n
  | 0 => h
  | n+1 => by
    rw [stage_succ,stage_succ]
    exact large_mono (support g n) (support k n) (stage_le g k h n)

theorem ceiling_le (g : Jumps T F) (k : Jumps S G) (h : F ≤ G) : ceilingAt F ≤ ceilingAt G := by
  have a := ceiling_spec g
  have b := ceiling_spec k
  exact a.2 ⟨b.1.1,large_range g k h b.1.2⟩

/-- **The height grows with the enumeration.** -/
theorem height_le (g : Jumps T F) (k : Jumps S G) (h : F ≤ G) : height F ≤ height G :=
  Ordinal.iSup_le fun n =>
    (ceiling_le (support g n) (support k n) (stage_le g k h n)).trans (Ordinal.le_iSup _ n)

theorem eps_least (g : Jumps T F) : (fun a => ε_ a) ≤ F := by
  apply compare_ranges base_step.normal g.normal
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,w⟩ := (mem_range_deriv (isNormal_opow one_lt_omega0)).mpr (g.eps a)
  exact ⟨b,(epsilon_eq_deriv _).trans w⟩

/-- **The epsilon base has the least height.** -/
theorem eps_height (g : Jumps T F) : height (fun a => ε_ a) ≤ height F :=
  height_le epsilon_jump g (eps_least g)

theorem height_stage (g : Jumps T F) (j : ℕ) : height (stage F j) = height F := by
  have e : ∀ n, stage (stage F j) n = stage F (n+j) := fun n =>
    (Function.iterate_add_apply largeOn n j F).symm
  apply le_antisymm
  · refine Ordinal.iSup_le fun n => ?_
    rw [e]; exact Ordinal.le_iSup (fun n => ceilingAt (stage F n)) _
  · refine Ordinal.iSup_le fun n => ?_
    refine ((ceiling_strict g).monotone (Nat.le_add_right n j)).trans ?_
    have := Ordinal.le_iSup (fun n => ceilingAt (stage (stage F j) n)) n
    rw [e] at this
    exact this

theorem deriv_large (g : Jumps T F) : deriv F ≤ largeOn F := by
  apply compare_ranges (isNormal_deriv _) g.large.normal
  intro z h
  exact (mem_range_deriv g.normal).mpr ((large_mem g.normal g.eps).mp h).1

/-- A derivative has the height of its base. -/
theorem height_deriv (g : Jumps T F) : height (deriv F) = height F := by
  apply le_antisymm
  · rw [←height_stage g 1]
    exact height_le g.derivative (support g 1) (deriv_large g)
  · exact height_le g g.derivative (compare_ranges g.normal (isNormal_deriv _) (by
      intro z h
      exact ⟨z,(mem_range_deriv g.normal).mp h⟩))

theorem named_iff (g : Jumps T F) : (∃ i, denotesE T i x) ↔ x < height F := by
  constructor
  · rintro ⟨i,d⟩
    exact (below_root g d (Nat.lt_succ_self _)).trans (under_height g _)
  · intro l
    obtain ⟨i,d⟩ := (spectrumC g x).mpr l
    exact ⟨_,denotesE_of d⟩

/-- **The rank of every composite input has a name at every supported base.** Existence only. -/
theorem composite_named (g : Jumps T F) (h : CompositeInput P) :
    ∃ x i, HasRankRaw P x ∧ denotesE T i x := by
  obtain ⟨_,x,r,l⟩ := h.ranked
  obtain ⟨i,d⟩ := (named_iff g).mpr (l.trans_le (eps_height g))
  exact ⟨x,i,r,d⟩

/-! ## The bases on the chain of `T` -/

theorem lifted_lifted (T : ℕ → Pat) (j n : ℕ) : lifted (lifted T j) n = lifted T (n+j) :=
  (Function.iterate_add_apply largeRows n j T).symm

theorem family_lifted (T : ℕ → Pat) (j n : ℕ) : family (lifted T j) n = family T (n+j) := by
  unfold family
  rw [lifted_lifted]

/-- **Names over `lifted T j` are the names over `T` with root at least `j`.** -/
theorem denotes_lifted {ss : List Step} : denotesE (lifted T j) (n,ss) x ↔ denotesE T (n+j,ss) x := by
  unfold denotesE
  rw [family_lifted]

/-- A name with a given later root. -/
def raiseTo (T : ℕ → Pat) (m fuel : ℕ) (i : CutAddr) : Option CutAddr :=
  if m ≤ i.1 then some i else (digitsOf T m fuel i).map fun r => (m,r.2)

theorem raiseTo_sound (g : Jumps T F) (d : denotesE T i x) (h : raiseTo T m fuel i = some k) :
    m ≤ k.1 ∧ denotesE T k x := by
  unfold raiseTo at h
  split at h
  next l => obtain rfl := Option.some.inj h; exact ⟨l,d⟩
  next l =>
    obtain ⟨r,e,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨le_rfl,(digitsOf_sound g d (below_root g d (not_le.mp l)) e).name⟩

theorem raiseTo_settles (g : Jumps T F) (m : ℕ) (d : denotesE T i x) :
    ∃ k, Settles (fun f => raiseTo T m f i) k := by
  by_cases l : m ≤ i.1
  · exact ⟨i,0,fun f _ => if_pos l⟩
  · obtain ⟨N,r,h⟩ := digitsOf_halts g d (below_root g d (not_le.mp l))
    exact ⟨(m,r.2),N,fun f hf => by simp only [raiseTo]; rw [if_neg l,h f hf]; rfl⟩

/-- From names over `T` to names over `lifted T j`. -/
def toLifted (T : ℕ → Pat) (j fuel : ℕ) (i : CutAddr) : Option CutAddr :=
  (raiseTo T j fuel i).map fun k => (k.1-j,k.2)

/-- From names over `lifted T j` to names over `T`. -/
def ofLifted (j : ℕ) (i : CutAddr) : CutAddr := (i.1+j,i.2)

theorem ofLifted_iff : denotesE T (ofLifted j i) x ↔ denotesE (lifted T j) i x := denotes_lifted.symm

theorem toLifted_sound (g : Jumps T F) (d : denotesE T i x) (h : toLifted T j fuel i = some k) :
    denotesE (lifted T j) k x := by
  obtain ⟨r,e,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨l,q⟩ := raiseTo_sound g d e
  rw [denotes_lifted,Nat.sub_add_cancel l]
  exact q

theorem toLifted_settles (g : Jumps T F) (j : ℕ) (d : denotesE T i x) :
    ∃ k, Settles (fun f => toLifted T j f i) k := by
  obtain ⟨k,N,h⟩ := raiseTo_settles g j d
  exact ⟨_,N,fun f hf => by
    have := h f hf
    dsimp only at this
    simp only [toLifted]; rw [this]; rfl⟩

/-- The translator over `T`, with its answer moved to the base `lifted T j`. -/
def nameLifted (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (j fuel : ℕ) (P : Pat) : Option CutAddr :=
  (nameB T Ss fuel P).bind (toLifted T j fuel)

theorem nameLifted_sound (g : Jumps T F) (hs : Supported Ss)
    (h : nameLifted T Ss j fuel P = some i) :
    Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE (lifted T j) i x := by
  obtain ⟨k,e,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,x,r,d⟩ := nameB_sound g hs e
  exact ⟨v,x,r,toLifted_sound g d h⟩

/-- **Every composite input over `T` gets a name at every base `lifted T j`**, the same for all large
budgets. -/
theorem nameLifted_settles (g : Jumps T F) (hs : Supported Ss) (j : ℕ) (h : CompositeAt T Ss P) :
    ∃ i x, Settles (fun f => nameLifted T Ss j f P) i ∧ HasRankRaw P x ∧
      denotesE (lifted T j) i x := by
  obtain ⟨i,x,s,r,d⟩ := nameB_settles g hs h
  obtain ⟨k,t⟩ := toLifted_settles g j d
  have w := s.bind (q:=fun f i => toLifted T j f i) t
  obtain ⟨N,e⟩ := t
  exact ⟨k,x,w,r,toLifted_sound g d (e N le_rfl)⟩

/-- **And back**: a composite input over `lifted T j` gets a name over `T`. -/
theorem nameLowered_settles (g : Jumps T F) (hs : Supported Ss) (j : ℕ)
    (h : CompositeAt (lifted T j) Ss P) :
    ∃ i x, Settles (fun f => (nameB (lifted T j) Ss f P).map (ofLifted j)) i ∧ HasRankRaw P x ∧
      denotesE T i x := by
  obtain ⟨i,x,⟨N,s⟩,r,d⟩ := nameB_settles (support g j) hs h
  exact ⟨_,x,⟨N,fun f hf => by
    have := s f hf
    dsimp only at this ⊢
    rw [this]; rfl⟩,r,ofLifted_iff.mpr d⟩

/-- The class of `nameC` itself, at every base on the epsilon chain. -/
theorem composite_lifted (j : ℕ) (h : CompositeInput P) :
    ∃ i x, Settles (fun f => nameLifted epsStep [epsStep] j f P) i ∧ HasRankRaw P x ∧
      denotesE (lifted epsStep j) i x :=
  nameLifted_settles epsilon_jump (fun S m => by rw [List.mem_singleton.mp m]; exact ⟨_,epsilon_jump⟩)
    j (compositeAt_eps.mpr h)

/-! ## Where the power limit lies -/

/-- **At a derived base every value of the enumeration lies above the range of the block terms.** The
bound ε_(ω^ω) of the block rule is the same at every base; at a derived base the steps of that base
never give a block below it. -/
theorem deriv_beyond (g : Jumps T F) (a : O) : powerLimit < deriv F a := by
  have h : F (deriv F a) = deriv F a := (mem_range_deriv g.normal).mp ⟨a,rfl⟩
  have e : ε_ (deriv F a) = deriv F a :=
    le_antisymm ((eps_least g _).trans_eq h) base_step.normal.strictMono.le_apply
  have l : (ω:O) < deriv F a := by
    have := omega0_lt_epsilon (deriv F a)
    rwa [e] at this
  have q : (ω:O)^ω < deriv F a := by
    have := (opow_lt_opow_iff_right one_lt_omega0).mpr l
    rwa [g.derivative.eps a] at this
  have := base_step.normal.strictMono q
  rwa [e] at this

end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.eps_height
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.height_stage
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.height_deriv
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.named_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.composite_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.denotes_lifted
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.toLifted_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.toLifted_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameLifted_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameLifted_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameLowered_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.composite_lifted
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.deriv_beyond
