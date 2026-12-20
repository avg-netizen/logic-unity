import LogicUnity.CrossRepo.ImageCoreCofinalLiftWidthTree


namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {xs zs : List Ω} {l n m : ℕ}
variable {F G L R H : Finset Ω} {f g h : Ω → Ω}

/-!
# The first limit above a pivot

The finite widths together are equivalent to a single triple reaching
the first limit after the pivot. They preserve all signs through every
finite offset, even with arbitrary parameters below the head.
-/

variable {reg : Reg Ω}

noncomputable def crest (reg : Reg Ω) (b : Ω) : Ω :=
  wellFounded_lt.min {p | ∀ n, run reg b n < p} (by
    obtain ⟨p,t⟩ := reg _ (Set.countable_range (run reg b))
    exact ⟨p,fun n => t _ ⟨n,rfl⟩⟩)

theorem run_lt_crest (reg : Reg Ω) (b : Ω) (n : ℕ) : run reg b n < crest reg b :=
  (show crest reg b ∈ {p | ∀ i, run reg b i < p} from wellFounded_lt.min_mem _ _) n

theorem lt_crest (reg : Reg Ω) (b : Ω) : b < crest reg b := run_lt_crest reg b 0

theorem crest_le (u : ∀ n, run reg b n < x) : crest reg b ≤ x :=
  wellFounded_lt.min_le (s:={p | ∀ n, run reg b n < p}) u

theorem before_crest (e : x < crest reg b) : ∃ n, x ≤ run reg b n := by
  by_contra! t
  exact e.not_ge (crest_le t)

theorem crest_limit (reg : Reg Ω) (b x : Ω) : ¬x ⋖ crest reg b := by
  intro h
  obtain ⟨n,t⟩ := before_crest h.1
  exact h.2 (t.trans_lt (run_cov reg _ _).1) (run_lt_crest reg _ _)

theorem crest_bound (low : ∀ x ∈ F, x < crest reg b) :
    ∃ n, ∀ x ∈ F, x ≤ run reg b n := by
  rcases F.eq_empty_or_nonempty with rfl|h
  · exact ⟨0,by simp⟩
  obtain ⟨n,k⟩ := before_crest (low _ (F.max'_mem h))
  exact ⟨n,fun _ i => (F.le_max' _ i).trans k⟩

def Wide (reg : Reg Ω) (a b : Ω) := ∀ n, Width reg n a b

theorem Wide.pin (v : Wide reg a b) : Pin a b := (v 0).pin

theorem Wide.le (v : Wide reg a b) : crest reg a ≤ b :=
  crest_le (fun n => (v n).gap)

theorem Wide.test (v : Wide reg a b) (l : ∀ x ∈ F, x < crest reg b) :
    ∃ f, PosCopy a F f ∧ f b = a ∧ ∀ x ∈ F, f x < crest reg a := by
  obtain ⟨n,u⟩ := crest_bound l
  obtain ⟨f,t,e,m⟩ := (v n).test u
  exact ⟨f,t,e 0 (by omega),fun _ i => (m _ i).trans_lt (run_lt_crest _ _ _)⟩

theorem wide_iff : Wide reg a b ↔ Fact [a,b,crest reg b] 1 := by
  constructor
  · intro v
    refine (triple_iff v.pin.lt (lt_crest reg b)).mpr ?_
    intro F _ low
    obtain ⟨f,k,e,m⟩ := v.test low
    exact ⟨f,k,e,fun _ i => ((m _ i).trans_le v.le).trans (lt_crest reg b)⟩
  exact fun h n => ⟨_,run_lt_crest reg _ n,h⟩

theorem Wide.reach (v : Wide reg a b) : Reach a (crest reg b) := by
  refine ⟨v.pin.lt.le.trans (lt_crest reg b).le,?_⟩
  intro F low
  obtain ⟨n,k⟩ := crest_bound low
  exact (v n).cover.2 _ (fun _ i => (k _ i).trans_lt (run_cov reg _ _).1)

theorem Wide.copy (v : Wide reg a b) (t : Translate reg a b f)
    (low : ∀ x ∈ F, x < crest reg a) : Copy a F f := by
  obtain ⟨n,k⟩ := crest_bound low
  exact (v n).copy t k

theorem Wide.trans (u : Wide reg a b) (v : Wide reg b c) : Wide reg a c :=
  fun n => (u n).trans (v n)

theorem Wide.tree (u : Wide reg a c) (v : Wide reg b c) (e : a < b) : Wide reg a b :=
  fun n => (u n).tree (v n) e

theorem wide_closed (u : a < b) (v : Accum a (fun r => Wide reg r b)) : Wide reg a b := by
  intro n
  apply width_closed u
  intro F low
  obtain ⟨r,l,m,t⟩ := v _ low
  exact ⟨r,l,m,t n⟩

theorem Wide.some (reg : Reg Ω) (u : Fact [a,b,z] 1) (v : crest reg b ≤ z) :
    Wide reg a b :=
  fun n => ⟨z,(run_lt_crest reg _ n).trans_le v,u⟩

theorem Wide.not_sparse (v : Wide reg a b) : ¬Sparse a :=
  fun s => (s.triple_covBy (v 1).row).2 (run_cov reg _ 0).1 (run_cov reg _ 1).1

theorem Wide.strong_gap (u : Wide reg a b) (v : Wide reg b c) : crest reg a < b := by
  obtain ⟨r,l,m,t⟩ := (v 1).incoming {a} (by simpa using u.pin.lt)
  exact (crest_le (fun n => run_below reg (m _ (Finset.mem_singleton_self _))
    t.pin.no_prev n)).trans_lt l

theorem wide_pair (reg : Reg Ω) (ca : (Set.Iio a).Countable) :
    ∃ x y, a < x ∧ CoreI x ∧ CoreI y ∧ Wide reg x y := by
  obtain ⟨p,t,v,k⟩ := shifted_cores reg ℕ ca
  have s := k 0 1 (by decide)
  refine ⟨p 0 0,p 1 0,t,v 0,v 1,fun n => width_iff.mpr ?_⟩
  rw [← (s.nat reg (n+1)).2]
  exact s.triple (show (0 : ℕ) < n+1 by omega)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.wide_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Wide.reach
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Wide.copy
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.wide_closed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.wide_pair
