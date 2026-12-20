import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitLow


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
# Translation through the first limit

A pin of every finite width moves the first limit above its head
to the first limit above its pivot. All signs up to the open limit
are preserved, and every positive fact at that limit lifts, including
completion rows.
-/

variable {reg : Reg Ω}

theorem translate_crest (reg : Reg Ω) (u : a < b) :
    ∃ f, Translate reg a b f ∧ f (crest reg a) = crest reg b := by
  obtain ⟨g,t⟩ := translate_exists reg u
  let f x := if x = crest reg a then crest reg b else g x
  exact ⟨f,⟨u,fun _ l => (if_neg (l.trans (lt_crest reg _)).ne).trans (t.fix _ l),
    fun i => (if_neg (run_lt_crest reg a i).ne).trans (t.move _)⟩,if_pos rfl⟩

theorem Translate.below (t : Translate reg a b f) (l : x < crest reg a) : f x < crest reg b := by
  obtain ⟨i,j⟩ := before_crest l
  exact (t.upper j).trans_lt (run_lt_crest reg _ _)

theorem Wide.limit_pull (v : Wide reg a b) (t : Translate reg a b f)
    (low : ∀ x ∈ F, x < crest reg b) :
    ∃ g, PosCopy a F g ∧ (∀ x ∈ F, g x < crest reg a) ∧
      ∀ x < crest reg a, f x ∈ F → g (f x) = x := by
  obtain ⟨n,h⟩ := crest_bound low
  obtain ⟨g,k,m,w⟩ := (v n).test h
  refine ⟨g,k,fun _ i => (w _ i).trans_lt (run_lt_crest reg _ _),?_⟩
  intro x u j
  rcases lt_or_ge x a with e|e
  · exact (k.2.1 _ j ((t.fix _ e).trans_lt e)).trans (t.fix _ e)
  obtain ⟨i,p⟩ := before_crest u
  obtain ⟨r,_,rfl⟩ := run_member e p
  have q := h _ j
  rw [t.move] at q ⊢
  exact m r ((run_strict reg _).le_iff_le.mp q)

theorem Wide.section (v : Wide reg a b) (t : Translate reg a b f)
    (e : f (crest reg a) = crest reg b) : Section a (crest reg a) (crest reg b) f := by
  refine ⟨(lt_crest reg _).le,?_,t.fix,e,?_,fun _ low => v.limit_pull t low,
    fun _ l _ => v.blank l le_rfl,fun h last s => v.completion_low h last s⟩
  · intro x y xy u
    rcases u.lt_or_eq with l|l
    · obtain ⟨n,q⟩ := before_crest l
      exact t.strict xy q
    exact (t.below (xy.trans_eq l)).trans_eq (e.symm.trans (congrArg f l.symm))
  intro zs l low h
  have onF (x) (i : x ∈ zs.toFinset) := low _ (List.mem_toFinset.mp i)
  exact ((v.copy t onF).2.2 _ _ (fun _ i => List.mem_toFinset.mpr i)).mp h

theorem Wide.rise (v : Wide reg a b) (low : ∀ x ∈ F, x ≤ crest reg a) :
    ∃ f, Translate reg a b f ∧ f (crest reg a) = crest reg b ∧ PosCopy a F f ∧
      ∀ x ∈ F, f x ≤ crest reg b := by
  obtain ⟨f,t,e⟩ := translate_crest reg v.pin.lt
  refine ⟨f,t,e,(v.section t e).copy low,?_⟩
  intro x i
  rcases (low _ i).lt_or_eq with l|l
  · exact (t.below l).le
  rw [l,e]

theorem Wide.transfer (v : Wide reg a b) (low : ∀ x ∈ xs, x < a)
    (h : Fact (xs ++ [crest reg a]) l) : Fact (xs ++ [crest reg b]) l := by
  obtain ⟨f,t,e⟩ := translate_crest reg v.pin.lt
  have k := (v.section t e).carries h (by simp)
  have w : xs.map f = xs :=
    (List.map_congr_left (g:=id) (fun _ i => t.fix _ (low _ i))).trans (List.map_id _)
  rwa [List.map_append,List.map_singleton,w,e] at k

theorem Wide.limit_tree (u : Pin a (crest reg c)) (v : Wide reg b c) (e : a < b) :
    Pin a (crest reg b) := by
  have j := cov_step reg (crest reg b)
  have p := e.trans (lt_crest reg b)
  refine ⟨_,(triple_iff p j.1).mpr ?_⟩
  intro F _ low
  obtain ⟨f,_,t,m,w⟩ := v.rise (F:=F) (fun _ i => le_of_not_gt fun l => j.2 l (low _ i))
  have small (x) (i : x ∈ F.image f) : x ≤ crest reg c := by
    obtain ⟨y,k,rfl⟩ := Finset.mem_image.mp i
    exact w _ k
  obtain ⟨g,k,gc,s⟩ := u.test small
  have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
  exact ⟨g ∘ f,posCopy_comp e.le m sub k,by simp [t,gc],
    fun _ i => (s _ (sub _ i)).trans_lt (p.trans j.1)⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Wide.section
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Wide.rise
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Wide.transfer
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Wide.limit_tree
