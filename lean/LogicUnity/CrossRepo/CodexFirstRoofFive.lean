import LogicUnity.CrossRepo.CodexFirstRoofLate

/-!
# Two further roofs for cofinal incoming triples

This conclusion has no first-failure premise. The old pairs all
persist for two more roofs, including the second one.
-/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
open Order

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] [SuccOrder Ω] [NoMaxOrder Ω]
variable {a b n p r u v w z : Ω} {F : Finset Ω}

omit [SuccOrder Ω] [NoMaxOrder Ω] in
def Incoming (b r : Ω) : Prop :=
  ∀ G : Finset Ω, (∀ x ∈ G, x < b) → ∃ n, T n b r ∧ ∀ x ∈ G, x < n

theorem Incoming.frequent (s : Incoming b r) : Frequent b := by
  intro G low
  obtain ⟨n,e,hi⟩ := s G low
  exact ⟨n,good_of_mark (asMark e),hi⟩

omit [SuccOrder Ω] [NoMaxOrder Ω] in
theorem Incoming.clear (s : Incoming b r) : Clear b r := by
  intro x y yb e
  obtain ⟨n,t,hi⟩ := s {y} (by simpa using yb)
  have yn := hi y (by simp)
  exact clear_of_triple t yn (top_down e yn ((unfold_T ..).mp t).1)

theorem Incoming.short (s : Incoming b r) (rs : r ≤ succ (succ (succ b))) :
    ManyColors b r := by
  classical
  obtain ⟨a,first⟩ := s.frequent.first
  intro G low
  obtain ⟨n,t,hi⟩ := s (insert a G) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|m
    · exact ((unfold_T ..).mp first.1).1
    · exact low _ m)
  obtain ⟨nb,br,_⟩ := (unfold_T ..).mp t
  refine ⟨n,nb,fun _ hx => hi _ (Finset.mem_insert_of_mem hx),
    colors_of_short t br rs ?_⟩
  intro x _ e
  have xa : x ≤ a := le_of_not_gt (fun h => first.blocks first.1 h e)
  exact xa.trans_lt (hi a (Finset.mem_insert_self _ _))

omit [WellFoundedLT Ω] [NoMaxOrder Ω] in
theorem finite_more (p : (Set.Ico b w).Finite) : (Set.Ico b (succ w)).Finite := by
  apply (p.insert w).subset
  intro x hx
  rcases (le_of_lt_succ hx.2).lt_or_eq with l|e
  · exact Or.inr ⟨hx.1,l⟩
  · exact Or.inl e

/-- Any length, with the named predicates sampled strictly below r.
The two final points of the test may be r and r+1. -/
theorem further (lim : ∀ x < b, succ x < b)
    (br : b ≤ r) (fin : (Set.Ico b r).Finite) (s : ManyColors b r)
    (l : Lasts b r) : Clear b (succ (succ r)) := by
  intro a k kb t
  have kz := kb.trans_le (br.trans ((le_succ _).trans (le_succ _)))
  refine (unfold_T ..).mpr ⟨((unfold_T ..).mp t).1,kz,?_⟩
  intro F low
  have copy := copy_interval lim l (fun _ h => le_of_lt_succ h)
    (br.trans (le_succ _)) (finite_more fin) s (F := F) (fun _ hx => le_of_lt_succ (low _ hx))
  exact respond t copy kz

theorem Incoming.two_more (s : Incoming b r) (rs : r ≤ succ (succ (succ b))) :
    Clear b (succ (succ r)) := by
  have br := ((unfold_T ..).mp (s ∅ (by simp)).choose_spec.1).2.1
  have f0 : (Set.Ico b b).Finite := by simp
  have f := finite_more (finite_more (finite_more f0))
  refine further (fun _ hx => s.frequent.often.succ_lt hx) br.le
    (f.subset (fun _ t => ⟨t.1,t.2.trans_le rs⟩)) (s.short rs) ?_
  exact fun _ _ kb t _ kr lr => top_down (s.clear kb t) kr lr

theorem past_five (s : Incoming b (succ (succ (succ b))))
    (e : T a p b) (bz : b < z) (bad : ¬ T a p z) :
    succ (succ (succ (succ (succ b)))) < z := by
  have pb := ((unfold_T ..).mp e).2.1
  have t := s.two_more le_rfl pb e
  by_contra! l
  rcases l.lt_or_eq with ll|rfl
  · exact bad (top_down t (pb.trans bz) ll)
  · exact bad t

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
