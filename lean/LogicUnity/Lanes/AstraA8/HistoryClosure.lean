import LogicUnity.Lanes.AstraA8.HistoryDescent
namespace LogicUnity.Lanes.AstraA8.Transform.History
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {P Q H K U T V W Z B D S : Pat} {r t q : R} {a b c p d e i j n k : ℕ}

variable {Γ : List ℕ}

def Fresh :=
  ∀ (Γ : List ℕ) W q, Real Γ W → Saved Γ q → Horizon Γ q →
    Six (W++[q]) → 3≤hd q → q.1.length=6 → Raw.case (W++[q])=.M →
    (∃ t∈spanRows W q, src t<cutLo q ∧ cutLo q<act q (src t) ∧
      ∀ y∈Γ, y<act q (src t)) → Ranked (W++[q])

theorem obstruction_free (a : Fresh) (o : Obstruction Γ W q) (hz : Horizon Γ q) : False := by
  obtain ⟨Δ,Z,r,b,z,m⟩ := o.escape hz
  obtain ⟨len,caseM⟩ := b.wide m
  have h := b.moving.1
  obtain ⟨u,save,f⟩ := b
  apply f.fail
  apply (ranked_iff_acc f.six.1).mp
  apply a Δ _ _ u save z f.six h len caseM
  obtain ⟨t,mt,l,late,no⟩ := m
  have v := rowAt_last f.six.1
  have lo : hd r≤cutLo r := head_le_cut v.increasing v.step_fits
  exact ⟨t,mt,l,late,z _ (act_old v l (by omega) (by omega)).2 (by omega) no⟩

def dense (n : ℕ) := ((List.range (n+1)).filter (fun x=>decide (3≤x))).reverse

theorem dense_mem {x : ℕ} : x∈dense n ↔ 3≤x ∧ x≤n := by
  simp [dense];omega

theorem dense_succ (l : 2≤n) : dense (n+1)=(n+1)::dense n := by
  unfold dense
  rw [List.range_succ,List.filter_append,List.reverse_append]
  simp [show 3≤n+1 by omega]

theorem singleton (a : Fresh) :
    Block (dense n) (n+1) [q] := by
  constructor
  · intro r m x _
    rw [dense_mem];by_cases e : n+1≤x
    · exact .inr (.inr (.inl e))
    exact (show x≤2 ∨ 3≤x ∧ x≤n by omega).imp_right Or.inl
  intro B sub g mv K e u s
  by_cases nil : B=[]
  · rw [nil,List.map_nil,List.append_nil];exact u.base.2
  have eq := sub.eq_of_length_le (List.length_pos_of_ne_nil nil)
  subst B
  rw [List.map_singleton] at s ⊢
  have bk : base<+:K := List.prefix_of_prefix_length_le s.1.starts (List.prefix_append ..) u.base.1
  by_contra no
  have b : Failure K (mapRow g q) := ⟨s.1.prefix bk (List.prefix_append ..),s,u.base.2,no⟩
  have all : ∀ y∈(mapRow g q).1,3≤y → y<g (n+1) → y∈(dense n).map g := by
    intro y m lo lt
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    have xlo : 3≤x := by
      by_contra! sm
      rw [mv.fix x (by omega)] at lo;omega
    exact List.mem_map_of_mem (dense_mem.mpr ⟨xlo,by have := mv.mono.lt_iff_lt.mp lt;omega⟩)
  apply obstruction_free a (Γ:=(dense n).map g) (W:=K) (q:=mapRow g q)
  · refine ⟨u,?_,b⟩
    intro x m lo le
    have bound := src_lt (rowAt_last s.1)
    rw [(rowAt_last s.1).own,e] at bound
    exact all x m lo (by omega)
  intro y my ly miss x mx
  have bound := (u.bound mx).2
  have ge : g (n+1)≤y := not_lt.mp (fun z=>miss (all _ my ly z))
  omega

theorem dense_real (a : Fresh) (s : Six P) : Real (dense P.length) P := by
  induction P using List.reverseRecOn with
  | nil => have := s.1.base_len;simp at this
  | append_singleton Z t ih =>
    by_cases size : (Z++[t]).length=2
    · rw [size]
      change 2≤(Z++[t]).length ∧ A (Z++[t])
      exact ⟨size.ge,(ranked_iff_acc s.1).mp ⟨_,.zero (by simp [Raw.case,size])⟩⟩
    have v : Valid Z := by simpa using s.1.dropLast (by have := s.1.base_len;omega)
    rw [List.length_append,List.length_singleton,dense_succ v.base_len]
    exact (ih (six_closed.pre s (List.prefix_append ..) v.starts)).cons v.base_len
      (singleton a) (by simp) s

theorem fresh_iff : LateClosure Six ↔ Fresh := by
  constructor
  · intro h _ _ _ _ _ _ s _ _ _ _
    exact (clean_iff_lateClosure six_closed).mpr h _ s.1 s.2.1 s
  intro h
  apply (clean_iff_lateClosure six_closed).mp
  intro P v _ s
  exact (ranked_iff_acc v).mpr (dense_real h s).base.2

theorem tests_iff : Squares ∧ TwoDonors ↔ Fresh := eleventh_iff.symm.trans fresh_iff

#print axioms obstruction_free
#print axioms dense_mem
#print axioms dense_succ
#print axioms singleton
#print axioms dense_real
#print axioms fresh_iff
#print axioms tests_iff
end LogicUnity.Lanes.AstraA8.Transform.History
