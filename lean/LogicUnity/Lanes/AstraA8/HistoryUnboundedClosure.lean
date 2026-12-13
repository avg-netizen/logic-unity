import LogicUnity.Lanes.AstraA8.HistoryUnboundedDescent
import LogicUnity.Lanes.AstraA8.HistoryClosure
import LogicUnity.Lanes.AstraA8.HistorySparseProfiles
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {P Q H K U T V W Z B D S : Pat} {r t q : R} {a b c p d e i j n k : ℕ}

variable {Γ : List ℕ}

def Fresh :=
  ∀ (Γ : List ℕ) W q, Real Γ W → Saved Γ q → Horizon Γ q →
    Tape (W++[q]) → 3≤hd q → 6≤q.1.length → Raw.case (W++[q])=.M →
    (∃ t∈spanRows W q, src t∈Wide.inputs q ∧ cutLo q<act q (src t) ∧
      ∀ y∈Γ, y<act q (src t)) → Ranked (W++[q])

theorem obstruction_free (a : Fresh) (o : Obstruction Γ W q) (hz : Horizon Γ q) : False := by
  obtain ⟨Δ,Z,r,b,z,m⟩ := o.escape hz
  obtain ⟨len,caseM,t,mt,named,late,no⟩ := b.named_missing m
  have h := b.moving.1
  obtain ⟨u,save,f⟩ := b
  apply f.fail
  apply (ranked_iff_acc f.tape.1).mp
  apply a Δ _ _ u save z f.tape h len caseM
  have v := rowAt_last f.tape.1
  have lo : hd r≤cutLo r := head_le_cut v.increasing v.step_fits
  have l : src t<cutLo r := (inputs_between v named).2
  exact ⟨t,mt,named,late,z _ (act_old v l (by omega) (by omega)).2 (by omega) no⟩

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
    have h : Names (dense n) (n+1) [q] x := .inr (.inr (.inr ⟨q,by simp,mx⟩))
    have ago := (mv.ren.cmp h (.inr (.inr (.inl le_rfl)))).mp lt
    exact List.mem_map_of_mem (dense_mem.mpr ⟨xlo,by omega⟩)
  apply obstruction_free a (Γ:=(dense n).map g) (W:=K) (q:=mapRow g q)
  · refine ⟨u,?_,b⟩
    intro x m lo le
    have bound := src_lt (rowAt_last s.1)
    rw [(rowAt_last s.1).own,e] at bound
    exact all x m lo (by omega)
  intro y my ly miss x mx
  have bound := (Real.bound u mx).2
  have ge : g (n+1)≤y := not_lt.mp (fun z=>miss (all _ my ly z))
  omega

theorem dense_real (a : Fresh) (s : Tape P) : Real (dense P.length) P := by
  induction P using List.reverseRecOn with
  | nil => have := s.1.base_len;simp at this
  | append_singleton Z t ih =>
    by_cases size : (Z++[t]).length=2
    · rw [size]
      change 2≤(Z++[t]).length ∧ A (Z++[t])
      exact ⟨size.ge,(ranked_iff_acc s.1).mp ⟨_,.zero (by simp [Raw.case,size])⟩⟩
    have v : Valid Z := by simpa using s.1.dropLast (by have := s.1.base_len;omega)
    rw [List.length_append,List.length_singleton,dense_succ v.base_len]
    exact (ih (closed.pre s (List.prefix_append ..) v.starts)).cons policy v.base_len
      (singleton a) (by simp) s

theorem fresh_iff : LateClosure Tape ↔ Fresh := by
  constructor
  · intro h _ _ _ _ _ _ s _ _ _ _
    exact (clean_iff_lateClosure closed).mpr h _ s.1 s.2 s
  intro h
  apply (clean_iff_lateClosure closed).mp
  intro P v _ s
  exact (ranked_iff_acc v).mpr (dense_real h s).base.2

theorem arbitrary_clean_ranked_iff :
    (∀ P, Valid P → Clean P → Ranked P) ↔ Fresh := by
  have equivalence := clean_iff_lateClosure closed
  constructor
  · intro rank
    exact fresh_iff.mp (equivalence.mp (fun P v c _=>rank P v c))
  · intro fresh P v c
    exact equivalence.mpr (fresh_iff.mpr fresh) P v c ⟨v,c⟩

#print axioms obstruction_free
#print axioms singleton
#print axioms dense_real
#print axioms fresh_iff
#print axioms arbitrary_clean_ranked_iff
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
