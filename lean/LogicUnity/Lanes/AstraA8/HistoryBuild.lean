import LogicUnity.Lanes.AstraA8.HistoryWide

/-! Build histories by consecutive simple rows or by reusing intervals.
A wide transient can finish a construction and its actual M image can
be used by later constructions. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {P Q H K U T V W Z B D S : Pat} {r t q : R} {a b c p d e i j n k : ℕ}

variable {Γ Δ : List ℕ}

theorem simple_row (easy : hd q<3 ∨ hd q=src q) (cl : Clear Γ i [q]) (l : 3≤ i) :
    Block Γ i [q] := by
  refine ⟨cl,?_⟩
  intro B sub g mv K e u s
  by_cases nil : B=[]
  · rw [nil,List.map_nil,List.append_nil];exact u.base.2
  have eq := sub.eq_of_length_le (List.length_pos_of_ne_nil nil)
  subst B
  rw [List.map_singleton] at s ⊢
  have bk : base<+:K := List.prefix_of_prefix_length_le s.1.starts (List.prefix_append ..) u.base.1
  by_contra no
  have b : Failure K (mapRow g q) := ⟨s.1.prefix bk (List.prefix_append ..),s,u.base.2,no⟩
  have v := rowAt_last s.1
  have rs := src_lt v
  rw [v.own,e] at rs
  have lo : 3≤src (mapRow g q) := by
    by_contra! sm
    exact no_base_exit (by omega : src (mapRow g q)≤2) b.bad
  have m : src (mapRow g q)∈Γ.map g := by
    rcases cl.map mv _ (by simp) _ (src_mem v) with t|t|t|t
    · omega
    · exact t
    · omega
    exact (t.2 rfl).elim
  have h := moving u m b
  have r := mv.total l le_rfl
  rw [r.head _,r.src q trivial] at h
  rcases easy with y|y
  · rw [mv.fix _ (by omega)] at h;omega
  rw [y] at h;omega

theorem reclaim (u : Real Γ H) (s : Six (H++D)) (r : Ranked (H++D))
    (z : Simple H.length D) (cl : Tight Γ (H.length+1) D) (nz : 0<D.length) :
    Real ((H.length+1)::Γ) (H++D) := by
  have l := u.base.1
  let L := fun x=>x≤2 ∨ x∈Γ ∨ H.length+1≤x
  have fr : Ren H.length H.length L id :=
    ⟨l,le_rfl,fun _ p=>.inl p,by intros;rfl,fun _ p=>.inr (.inr p),
      by intros;simp,fun _ _ h=>h⟩
  have bh : base<+:H := List.prefix_of_prefix_length_le s.1.starts (List.prefix_append ..) l
  have off : Offered Γ H.length L id := by
    rintro x (a|a|a) le
    · exact .inl a
    · exact .inr a
    omega
  have b := simple_action fr bh s.1 s.2.1 ((ranked_iff_acc s.1).mp r) cl off z
  rw [show mapRow id=id by funext t;simp [mapRow],List.map_id] at b
  exact u.cons l b nz s

def Ready (Γ : List ℕ) (W : Pat) (q : R) :=
  Valid (W++[q]) ∧ 3≤hd q ∧ Fits q (spanRows W q) ∧ Simple (cutLo q-1) (spanRows W q) ∧
    ∀ t∈spanRows W q, ∀ x∈t.1, 3≤x → x<cutLo q → act q x∈Γ

inductive Built : List ℕ → Pat → Prop
  | start : Built [] base
  | line {Γ : List ℕ} {W : Pat} {q : R} : Built Γ W → Six (W++[q]) → Clear Γ (W.length+1) [q] →
      (hd q<3 ∨ hd q=src q) → Built ((W.length+1)::Γ) (W++[q])
  | copy {Γ : List ℕ} {W : Pat} {q : R} : Built Γ W → Ready Γ W q →
      Built Γ (W++(spanRows W q).map (mapRow (act q)))
  | packet {Γ Δ : List ℕ} {H D : Pat} {q : R} : Built Γ H → Built Δ (H++D) → Ready Δ (H++D) q →
      Six (H++(D++[q])) → Simple H.length (D++[q]) → Tight Γ (H.length+1) (D++[q]) →
      Built ((H.length+1)::Γ) (H++(D++[q]))

theorem Built.real (b : Built Γ W) : Real Γ W ∧ Six W := by
  induction b with
  | start =>
    have v : Valid base := valid_iff_syntax.mpr (by decide)
    exact ⟨⟨by decide,(ranked_iff_acc v).mp ⟨_,.zero (by decide)⟩⟩,v,by decide,
      by simp [Width,base]⟩
  | line _ s cl e ih =>
    exact ⟨ih.1.cons ih.1.base.1 (simple_row e cl (by have := ih.1.base.1;omega)) (by simp) s,s⟩
  | copy _ a ih =>
    obtain ⟨v,h,f,z,t⟩ := a
    obtain ⟨_,_,s,u⟩ := wide ih.1 ih.2 v h f z t
    exact ⟨u,s⟩
  | packet _ _ a s z cl ih jh =>
    obtain ⟨v,h,f,x,t⟩ := a
    have r := (wide jh.1 jh.2 v h f x t).1
    rw [List.append_assoc] at r
    exact ⟨reclaim ih.1 s r z cl (by simp),s⟩

theorem Built.rank (b : Built Γ W) : Ranked W :=
  (ranked_iff_acc b.real.2.1).mpr b.real.1.base.2

theorem Built.terminal (b : Built Γ W) (a : Ready Γ W q) : Ranked (W++[q]) := by
  obtain ⟨v,h,f,z,t⟩ := a
  exact (wide b.real.1 b.real.2 v h f z t).1

theorem Built.square (b : Built Γ (H++D)) (m : H.length+1∈Γ) :
    Ranked (H++D++D.map (mapRow (sh (H.length+1) D.length))) :=
  b.real.1.duplicate m b.real.2 rfl

#print axioms simple_row
#print axioms reclaim
#print axioms Built.real
#print axioms Built.rank
#print axioms Built.terminal
#print axioms Built.square
end LogicUnity.Lanes.AstraA8.Transform.History
