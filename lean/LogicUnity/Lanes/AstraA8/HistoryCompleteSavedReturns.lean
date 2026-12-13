import LogicUnity.Lanes.AstraA8.HistoryWorldPayments
import LogicUnity.Lanes.AstraA8.HistoryProfileTransientBoundary

/-! Stable saved-world certificates pay an external canonical limit
and any affine M at a saved source. Completion-aware external
failures over such worlds must genuinely move a reference. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {Accept : Pat→Prop} {Γ : List ℕ} {P W H K D : Pat} {r : R} {a b d i n p : ℕ}

theorem Real.split_saved (u : Real Accept Γ K) (m : p∈Γ) :
    ∃ Δ, Real Accept Δ K ∧ 3≤p ∧ p≤K.length ∧ (∀ x∈Δ,x<p) ∧ Block Accept Δ p (K.drop (p-1)) := by
  induction Γ with
  | nil => simp at m
  | cons j Γ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨a,b,c,d,e⟩ := pushed.mp u
      refine ⟨Γ,a,b,c,?_,e⟩
      have all {U : Pat} {L : List ℕ} (v : Real Accept L U) : ∀ x∈L,x≤U.length := by
        induction L with
        | nil => simp
        | cons i L aux =>
          intro x mx
          rcases List.mem_cons.mp mx with rfl|m
          · exact (pushed.mp v).2.2.1
          exact aux v.tail _ m
      intro x mx
      have := all d x mx
      rw [List.length_take] at this;omega
    exact ih u.tail m

theorem Real.slide_saved (cls : PrefixClass Accept) (u : Real Accept Γ K) (low : 3≤p) (old : ∀ x∈Γ,x<p)
    (b : Block Accept Γ p D) (len : K.length+1=p+d) (s : Accept (placed K p d D)) :
    Real Accept Γ (placed K p d D) := by
  have a := b.map (SparseMove.total (Move.shift low d) low)
  have same : Γ.map (sh p d)=Γ := by
    conv_rhs => rw [←List.map_id Γ]
    exact List.map_congr_left (fun _ m=>if_pos (old _ m))
  rw [same,show sh p d p=p+d from if_neg (by omega),←len] at a
  exact u.extend cls a s

theorem Real.repeat_saved (cls : PrefixClass Accept) (u : Real Accept Γ (H++D)) (low : 3≤H.length+1)
    (old : ∀ x∈Γ,x<H.length+1) (b : Block Accept Γ (H.length+1) D)
    (pos : 1≤n) (s : Accept (Blocks H D n)) : Real Accept Γ (Blocks H D n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rwa [rep_first]
    | succ n =>
      have eq : Blocks H D (n+1+1)=placed (Blocks H D (n+1)) (H.length+1) (D.length*(n+1)) D :=
        (rep_out (S:=fun _=>True)).symm
      rw [eq] at s ⊢
      have len : (Blocks H D (n+1)).length=H.length+D.length*(n+1) := by
        simp [Blocks,RawTransientClosure.copies_len]
      have x := ih (by omega) (cls.pre s (List.prefix_append ..)
        (List.prefix_of_prefix_length_le (cls.valid s).starts (List.prefix_append ..) (by change 2≤_;omega)))
      exact x.slide_saved cls low old b (by omega) s

theorem Real.paid_limit (u : Real Complete Γ W) (m : p∈Γ)
    (v : Valid (W++[([0,1,2,p,a,b],3)])) (stable : Stable (W++[([0,1,2,p,a,b],3)])) :
    Ranked (W++[([0,1,2,p,a,b],3)]) := by
  obtain ⟨Δ,t,lo,le,old,c⟩ := u.split_saved m
  let H := W.take (p-1)
  let D := W.drop (p-1)
  have len : H.length+1=p := by rw [List.length_take];omega
  have native : Real Complete Δ (H++D) := by unfold H D;rwa [List.take_append_drop]
  apply (ranked_iff_acc v).mpr
  refine Acc.intro _ ?_
  rintro Q ⟨j,call⟩
  have valid := raw_call_valid v call
  have st := raw_stable v stable ⟨j,call⟩
  rw [(node_run lo v j).2] at call
  obtain rfl := Option.some.inj call
  have ready := native.repeat_saved complete_policy (n:=2^(j+1)) (len.symm ▸ lo)
    (by rw [len];exact old) (by rw [len];exact c) (Nat.one_le_pow _ _ (by decide))
  unfold Blocks at ready
  rw [len] at ready
  exact (ready ⟨valid,st⟩).base.2

theorem Real.paid_affine (u : Real Complete Γ W) (m : cutLo r∈Γ)
    (v : Valid (W++[r])) (stable : Stable (W++[r])) (caseM : Raw.case (W++[r])=.M)
    (aff : Affine (W++[r])) : Ranked (W++[r]) := by
  obtain ⟨Δ,t,lo,le,old,c⟩ := u.split_saved m
  obtain ⟨l,flight⟩ := (affine_snoc v).mp aff
  have run := affine_M v stable l flight
  apply (ranked_iff_acc v).mpr
  refine Acc.intro _ ?_
  rintro Q ⟨j,call⟩
  have st := raw_stable v stable ⟨j,call⟩
  have valid := raw_call_valid v call
  have eq := step_M caseM run call
  subst Q
  exact (t.slide_saved complete_policy lo old (c.pre (List.take_prefix ..)) (by omega) ⟨valid,st⟩).base.2

theorem Real.external_failure_moves (u : Real Complete Γ W)
    (v : Valid (W++[r])) (stable : Stable (W++[r])) (fail : ¬Ranked (W++[r]))
    (ext : (Raw.case (W++[r])=.M ∧ cutLo r∈Γ) ∨ (Raw.case (W++[r])=.limit ∧ src r∈Γ)) :
    Raw.case (W++[r])=.M ∧ ¬Affine (W++[r]) := by
  rcases ext with ⟨caseM,m⟩|⟨caseE,m⟩
  · exact ⟨caseM,fun a=>fail (u.paid_affine m v stable caseM a)⟩
  have size := u.base.1
  obtain ⟨p,i,j,rfl⟩ := limit_shape size caseE
  exact (fail (u.paid_limit m v stable)).elim

#print axioms Real.split_saved
#print axioms Real.repeat_saved
#print axioms Real.paid_limit
#print axioms Real.external_failure_moves
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
