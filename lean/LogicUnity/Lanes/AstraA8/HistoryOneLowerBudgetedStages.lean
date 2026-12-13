import LogicUnity.Lanes.AstraA8.HistoryOneLowerDebtBudget

/-! The extra upper receipt is the only way a genuine
semantic stage failure can regain a second input.
The first stage remains one-input, even when the
older receiving archive was replaced. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ Extra : List ℕ} {P K W V : Pat} {q t : R} {g : ℕ→ℕ} {a b p : ℕ}

def LocalClearConflict (Γ Extra : List ℕ) (W : Pat) (b p : ℕ) : Prop :=
  ∃ r∈W.drop (p-1), ∃ x∈r.1, b≤x ∧ x < p∧ x∉(Extra++Γ) ∧
    (x=src r ∨ ∃ u∈Extra,x≤u)

theorem local_clear_conflict_of_unpaid
    (tile : TileOlderPaid Γ W b) (older : ∀ x∈Γ,x < b) (cut : b≤p)
    (missing : ¬Clear (Extra++Γ) p (W.drop (p-1))) :
    LocalClearConflict Γ Extra W b p := by
  unfold Clear at missing
  push Not at missing
  obtain ⟨r,mr,x,mx,hi,no,below,fence⟩ := missing
  have old : b≤x := by
    by_contra! prior
    have m := List.drop_subset_drop_left W (by omega : b-1≤p-1) mr
    exact no (List.mem_append_right _ (tile _ m _ mx (by omega) prior))
  refine ⟨r,mr,x,mx,old,by omega,no,?_⟩
  by_cases same : x=src r
  · exact .inl same
  have existsAbove : ¬∀ u∈Extra++Γ,u < x:= fun quiet=>same (fence quiet)
  push Not at existsAbove
  obtain ⟨u,mu,above⟩ := existsAbove
  rcases List.mem_append.mp mu with new|paid
  · exact .inr ⟨u,new,above⟩
  exact ((older _ paid).not_ge (old.trans above)).elim

/-- For a native one-lower step-three read, a bad
six-wide exit cannot create an arbitrary follow-up:
failure is either a local Clear conflict, a single
input at the first stage, or at most two at the
second stage. A second input requires that the
bad terminal is reading the just-paid upper cut. -/
theorem one_lower_bad_six_exit_budgeted_stages
    (world : Unbounded.Real Γ P) (row : RowAt (P.length+1) q)
    (width : q.1.length=6) (step : q.2=3) (head : hd q∈Γ) (cut : cutLo q∈Γ)
    (recv : History.receiving q∈Γ) (one : OneLowerSave Γ a (hd q))
    (sup : OnRows (available P q) (V++[t]))
    (move : SparseMove Γ (P.length+1) ((V++[t]).map (mapRow (act q))) g)
    (pin : K.length+1=g (P.length+1)) :
    let r := mapRow (g∘act q) t
    let W := K++V.map (mapRow (g∘act q))
    let Δ := Γ.map g
    let b := g (P.length+1)
    Unbounded.Real Δ W → Unbounded.Failure W r →
    3≤hd r → hd r < src r → src t < cutLo q → r.1.length=6 →
    (LocalClearConflict Δ [] W b (cutHi r) ∨
      Unbounded.OriginRankDebt Δ W (cutHi r) (fun u=>arity u≤1)) ∨
    (Block Unbounded.Tape Δ (cutHi r) (W.drop (cutHi r-1)) ∧
      (LocalClearConflict Δ [cutHi r] W b (History.receiving r) ∨
        Unbounded.OriginRankDebt (cutHi r::Δ) W (History.receiving r)
          (fun u=>arity u≤2 ∧ (1 < arity u → src u=cutHi r)))) := by
  intro r W Δ b u bad high moving old six
  have tag := rowAt_last bad.tape.1
  obtain ⟨_,_,_,_,_,_,inside,next,room,_,_⟩ := one_lower_six_exit_has_generated_cuts
    world row width step head cut recv one sup move tag high moving old six
  change b≤cutHi r at inside
  change cutHi r < History.receiving r at next
  change History.receiving r < W.length+1 at room
  have shorter : SparseMove Γ (P.length+1) (V.map (mapRow (act q))) g :=
    move.pre (by rw [List.map_append,List.map_singleton];exact List.prefix_append ..)
  have supported : OnRows (available P q) V := fun y my=>sup _ (List.mem_append_left _ my)
  have floor := step_three_paid_tile_older world row width step head cut recv supported shorter pin
  have w : Unbounded.Tape W := ⟨bad.pre,clean_pre bad.tape.2 (List.prefix_append ..)⟩
  have archive (x : ℕ) (mx : x∈Δ) : x < b := by
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
    exact move.lt (.inr (.inl my)) (.inr (.inr (.inl le_rfl))) (by have := (world.bound my).2;omega)
  obtain ⟨_,_,cases⟩ := one_lower_bad_six_exit_has_receiver_debt
    world row width step head cut recv one sup move u bad high moving old six
  have positive : 3≤cutHi r := by
    have m := move.nonshrinking
    have z := world.base.1
    omega
  have render : cutHi r≤W.length := by omega
  have report₁ (failure : ¬Block Unbounded.Tape Δ (cutHi r) (W.drop (cutHi r-1))) :
      LocalClearConflict Δ [] W b (cutHi r) ∨
        Unbounded.OriginRankDebt Δ W (cutHi r) (fun u=>arity u≤1) := by
    by_cases cl : Clear Δ (cutHi r) (W.drop (cutHi r-1))
    · right
      have out := one_lower_generated_stage_arity_bound world row width step head cut recv one supported shorter pin
        inside (Extra:=[]) (by simp) (by decide) u w render (fun x mx=>(archive x mx).trans_le inside) cl failure
      obtain ⟨f,L,C,t,h,s,m,ren,link,ctx,path,desc,rank,paid,fail,hz,origin,_,small⟩ := out
      exact ⟨f,L,C,t,h,s,m,ren,link,ctx,path,desc,rank,paid,fail,hz,origin,small (archive _ m)⟩
    exact .inl (local_clear_conflict_of_unpaid floor archive inside cl)
  rcases cases with already|⟨_,badUpper⟩|⟨_,paidUpper,badTarget⟩
  · exact ((archive _ already.1).not_ge inside).elim
  · exact .inl (report₁ badUpper)
  right
  refine ⟨paidUpper,?_⟩
  have plus : Unbounded.Real (cutHi r::Δ) W :=
    (u.saveAbove w.1 (clean_stable w.1 w.2) positive render
      (fun x mx=>(archive x mx).trans_le inside)).mpr paidUpper
  have bound : ∀ x∈cutHi r::Δ,x < History.receiving r := by
    intro x mx
    rcases List.mem_cons.mp mx with rfl|prior
    · exact next
    exact (archive _ prior).trans (inside.trans_lt next)
  by_cases cl : Clear (cutHi r::Δ) (History.receiving r) (W.drop (History.receiving r-1))
  · right
    have tople : History.receiving r≤W.length := by omega
    have out := one_lower_generated_stage_arity_bound (p:=History.receiving r) world row width step head cut recv one supported shorter pin
      (inside.trans next.le) (Extra:=[cutHi r]) (by simpa using inside) (by simp)
      plus w tople bound cl badTarget
    obtain ⟨f,L,C,t,h,s,m,ren,link,ctx,path,desc,rank,paid,fail,hz,origin,arity2,small⟩ := out
    refine ⟨f,L,C,t,h,s,m,ren,link,ctx,path,desc,rank,paid,fail,hz,origin,arity2,?_⟩
    intro large
    rcases List.mem_cons.mp m with exactCut|prior
    · exact exactCut
    exact ((small (archive _ prior)).not_gt large).elim
  exact .inl (local_clear_conflict_of_unpaid floor archive (inside.trans next.le) cl)

#print axioms one_lower_bad_six_exit_budgeted_stages
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
