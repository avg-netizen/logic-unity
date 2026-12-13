import LogicUnity.CrossRepo.RawFrozenSuffixRank
import LogicUnity.CrossRepo.BOCutSeries

/-! After the original two M operations, the entire old
BO prefix is frozen. The exact single-pair gain is the
literal rank of the shifted donor at the standard base. -/
namespace LogicUnity.CrossRepo.BOErasedGain
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawStableFrontier RawMacroLeaves RawCallOrder
open RawFrozenSuffixCopy RawPrefixRelativeRank RawAffineTransient
open LogicUnity.Lanes.AstraA7.Resumption
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform

def transplanted (P : Pat) : Pat :=
  [rt 3,pt 3 4]++tr (rename 3 4 5) (P.drop 1)

theorem transplanted_isolated (P : Pat) : Isolated (transplanted P) := by
  apply isolated_append
  · intro r m
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at m
    rcases m with rfl|rfl
    · exact Shell.root (z:=[3,4]) rfl (by simp [High])
    · exact Shell.node (z:=[3,4,5]) rfl (by simp [High])
  · intro r m
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
    apply Shell.high
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    unfold rename
    split_ifs <;> omega

theorem home_inflate {P : Pat} (v : Valid P) :
    Two.home P (P.length+1)=inflate P (transplanted P) := by
  let h := P.length+1
  let d := P.length-2
  have len := v.base_len
  have hs : h=3+d := by dsimp [h,d];omega
  have top : Lift d [rt 3,pt 3 4]=[rt h,pt h (h+1)] := by
    simp [Lift,rt,pt,mapRow,sh,hs,Nat.add_comm]
    omega
  have ren : sh 3 d ∘ rename 3 4 5=rename h (h+1) (h+2) := by
    funext x
    simp only [Function.comp_apply,rename]
    unfold sh
    split_ifs <;> omega
  have tail : Lift d (tr (rename 3 4 5) (P.drop 1))=tr (rename h (h+1) (h+2)) (P.drop 1) := by
    change tr (sh 3 d) (tr (rename 3 4 5) (P.drop 1))=_
    rw [tr_comp,ren]
  have e : Lift d (transplanted P)=[rt h,pt h (h+1)]++tr (rename h (h+1) (h+2)) (P.drop 1) := by
    change Lift d ([rt 3,pt 3 4]++tr (rename 3 4 5) (P.drop 1))=_
    rw [show ∀ A B,Lift d (A++B)=Lift d A++Lift d B by simp [Lift],top,tail]
  change Two.home P h=P++Lift d (transplanted P)
  rw [e]
  simp only [Two.home,Two.placed,Two.image,List.append_assoc,List.cons_append,List.nil_append,Nat.add_assoc]

private theorem exact_M {P Q : Pat} {α : Ordinal.{0}} (kind : Raw.case P=.M) (e : M P=some Q) :
    HasRankRaw P α ↔ HasRankRaw Q α := by
  constructor
  · intro r
    cases r with
    | zero c | del c _ | succ c _ | lim _ _ c _ _ => rw [kind] at c;cases c
    | trans _ v s => exact Option.some.inj (v.symm.trans e) ▸ s
  · exact .trans kind e

private theorem pair_case {P : Pat} {h : ℕ} (hh : 3<h) (ad : P.length+1=h)
    (v : Valid (P++Named.pair h)) (m : M (P++Named.pair h)=some (Two.top P h)) :
    Raw.case (P++Named.pair h)=.M := by
  have e : P++Named.pair h=P++[rt h]++[Stages.pair 2 h (h+1)] := by rw [List.append_assoc];rfl
  rw [e] at v m ⊢
  have w : Valid (P++[rt h]) := by
    have u := v.dropLast (by simp;omega)
    simpa using u
  exact Two.can_move (rowAt_last v) (show 2 ≤ h by omega) w (by intro z;rw [M,z] at m;contradiction)

private theorem seat_move {P : Pat} {h : ℕ} (ad : P.length+1=h)
    (w : Valid (Two.top P h)) (s : Stable (Two.top P h)) :
    Raw.case (Two.top P h)=.M ∧ M (Two.top P h)=some (Two.home P h) := by
  have sz : (Two.seat P h).length+1=h+2 := by simp [Two.seat];omega
  have pre : P<+:Two.seat P h := (List.prefix_append ..).trans (List.prefix_append ..)
  have shape : largeCap h (h+1)=largeCap h (h+1) ∧ h=h ∧ h+2=h+1+1 := ⟨rfl,rfl,rfl⟩
  exact big_copy ad pre sz w s (Or.inl shape)

theorem gain_at_standard_base (n : ℕ) :
    HasRankRaw (base++transplanted (Floor.bare (n+1))) (BOCutSeries.gain (n+1)) := by
  let P := Floor.bare (n+1)
  let h := 5+2*n
  have p := (Two.bare_under (n+1)).2
  have q := (Two.bare_under (n+1+1)).2
  obtain ⟨ad,m⟩ := Two.bare_call n
  change P.length+1=h at ad
  have he : Floor.bare (n+1+1)=P++Named.pair h := Two.bare_step n
  rw [he] at m q
  have kind := pair_case (by dsimp [h];omega) ad q.1 m
  have vp := M_valid q.1 m
  have sp := raw_stable q.1 q.2 (show StepR rawStep (Two.top P h) (P++Named.pair h) from ⟨0,by erw [rawStep,kind];exact m⟩)
  obtain ⟨cl,move⟩ := seat_move ad vp sp
  have vw := M_valid vp move
  have sw := raw_stable vp sp (show StepR rawStep (Two.home P h) (Two.top P h) from ⟨0,by erw [rawStep,cl];exact move⟩)
  let β := BOCutSeries.partialSum BOCutSeries.gain (n+1)
  let γ := BOCutSeries.gain (n+1)
  have r : HasRankRaw (P++Named.pair h) (β+γ) := by
    rw [←he]
    exact BOCutSeries.stage_rank (n+1+1)
  have home := (exact_M cl move).mp ((exact_M kind m).mp r)
  have eq : Two.home P h=inflate P (transplanted P) := by rw [←ad];exact home_inflate p.1
  rw [eq] at home vw sw
  have pre : P<+:inflate P (transplanted P) := List.prefix_append ..
  have rankP : HasRankRaw P β := BOCutSeries.stage_rank _
  obtain ⟨g,rg,same⟩ := (rank_iff_relative rankP vw sw pre p.1.base_len).mp home
  have e : γ=g := (Ordinal.isNormal_add_right β).strictMono.injective same
  have sourceValid := deflate_valid p.1 vw
  apply (rank_iff_cut_erasure p.1 p.2 sourceValid (transplanted_isolated P) rankP).mpr
  change Relative P (inflate P (transplanted P)) γ
  rw [e]
  exact rg

#print axioms gain_at_standard_base
end LogicUnity.CrossRepo.BOErasedGain
