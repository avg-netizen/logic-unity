import LogicUnity.CrossRepo.CodexCrossRootFreeNames

/-!
# CROSS-ROOT. The weak word class contains the old classes

These are inclusions of the original tape classes. The implementation of
a name is independent of which parse exhibits the membership.
-/
namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy RawAffineTransient
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Calc.Gen
open RoadCrossRoot.Open RoadCrossRoot.More RoadCrossRoot.Comp
open RoadCrossRoot.NOrdE (ix ix_lt end_ix)
open RoadCrossRoot.Joint (Prime)
open RoadCrossRoot.Compose (advance_step)
open RoadCrossRoot.Plain.PlainArith (sum_program ord3 ord3_computable)
open StandIns
open RawMacroLeaves (Ranked)
open BOGainMultiplication (stub)
open Nat.Partrec (Code)
open scoped Ordinal

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P Q U V W D Z : Pat} {x y z a b d : O} {k m n p : ℕ} {T : ℕ → Pat}
    {F : O → O} {i j : CutAddr} {c : Code}

namespace WeakWords

open RoadCrossRoot.NOrdE (SC Tools SL OS OkL Ob hd hd_computable nmL nmL_computable
  ok_none ok_one ok_two mk putR appH capR capR_computable lapR lapR_computable one_mem two_mem)
open RoadCrossRoot.CtoA (eq_of eq_self beq_comp low)
open RoadCrossRoot.NOrdE (clN clN_computable clN_spec nx lx nx_computable lx_computable
  evN evN_spec evN_computable SN ok_cl lim_congr Lim_congr cap_law lap_law omega_run)
variable {b : Tools} {l m' : List SC}

variable {K : Pat → Prop} {R S : Pat} {o : Ob} {ps : List Ob}

theorem seed (h : K U) : Produced K U :=
  .mk (ps:=[]) (.inl (.inl ⟨rfl,rfl,h⟩)) (fun _ m => by cases m)

theorem undo (u : Produced K V) (p : Tail.Drop U V ∨ OutsideFour.Back U V) :
    Produced K U :=
  .mk (ps:=[(true,V)]) (.inl (.inr (.inl ⟨_,rfl,rfl,rfl,pull_iff.mpr p⟩))) (one_mem u)

theorem apply_word (u : Produced K U) (l : U ≠ []) (v : Word K V) :
    Produced K (U++putR (V,slot U)) :=
  .mk (ps:=[(true,U),(false,V)]) (.inl (.inr (.inr
    ⟨_,_,rfl,by simpa using l,rfl⟩))) (two_mem u v)

theorem self_word (K : Pat → Prop) : Word K [stub 5] :=
  .mk (ps:=[]) (.inr (.inr (.inl (.inl ⟨rfl,rfl⟩)))) (fun _ m => by cases m)

theorem coef_word (h : p ≤ 1) (u : Produced K U) (l : U ≠ []) :
    Word K (relabel p 1 U) := by
  refine .mk (ps:=[(true,U)]) (.inr (.inr (.inl (.inr ?_)))) (one_mem u)
  rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
  · exact .inl ⟨_,rfl,by simpa using l,rfl⟩
  exact .inr ⟨_,rfl,by simpa using l,rfl⟩

theorem concat_word (u : Word K U) (v : Word K V) :
    Word K (U++putR (V,5+U.length)) :=
  .mk (ps:=[(false,U),(false,V)]) (.inr (.inr (.inr (.inl ⟨_,_,rfl,rfl,rfl⟩)))) (two_mem u v)

theorem cap_word (u : Word K U) : Word K (capR U) :=
  .mk (ps:=[(false,U)]) (.inr (.inr (.inr (.inr (.inl ⟨_,rfl,rfl,rfl⟩))))) (one_mem u)

theorem lap_word (u : Word K U) : Word K (lapR U) :=
  .mk (ps:=[(false,U)]) (.inr (.inr (.inr (.inr (.inr ⟨_,rfl,rfl,rfl⟩))))) (one_mem u)

theorem joined (f : fits k U V) (u : Produced K U) (v : Produced K V) :
    Produced K (assembly k U V) := by
  have q : Join k (true,assembly k U V) [(true,U),(true,V)] :=
    ⟨_,_,rfl,by simpa using f,rfl⟩
  refine .mk (ps:=[(true,U),(true,V)]) (.inr (.inl ?_)) (two_mem u v)
  rcases k_cases f with rfl|rfl|rfl|rfl
  exacts [.inl (.inl q),.inl (.inr q),.inr (.inl q),.inr (.inr q)]

theorem diagonal (u : Produced K U) (l : U ≠ []) : Produced K (ready U) := by
  have p := List.length_pos_iff.mpr l
  have g : 4 < slot U := by rw [slot_eq]; omega
  have r : [stub (slot U)] = putR ([stub 5],slot U) := place Tail.WL.stub g
  rw [RoadCrossRoot.Calc.ready,r]
  exact apply_word u l (self_word K)

theorem empty_block : WordBlock [] :=
  seed (K:=Tail.BlkG) ⟨_,.leaf (.leaf (.inl (leafCB_iff.mp (by decide +kernel))))⟩

theorem inserted (u : WordBlock U) (v : WordBlock V) (l : U ≠ []) :
    WordBlock (substitute U V) :=
  assembly_eps U V ▸ joined (k:=2) ⟨by decide,l,.inr le_rfl⟩ u v

theorem advanced (u : WordBlock U) (l : U ≠ []) : WordBlock (Product.advance U) := by
  have t := inserted u empty_block l
  simpa [substitute,Product.placed,relabel,advance_step] using t

theorem raised (u : WordBlock U) (l : U ≠ []) : WordBlock (raise U) := by
  have t := joined (k:=3) ⟨le_rfl,l,.inr (by decide)⟩ u empty_block
  simpa [assembly,front,pivot,layer,relabel] using t

theorem derivative_block (h : DerivBlock U) : WordBlock U := by
  induction h with
  | @mk W ps d _ ih =>
    rcases d with (((a|a)|(a|a))|a)|((a|a)|a)
    · exact seed (K:=Tail.BlkG) ⟨_,.leaf (.leaf a.2)⟩
    · obtain ⟨U,V,rfl,rfl⟩ := a
      have u := ih U (by simp)
      have v := ih V (by simp)
      by_cases p : U = []
      · subst U
        have e : product [] V = V := by
          simp only [product,liftAt,List.nil_append,List.length_nil]
          exact (List.map_congr_left fun r _ => RawTransientClosure.mapRow_zero 4 r).trans (List.map_id _)
        rw [e]; exact v
      by_cases q : V = []
      · subst V; simpa [product,liftAt] using u
      rw [←layer_mul]
      exact joined (k:=0) ⟨by decide,p,.inl q⟩ u v
    · obtain ⟨U,V,rfl,p,rfl⟩ := a
      have u := ih U (by simp)
      by_cases q : V = []
      · subst V; simpa [layer,relabel] using u
      exact joined (k:=1) ⟨by decide,p,.inl q⟩ u (ih V (by simp))
    · obtain ⟨U,rfl,p,rfl⟩ := a
      exact diagonal (ih U (by simp)) p
    · obtain ⟨V,rfl,q,e⟩ := a
      exact undo (ih V (by simp)) (.inr ⟨q.linked,q.valid,q.stable,e.1,e.2⟩)
    · obtain ⟨U,rfl,p,rfl⟩ := a
      exact advanced (ih U (by simp)) (of_decide_eq_true p)
    · obtain ⟨U,V,rfl,p,_,rfl⟩ := a
      exact inserted (ih U (by simp)) (ih V (by simp)) p
    obtain ⟨U,rfl,p,rfl⟩ := a
    exact raised (ih U (by simp)) (of_decide_eq_true p)

theorem of_G (h : Tail.OrdG P) : WordClass P :=
  h.mono fun _ k => k.imp_right fun ⟨U,e,u⟩ => ⟨U,e,seed u⟩

theorem of_derivative (h : WithDerivative P) : WordClass P := by
  rcases h with g|g
  · exact of_G g
  exact g.mono fun _ k => k.imp_right fun ⟨U,e,u⟩ => ⟨U,e,derivative_block u⟩

theorem produced_low (h : WordBlock U) : ∃ x, Weak U x ∧ x < height εF := by
  obtain ⟨p,_,s,t⟩ := right_produced right_G
  obtain ⟨k,z⟩ := t U h
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp z
  obtain ⟨x,u,n⟩ := s k U i e
  exact ⟨x,u,low n⟩

theorem over_block (h : WordBlock U) : WordClass (stem++U) :=
  .extra (produced_low h).choose_spec.1.valid (.inr ⟨U,rfl,h⟩)

theorem of_tree (h : TreeTape P) : WordClass P := by
  obtain ⟨U,rfl,u⟩ := h
  exact over_block (derivative_block u.deriv)

end WeakWords
end LogicUnity.CrossRepo.CodexCrossRoot
