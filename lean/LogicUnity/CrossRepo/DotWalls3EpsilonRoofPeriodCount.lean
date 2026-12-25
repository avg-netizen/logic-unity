import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPeriodAnchor
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open Walls3LocalizedIsoReflection Walls3IsoCoreDownwardCofinal
open scoped Ordinal
variable {R:Rows} {n r m k:ℕ} {L H P A:O}

/-- At least k distinct proper second-row targets at a
single root, without a bound on the target ordinals. -/
def ForkAt (R:Rows) (k:ℕ) (x:O):Prop:=
  ∃ f:Fin k→O,StrictMono f∧∀ i,x<f i∧R 2 x (f i)
namespace ForkAt
theorem mono {k l:ℕ} {x:O} (kl:k≤l) (F:ForkAt R l x):ForkAt R k x:=by
  obtain ⟨f,fm,fr⟩:=F
  exact ⟨fun i=>f (Fin.castLE kl i),fun i j ij=>fm (by exact ij),fun i=>fr _⟩

theorem down_period (B:Period R n L H P) (k:ℕ) {a:O}
    (F:ForkAt R m (P*(k:O)+a)):ForkAt R m a:=by
  obtain ⟨f,fm,fr⟩:=F
  let z:=P*(k:O)
  have ez:∀ i,z+(f i-z)=f i:=fun i=>Ordinal.add_sub_cancel_of_le (le_self_add.trans (fr i).1.le)
  refine ⟨fun i=>f i-z,fun i j ij=>(add_lt_add_iff_left _).1 (by rw [ez,ez];exact fm ij),fun i=>?_⟩
  have af:a<f i-z:=(add_lt_add_iff_left _).1 (by rw [ez];exact (fr i).1)
  exact ⟨af,(B.shift_mul k af.le (by decide) B.base.hn).1 (by rw [ez];exact (fr i).2)⟩

theorem of_universal (F:UniversalForkBelow R k A):∃ x<A,R 1 x x∧ForkAt R k x∧
    ∀ z<A,x≤z→R 1 x z:=by
  obtain ⟨f,fb,mono,targets,reach⟩:=F
  refine ⟨f 0,fb 0,reach _ (fb 0) le_rfl,⟨fun i=>f i.succ,?_,?_⟩,reach⟩
  · intro i j ij;exact mono (by exact Nat.succ_lt_succ ij)
  · intro i
    have hp:(0:Fin (k+1)) < i.succ:=by exact Nat.succ_pos _
    exact ⟨mono hp,targets _ hp⟩
end ForkAt

theorem FullAnchor.no_more (F:FullAnchor R n L H A m):¬ForkAt R (m+1) A:=by
  classical
  rintro ⟨f,mono,fr⟩
  have ex:∀ i:Fin (m+1),∃ k:ℕ,0<k∧k≤m∧f i=A+L*(k:O):=by
    intro i
    obtain ⟨b,e⟩:=exists_add_of_le (fr i).1.le
    have bp:0<b:=by simpa [e] using (fr i).1
    obtain ⟨k,kp,km,eq⟩:=F.only b bp (e ▸ (fr i).2)
    exact ⟨k,kp,km,by rw [e,eq]⟩
  choose k kp km eq using ex
  let g:Fin (m+1)→Fin m:=fun i=>⟨k i-1,by have :=kp i;have :=km i;omega⟩
  have gi:Function.Injective g:=by
    intro i j h
    have e:k i-1=k j-1:=congrArg Fin.val h
    have h':k i=k j:=by have :=kp i;have :=kp j;omega
    exact mono.injective (by rw [eq,eq,h'])
  have con:=Fintype.card_le_of_injective g gi
  simp at con

/-- The information needed for the uniform step P -> P*omega:
every requested template already fits in a single period,
and universally reaching sources have at most r proper
second-row targets. -/
structure ForkPeriod (R:Rows) (n:ℕ) (L H P:O) (r:ℕ):Prop where
  period:Period R n L H P
  anchors:∀ m≤r,∃ A,A+L*(m:O)≤P∧FullAnchor R n L H A m
  count:∀ x<P,R 1 x P→¬ForkAt R (r+1) x

namespace ForkPeriod
theorem below_omega_count (B:ForkPeriod R n L H P r)
    {x:O} (xQ:x<P*ω) (reach:R 1 x (P*ω)):¬ForkAt R (r+1) x:=by
  intro F
  obtain ⟨k,hk⟩:=Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt B.period.pos.ne').1 xQ)
  have decomp:=Ordinal.div_add_mod x P
  rw [hk] at decomp
  let a:=x%P
  have al:a<P:=Ordinal.mod_lt _ B.period.pos.ne'
  have eq:P*(k:O)+a=x:=decomp
  have xt:x<P*((k+1:ℕ):O):=by rw [←eq,mul_succ_right];exact (add_lt_add_iff_left _).2 al
  have rel:R 1 x (P*((k+1:ℕ):O)):=(rowsN_laws1 B.period.base.hR B.period.base.n1).between reach xt.le (B.period.period_lt _).le
  have rr:R 1 a P:=(B.period.shift_mul k al.le le_rfl B.period.base.n1).1 (by rw [eq,←mul_succ_right];exact rel)
  exact B.count a al rr (ForkAt.down_period B.period k (eq.symm ▸ F))

theorem no_universal (B:ForkPeriod R n L H P r):¬UniversalForkBelow R (r+1) (P*ω):=by
  intro F
  obtain ⟨x,xQ,_,fork,reach⟩:=ForkAt.of_universal F
  have all:R 1 x (P*ω):=by
    apply rowsN_closed1 B.period.base.hR B.period.base.n1 _ _ xQ.le
    intro p pp
    have lim:Order.IsSuccLimit (P*ω):=(isNormal_mul_right B.period.pos).map_isSuccLimit isSuccLimit_omega0
    let t:=max x (p+1)
    have tp:p<t:=(lt_add_one p).trans_le (le_max_right _ _)
    have tq:t<P*ω:=max_lt xQ (lim.add_one_lt pp)
    exact ⟨t,tp,tq,reach _ tq (le_max_left _ _)⟩
  exact B.below_omega_count xQ all fork

theorem builder (B:ForkPeriod R n L H P r):MultiBuilder R n L H (P*ω) r:=by
  refine ⟨B.period.base,B.period.one,B.period.greatest,
    B.period.LP.trans (Ordinal.le_mul_left P omega0_pos),B.period.omega_bound,B.period.omega_profile,B.period.omega_cut,?_⟩
  intro m mr b bQ
  obtain ⟨k,hk⟩:=lt_mul_nat bQ
  obtain ⟨A,cap,F⟩:=B.anchors m mr
  have G:=F.shift_period B.period k
  have fit:∀ a<L*(m:O)+P*ω,P*(k:O)+A+a<P*ω:=fun a ha=>FullAnchor.period_fit B.period cap k ha
  exact ⟨P*(k:O)+A,hk.trans_le le_self_add,G.profile,
    G.open_frame B.period.base.hR B.period.base.hn (fun a ha=>(fit a ha).le.trans B.period.omega_bound),fit⟩

#print axioms FullAnchor.no_more
#print axioms no_universal
#print axioms builder
end ForkPeriod
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
