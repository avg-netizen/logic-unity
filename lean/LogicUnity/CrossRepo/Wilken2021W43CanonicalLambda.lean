import LogicUnity.CrossRepo.Wilken2021W42CanonicalLogsZeta

namespace LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
open LogicUnity.CrossRepo.Wilken2021W33ResolvedANF hiding normalize
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness
open LogicUnity.CrossRepo.Wilken2021W39CanonicalExistence
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
open LogicUnity.CrossRepo.Wilken2021W41CanonicalIota
open LogicUnity.CrossRepo.Wilken2021W42CanonicalLogsZeta

noncomputable section

private theorem canon_front_le_val {s : O → O → O} {τ : O} {c : Code}
    (hc : Canon s τ c) : front c≤val c := by
  cases hc with
  | nil => exact le_rfl
  | cons => exact le_self_add

private theorem canon_zero {s : O → O → O} {τ : O} {c : Code}
    (hc : Canon s τ c) (z : val c=0) : c=.hole 0 :=
  canon_unique hc (.nil τ) z

/-- No ANF atom is absorbed at a genuine Ω₁ split: all atoms of the high
divisible part are at least Ω₁, and all atoms of the small tail are below it. -/
theorem exact_divisible_concat {s : O → O → O} {τ B : O} {c d : Code}
    (hc : Canon s τ c) (hd : Canon s τ d) (P : IsAddPrincipal B) (dv : B∣val c)
    (lo : val d<B) :
    ∃ e, Canon s τ e ∧ val e=val c+val d ∧ termLength e=termLength c+termLength d ∧
      (val c≠0 → front e=front c) := by
  induction hc with
  | nil t => exact ⟨d,hd,(zero_add _).symm,(Nat.zero_add _).symm,fun h => (h rfl).elim⟩
  | @cons τ a r ha ac g pick harg hr fr _ ih =>
    by_cases z : val r=0
    · have ea : B∣a.value := by simpa [val,Atom.value,z] using dv
      have b : B≤a.value := Ordinal.le_of_dvd (thetaLim_pos (baseLadder ha) _ _).ne' ea
      refine ⟨.sum a.code d,.cons ha ac g pick harg hd ((canon_front_le_val hd).trans (lo.le.trans b)),?_,?_,fun _ => rfl⟩
      · simp [val,z]
      · simp [termLength,canon_zero hr z]
    · have dr : B∣val r := (principal_dvd_add_iff P.1 P.2 z).1 dv
      obtain ⟨q,hq,eq,lq,fq⟩ := ih hd dr
      exact ⟨.sum a.code q,.cons ha ac g pick harg hq ((fq z).trans_le fr),
        by simp [val,eq,add_assoc],by simp [termLength,lq,add_assoc],fun _ => rfl⟩

theorem epsilon_delta_ne_zero {τ a : O} (ht : IsE1 τ) (e : IsEps a) (l : τ<a)
    (A : IsTheta0 (baseΩ τ) a) : argD (baseΩ τ) a≠0 := by
  let L := baseLadder ht
  obtain ⟨ad, _, av⟩ := A.spec L
  intro z
  have ze := argD_add_argE (Ω := baseΩ τ) a
  rw [z,zero_add] at ze
  have E : IsEps (thetaLim (baseΩ τ) 0 (arg0 (baseΩ τ) a)) := by rw [av]; exact e
  have T : baseΩ τ 0<thetaLim (baseΩ τ) 0 (arg0 (baseΩ τ) a) := by rw [av]; exact l
  have aq := (thetaLim_epsilon_iff L ad).1 ⟨E,T⟩
  have q : argE (baseΩ τ) a<baseΩ τ 1 := mod_lt _ (L.pos 1).ne'
  rw [ze] at q
  exact q.not_ge aq

/-- The recursive λ argument also stays in the first sector common to
the old and the extended reference base. -/
theorem lambda_in_segment {τ a : O} (ht : IsE1 τ) (e : IsEps a) (l : τ<a) (u : a < infOp τ) :
    lambdaOp (baseΩ τ) (baseΩ a) a < infOp a := by
  let L := baseLadder ht
  let A := baseLadder (.inr e)
  have b := evalTheta ht (epsP₁₉ e) l.le u
  have Lb := lambdaOp_lt_alphaPlus' L A (baseΩ_zero a) b
  have dd := (lt_alphaPlus L b).2
  have one : (1:O)<a := one_lt_of_eps e
  have T1 := (TLim_zero_iff_lt_oneInf L (one.trans b.2.2.2)).2 (one.trans u)
  have Tal := TLim.high (k := 0) (Nat.zero_le _) ((dom0_iff L).1 dd).2
    (TLim.add (b.spec L).2.1 T1)
  have hα := (TLim_zero_iff_lt_oneInf L (thetaLim_lt L dd)).1 Tal
  have eq := infOp_eq_of_mem_Ico ht (.inr e) l.le u
  rw [eq]
  exact Lb.trans hα

/-- The epsilon permitted by the local λ domain is an actual next μ
reference. This also covers μ<a, when the hypothesis is impossible. -/
theorem epsilon_in_lambda_is_mu_reference {t a b : O} (ht : IsE1 t)
    (ea : IsEps a) (eb : IsEps b) (ta : t<a) (ai : a < infOp t) (ab : a<b)
    (h : b≤lambdaOp (baseΩ t) (baseΩ a) a) : b≤muBase t a := by
  let L := baseLadder ht
  let A := baseLadder (.inr ea)
  have T := evalTheta ht (epsP₁₉ ea) ta.le ai
  have D := epsilon_delta_ne_zero ht ea ta T
  have W := lemma_3_14c L A (baseΩ_zero a) T D
  rcases lt_or_ge (muBase t a) a with z | z
  · have two := (epsMult₁₉ eb).1 ab ab
    exact ((lt_irrefl b) (h.trans_lt ((W.1 z).2.trans two))).elim
  · exact (W.2 z b eb).2 h

/-- Canonical quantitative Lemma 3.42 λ decrease for the actual expanded
countable reference context, not just a choice of compatible codes. -/
theorem canonical_lambda_drop {S : List O} {τ a : O}
    (τs : τ∈S) (ordS : ∀ t∈S,t≤τ) (bases : ∀ t∈S,IsE1 t)
    (ea : IsEps a) (la : τ<a) (ua : a < infOp τ) (ac : a<ω₁) :
    scopedLength (refScope (a::S)) a (lambdaOp (baseΩ τ) (baseΩ a) a)+4 ≤
      scopedLength (refScope S) τ a := by
  let ht := bases τ τs
  let L := baseLadder ht
  let M := baseLadder (.inr ea)
  let Ω := baseΩ τ
  have tc := la.trans ac
  have T := evalTheta ht (epsP₁₉ ea) la.le ua
  obtain ⟨hd,hT,eT⟩ := T.spec L
  have hn := epsilon_delta_ne_zero ht ea la T
  have eta : argE Ω a<Ω 1 := mod_lt _ (L.pos 1).ne'
  have D : Ω 1 ∣ argD Ω a := lvl_dvd 0 _
  have I : baseΩ a 0<oneInf Ω := ua
  have Rs := argD_mem_TRestr L T
  obtain ⟨n,y,R⟩ := IT.total L M I (by simpa using la.le) Rs
  change IT Ω (baseΩ a) n (argD Ω a) y at R
  have ry := iotaT_eq L M I R
  obtain ⟨p,q,P,Q,ep,eq,Lpq⟩ := canonical_iota τs ordS bases (.inr ea) la ua ac R
  have Et : TLim Ω 0 (argE Ω a) := TLim_zero_mod L D eta (by rwa [argD_add_argE])
  obtain ⟨r,R',er⟩ := canonical_from_TLim (reference_policy S bases) ht tc Et
  obtain ⟨z,Z,ez,Lz,_⟩ := exact_divisible_concat P R'
    ⟨L.principal 1,(L.pos 1).ne'⟩ (by rwa [ep]) (by rwa [er])
  have sr : val r<a := by rw [er]; exact argE_lt_self L T
  have R'' := promote_low_parameter τs ordS bases la ua ac R' sr
  have bases' : ∀ t∈a::S, IsE1 t := fun t h =>
    (List.mem_cons.1 h).elim (fun g => g.symm ▸ (.inr ea)) (bases t)
  obtain ⟨f,F,ef,Lf⟩ := canonical_zeta (reference_policy (a::S) bases') (.inr ea) R'' er (sr.trans ac)
  obtain ⟨w,W,ew,Lw⟩ := scoped_add Q F
  have ew' : val w=lambdaOp Ω (baseΩ a) a := by rw [ew,eq,ef,lambdaOp_of_eps hn,ry]
  have ez' : val z=arg0 Ω a := by rw [ez,ep,er,argD_add_argE]
  have z0 : val z≠0 := by rw [ez,ep,er]; exact ((pos_iff_ne_zero.2 hn).trans_le le_self_add).ne'
  let u : Atom := ⟨τ,0,z⟩
  have U : Canon (refScope S) τ (.sum u.code (.hole 0)) := by
    refine .cons ht tc (ez'.symm ▸ hd) ?_ Z (.nil τ) zero_le
    change τ=(if (0:ℕ)=0 then refScope S τ (thetaLim Ω 0 (val z)) else τ)
    rw [if_pos rfl,ez',eT,refScope_stay S la.le]
  have eu : val (.sum u.code (.hole 0))=a := by
    change thetaLim Ω 0 (val z)+0=a
    rw [add_zero,ez',eT]
  have Ls : termLength (.sum u.code (.hole 0))=termLength p+termLength r+4 := by
    simp [u,Atom.code,termLength,z0,Lz]
  change scopedLength (refScope (a::S)) a (lambdaOp Ω (baseΩ a) a)+4≤_
  rw [←ew',scopedLength_eq W,←eu,scopedLength_eq U,Ls]
  omega

end
end LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda


#print axioms LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda.exact_divisible_concat
#print axioms LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda.epsilon_delta_ne_zero
#print axioms LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda.lambda_in_segment
#print axioms LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda.epsilon_in_lambda_is_mu_reference
#print axioms LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda.canonical_lambda_drop
