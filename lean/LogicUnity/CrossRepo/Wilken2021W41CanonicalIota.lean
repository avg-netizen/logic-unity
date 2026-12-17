import LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
import LogicUnity.CrossRepo.Wilken2021MuLaws

namespace LogicUnity.CrossRepo.Wilken2021W41CanonicalIota
open Ordinal Order
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
open LogicUnity.CrossRepo.Wilken2021W33ResolvedANF
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness
open LogicUnity.CrossRepo.Wilken2021W39CanonicalExistence
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy

noncomputable section

private theorem empty_of_zero {s : O → O → O} {τ : O} {c : Code}
    (h : Canon s τ c) (z : val c=0) : c=.hole 0 := by
  cases h with
  | nil => rfl
  | @cons τ a r e ca d sa ha hr f =>
    have p : 0<a.value := thetaLim_pos (baseLadder e) _ _
    exact (p.trans_le le_self_add).ne' z |>.elim

theorem single_of_principal {s : O → O → O} {τ : O} {c : Code}
    (h : Canon s τ c) (p : IsAddPrincipal (val c)) : ∃ a : Atom, c=.sum a.code (.hole 0) := by
  induction h with
  | nil => exact (p.2 rfl).elim
  | @cons τ a r e ca d sa ha hr f _ ih =>
    by_cases z : val r=0
    · exact ⟨a,by rw [empty_of_zero hr z]⟩
    · have pp : 0<val r := pos_iff_ne_zero.2 z
      have gt : a.value<val (.sum a.code r) := by
        change a.value<a.value+val r
        simpa only [add_zero] using (add_lt_add_iff_left a.value).2 pp
      have P : IsPrincipal (· + ·) (a.value+val r) := p.1
      rcases principal_add_cases P with q | q
      · exact (gt.ne' q).elim
      · have Q : IsAddPrincipal (val r) := ⟨q ▸ P,z⟩
        obtain ⟨b,rb⟩ := ih Q
        have f' : val r≤a.value := by
          rw [rb] at f ⊢
          simpa [val,Atom.value,front] using f
        exact (gt.not_ge (q.le.trans f')).elim

private theorem dvd_front {s : O → O → O} {τ p : O} {c : Code}
    (h : Canon s τ c) (pp : IsAddPrincipal p) (n : val c≠0) (v : p∣val c) :
    p≤front c := by
  induction h with
  | nil => exact (n rfl).elim
  | @cons τ a r e ca d sa aC rC f _ ih =>
    by_cases z : val r=0
    · have pD : p∣a.value := by simpa [val,Atom.value,z] using v
      exact Ordinal.le_of_dvd (thetaLim_pos (baseLadder e) _ _).ne' pD
    · have pD : p∣val r := (principal_dvd_add_iff pp.1 pp.2 z).1 v
      exact (ih z pD).trans f

/-- Add one genuine ANF final summand without dropping atoms. In contrast
to general addition, the scoped lengths are exactly additive. -/
theorem scoped_anf_append {s : O → O → O} {τ : O} {c d : Code}
    (hc : Canon s τ c) (hd : Canon s τ d) (pd : IsAddPrincipal (val d))
    (q : val d∣val c) :
    ∃ e, Canon s τ e ∧ val e=val c+val d ∧ termLength e=termLength c+termLength d ∧
      front e≤max (front c) (val d) := by
  obtain ⟨b,rb⟩ := single_of_principal hd pd
  have fb : front d=val d := by rw [rb]; simp [front,val]
  induction hc with
  | nil τ =>
    exact ⟨d,hd,by simp [val],by simp [termLength],by rw [fb]; exact le_max_right _ _⟩
  | @cons τ a r hA ca da sa ha hr f _ ih =>
    have ap : 0<a.value := thetaLim_pos (baseLadder hA) _ _
    have p : val d≤a.value :=
      dvd_front (.cons hA ca da sa ha hr f) pd (ap.trans_le le_self_add).ne' q
    by_cases z : val r=0
    · have rz := empty_of_zero hr z
      refine ⟨.sum a.code d,.cons hA ca da sa ha hd (fb.symm ▸ p),?_,?_,le_max_left _ _⟩
      · simp [val,z]
      · simp [rz,termLength]
    · have qr : val d∣val r := (principal_dvd_add_iff pd.1 pd.2 z).1 q
      obtain ⟨w,wC,ew,lw,fw⟩ := ih hd qr
      refine ⟨.sum a.code w,.cons hA ca da sa ha wC (fw.trans (max_le f p)),?_,?_,le_max_left _ _⟩
      · simp [val,ew,add_assoc]
      · simp [termLength,lw,add_assoc]

/-- Canonical ι transport: equal lengths in the actual fixed reference
contexts, rather than merely in a pair of selected ad hoc representations. -/
theorem canonical_iota {S : List O} {τ a : O}
    (τS : τ∈S) (ordS : ∀ t∈S,t≤τ) (bases : ∀ t∈S,IsE1 t)
    (ea : IsE1 a) (la : τ<a) (ua : a < infOp τ) (ac : a<ω₁)
    {n : ℕ} {x y : O} (h : IT (baseΩ τ) (baseΩ a) n x y) :
    ∃ c d, Canon (refScope S) τ c ∧ Canon (refScope (a::S)) a d ∧
      val c=x ∧ val d=y ∧ termLength c=termLength d := by
  let T := baseLadder (bases τ τS)
  let A := baseLadder ea
  have τc := la.trans ac
  have Ia : baseΩ a 0<oneInf (baseΩ τ) := ua
  have b' : ∀ b∈a::S, IsE1 b := fun b hb => (List.mem_cons.1 hb).elim (fun r => r.symm ▸ ea) (bases b)
  induction h with
  | @par p t =>
    have pI : p < infOp τ := t.trans ua
    obtain ⟨c,⟨hc,ec⟩,_⟩ := canonical_in_interval (reference_policy S bases) (bases τ τS) τc pI
    exact ⟨c,c,hc,promote_low_parameter τS ordS bases la ua ac hc (ec.symm ▸ t),ec,ec,rfl⟩
  | @add n m x p x' p' ge pp p0 dvd0 x0 ix ip dvd' i1 i2 =>
    obtain ⟨cx,dx,Cx,Dx,ex,fx,lx⟩ := i1
    obtain ⟨cp,dp,Cp,Dp,ep,fp,lp⟩ := i2
    have pv : IsAddPrincipal (val cp) := ep.symm ▸ ⟨pp,p0⟩
    have pd : IsAddPrincipal (val dp) := fp.symm ▸
      ⟨(ip.facts T A Ia).2.2.2.2.2.2.1 pp,fun z => p0 ((ip.facts T A Ia).2.2.2.2.2.1.2 z)⟩
    obtain ⟨c,C,hc,lc,_⟩ := scoped_anf_append Cx Cp pv (by rwa [ep,ex])
    obtain ⟨d,D,hd,ld,_⟩ := scoped_anf_append Dx Dp pd (by rwa [fp,fx])
    exact ⟨c,d,C,D,by simpa [ex,ep] using hc,by simpa [fx,fp] using hd,by rw [lc,ld,lx,lp]⟩
  | @theta n k x y xd i ih =>
    obtain ⟨c,d,vc,vd,ec,ed,lc⟩ := ih
    let u : Atom := ⟨τ,k+1,c⟩
    let v : Atom := ⟨a,k,d⟩
    have x'd := i.dom T A Ia xd
    have st : v.base=(if v.k=0 then refScope (a::S) a v.value else a) := by
      change a=(if k=0 then refScope (a::S) a (thetaLim (baseΩ a) k (val d)) else a)
      split
      · exact (refScope_stay _ ((A.strictMono.monotone (Nat.zero_le k)).trans (Omega_le_thetaLim A k _))).symm
      · rfl
    have xx : x=0 ↔ y=0 := (i.facts T A Ia).2.2.2.2.2.1
    refine ⟨.sum u.code (.hole 0),.sum v.code (.hole 0),?_,?_,?_,?_,?_⟩
    · exact .cons (bases τ τS) τc (ec.symm ▸ xd) (by simp [u]) vc (.nil τ) zero_le
    · exact .cons ea ac (ed.symm ▸ x'd) st vd (.nil a) zero_le
    · simp [u,Atom.code,val,ec]
    · simp [v,Atom.code,val,ed]
    · simp only [u,v,Atom.code,termLength,ec,ed,xx,lc,Nat.add_zero]

theorem canonical_iota_length {S : List O} {τ a : O}
    (τS : τ∈S) (ordS : ∀ t∈S,t≤τ) (bases : ∀ t∈S,IsE1 t)
    (ea : IsE1 a) (la : τ<a) (ua : a < infOp τ) (ac : a<ω₁)
    {n : ℕ} {x y : O} (h : IT (baseΩ τ) (baseΩ a) n x y) :
    scopedLength (refScope S) τ x=scopedLength (refScope (a::S)) a y := by
  obtain ⟨c,d,hc,hd,ec,ed,s⟩ := canonical_iota τS ordS bases ea la ua ac h
  rw [←ec,←ed,scopedLength_eq hc,scopedLength_eq hd,s]

end
end LogicUnity.CrossRepo.Wilken2021W41CanonicalIota


#print axioms LogicUnity.CrossRepo.Wilken2021W41CanonicalIota.single_of_principal
#print axioms LogicUnity.CrossRepo.Wilken2021W41CanonicalIota.scoped_anf_append
#print axioms LogicUnity.CrossRepo.Wilken2021W41CanonicalIota.canonical_iota
#print axioms LogicUnity.CrossRepo.Wilken2021W41CanonicalIota.canonical_iota_length
