import re
C='lean/LogicUnity/CrossRepo/';A='lanes/main/agents-2026-12-23/kt-order/scratch/'
s=open(C+'RoadWeakBaseNtOrdSys.lean').read()
def cut(t,a,b):
    i=t.index(a); return t[i:t.index(b,i)]
W=lambda t,ps:[t:=re.sub(r'(?<!\w)'+a+r'(?!\w)',b,t) for a,b in ps][-1]
top=cut(s,'theorem top_all','/-- **M_ℓ is an initial')
up=[('Mls','Mgs'),('Ml','Mg'),('mls_iff','mgs_iff'),('ml_iff','mg_iff'),('sig_mls','sig_mgs'),('sig_ml','sig_mg'),('ell','gam'),('top_all','mg_top_all'),('ml_top','mg_top')]
t1=W(top,up).replace('M_ℓ','M_Γ').replace('ℓ <','Γ <')
f=[('Mls','Fts'),('Ml','Ft'),('mls_iff','fts_iff'),('ml_iff','ft_iff'),('sig_mls','sig_fts'),('sig_ml','sig_ft'),('top_all','ft_top_all'),('ml_top','ft_top')]
t2=W(top,f).replace('M_ℓ','F')
def rep(s,a,b):
    assert s.count(a)==1,(s.count(a),a); return s.replace(a,b)
t2=rep(t2,'(hv : hd v = 1 + 1)','(hv : hd v = 1 + 1 + 1)'); t2=rep(t2,'(e2 : cE ell (t2 v) = .lt)','(e2 : t2 v ≠ 0)')
i=t2.index('    rcases sh with'); j=t2.index('  · by_cases u0',i)
t2=t2[:i]+'''    rcases sh with m | ⟨m | m, -⟩ | ⟨m, d1, d2⟩
    · exact low (by rw [m, hv]; exact lt_of_le_of_lt _root_.zero_le (lt_succ_self _))
    · exact low (by rw [m, hv]; exact (lt_succ_self _).trans (lt_succ_self _))
    · exact low (by rw [m, hv]; exact lt_succ_self _)
    · rw [cE_ne u0 v0, m, hv, if_neg (lt_irrefl _), if_neg (lt_irrefl _), d1, e1, cE_refl, sel_eq, d2, seed_lt e2, sel_lt, k3]
'''+t2[j:]
t2=rep(t2,'each ⟨2;0,q;s⟩ with ℓ < q.','each ⟨3;0,q;s⟩ with q not the seed.'); t2=rep(t2,'(q0 : cE ell q = .lt)','(q0 : q ≠ 0)'); t2=rep(t2,'(mv (1 + 1) 0 q s)','(mv (1 + 1 + 1) 0 q s)')
el=cut(s,'/-- G([ℓ, 0])','theorem ell1_gam')
el=W(el,[('ell1','gam1'),('ell_ell1','gam_gam1'),('mg_ell1','ft_gam1'),('ell','gam'),('Mg','Ft'),('mg_mv','ft_mv'),('mg_seed','ft_seed'),('mgs_cons','fts_cons'),('mgs_one','fts_one'),('ml_mg','mg_ft'),('ml_ell','mg_gam')]).replace('ℓ','Γ')
nat=cut(s,'namespace LogicUnity.CrossRepo.WeakBase.Std','#print axioms')
nat=W(nat,[('Mgs','Fts'),('Mg','Ft'),('mgs_iff','fts_iff'),('mg_iff','ft_iff'),('mg_expr','ft_expr'),('mgSent_nat','ftSent_nat'),('Uni.mgSent','Uni.ftSent'),('Uni.tru_mgSent','Uni.tru_ftSent'),('Ntg','Fto')]).replace('mgSent','ftSent').replace('M_Γ','F').replace('RCA0 Fto','RCA0 Fto')
out='''import LogicUnity.CrossRepo.RoadWeakBaseKtOrdF

/-!
# WEAK BASE, the systems M_Γ, F and K one above the other

* **`mg_kapF`: each expression of M_Γ is below κ₁ = ⟨2; 0, G([Γ,0]); []⟩** (`kapF`), a member of F (`ft_kapF`).
* **`ft_kapK`: each expression of F is below κ₂ = ⟨3; 0, G([]); []⟩** (`kapK`), a member of K (`kk_kapK`).
* `ftSent_nat`: no sequence in F descends, on ℕ.

These are the heights for the two separations in `RoadWeakBaseKtOrdAEnd` and `RoadWeakBaseKtOrdBEnd`. Made by script from `RoadWeakBaseNtOrdSys`, except the stages of F.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fto
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j k n p q r s t u v w x y z a b c : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Swo (seed_le cE_le lt_le)
open Cml (seed_lt)
open Ntg (Mg Mgs mg_iff mgs_iff sig_mg sig_mgs gam gam_ne mg_gam)
open Kto (Kk kk_mv kk_seed kks_nil)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### M_Γ below a member of F -/

'''+t1+el+'''/-- **κ₁ = ⟨2; 0, G([Γ,0]); []⟩**, a member of F above all of M_Γ. -/
noncomputable def kapF : 𝔐.N := mv (1 + 1) 0 gam1 0
theorem ft_kapF : Ft (kapF : 𝔐.N) := ft_mv.mpr ⟨.inr (.inl ⟨.inr rfl, rfl⟩), ft_seed, ft_gam1, fts_nil⟩
theorem mg_kapF (h : Mg u) : cE u kapF = .lt := mg_top h gam_gam1

/-! ### F below a member of K -/

'''+t2+'''/-- **κ₂ = ⟨3; 0, G([]); []⟩**, a member of K above all of F. -/
noncomputable def kapK : 𝔐.N := mv (1 + 1 + 1) 0 (mv 0 0 0 0) 0
theorem kk_kapK : Kk (kapK : 𝔐.N) := kk_mv.mpr ⟨(lt_sig4 (𝔐 := 𝔐)).2.2.2, kk_seed, kk_mv.mpr ⟨(lt_sig4 (𝔐 := 𝔐)).1, kk_seed, kk_seed, kks_nil⟩, kks_nil⟩
theorem ft_kapK (h : Ft u) : cE u kapK = .lt := ft_top h (mv_ne _ _ _ _)
end LogicUnity.CrossRepo.WeakBase.Fto

/-! ### On ℕ -/

'''+nat+'''#print axioms LogicUnity.CrossRepo.WeakBase.Fto.mg_kapF
#print axioms LogicUnity.CrossRepo.WeakBase.Fto.ft_kapK
#print axioms LogicUnity.CrossRepo.WeakBase.Std.ftSent_nat
'''
open(A+'RoadWeakBaseKtOrdTop.lean','w').write(out)
