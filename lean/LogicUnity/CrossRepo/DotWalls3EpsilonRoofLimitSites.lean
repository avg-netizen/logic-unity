import LogicUnity.CrossRepo.DotWalls3EpsilonRoofCommonMarker
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H K J s:O}
inductive LimitSite
  | finite (k:ℕ) (a:O)
  | peak
  | tail (a:O)
namespace LimitSite
noncomputable def point (L:O):LimitSite→O
  | finite k a=>limitRoot L+L*(k:O)+a
  | peak=>limitTarget L
  | tail a=>limitCap L+a
def offset:LimitSite→O
  | finite _ a=>a
  | peak=>0
  | tail a=>a
def fits (L s:O):LimitSite→Prop
  | finite _ a=>a < L
  | peak=>True
  | tail a=>a≤s

theorem offset_lt (B:LimitPeriods R n L H) (sL:s < L) {u:LimitSite} (hu:fits L s u):offset u < L:=by
  cases u with
  | finite k a=>exact hu
  | peak=>exact B.base.pos
  | tail a=>exact hu.trans_lt sL
theorem fit_transfer {u:LimitSite} (hu:fits L s u) (off:offset u < K):fits K s u:=by
  cases u with
  | finite k a=>exact off
  | peak=>trivial
  | tail a=>exact hu

theorem finite_lt (B:LimitPeriods R n L H) (k:ℕ) {a:O} (ha:a < L):
    point L (.finite k a)< limitTarget L:=by
  change limitRoot L+L*(k:O)+a < limitTarget L
  have h:limitRoot L+L*(k:O)+a < limitRoot L+L*((k+1:ℕ):O):=by
    rw [mul_succ_right,←add_assoc];exact (add_lt_add_iff_left _).2 ha
  exact h.trans (B.cap_lt _)
theorem lower (B:LimitPeriods R n L H) (u:LimitSite):limitRoot L≤point L u:=by
  cases u with
  | finite k a=>exact le_self_add.trans le_self_add
  | peak=>exact B.Q_lt_M.le
  | tail a=>exact B.Q_lt_M.le.trans (le_self_add.trans le_self_add)
theorem upper (B:LimitPeriods R n L H) {u:LimitSite} (hu:fits L s u):point L u≤limitCap L+s:=by
  cases u with
  | finite k a=>exact (finite_lt B k hu).le.trans (le_self_add.trans le_self_add)
  | peak=>exact le_self_add.trans le_self_add
  | tail a=>exact (add_le_add_iff_left _).2 hu

theorem site_of_point (B:LimitPeriods R n L H) {x:O} (hx:limitRoot L≤x) (xt:x≤limitCap L+s):
    ∃ u:LimitSite,fits L s u∧point L u=x:=by
  rcases lt_trichotomy x (limitTarget L) with low|eq|high
  · obtain ⟨a,ea⟩:=exists_add_of_le hx
    have al:a < L*ω:=(add_lt_add_iff_left _).1 (ea ▸ low)
    obtain ⟨m,hm⟩:=lt_mul_nat al
    obtain ⟨u,uf,ue⟩:=MultiFrame.code_of_offset B.base.pos (d:=0) (by simpa using hm)
    have ul:u.1 < m:=by
      rcases uf.1.lt_or_eq with p|e
      · exact p
      · exact False.elim (not_lt_zero (uf.2.2 e))
    exact ⟨.finite u.1 u.2,uf.2.1 ul,by change limitRoot L+L*(u.1:O)+u.2=x;rw [add_assoc,←MultiFrame.off,ue,←ea]⟩
  · exact ⟨.peak,trivial,eq.symm⟩
  · have tx:limitCap L≤x:=Order.add_one_le_of_lt high
    obtain ⟨a,ea⟩:=exists_add_of_le tx
    exact ⟨.tail a,(add_le_add_iff_left _).1 (ea ▸ xt),ea.symm⟩

theorem root_finite (B:LimitPeriods R n L H) (k:ℕ) (a:O):
    point L (.finite k a)=limitRoot L↔k=0∧a=0:=by
  change limitRoot L+L*(k:O)+a=limitRoot L↔_
  constructor
  · intro e
    have z:L*(k:O)+a=0:=add_left_cancel (by rw [←add_assoc,e,add_zero])
    have k0:k=0:=by
      by_contra! ne
      have p:0<(k:O):=by exact_mod_cast Nat.pos_of_ne_zero ne
      exact (mul_pos B.base.pos p).not_ge (le_self_add.trans_eq z)
    subst k;simpa using z
  · rintro ⟨rfl,rfl⟩;simp

theorem finite_peak_edge (B:LimitPeriods R n L H) {k:ℕ} {a:O} (aL:a < L)
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (point L (.finite k a)) (limitTarget L)↔(k=0∧a=0)∧(j=1∨j=2):=by
  classical
  by_cases root:k=0∧a=0
  · rw [(root_finite B k a).2 root]
    rcases j1.eq_or_lt with rfl|jr
    · exact iff_of_true (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn B.M_rowTwo) (by simp [root])
    rcases (show 2≤j by omega).eq_or_lt with rfl|j3
    · exact iff_of_true B.M_rowTwo (by simp [root])
    · exact iff_of_false ((B.builder 0).no3 (by omega) jn B.Q_lt_M) (by simp [root,show j≠1 by omega,show j≠2 by omega])
  · have qx:limitRoot L < point L (.finite k a):=lt_of_le_of_ne (lower B _) (fun e=>root ((root_finite B k a).1 e.symm))
    exact iff_of_false (fun T=>B.inner_dead qx (finite_lt B k aL) le_rfl (rowsN_mono B.base.hR le_rfl j1 jn T)) (by simp [root])

theorem finite_tail_edge (B:LimitPeriods R n L H) {k:ℕ} {a b:O} (aL:a < L) (bs:b≤s)
    (reach:R 1 (limitRoot L) (limitCap L+s)) {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (point L (.finite k a)) (limitCap L+b)↔(k=0∧a=0)∧j=1:=by
  classical
  by_cases root:k=0∧a=0
  · rw [(root_finite B k a).2 root]
    have mlt:limitTarget L < limitCap L+b:=(lt_add_one _).trans_le le_self_add
    rcases j1.eq_or_lt with rfl|jr
    · exact iff_of_true ((rowsN_laws1 B.base.hR B.base.n1).between reach (B.Q_lt_M.le.trans mlt.le) ((add_le_add_iff_left _).2 bs)) (by simp [root])
    · exact iff_of_false (fun T=>B.no_extra_target mlt (rowsN_mono B.base.hR (by decide) (by omega) jn T)) (by simp [root,show j≠1 by omega])
  · have qx:limitRoot L < point L (.finite k a):=lt_of_le_of_ne (lower B _) (fun e=>root ((root_finite B k a).1 e.symm))
    exact iff_of_false (fun T=>B.inner_dead qx (finite_lt B k aL) (le_self_add.trans le_self_add) (rowsN_mono B.base.hR le_rfl j1 jn T)) (by simp [root])

theorem peak_tail_edge (B:LimitPeriods R n L H) {a:O} {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (limitTarget L) (limitCap L+a)↔a=0∧j=1:=by
  rcases eq_zero_or_pos a with rfl|ap
  · simp only [add_zero,true_and]
    rcases j1.eq_or_lt with rfl|jr
    · exact iff_of_true B.M_succ rfl
    · refine iff_of_false ?_ (by omega)
      intro T
      have lim:=RnAllRowCore313.strict_row_target_isLimit B.base.hR B.base.hn (by omega) jn (lt_add_one (limitTarget L)) T
      exact Order.not_isSuccLimit_succ (limitTarget L) (by simpa [limitCap,Order.succ_eq_add_one] using lim)
  · exact iff_of_false (fun T=>B.M_sharp (lt_add_of_pos_right _ ap) (rowsN_mono B.base.hR le_rfl j1 jn T)) (by simp [ap.ne'])

theorem compare (B:LimitPeriods R n L H) (D:LimitPeriods R n K J)
    (reach:R 1 (limitRoot L) (limitCap L+s)) (reachK:R 1 (limitRoot K) (limitCap K+s))
    {u v:LimitSite} (uL:fits L s u) (vL:fits L s v) (uK:fits K s u) (vK:fits K s v)
    (uv:point L u < point L v):
    point K u < point K v∧∀ j,1≤j→j≤n→(R j (point K u) (point K v)↔R j (point L u) (point L v)):=by
  cases u with
  | finite k a=>
    cases v with
    | finite l b=>
      let m:=max k l+1
      have kL:MultiFrame.fits L m 0 (k,a):=⟨by dsimp [m];omega,fun _=>uL,fun e=>False.elim (by dsimp [m] at e;omega)⟩
      have lL:MultiFrame.fits L m 0 (l,b):=⟨by dsimp [m];omega,fun _=>vL,fun e=>False.elim (by dsimp [m] at e;omega)⟩
      have kK:MultiFrame.fits K m 0 (k,a):=⟨by dsimp [m];omega,fun _=>uK,fun e=>False.elim (by dsimp [m] at e;omega)⟩
      have lK:MultiFrame.fits K m 0 (l,b):=⟨by dsimp [m];omega,fun _=>vK,fun e=>False.elim (by dsimp [m] at e;omega)⟩
      exact FullAnchor.point_compare B.base.hR B.base.hn B.base D.base (B.all_frames m) (D.all_frames m) kL lL kK lK uv
    | peak=>exact ⟨finite_lt D k uK,fun j j1 jn=>(finite_peak_edge D uK j1 jn).trans (finite_peak_edge B uL j1 jn).symm⟩
    | tail b=>exact ⟨(finite_lt D k uK).trans_le (le_self_add.trans le_self_add),
        fun j j1 jn=>(finite_tail_edge D uK vK reachK j1 jn).trans (finite_tail_edge B uL vL reach j1 jn).symm⟩
  | peak=>
    cases v with
    | finite k a=>exact False.elim ((finite_lt B k vL).not_gt uv)
    | peak=>exact False.elim (lt_irrefl _ uv)
    | tail a=>exact ⟨(lt_add_one (limitTarget K)).trans_le le_self_add,
        fun j j1 jn=>(peak_tail_edge D j1 jn).trans (peak_tail_edge B j1 jn).symm⟩
  | tail a=>
    cases v with
    | finite k b=>exact False.elim ((finite_lt B k vL).le.trans (le_self_add.trans le_self_add) |>.not_gt uv)
    | peak=>exact False.elim ((show limitTarget L≤limitCap L+a from le_self_add.trans le_self_add).not_gt uv)
    | tail b=>
      have ab:a < b:=(add_lt_add_iff_left (limitCap L)).1 uv
      exact ⟨(add_lt_add_iff_left _).2 ab,fun j j1 jn=>(D.global_shift ab.le j1 jn).trans (B.global_shift ab.le j1 jn).symm⟩

#print axioms site_of_point
#print axioms compare
end LimitSite
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
