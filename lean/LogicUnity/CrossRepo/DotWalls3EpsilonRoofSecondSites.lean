import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostLocalCompare
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L K H J s:O}
inductive SecondSite
  | old (u:PostSite)
  | peak
  | tail (a:O)
namespace SecondSite
noncomputable def point (L:O):SecondSite→O
  | old u=>PostSite.point (secondRoot L) L u
  | peak=>secondRoot L+secondWidth L
  | tail a=>secondCap L+a
def oldFits (L:O):PostSite→Prop
  | .finite _ a=>a < L
  | .peak=>True
  | .post _ a=>a < L
def fits (L s:O):SecondSite→Prop
  | old u=>oldFits L u
  | peak=>True
  | tail a=>a≤s
def offset:SecondSite→O
  | old u=>PostSite.offset u
  | peak=>0
  | tail a=>a

theorem old_offset_lt (B:Base R n L) {u:PostSite} (h:oldFits L u):PostSite.offset u < L:=by
  cases u <;> first | exact h | exact B.pos
theorem offset_lt (B:Base R n L) (sL:s < L) {u:SecondSite} (h:fits L s u):offset u < L:=by
  cases u with
  | old u=>exact old_offset_lt B h
  | peak=>exact B.pos
  | tail a=>exact h.trans_lt sL

theorem fit_transfer {u:SecondSite} (h:fits L s u) (off:offset u < K):fits K s u:=by
  cases u with
  | old u=>cases u <;> first | exact off | trivial
  | peak=>trivial
  | tail a=>exact h

theorem old_lt (B:SecondPeriods R n L H) {u:PostSite} (h:oldFits L u):
    PostSite.point (secondRoot L) L u < secondRoot L+secondWidth L:=by
  have F:=B.infinity
  have pc:secondRoot L+L*ω+1<secondRoot L+secondWidth L:=by simpa [postWidth,←add_assoc] using F.C0_lt
  cases u with
  | finite k a=>exact (PostSite.finite_lt F.peak k h).trans ((lt_add_one (secondRoot L+L*ω)).trans pc)
  | peak=>exact ((lt_add_one (secondRoot L+L*ω)).trans pc)
  | post k a=>
    have lt:PostSite.point (secondRoot L) L (.post k a)< secondRoot L+postWidth L (k+1):=by
      rw [postWidth_succ,←add_assoc];exact (add_lt_add_iff_left _).2 h
    exact lt.trans (F.cap_lt _)
theorem lower (B:SecondPeriods R n L H) (u:SecondSite):secondRoot L≤point L u:=by
  cases u with
  | old u=>exact PostSite.lower _
  | peak=>exact B.infinity.Q_lt.le
  | tail a=>exact B.infinity.Q_lt.le.trans (le_self_add.trans le_self_add)
theorem upper (B:SecondPeriods R n L H) {u:SecondSite} (h:fits L s u):point L u≤secondCap L+s:=by
  cases u with
  | old u=>exact (old_lt B h).le.trans (le_self_add.trans le_self_add)
  | peak=>exact le_self_add.trans le_self_add
  | tail a=>exact (add_le_add_iff_left _).2 h

theorem site_of_point (B:SecondPeriods R n L H) {x:O} (hx:secondRoot L≤x) (xt:x≤secondCap L+s):
    ∃ u:SecondSite,fits L s u∧point L u=x:=by
  let Q:=secondRoot L
  let N:=Q+secondWidth L
  rcases lt_trichotomy x N with low|eq|high
  · rcases lt_trichotomy x (Q+L*ω) with lo|e|hi
    · obtain ⟨a,ea⟩:=exists_add_of_le hx
      have al:a < L*ω:=(add_lt_add_iff_left _).1 (ea ▸ lo)
      obtain ⟨m,hm⟩:=lt_mul_nat al
      obtain ⟨u,uf,ue⟩:=MultiFrame.code_of_offset B.base.pos (d:=0) (by simpa using hm)
      have ul:u.1 < m:=by
        rcases uf.1.lt_or_eq with p|e
        · exact p
        · exact False.elim (not_lt_zero (uf.2.2 e))
      exact ⟨.old (.finite u.1 u.2),uf.2.1 ul,by change Q+L*(u.1:O)+u.2=x;rw [add_assoc,←MultiFrame.off,ue,←ea]⟩
    · exact ⟨.old .peak,trivial,e.symm⟩
    · have ax:Q+(L*ω+1)≤x:=by simpa only [←add_assoc] using Order.add_one_le_of_lt hi
      obtain ⟨a,ea⟩:=exists_add_of_le ax
      have al:a < L*ω:=(add_lt_add_iff_left (Q+(L*ω+1))).1 (by rw [←ea];simpa [N,secondWidth,add_assoc] using low)
      obtain ⟨m,hm⟩:=lt_mul_nat al
      obtain ⟨u,uf,ue⟩:=MultiFrame.code_of_offset B.base.pos (d:=0) (by simpa using hm)
      have ul:u.1 < m:=by
        rcases uf.1.lt_or_eq with p|e
        · exact p
        · exact False.elim (not_lt_zero (uf.2.2 e))
      exact ⟨.old (.post u.1 u.2),uf.2.1 ul,by change Q+postWidth L u.1+u.2=x;rw [ea,←ue,postWidth,MultiFrame.off];simp only [add_assoc]⟩
  · exact ⟨.peak,trivial,eq.symm⟩
  · have tx:secondCap L≤x:=Order.add_one_le_of_lt high
    obtain ⟨a,ea⟩:=exists_add_of_le tx
    exact ⟨.tail a,(add_le_add_iff_left _).1 (ea ▸ xt),ea.symm⟩

def oldIndex:PostSite→ℕ
  | .post k _=>k
  | _=>0

theorem local_fit {u:PostSite} {m:ℕ} (h:oldFits L u) (um:oldIndex u < m):PostSite.localFits L m u:=by
  cases u with
  | finite k a=>exact h
  | peak=>trivial
  | post k a=>exact ⟨um.le,fun _=>h,fun e=>False.elim (um.ne e)⟩

def root:PostSite→Prop
  | .finite k a=>k=0∧a=0
  | _=>False

theorem old_root (B:SecondPeriods R n L H) {u:PostSite}:
    PostSite.point (secondRoot L) L u=secondRoot L↔root u:=by
  cases u with
  | finite k a=>exact PostSite.root_finite B.base k a
  | peak=>exact iff_of_false B.infinity.peak.Q_lt_M.ne' id
  | post k a=>exact iff_of_false (B.infinity.peak.Q_lt_M.trans (PostSite.peak_lt_post L (secondRoot L) k a)).ne' id

theorem old_peak_edge (B:SecondPeriods R n L H) {u:PostSite} (h:oldFits L u)
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (PostSite.point (secondRoot L) L u) (secondRoot L+secondWidth L)↔root u∧(j=1∨j=2):=by
  classical
  by_cases rt:root u
  · rw [(old_root B).2 rt]
    rcases j1.eq_or_lt with rfl|jr
    · exact iff_of_true (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn B.infinity.N_rowTwo) (by simp [rt])
    rcases (show 2≤j by omega).eq_or_lt with rfl|j3
    · exact iff_of_true B.infinity.N_rowTwo (by simp [rt])
    · exact iff_of_false ((B.builder 0).no3 (by omega) jn B.infinity.Q_lt) (by simp [rt,show j≠1 by omega,show j≠2 by omega])
  · have qx:secondRoot L < PostSite.point (secondRoot L) L u:=lt_of_le_of_ne (PostSite.lower _) (fun e=>rt ((old_root B).1 e.symm))
    exact iff_of_false (fun T=>B.infinity.inner_dead qx (old_lt B h) le_rfl (rowsN_mono B.base.hR le_rfl j1 jn T)) (by simp [rt])

theorem old_tail_edge (B:SecondPeriods R n L H) {u:PostSite} (h:oldFits L u) {a:O} (as':a≤s)
    (reach:R 1 (secondRoot L) (secondCap L+s)) {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (PostSite.point (secondRoot L) L u) (secondCap L+a)↔root u∧j=1:=by
  classical
  by_cases rt:root u
  · rw [(old_root B).2 rt]
    have lt:secondRoot L+secondWidth L < secondCap L+a:=(lt_add_one _).trans_le le_self_add
    rcases j1.eq_or_lt with rfl|jr
    · exact iff_of_true ((rowsN_laws1 B.base.hR B.base.n1).between reach (B.infinity.Q_lt.le.trans lt.le) ((add_le_add_iff_left _).2 as')) (by simp [rt])
    · exact iff_of_false (fun T=>B.no_extra_target lt (rowsN_mono B.base.hR (by decide) (by omega) jn T)) (by simp [rt,show j≠1 by omega])
  · have qx:secondRoot L < PostSite.point (secondRoot L) L u:=lt_of_le_of_ne (PostSite.lower _) (fun e=>rt ((old_root B).1 e.symm))
    exact iff_of_false (fun T=>B.infinity.inner_dead qx (old_lt B h) (le_self_add.trans le_self_add) (rowsN_mono B.base.hR le_rfl j1 jn T)) (by simp [rt])

theorem peak_tail_edge (B:SecondPeriods R n L H) {a:O} {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (secondRoot L+secondWidth L) (secondCap L+a)↔a=0∧j=1:=by
  rcases eq_zero_or_pos a with rfl|ap
  · simp only [add_zero,true_and]
    rcases j1.eq_or_lt with rfl|jr
    · exact iff_of_true B.infinity.N_succ rfl
    · refine iff_of_false ?_ (by omega)
      intro T
      have lim:=RnAllRowCore313.strict_row_target_isLimit B.base.hR B.base.hn (by omega) jn (lt_add_one (secondRoot L+secondWidth L)) T
      exact Order.not_isSuccLimit_succ (secondRoot L+secondWidth L) (by simpa [secondCap,Order.succ_eq_add_one] using lim)
  · exact iff_of_false (fun T=>B.infinity.N_sharp (lt_add_of_pos_right _ ap) (rowsN_mono B.base.hR le_rfl j1 jn T)) (by simp [ap.ne'])

theorem compare (B:SecondPeriods R n L H) (D:SecondPeriods R n K J)
    (reach:R 1 (secondRoot L) (secondCap L+s)) (reachK:R 1 (secondRoot K) (secondCap K+s))
    {u v:SecondSite} (uL:fits L s u) (vL:fits L s v) (uK:fits K s u) (vK:fits K s v)
    (uv:point L u < point L v):
    point K u < point K v∧∀ j,1≤j→j≤n→(R j (point K u) (point K v)↔R j (point L u) (point L v)):=by
  cases u with
  | old u=>
    cases v with
    | old v=>
      let m:=max (oldIndex u) (oldIndex v)+1
      have um:oldIndex u < m:=by dsimp [m];omega
      have vm:oldIndex v < m:=by dsimp [m];omega
      exact PostSite.local_compare (B.post_geometry m) (D.post_geometry m)
        (local_fit uL um) (local_fit vL vm) (local_fit uK um) (local_fit vK vm) uv
    | peak=>exact ⟨old_lt D uK,fun j j1 jn=>(old_peak_edge D uK j1 jn).trans (old_peak_edge B uL j1 jn).symm⟩
    | tail a=>exact ⟨(old_lt D uK).trans_le (le_self_add.trans le_self_add),
        fun j j1 jn=>(old_tail_edge D uK vK reachK j1 jn).trans (old_tail_edge B uL vL reach j1 jn).symm⟩
  | peak=>
    cases v with
    | old v=>exact False.elim ((old_lt B vL).not_gt uv)
    | peak=>exact False.elim (lt_irrefl _ uv)
    | tail a=>exact ⟨(lt_add_one (secondRoot K+secondWidth K)).trans_le le_self_add,
        fun j j1 jn=>(peak_tail_edge D j1 jn).trans (peak_tail_edge B j1 jn).symm⟩
  | tail a=>
    cases v with
    | old v=>exact False.elim ((old_lt B vL).le.trans (le_self_add.trans le_self_add) |>.not_gt uv)
    | peak=>exact False.elim ((show secondRoot L+secondWidth L≤secondCap L+a from le_self_add.trans le_self_add).not_gt uv)
    | tail b=>
      have ab:a < b:=(add_lt_add_iff_left (secondCap L)).1 uv
      exact ⟨(add_lt_add_iff_left _).2 ab,fun j j1 jn=>(D.global_shift ab.le j1 jn).trans (B.global_shift ab.le j1 jn).symm⟩

#print axioms site_of_point
#print axioms compare
end SecondSite
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
