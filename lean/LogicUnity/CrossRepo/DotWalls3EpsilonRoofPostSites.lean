import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostPeriod
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n m:ℕ} {L K H J A A' s:O}

inductive PostSite
  | finite (k:ℕ) (a:O)
  | peak
  | post (k:ℕ) (a:O)
namespace PostSite
noncomputable def point (A L:O):PostSite→O
  | finite k a=>A+L*(k:O)+a
  | peak=>A+L*ω
  | post k a=>A+postWidth L k+a
def offset:PostSite→O
  | finite _ a=>a
  | peak=>0
  | post _ a=>a
def fits (L:O) (m:ℕ) (s:O):PostSite→Prop
  | finite _ a=>a < L
  | peak=>True
  | post k a=>MultiFrame.fits L m (s+1) (k,a)

theorem offset_lt (B:Base R n L) (sL:s < L) {u:PostSite} (hu:fits L m s u):offset u < L:=by
  cases u with
  | finite k a=>exact hu
  | peak=>exact B.pos
  | post k a=>
    have h:MultiFrame.fits L m (s+1) (k,a):=hu
    rcases h.1.lt_or_eq with low|eq
    · exact h.2.1 low
    · exact (Order.lt_add_one_iff.mp (h.2.2 eq)).trans_lt sL

theorem fit_transfer {u:PostSite} (hu:fits L m s u) (off:offset u < K):fits K m s u:=by
  cases u with
  | finite k a=>exact off
  | peak=>trivial
  | post k a=>exact ⟨hu.1,fun _=>off,hu.2.2⟩

theorem finite_lt (B:InfiniteFork R n L H A) (k:ℕ) {a:O} (ha:a < L):
    point A L (.finite k a)< A+L*ω:=by
  change A+L*(k:O)+a < A+L*ω
  have h:A+L*(k:O)+a < A+L*((k+1:ℕ):O):=by
    rw [mul_succ_right,←add_assoc];exact (add_lt_add_iff_left _).2 ha
  exact h.trans (B.cap_lt _)
theorem peak_lt_post (L A:O) (k:ℕ) (a:O):A+L*ω< point A L (.post k a):=by
  have h:A+L*ω< A+postWidth L 0:=by simp [postWidth,←add_assoc]
  exact h.trans_le (((add_le_add_iff_left _).2 (postWidth_mono L (Nat.zero_le k))).trans le_self_add)
theorem lower (u:PostSite):A≤point A L u:=by
  cases u with
  | finite k a=>exact le_self_add.trans le_self_add
  | peak=>exact le_self_add
  | post k a=>exact le_self_add.trans le_self_add
theorem upper (F:FullPost R n L H A m) {u:PostSite} (hu:fits L m s u):point A L u≤A+postWidth L m+s:=by
  cases u with
  | finite k a=>exact (finite_lt F.geometry.peak k hu).le.trans ((peak_lt_post L A m s).le)
  | peak=>exact (peak_lt_post L A m s).le
  | post k a=>
    have off:=MultiFrame.off_upper (show MultiFrame.fits L m (s+1) (k,a) from hu)
    have le:L*(k:O)+a≤L*(m:O)+s:=Order.lt_add_one_iff.mp (by simpa [MultiFrame.off,add_assoc] using off)
    change A+(L*ω+1+L*(k:O))+a≤A+(L*ω+1+L*(m:O))+s
    simpa only [add_assoc] using (add_le_add_iff_left (A+(L*ω+1))).2 le

theorem site_of_point (F:FullPost R n L H A m) {x:O} (hx:A≤x) (xt:x≤A+postWidth L m+s):
    ∃ u:PostSite,fits L m s u∧point A L u=x:=by
  rcases lt_trichotomy x (A+L*ω) with low|eq|high
  · obtain ⟨a,ea⟩:=exists_add_of_le hx
    have al:a < L*ω:=(add_lt_add_iff_left _).1 (ea ▸ low)
    obtain ⟨k,hk⟩:=lt_mul_nat al
    obtain ⟨u,uf,ue⟩:=MultiFrame.code_of_offset F.geometry.peak.base.pos (d:=0) (by simpa using hk)
    have ul:u.1 < k:=by
      rcases uf.1.lt_or_eq with p|e
      · exact p
      · exact False.elim (not_lt_zero (uf.2.2 e))
    exact ⟨.finite u.1 u.2,uf.2.1 ul,by change A+L*(u.1:O)+u.2=x;rw [add_assoc,←MultiFrame.off,ue,←ea]⟩
  · exact ⟨.peak,trivial,eq.symm⟩
  · have ax:A+(L*ω+1)≤x:=by simpa only [←add_assoc] using Order.add_one_le_of_lt high
    obtain ⟨a,ea⟩:=exists_add_of_le ax
    have al:a≤L*(m:O)+s:=(add_le_add_iff_left (A+(L*ω+1))).1 (by rw [←ea];simpa [postWidth,add_assoc] using xt)
    obtain ⟨u,uf,ue⟩:=MultiFrame.code_of_offset F.geometry.peak.base.pos (d:=s+1) (Order.lt_add_one_iff.mpr al |>.trans_eq (add_assoc _ _ _))
    exact ⟨.post u.1 u.2,uf,by change A+postWidth L u.1+u.2=x;rw [ea,←ue,postWidth,MultiFrame.off];simp only [add_assoc]⟩

theorem root_finite (B:Base R n L) (k:ℕ) (a:O):
    point A L (.finite k a)=A↔k=0∧a=0:=by
  constructor
  · intro e
    change A+L*(k:O)+a=A at e
    have z:L*(k:O)+a=0:=add_left_cancel (by change A+(L*(k:O)+a)=A+0;rw [←add_assoc,e,add_zero])
    have k0:k=0:=by
      by_contra! ne
      have p:0<(k:O):=by exact_mod_cast Nat.pos_of_ne_zero ne
      exact (mul_pos B.pos p).not_ge (le_self_add.trans_eq z)
    subst k;simpa using z
  · rintro ⟨rfl,rfl⟩;simp [point]

theorem finite_peak_edge (B:InfiniteFork R n L H A) {k:ℕ} {a:O} (aL:a < L)
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (point A L (.finite k a)) (A+L*ω)↔(k=0∧a=0)∧(j=1∨j=2):=by
  classical
  by_cases root:k=0∧a=0
  · rw [(root_finite B.base k a).2 root]
    rcases j1.eq_or_lt with rfl|jr
    · exact iff_of_true (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn B.M_rowTwo) (by simp [root])
    rcases (show 2≤j by omega).eq_or_lt with rfl|j3
    · exact iff_of_true B.M_rowTwo (by simp [root])
    · exact iff_of_false ((B.builder 0).no3 (by omega) jn B.Q_lt_M) (by simp [root,show j≠1 by omega,show j≠2 by omega])
  · have qx:A < point A L (.finite k a):=lt_of_le_of_ne (lower _) (fun e=>root ((root_finite B.base k a).1 e.symm))
    exact iff_of_false (fun T=>B.inner_dead qx (finite_lt B k aL) le_rfl (rowsN_mono B.base.hR le_rfl j1 jn T)) (by simp [root])

theorem post_target_iff (F:FullPost R n L H A m) {k:ℕ} {a:O} (fit:fits L m s (.post k a)):
    R 2 A (point A L (.post k a))↔0 < k∧a=0:=by
  have B:=F.geometry.peak.base
  have kk:k≤m:=fit.1
  rcases eq_zero_or_pos a with rfl|ap
  · rcases Nat.eq_zero_or_pos k with rfl|kp
    · refine iff_of_false ?_ (by simp)
      intro T
      have lim:=RnAllRowCore313.strict_row_target_isLimit B.hR B.hn le_rfl B.hn
        (lt_add_of_pos_right A (zero_le.trans_lt (lt_add_one (L*ω)))) (by simpa [point,postWidth] using T)
      exact Order.not_isSuccLimit_succ (A+L*ω) (by simpa [←add_assoc,Order.succ_eq_add_one] using lim)
    · exact iff_of_true (by simpa [point] using F.geometry.targets k kp kk) ⟨kp,rfl⟩
  · refine iff_of_false ?_ (by simp [ap.ne'])
    intro T
    rcases kk.lt_or_eq with low|eq
    · have aL:a < L:=fit.2.1 low
      exact (F.geometry.opens k low).noafter _ (lt_add_of_pos_right _ ap) ((add_lt_add_iff_left _).2 aL) (by simpa [point,←add_assoc] using T)
    · subst k
      exact F.full.noafter _ (lt_add_of_pos_right _ ap) (by simpa [point,←add_assoc] using T)

theorem finite_post_edge (F:FullPost R n L H A m) {k l:ℕ} {a b:O} (aL:a < L)
    (fit:fits L m s (.post l b)) (reach:R 1 A (A+postWidth L m+s))
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (point A L (.finite k a)) (point A L (.post l b))↔(k=0∧a=0)∧(j=1∨j=2∧0 < l∧b=0):=by
  let B:=F.geometry.peak
  classical
  by_cases root:k=0∧a=0
  · rw [(root_finite B.base k a).2 root]
    rcases j1.eq_or_lt with rfl|jr
    · exact iff_of_true ((rowsN_laws1 B.base.hR B.base.n1).between reach (lower _) (upper F fit)) (by simp [root])
    rcases (show 2≤j by omega).eq_or_lt with rfl|j3
    · simpa [root] using post_target_iff F fit
    · exact iff_of_false ((B.builder 0).no3 (by omega) jn (B.Q_lt_M.trans (peak_lt_post L A l b))) (by simp [root,show j≠1 by omega,show j≠2 by omega])
  · have qx:A < point A L (.finite k a):=lt_of_le_of_ne (lower _) (fun e=>root ((root_finite B.base k a).1 e.symm))
    exact iff_of_false (fun T=>B.inner_dead qx (finite_lt B k aL) (peak_lt_post L A l b).le
      (rowsN_mono B.base.hR le_rfl j1 jn T)) (by simp [root])

theorem peak_post_edge (B:InfiniteFork R n L H A) {k:ℕ} {a:O} {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (A+L*ω) (point A L (.post k a))↔k=0∧a=0∧j=1:=by
  rcases Nat.eq_zero_or_pos k with rfl|kp
  · rcases eq_zero_or_pos a with rfl|ap
    · simp only [true_and,point,postWidth,Nat.cast_zero,mul_zero,add_zero,←add_assoc]
      rcases j1.eq_or_lt with rfl|jr
      · exact iff_of_true B.M_succ rfl
      · refine iff_of_false ?_ (by omega)
        intro T
        have lim:=RnAllRowCore313.strict_row_target_isLimit B.base.hR B.base.hn (by omega) jn (lt_add_one (A+L*ω)) T
        exact Order.not_isSuccLimit_succ (A+L*ω) (by simpa [Order.succ_eq_add_one] using lim)
    · have lt:A+L*ω+1 < point A L (.post 0 a):=by simp [point,postWidth,←add_assoc,ap]
      exact iff_of_false (fun T=>B.M_sharp lt (rowsN_mono B.base.hR le_rfl j1 jn T)) (by simp [ap.ne'])
  · have lt:A+L*ω+1 < point A L (.post k a):=by
      change A+L*ω+1 < A+(L*ω+1+L*(k:O))+a
      rw [←add_assoc,←add_assoc]
      exact (lt_add_of_pos_right _ (mul_pos B.base.pos (by exact_mod_cast kp))).trans_le le_self_add
    exact iff_of_false (fun T=>B.M_sharp lt (rowsN_mono B.base.hR le_rfl j1 jn T)) (by simp [kp.ne'])

theorem later_edge (F:FullPost R n L H A m) {k l:ℕ} {a b:O}
    (uf:fits L m s (.post k a)) (vf:fits L m s (.post l b))
    (earlier:MultiFrame.Earlier (k,a) (l,b)) {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (point A L (.post k a)) (point A L (.post l b))↔k=l∧R j a b:=by
  have B:=F.geometry.peak.base
  rcases earlier with kl|⟨eq,ab⟩
  · have km:k < m:=kl.trans_le vf.1
    have aL:a < L:=uf.2.1 km
    let X:=A+postWidth L k
    have boundary:X+L≤point A L (.post l b):=by
      rw [add_assoc,←postWidth_succ]
      exact ((add_le_add_iff_left _).2 (postWidth_mono L (by omega : k+1≤l))).trans le_self_add
    have xl:point A L (.post k a)< X+L:=(add_lt_add_iff_left _).2 aL
    refine iff_of_false (fun T=>?_ ) (by simp [kl.ne])
    have row:R 1 (X+a) (X+L):=(rowsN_laws1 B.hR B.n1).between (rowsN_mono B.hR le_rfl j1 jn T) xl.le boundary
    rcases eq_zero_or_pos a with rfl|ap
    · exact (F.geometry.stems k uf.1).outside X (lt_add_of_pos_right _ (zero_le.trans_lt (lt_add_one _)) |>.trans_le ((add_le_add_iff_left _).2 le_self_add))
        le_rfl _ (lt_add_of_pos_right _ B.pos) (by simpa using row)
    · exact B.m _ aL ((F.geometry.shifts k km a L aL.le le_rfl 1 le_rfl B.n1).1 row)
  · change k=l at eq
    change a < b at ab
    subst l
    simp only [true_and]
    rcases uf.1.lt_or_eq with low|eq
    · exact F.geometry.shifts k low a b ab.le (vf.2.1 low).le j j1 jn
    · change k=m at eq;subst k;exact F.full.shift a b ab.le j j1 jn

#print axioms site_of_point
#print axioms post_target_iff
#print axioms later_edge
end PostSite
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
