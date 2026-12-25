import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostUniversal
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open RnCarlsonRecurrence (NoRow2Across)
open scoped Ordinal
variable {R:Rows} {n r:ℕ} {L H P:O}

/-- Period with all ordinary finite templates and a finite
number of post-P3 targets. Its count bound is only for
sources genuinely crossing the period. -/
structure PostPeriod (R:Rows) (n:ℕ) (L H P:O) (r:ℕ):Prop where
  period:StrictPeriod R n L H P
  ordinary:∀ m:ℕ,∃ A,A+L*(m:O)≤P∧FullAnchor R n L H A m
  anchors:∀ m≤r,∃ A,A+postWidth L m≤P∧FullPost R n L H A m
  count:∀ x < P,∀ y,P < y→R 1 x y→¬PostAt R (r+1) x

namespace PostPeriod
local notation "Q" => P*ω
noncomputable def nextCap (L P:O) (r:ℕ):O:=P*ω+postWidth L (r+1)

theorem below_omega_count (B:PostPeriod R n L H P r) {x:O} (xQ:x < Q) (reach:R 1 x Q):¬PostAt R (r+1) x:=by
  intro F
  obtain ⟨k,hk⟩:=Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt B.period.pos.ne').1 xQ)
  have decomp:=Ordinal.div_add_mod x P
  rw [hk] at decomp
  let a:=x%P
  have al:a < P:=Ordinal.mod_lt _ B.period.pos.ne'
  have eq:P*(k:O)+a=x:=decomp
  have xt:x < P*((k+1:ℕ):O):=by rw [←eq,mul_succ_right];exact (add_lt_add_iff_left _).2 al
  have Y:P*((k+1:ℕ):O)+1 < Q:=by
    have lim:Order.IsSuccLimit Q:=(isNormal_mul_right B.period.pos).map_isSuccLimit isSuccLimit_omega0
    exact lim.add_one_lt (B.period.period_lt _)
  have rel:R 1 x (P*((k+1:ℕ):O)+1):=(rowsN_laws1 B.period.base.hR B.period.base.n1).between reach
    (xt.le.trans le_self_add) Y.le
  have rr:R 1 a (P+1):=(B.period.shift_mul k (al.le.trans le_self_add) le_rfl B.period.base.n1).1
    (by rw [eq,←add_assoc,←mul_succ_right P k];exact rel)
  exact B.count a al (P+1) (lt_add_one _) rr (PostAt.down_period B.period k (eq.symm ▸ F))

theorem no_universal (B:PostPeriod R n L H P r):¬UniversalPostBelow R (r+1) Q:=by
  intro T
  obtain ⟨f,fb,fw,reach⟩:=T
  have all:R 1 (f 0) Q:=by
    apply rowsN_closed1 B.period.base.hR B.period.base.n1 _ _ (fb 0).le
    intro p pp
    have lim:Order.IsSuccLimit Q:=(isNormal_mul_right B.period.pos).map_isSuccLimit isSuccLimit_omega0
    let t:=max (f 0) (p+1)
    exact ⟨t,(lt_add_one p).trans_le (le_max_right _ _),max_lt (fb 0) (lim.add_one_lt pp),reach _ (max_lt (fb 0) (lim.add_one_lt pp)) (le_max_left _ _)⟩
  exact B.below_omega_count (fb 0) all fw.postAt

theorem geometry (B:PostPeriod R n L H P r) (m:ℕ) (mr:m≤r+1):PostGeometry R n L H Q m:=by
  induction m with
  | zero=>exact PostGeometry.init (B.period.infinite_fork B.ordinary) B.period.omega_reach
  | succ m ih=>
    have F:=ih (by omega)
    obtain ⟨A,fit,G⟩:=B.anchors m (by omega)
    have builder:=B.period.section_builder (F.stems m le_rfl) ⟨A,fit,G.full,F.eq_on G.geometry m le_rfl le_rfl⟩
    exact F.extend builder

theorem no_extra (B:PostPeriod R n L H P r) {t:O} (ht:nextCap L P r < t):¬R 2 Q t:=by
  intro T
  apply B.no_universal
  apply (universalPost_transfer B.period.base.hR B.period.base.hn
    (B.period.pos.trans_le (Ordinal.le_mul_left P omega0_pos)) (B.period.pos.trans (by exact (Ordinal.le_mul_left P omega0_pos).trans_lt (le_self_add.trans_lt ht))) T).mpr
  have F:=B.geometry (r+1) le_rfl
  have M:Q+L*ω< Q+postWidth L 0:=by simpa [postWidth,←add_assoc] using lt_add_one (Q+L*ω)
  let f:Fin (r+1)→O:=fun i=>Q+postWidth L (i.val+1)
  have fm:StrictMono f:=by
    intro i j ij
    change Q+postWidth L (i.val+1)< Q+postWidth L (j.val+1)
    exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 ((mul_lt_mul_iff_right₀ B.period.base.pos).2
      (by exact_mod_cast Nat.succ_lt_succ ij)))
  have fr:∀ i,Q+postWidth L 0 < f i∧R 2 Q (f i):=by
    intro i
    refine ⟨?_,F.targets _ (by omega) (by omega)⟩
    exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 ((mul_lt_mul_iff_right₀ B.period.base.pos).2
      (by exact_mod_cast Nat.succ_pos i.val)))
  refine universalPost_of Q (Q+L*ω) (Q+postWidth L 0) f F.peak.Q_lt_M M F.peak.M_rowTwo
    (by simpa [postWidth,←add_assoc] using F.peak.M_succ) fm fr
    (le_self_add.trans_lt ht) (M.trans_le ((add_le_add_iff_left _).2 (postWidth_mono L (Nat.zero_le _))) |>.trans ht)
    (((add_le_add_iff_left _).2 (postWidth_mono L (Nat.zero_le _))).trans_lt ht) ?_ ?_
  · intro i;exact ((add_le_add_iff_left _).2 (postWidth_mono L (by omega : i.val+1≤r+1))).trans_lt ht
  · intro z zt hz
    exact (rowsN_laws1 B.period.base.hR B.period.base.n1).between
      (rowsN_mono B.period.base.hR le_rfl (by decide) B.period.base.hn T) hz zt.le

theorem global_cut (B:PostPeriod R n L H P r) (γ:O):NoRow2Across R (nextCap L P r) γ:=by
  intro x xc y cy ye rel
  by_cases eq:x=Q
  · subst x;exact B.no_extra cy rel
  · exact ((B.geometry (r+1) le_rfl).stems (r+1) le_rfl).closed_cut B.period.base.hR B.period.base.hn eq xc cy rel

theorem global_shift (B:PostPeriod R n L H P r) {a b:O} (ab:a≤b) {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (nextCap L P r+a) (nextCap L P r+b)↔R j a b:=by
  rcases eq_zero_or_pos a with rfl|ap
  · rcases eq_zero_or_pos b with rfl|bp
    · exact iff_of_true (rowsN_refl B.period.base.hR jn _) (rowsN_refl B.period.base.hR jn _)
    have F:Section R n Q (postWidth L (r+1)) H:=(B.geometry (r+1) le_rfl).stems (r+1) le_rfl
    have no:¬R j (nextCap L P r+0) (nextCap L P r+b):=fun T=>F.outside _
      (lt_add_of_pos_right _ F.Wpos) le_rfl _ (lt_add_of_pos_right _ bp)
      (rowsN_mono B.period.base.hR le_rfl j1 jn (by simpa [nextCap] using T))
    have no0:¬R j 0 b:=fun T=>(strict_row_source_isLimit B.period.base.hR (j:=j) (by omega) jn bp T).bot_lt.false
    exact iff_of_false no no0
  exact mainStructuralLemmaN B.period.base.hR B.period.base.hn b (B.global_cut b) a b ap ab le_rfl j j1 jn

theorem next_full (B:PostPeriod R n L H P r):FullPost R n L H Q (r+1):=by
  have F:=B.geometry (r+1) le_rfl
  exact ⟨F,⟨F.stems _ le_rfl,fun b bp T=>B.no_extra ((add_lt_add_iff_left _).2 bp) T,
    fun a b ab j j1 jn=>B.global_shift ab j1 jn⟩⟩

theorem next_period (B:PostPeriod R n L H P r) (abs:nextCap L P r+H=H):
    PostPeriod R n L H (nextCap L P r) (r+1):=by
  have F:=B.next_full
  have pc:P≤nextCap L P r:=(Ordinal.le_mul_left P omega0_pos).trans le_self_add
  have qc:Q≤nextCap L P r:=le_self_add
  refine ⟨⟨B.period.base,B.period.one,B.period.greatest,B.period.LP.trans pc,abs,
    fun a b ab j j1 jn=>B.global_shift ab j1 jn,B.global_cut,?_⟩,?_,?_,?_⟩
  · intro x xc y cy rel
    rcases lt_trichotomy x Q with low|eq|high
    · exact (B.period.omega_profile.one x low _ le_rfl B.period.omega_bound).1
        ((rowsN_laws1 B.period.base.hR B.period.base.n1).between rel low.le (qc.trans cy.le))
    · exact eq ▸ F.geometry.rootReach
    · exact False.elim (F.full.stem.outside x high xc.le y cy rel)
  · intro m
    obtain ⟨A,fit,G⟩:=B.ordinary m
    exact ⟨A,fit.trans pc,G⟩
  · intro m mr
    rcases lt_or_ge r m with high|low
    · have e:m=r+1:=by omega
      subst m;exact ⟨Q,le_rfl,F⟩
    · obtain ⟨A,fit,G⟩:=B.anchors m low
      exact ⟨A,fit.trans pc,G⟩
  · intro x xc y cy rel post
    rcases lt_trichotomy x Q with low|eq|high
    · exact B.below_omega_count low ((rowsN_laws1 B.period.base.hR B.period.base.n1).between rel low.le (qc.trans cy.le))
        (PostAt.mono (by omega) post)
    · exact F.no_more (eq ▸ post)
    · exact F.full.stem.outside x high xc.le y cy rel

#print axioms geometry
#print axioms no_extra
#print axioms next_period
end PostPeriod

theorem LimitPeriods.as_post_period (B:LimitPeriods R n L H) (abs:limitCap L+H=H):PostPeriod R n L H (limitCap L) 0:=by
  have F:=B.full_post
  refine ⟨B.strict_period abs,B.all_finite_anchors,?_,?_⟩
  · intro m mr
    have e:m=0:=by omega
    subst m;exact ⟨limitRoot L,by simp [limitCap,limitTarget,postWidth,←add_assoc],F⟩
  · intro x xc y cy rel post
    rcases lt_trichotomy x (limitRoot L) with low|eq|high
    · exact B.no_p3_below low ((rowsN_laws1 B.base.hR B.base.n1).between rel low.le
        (B.Q_lt_M.le.trans (le_self_add.trans cy.le))) post.p3
    · exact F.no_more (eq ▸ post)
    · exact F.full.stem.outside x high (by simpa [postWidth,limitCap,limitTarget,←add_assoc] using xc.le) y
        (by simpa [postWidth,limitCap,limitTarget,←add_assoc] using cy) rel

#print axioms LimitPeriods.as_post_period
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
