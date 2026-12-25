import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSelfConverse
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw RnGeneralWallShiftKappa
open RnCarlsonRecurrence (NoRow2Across)
open Walls3LaneMin1Source Walls3LocalizedIsoReflection
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H:O}
local notation "P" => L*ω+L
local notation "Q" => P*ω
local notation "Fcap" => Q+L+L

theorem no_root_two_global (B:Base R n L) (m:ℕ) {y:O} (xy:L*((m+1:ℕ):O)<y):
    ¬R 2 (L*((m+1:ℕ):O)) y := by
  intro T
  obtain ⟨b,eq⟩:=exists_add_of_le xy.le
  have bp:0<b:=by simpa [eq] using xy
  have rel: R 2 (L*((m+1:ℕ):O)) (L*((m+1:ℕ):O)+b):=eq ▸ T
  exact not_min1_of_rowTwo B.hR B.hn (lt_add_of_pos_right _ bp) ((B.up_root m b (by decide) B.hn).1 rel) B.m

/-- In one original period, any source reaching the cap
can have at most one proper row-two target anywhere. -/
theorem period_fork_impossible (B:Base R n L) {x y z:O} (xp:x<P) (reach:R 1 x P)
    (xy:x<y) (yz:y<z) (two:R 2 x y) (two':R 2 x z):False:=by
  rcases lt_or_ge x L with low|high
  · exact B.m x low ((rowsN_laws1 B.hR B.n1).between reach low.le (B.L_lt_top.le.trans le_self_add))
  obtain ⟨s,fit,eq⟩:=Site.site_of_point B high xp.le
  cases s with
  | finite m a =>
    change L*((m+1:ℕ):O)+a=x at eq
    have xH:x<L*((m+2:ℕ):O):=eq ▸ Site.fin_upper m fit
    have r:R 1 (L*((m+1:ℕ):O)+a) (L*((m+2:ℕ):O)):=
      eq.symm ▸ ((rowsN_laws1 B.hR B.n1).between reach xH.le ((B.mul_lt (m+2)).le.trans le_self_add))
    have az:=((Base.finite_block_next_type B m fit le_rfl B.n1).mp r).1
    rw [az,add_zero] at eq
    exact no_root_two_global B m (eq.symm ▸ xy) (eq.symm ▸ two)
  | tail a =>
    change L*ω+a=x at eq
    rcases eq_zero_or_pos a with rfl|ap
    · rw [add_zero] at eq
      have only (t:O) (xt:x<t) (rel:R 2 x t):t=P:=by
        rcases lt_trichotomy t P with low|e|high
        · have lo:L*ω≤t:=eq.symm ▸ xt.le
          obtain ⟨b,rfl⟩:=exists_add_of_le lo
          have bp:0<b:=by simpa [←eq] using xt
          have bl:b<L:=(add_lt_add_iff_left _).1 low
          exact False.elim (B.no_short b bp bl (eq.symm ▸ rel))
        · exact e
        · exact False.elim (no_second_top_target B high (eq.symm ▸ rel))
      exact yz.ne ((only y xy two).trans (only z (xy.trans yz) two').symm)
    · exact Base.after_root_cap_type B ap fit le_rfl B.n1 (eq.symm ▸ reach)
  | cap=>exact xp.ne eq.symm

theorem no_universal_fork_below_Q (B:LongBase R n L H) {x y z:O} (xy:x<y) (yz:y<z) (zQ:z<Q)
    (two:R 2 x y) (two':R 2 x z):∃ t<Q,x≤t∧¬R 1 x t := by
  have xQ:=xy.trans (yz.trans zQ)
  obtain ⟨m,hm⟩:=Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt B.pos.ne').1 xQ)
  have decomp:=Ordinal.div_add_mod x P
  rw [hm] at decomp
  let a:=x%P
  have al:a<P:=Ordinal.mod_lt _ B.pos.ne'
  have eq:P*(m:O)+a=x:=decomp
  let t:=P*((m+1:ℕ):O)
  have xa:x<t:=by change x<P*((m+1:ℕ):O);rw [←eq,mul_succ_right];exact (add_lt_add_iff_left _).2 al
  refine ⟨t,B.period_lt _,xa.le,fun T=>?_⟩
  have ax:P*(m:O)≤x:=eq ▸ le_self_add
  obtain ⟨b,eb⟩:=exists_add_of_le (ax.trans xy.le)
  obtain ⟨c,ec⟩:=exists_add_of_le (ax.trans (xy.trans yz).le)
  have ab:a<b:=(add_lt_add_iff_left _).1 (by rwa [eq,←eb])
  have bc:b<c:=(add_lt_add_iff_left _).1 (by rwa [←eb,←ec])
  have r:R 1 a P:=(cap_shift_mul B.base m al.le le_rfl B.base.n1).1 (by rw [eq,←mul_succ_right P m];exact T)
  have t1:R 2 a b:=(cap_shift_mul B.base m ab.le (by decide) B.base.hn).1 (by rwa [eq,←eb])
  have t2:R 2 a c:=(cap_shift_mul B.base m (ab.trans bc).le (by decide) B.base.hn).1 (by rwa [eq,←ec])
  exact period_fork_impossible B.base al r ab bc t1 t2

def universalForkMatrix : Matrix :=
  .conj (.neg (.le 2 1)) (.conj (.neg (.le 3 2)) (.conj (.row 2 1 2)
    (.conj (.row 2 1 3) (.neg (.conj (.le 1 0) (.neg (.row 1 1 0)))))))

theorem universalFork_eval (B:Base R n L) (x:Fin 3→O) (z:Fin 1→O):
    universalForkMatrix.eval R (·≤n) false (push 1 z (push 3 x fun _=>0)) ↔
      x 0<x 1∧x 1<x 2∧R 2 (x 0) (x 1)∧R 2 (x 0) (x 2)∧(x 0≤z 0→R 1 (x 0) (z 0)) := by
  simp [universalForkMatrix,Matrix.eval,push,not_le,B.hn,B.n1]

theorem no_third_target_Q (B:LongBase R n L H) {t:O} (ht:Fcap<t):¬R 2 Q t := by
  intro T
  have scope:universalForkMatrix.inScope ([3,1].sum+0):=by simp [universalForkMatrix,Matrix.inScope]
  have tr:=((B.base.hR.2 2 (by decide) B.base.hn _ _).1 T).2 [3,1] (by simp) 0 universalForkMatrix scope
    (fun _=>0) (fun _ h=>False.elim (Nat.not_lt_zero _ h))
  rw [sigma_two,sigma_two] at tr
  have up:∃ x:Fin 3→O,(∀ i,x i<t)∧∀ z:Fin 1→O,(∀ i,z i<t)→
      universalForkMatrix.eval R (·≤n) false (push 1 z (push 3 x fun _=>0)):=by
    refine ⟨![Q,Q+L,Fcap],?_,?_⟩
    · intro i
      fin_cases i <;> first | exact ((lt_add_of_pos_right _ B.base.pos).trans (lt_add_of_pos_right _ B.base.pos)).trans ht | exact (lt_add_of_pos_right _ B.base.pos).trans ht | exact ht
    · intro z hz
      apply (universalFork_eval B.base _ z).mpr
      refine ⟨lt_add_of_pos_right _ B.base.pos,lt_add_of_pos_right _ B.base.pos,B.Q_rowTwo,B.Q_second_rowTwo,fun h=>?_⟩
      exact (rowsN_laws1 B.base.hR B.base.n1).between (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn T) h (hz 0).le
  obtain ⟨x,xQ,univ⟩:=tr.mpr up
  obtain ⟨xy,yz,one,two,_⟩:=
    (universalFork_eval B.base x (fun _=>0)).mp (univ (fun _=>0) (fun _=>B.pos.trans (by simpa using B.period_lt 1)))
  obtain ⟨z,zQ,xz,no⟩:=no_universal_fork_below_Q B xy yz (xQ 2) one two
  exact no (((universalFork_eval B.base x (fun _=>z)).mp (univ (fun _=>z) (fun _=>zQ))).2.2.2.2 xz)

theorem fork_cap_no_successor (B:LongBase R n L H):¬ R 1 Fcap (Fcap+1) := by
  classical
  intro T
  obtain ⟨f,iso,fix,small⟩:=(rows1_iff_isoReflects B.base.hR B.base.n1 le_self_add).mp T {Q,Q+L} {Fcap}
    (fun x hx=>by
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact (lt_add_of_pos_right _ B.base.pos).trans (lt_add_of_pos_right _ B.base.pos)
      rw [Finset.mem_singleton.mp hx];exact lt_add_of_pos_right _ B.base.pos)
    (fun x hx=>by rw [Finset.mem_singleton.mp hx];exact ⟨le_rfl,lt_add_one _⟩)
  have fQ:=fix Q (Finset.mem_insert_self _ _)
  have fcap:=fix (Q+L) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have small':=small _ (Finset.mem_singleton_self _)
  have e:=iso.1 (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    (Finset.mem_union_right _ (Finset.mem_singleton_self _)) (lt_add_of_pos_right (Q+L) B.base.pos)
  rw [fcap] at e
  have rel:R 2 Q (f Fcap):=by
    have q:=(iso.2 _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)) 2 (by decide) B.base.hn).mpr B.Q_second_rowTwo
    simpa only [fQ] using q
  obtain ⟨a,eq⟩:=exists_add_of_le e.le
  have ap:0<a:=by simpa [eq] using e
  have al:a<L:=(add_lt_add_iff_left _).mp (eq ▸ small')
  exact no_short_after_second B a ap al (eq ▸ rel)

theorem no_rowTwo_across_fork_cap (B:LongBase R n L H) (γ:O):NoRow2Across R Fcap γ:=by
  intro u hu y uy ye r
  rcases lt_trichotomy u Q with l|eq|high
  · exact cap_omega_cut B.base u l y (le_self_add.trans (le_self_add.trans uy.le)) r
  · subst u;exact no_third_target_Q B uy r
  rcases lt_trichotomy u (Q+L) with low|eq|high'
  · obtain ⟨a,rfl⟩:=exists_add_of_le high.le
    have ap:0<a:=by simpa using high
    have al:a<L:=(add_lt_add_iff_left _).1 low
    exact no_second_inner_to_cap B ap al le_rfl B.base.n1
      ((rowsN_laws1 B.base.hR B.base.n1).between (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn r) low.le (le_self_add.trans uy.le))
  · subst u
    exact second_cap_no_successor B ((rowsN_laws1 B.base.hR B.base.n1).between
      (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn r) le_self_add
      ((Order.add_one_le_of_lt (lt_add_of_pos_right _ B.base.pos)).trans uy.le))
  rcases hu.lt_or_eq with low|eq
  · obtain ⟨a,rfl⟩:=exists_add_of_le high'.le
    have ap:0<a:=by simpa using high'
    have al:a<L:=(add_lt_add_iff_left _).1 low
    have h:R 1 (Q+L+a) Fcap:=(rowsN_laws1 B.base.hR B.base.n1).between
      (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn r) low.le uy.le
    exact B.base.m a al ((shift_after_second B al.le le_rfl le_rfl B.base.n1).1 h)
  · subst u
    exact fork_cap_no_successor B ((rowsN_laws1 B.base.hR B.base.n1).between
      (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn r) le_self_add (Order.add_one_le_of_lt uy))

theorem global_postfork_shift (B:LongBase R n L H) {a b:O} (ab:a≤b)
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (Fcap+a) (Fcap+b)↔ R j a b := by
  rcases eq_zero_or_pos a with rfl|ap
  · rcases eq_zero_or_pos b with rfl|bp
    · exact iff_of_true (rowsN_refl B.base.hR jn _) (rowsN_refl B.base.hR jn _)
    have no:¬R j (Fcap+0) (Fcap+b):=fun T=>fork_cap_no_successor B
      ((rowsN_laws1 B.base.hR B.base.n1).between (rowsN_mono B.base.hR le_rfl j1 jn (by simpa using T))
        le_self_add (Order.add_one_le_of_lt (lt_add_of_pos_right _ bp)))
    have no0:¬R j 0 b:=fun T=>(strict_row_source_isLimit B.base.hR (j:=j) (by omega) jn bp T).bot_lt.false
    exact iff_of_false no no0
  exact mainStructuralLemmaN B.base.hR B.base.hn b (no_rowTwo_across_fork_cap B b) a b ap ab le_rfl j j1 jn

#print axioms no_universal_fork_below_Q
#print axioms no_third_target_Q
#print axioms global_postfork_shift
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
