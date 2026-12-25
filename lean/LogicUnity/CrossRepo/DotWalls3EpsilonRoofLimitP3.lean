import LogicUnity.CrossRepo.DotWalls3EpsilonRoofLimitTarget
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n r m:ℕ} {L H A P x:O}
def HasP3 (R:Rows) (x:O):Prop:=∃ y z,x < y∧y < z∧R 2 x y∧R 1 y z

theorem FullAnchor.no_p3 (B:Base R n L) (F:FullAnchor R n L H A m):¬HasP3 R A:=by
  rintro ⟨y,z,xy,yz,two,one⟩
  obtain ⟨b,eb⟩:=exists_add_of_le xy.le
  have bp:0 < b:=by simpa [eb] using xy
  obtain ⟨k,kp,km,be⟩:=F.only b bp (eb ▸ two)
  have e:y=A+L*(k:O):=by rw [eb,be]
  exact F.closed.stop k kp km ((rowsN_laws1 B.hR B.n1).between (e ▸ one) le_self_add (Order.add_one_le_of_lt (e ▸ yz)))

theorem Period.down_p3 (B:Period R n L H P) (k:ℕ) {a:O} (F:HasP3 R (P*(k:O)+a)):HasP3 R a:=by
  obtain ⟨y,z,xy,yz,two,one⟩:=F
  let Z:=P*(k:O)
  have ey:Z+(y-Z)=y:=Ordinal.add_sub_cancel_of_le (le_self_add.trans xy.le)
  have ez:Z+(z-Z)=z:=Ordinal.add_sub_cancel_of_le (le_self_add.trans (xy.trans yz).le)
  have ab:a < y-Z:=(add_lt_add_iff_left _).1 (by rw [ey];exact xy)
  have bc:y-Z < z-Z:=(add_lt_add_iff_left _).1 (by rwa [ey,ez])
  exact ⟨y-Z,z-Z,ab,bc,(B.shift_mul k ab.le (by decide) B.base.hn).1 (by rwa [ey]),
    (B.shift_mul k bc.le le_rfl B.base.n1).1 (by rwa [ey,ez])⟩

theorem base_no_p3 (B:Base R n L) {x:O} (xp:x < L*ω+L) (reach:R 1 x (L*ω+L)):¬HasP3 R x:=by
  rintro ⟨y,z,xy,yz,two,one⟩
  rcases lt_or_ge x L with low|high
  · exact B.m x low ((rowsN_laws1 B.hR B.n1).between reach low.le (B.L_lt_top.le.trans le_self_add))
  obtain ⟨s,fit,eq⟩:=Site.site_of_point B high xp.le
  cases s with
  | finite m a =>
    change L*((m+1:ℕ):O)+a=x at eq
    have xH:x < L*((m+2:ℕ):O):=eq ▸ Site.fin_upper m fit
    have rel:R 1 (L*((m+1:ℕ):O)+a) (L*((m+2:ℕ):O)):=
      eq.symm ▸ ((rowsN_laws1 B.hR B.n1).between reach xH.le ((B.mul_lt (m+2)).le.trans le_self_add))
    have az:=((Base.finite_block_next_type B m fit le_rfl B.n1).mp rel).1
    rw [az,add_zero] at eq
    exact no_root_two_global B m (eq.symm ▸ xy) (eq.symm ▸ two)
  | tail a =>
    change L*ω+a=x at eq
    rcases eq_zero_or_pos a with rfl|ap
    · rw [add_zero] at eq
      have only:y=L*ω+L:=by
        rcases lt_trichotomy y (L*ω+L) with low|e|high
        · have lo:L*ω≤y:=eq.symm ▸ xy.le
          obtain ⟨b,rfl⟩:=exists_add_of_le lo
          have bp:0 < b:=by simpa [←eq] using xy
          have bl:b < L:=(add_lt_add_iff_left _).1 low
          exact False.elim (B.no_short b bp bl (eq.symm ▸ two))
        · exact e
        · exact False.elim (no_second_top_target B high (eq.symm ▸ two))
      exact cap_no_successor B ((rowsN_laws1 B.hR B.n1).between (only ▸ one) le_self_add (Order.add_one_le_of_lt (only ▸ yz)))
    · exact Base.after_root_cap_type B ap fit le_rfl B.n1 (eq.symm ▸ reach)
  | cap => exact xp.ne eq.symm

theorem finite_period_no_p3 (geom:∀ j≤r,ForkPeriod R n L H (finitePeriod L j) (j+1))
    {x:O} (xp:x < finitePeriod L r) (reach:R 1 x (finitePeriod L r)):¬HasP3 R x:=by
  induction r generalizing x with
  | zero=>exact base_no_p3 (geom 0 le_rfl).period.base xp reach
  | succ r ih=>
    have B:=geom r (by omega)
    let P:=finitePeriod L r
    let Q:=P*ω
    rcases lt_trichotomy x Q with low|eq|high
    · obtain ⟨k,hk⟩:=Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt B.period.pos.ne').1 low)
      have decomp:=Ordinal.div_add_mod x P
      rw [hk] at decomp
      let a:=x%P
      have al:a < P:=Ordinal.mod_lt _ B.period.pos.ne'
      have e:P*(k:O)+a=x:=decomp
      have xt:x < P*((k+1:ℕ):O):=by rw [←e,mul_succ_right];exact (add_lt_add_iff_left _).2 al
      have rel:R 1 x (P*((k+1:ℕ):O)):=(rowsN_laws1 B.period.base.hR B.period.base.n1).between reach xt.le
        ((B.period.period_lt _).le.trans le_self_add)
      have rr:R 1 a P:=(B.period.shift_mul k al.le le_rfl B.period.base.n1).1 (by rw [e,←mul_succ_right];exact rel)
      intro T
      exact ih (fun j hj=>geom j (by omega)) al rr (Period.down_p3 B.period k (e.symm ▸ T))
    · subst x;exact FullAnchor.no_p3 B.period.base B.next_anchor
    · exact False.elim (B.builder.closed_inner_no_reach (B.builder.frame_all (r+1+1) le_rfl) high xp reach)

theorem LimitPeriods.no_p3_below (B:LimitPeriods R n L H) {x:O} (xQ:x < limitRoot L) (reach:R 1 x (limitRoot L)):
    ¬HasP3 R x:=by
  obtain ⟨r,hx⟩:=B.cofinal xQ
  exact finite_period_no_p3 (fun j _=>B.all j) hx
    ((rowsN_laws1 B.base.hR B.base.n1).between reach hx.le (B.period_lt r).le)

#print axioms finite_period_no_p3
#print axioms LimitPeriods.no_p3_below
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
