import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostInfinity
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n r m:ℕ} {L H P A:O}
def DoubleP3 (R:Rows) (x:O):Prop:=
  ∃ a b c d,x < a∧a < b∧b < c∧c < d∧R 2 x a∧R 1 a b∧R 2 x c∧R 1 c d

theorem FullPost.no_double (F:FullPost R n L H A m):¬DoubleP3 R A:=by
  rintro ⟨y,z,u,v,xy,yz,zu,uv,two,one,two',one'⟩
  have e:=(F.p3_fixed xy yz two one).1
  have e':=(F.p3_fixed (xy.trans (yz.trans zu)) uv two' one').1
  exact (yz.trans zu).ne (e.trans e'.symm)

theorem DoubleP3.postAtOne {x:O} (T:DoubleP3 R x):PostAt R 1 x:=by
  obtain ⟨y,z,u,v,xy,yz,zu,uv,two,one,two',one'⟩:=T
  exact ⟨y,z,xy,yz,two,one,fun _=>u,fun i j ij=>False.elim (by have hi:=i.isLt;have hj:=j.isLt;change i.val < j.val at ij;omega),fun _=>⟨zu,two'⟩⟩
theorem DoubleP3.down_period (B:StrictPeriod R n L H P) (k:ℕ) {x:O}
    (T:DoubleP3 R (P*(k:O)+x)):DoubleP3 R x:=by
  obtain ⟨y,z,u,v,xy,yz,zu,uv,two,one,two',one'⟩:=T
  let Z:=P*(k:O)
  have ey:Z+(y-Z)=y:=Ordinal.add_sub_cancel_of_le (le_self_add.trans xy.le)
  have ez:Z+(z-Z)=z:=Ordinal.add_sub_cancel_of_le (le_self_add.trans (xy.trans yz).le)
  have eu:Z+(u-Z)=u:=Ordinal.add_sub_cancel_of_le (le_self_add.trans (xy.trans (yz.trans zu)).le)
  have ev:Z+(v-Z)=v:=Ordinal.add_sub_cancel_of_le (le_self_add.trans (xy.trans (yz.trans (zu.trans uv))).le)
  have xy':x < y-Z:=(add_lt_add_iff_left _).1 (by rwa [ey])
  have yz':y-Z < z-Z:=(add_lt_add_iff_left _).1 (by rwa [ey,ez])
  have zu':z-Z < u-Z:=(add_lt_add_iff_left _).1 (by rwa [ez,eu])
  have uv':u-Z < v-Z:=(add_lt_add_iff_left _).1 (by rwa [eu,ev])
  exact ⟨y-Z,z-Z,u-Z,v-Z,xy',yz',zu',uv',
    (B.shift_mul k xy'.le (by decide) B.base.hn).1 (by rwa [ey]),
    (B.shift_mul k yz'.le le_rfl B.base.n1).1 (by rwa [ey,ez]),
    (B.shift_mul k (xy'.trans (yz'.trans zu')).le (by decide) B.base.hn).1 (by rwa [eu]),
    (B.shift_mul k uv'.le le_rfl B.base.n1).1 (by rwa [eu,ev])⟩

theorem post_period_no_double (geom:∀ j≤r,PostPeriod R n L H (postPeriodCap L j) j)
    {x y:O} (xp:x < postPeriodCap L r) (py:postPeriodCap L r < y) (reach:R 1 x y):¬DoubleP3 R x:=by
  induction r generalizing x y with
  | zero=>intro T;exact (geom 0 le_rfl).count x xp y py reach T.postAtOne
  | succ r ih=>
    have B:=geom r (by omega)
    let P:=postPeriodCap L r
    let Q:=P*ω
    rcases lt_trichotomy x Q with low|eq|high
    · obtain ⟨k,hk⟩:=Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt B.period.pos.ne').1 low)
      have decomp:=Ordinal.div_add_mod x P
      rw [hk] at decomp
      let a:=x%P
      have al:a < P:=Ordinal.mod_lt _ B.period.pos.ne'
      have e:P*(k:O)+a=x:=decomp
      have xt:x < P*((k+1:ℕ):O):=by rw [←e,mul_succ_right];exact (add_lt_add_iff_left _).2 al
      have yQ:Q≤y:=le_self_add.trans py.le
      have lim:Order.IsSuccLimit Q:=(isNormal_mul_right B.period.pos).map_isSuccLimit isSuccLimit_omega0
      have rel:R 1 x (P*((k+1:ℕ):O)+1):=(rowsN_laws1 B.period.base.hR B.period.base.n1).between reach
        (xt.le.trans le_self_add) ((lim.add_one_lt (B.period.period_lt _)).le.trans yQ)
      have rr:R 1 a (P+1):=(B.period.shift_mul k (al.le.trans le_self_add) le_rfl B.period.base.n1).1
        (by rw [e,←add_assoc,←mul_succ_right];exact rel)
      intro T
      exact ih (fun j hj=>geom j (by omega)) al (lt_add_one _) rr (DoubleP3.down_period B.period k (e.symm ▸ T))
    · subst x;exact B.next_full.no_double
    · exact False.elim (B.next_full.full.stem.outside _ high xp.le _ py reach)

theorem SecondPeriods.no_double_below (B:SecondPeriods R n L H) {x:O} (xQ:x < secondRoot L) (reach:R 1 x (secondRoot L)):
    ¬DoubleP3 R x:=by
  obtain ⟨r,hx⟩:=B.cofinal xQ
  exact post_period_no_double (fun j _=>B.all j) hx (B.period_lt r) reach

#print axioms post_period_no_double
#print axioms SecondPeriods.no_double_below
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
