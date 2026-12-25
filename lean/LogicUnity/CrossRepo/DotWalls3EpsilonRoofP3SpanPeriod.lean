import LogicUnity.CrossRepo.DotWalls3EpsilonRoofP3Span
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H P A x t:O} {G:O→O→Prop}
namespace P3Span
theorem down_period (S:P3Span R n G) (B:StrictPeriod R n L H P) (k:ℕ)
    (T:G x t) (ax:P*(k:O)≤x):G (x-P*(k:O)) (t-P*(k:O)):=by
  apply S.down T ax
  intro a b Aa xa ab bt j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have le:a-P*(k:O)≤b-P*(k:O):=(add_le_add_iff_left _).1 (by rwa [ea,eb])
  simpa only [ea,eb] using B.shift_mul k le j1 jn

/-- The payload may reach the next period boundary, but not
strictly cross it. It shifts as a whole into one period. -/
theorem period_inside (S:P3Span R n G) (B:StrictPeriod R n L H P)
    (absent:∀ x < P,∀ y,P < y→R 1 x y→¬HasP3 R x) (T:G x t) (xQ:x < P*ω):
    ∃ x' t',t'≤P∧G x' t':=by
  obtain ⟨xt,row⟩:=S.span T
  obtain ⟨k,hk⟩:=Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt B.pos.ne').1 xQ)
  have decomp:=Ordinal.div_add_mod x P
  rw [hk] at decomp
  let a:=x%P
  have al:a < P:=Ordinal.mod_lt _ B.pos.ne'
  have e:P*(k:O)+a=x:=decomp
  let Z:=P*(k:O)
  have zx:Z≤x:=e ▸ le_self_add
  have tP:t≤P*((k+1:ℕ):O):=by
    by_contra! no
    have hz:Z≤t:=zx.trans xt.le
    let b:=t-Z
    have eb:Z+b=t:=Ordinal.add_sub_cancel_of_le hz
    have pb:P < b:=(add_lt_add_iff_left Z).1 (by rw [eb];change P*(k:O)+P<t;rw [←mul_succ_right];exact no)
    have rel:R 1 a b:=(B.shift_mul k (al.le.trans pb.le) le_rfl B.base.n1).1 (by rw [e,eb];exact row)
    exact absent a al b pb rel (by
      obtain ⟨y,z,xy,yz,two,one⟩:=S.p3 T
      let y':=y-Z
      let z':=z-Z
      have ey:Z+y'=y:=Ordinal.add_sub_cancel_of_le (zx.trans xy.le)
      have ez:Z+z'=z:=Ordinal.add_sub_cancel_of_le (zx.trans (xy.trans yz).le)
      have ay:a < y':=(add_lt_add_iff_left _).1 (by rwa [e,ey])
      have yz':y'< z':=(add_lt_add_iff_left _).1 (by rwa [ey,ez])
      exact ⟨y',z',ay,yz',(B.shift_mul k ay.le (by decide) B.base.hn).1 (by rwa [e,ey]),
        (B.shift_mul k yz'.le le_rfl B.base.n1).1 (by rwa [ey,ez])⟩)
  have U:=S.down_period B k T zx
  have tp:t-Z≤P:=(add_le_add_iff_left Z).1 (by rw [Ordinal.add_sub_cancel_of_le (zx.trans xt.le),←mul_succ_right P k];exact tP)
  exact ⟨_,_,tp,U⟩
end P3Span

theorem Period.toStrict (B:Period R n L H P):StrictPeriod R n L H P:=
  ⟨B.base,B.one,B.greatest,B.LP,B.absorb,B.shift,B.cut,
    fun x hx y hy rel=>B.reaches x hx ((rowsN_laws1 B.base.hR B.base.n1).between rel hx.le hy.le)⟩

namespace P3Span
theorem finite_period_inside (S:P3Span R n G) (r:ℕ) (geom:∀ j≤r,ForkPeriod R n L H (finitePeriod L j) (j+1))
    {s:O} (sL:s < L) (T:G x t) (tt:t≤finitePeriod L r+s):
    ∃ x' t',t'< L∧G x' t':=by
  induction r generalizing x t s with
  | zero=>exact S.base_all (geom 0 le_rfl).period.base sL T tt
  | succ r ih=>
    have B:=geom r (by omega)
    rcases lt_or_ge x (finitePeriod L r*ω) with low|high
    · obtain ⟨x',t',tl,U⟩:=S.period_inside B.period.toStrict
        (fun a ha y hy rel=>finite_period_no_p3 (fun j hj=>geom j (by omega)) ha
          ((rowsN_laws1 B.period.base.hR B.period.base.n1).between rel ha.le hy.le)) T low
      exact ih (fun j hj=>geom j (by omega)) B.period.base.pos U (by simpa using tl)
    · exact S.anchor_inside B.period.base B.next_anchor (by omega) sL T high tt

theorem finite_next_inside (S:P3Span R n G) (r:ℕ) (geom:∀ j≤r,ForkPeriod R n L H (finitePeriod L j) (j+1))
    {s:O} (sL:s < L) (T:G x t) (tt:t≤finitePeriod L (r+1)+s):
    ∃ x' t',t'< L∧G x' t':=by
  have B:=geom r le_rfl
  rcases lt_or_ge x (finitePeriod L r*ω) with low|high
  · obtain ⟨x',t',tl,U⟩:=S.period_inside B.period.toStrict
      (fun a ha y hy rel=>finite_period_no_p3 geom ha ((rowsN_laws1 B.period.base.hR B.period.base.n1).between rel ha.le hy.le)) T low
    exact S.finite_period_inside r geom B.period.base.pos U (by simpa using tl)
  · exact S.anchor_inside B.period.base B.next_anchor (by omega) sL T high tt

#print axioms period_inside
#print axioms finite_next_inside
end P3Span
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
