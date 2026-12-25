import LogicUnity.CrossRepo.DotWalls3EpsilonRoofZetaExact
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal
open scoped Ordinal

/-- Multiples of ω^d give points of derivative depth d in
the epsilon enumeration. Together with the index gap theorem,
this identifies the self-depth indices exactly. -/
theorem transDepth_multiples (d:O) {β:O} (bp:0 < β):
    TransDepth d (ε_ (ω^d*β)) := by
  induction d using WellFoundedLT.induction generalizing β with
  | ind d ih =>
    rw [TransDepth]
    refine ⟨omega0_opow_epsilon _,fun e ed b bi=>?_⟩
    have dp:0 < d:=zero_le.trans_lt ed
    obtain ⟨g,eg⟩:=exists_add_of_le ed.le
    have gp:0 < g:=by simpa [eg] using ed
    have eq:ω^d*β=ω^e*(ω^g*β):=by rw [eg,opow_add,mul_assoc]
    have gl:Order.IsSuccLimit (ω^g*β):=Ordinal.isSuccLimit_mul_left
      (Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 gp.ne') bp
    have dl:Order.IsSuccLimit (ω^d*β):=Ordinal.isSuccLimit_mul_left
      (Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 dp.ne') bp
    letI:Nonempty (Set.Iio (ω^d*β)):=⟨⟨0,dl.bot_lt⟩⟩
    have norm:Order.IsNormal (epsilon:O→O):=isNormal_veblen 1
    rw [←dl.iSup_Iio,norm.map_iSup Ordinal.bddAbove_of_small] at bi
    obtain ⟨a,ba⟩:=Ordinal.lt_iSup_iff.mp bi
    have l:a.1 < ω^e*(ω^g*β):=a.2.trans_eq eq
    let t:=a.1/(ω^e)
    have op:0 < (ω:O)^e:=opow_pos _ omega0_pos
    have tl:t < ω^g*β:=(Ordinal.lt_mul_iff_div_lt op.ne').1 l
    have tp:0 < t+1:=zero_le.trans_lt (lt_add_one _)
    have tlt:t+1 < ω^g*β:=gl.add_one_lt tl
    have up:a.1 < ω^e*(t+1):=(Ordinal.lt_mul_iff_div_lt op.ne').2 (lt_add_one _)
    have low:ω^e*(t+1) < ω^d*β:=
      ((Ordinal.isNormal_mul_right op).strictMono tlt).trans_eq eq.symm
    exact ⟨ε_ (ω^e*(t+1)),ba.trans (norm.strictMono up),norm.strictMono low,ih e ed tp⟩

theorem self_depth_iff_epsilon_fixed {i:O}:TransDepth i i↔ε_ i=i := by
  constructor
  · exact self_depth_epsilon_fixed
  intro H
  have e:ω^i=i:=H ▸ omega0_opow_epsilon i
  have D:=transDepth_multiples i (β:=1) zero_lt_one
  rwa [mul_one,e,H] at D

#print axioms transDepth_multiples
#print axioms self_depth_iff_epsilon_fixed
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
