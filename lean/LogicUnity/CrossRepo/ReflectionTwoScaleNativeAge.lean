import LogicUnity.CrossRepo.ReflectionTwoScaleTransfer

/-! The abstract laminar geometry is the actual signed finite age's
endpoint geometry, not merely a separate point layout. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleNativeAge

open Ordinal Order TwoScaleCore TwoScaleExact LeastSelectors
open TransfiniteWaveInduction (rho cutoff D H)
open OrdinaryWaveTail (D_mul)
abbrev O := Ordinal.{0}

theorem D_translate (i j : O) : D (i+j)=D i+D j := by
  simp only [D_mul,mul_add]

theorem H_translate (i j : O) : H (i+j)=D i+H j := by
  rw [H,H,D_translate,add_assoc]

theorem represents {a c : O} (endp : Ends a c) :
    ∃ w : WaveGeometry.Wave, WaveGeometry.physical w.span=⟨a,c⟩ := by
  rcases endp with ⟨j,rfl,rfl⟩|⟨j,rfl,rfl⟩
  · let i := j/(rho*2)
    let r := j%(rho*2)
    have wp : 0 < rho*2 := mul_pos WaveGeometry.rho_pos (by exact_mod_cast (show (0:ℕ) < 2 by decide))
    have rs : r < rho*2 := mod_lt _ wp.ne'
    have split : D i+r=j := by
      rw [D_mul,OrdinaryWaveTail.w,←show rho*2=rho+rho from (by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one])]
      exact div_add_mod j (rho*2)
    refine ⟨.ordinary i ⟨r,rs⟩,?_⟩
    change WaveGeometry.physical (WaveGeometry.small i r)=⟨H j,D (j+1)⟩
    rw [WaveGeometry.physical_small,←split, H_translate,add_assoc,D_translate]
    have c1 : WaveGeometry.θ*WaveGeometry.slot i=D (D i) := by
      change WaveGeometry.θ*WaveGeometry.slot i=G i
      rw [macro_grid,theta_eq]
      rfl
    have c2 : WaveGeometry.ρ*WaveGeometry.slot r+WaveGeometry.ρ=H r := rfl
    have c3 : WaveGeometry.ρ*WaveGeometry.slot (r+1)=D (r+1) := rfl
    rw [c1,c2,c3]
  · refine ⟨.long j,?_⟩
    change WaveGeometry.physical (WaveGeometry.large j)=⟨D (center j),G (j+1)⟩
    rw [WaveGeometry.physical_large,long_head,macro_grid,mul_add,mul_one,theta_eq]
    rfl

theorem all_laminar {a c b d : O} (ac : Ends a c) (bd : Ends b d) :
    (a=b ∧ c=d) ∨ c < b ∨ d < a ∨ (b < a ∧ c < d) ∨ (a < b ∧ d < c) := by
  obtain ⟨x,xe⟩ := represents ac
  obtain ⟨y,ye⟩ := represents bd
  have m := (isNormal_mul_right WaveGeometry.rho_pos).strictMono
  rcases WaveGeometry.laminar x y with same|left|right|inner|outer
  · have eq : (⟨a,c⟩ : WaveGeometry.Span)=⟨b,d⟩ := xe.symm.trans ((congrArg WaveGeometry.physical same).trans ye)
    cases eq
    exact Or.inl ⟨rfl,rfl⟩
  · right; left
    have h : (WaveGeometry.physical x.span).roof < (WaveGeometry.physical y.span).head := m left
    rwa [xe,ye] at h
  · right; right; left
    have h : (WaveGeometry.physical y.span).roof < (WaveGeometry.physical x.span).head := m right
    rwa [xe,ye] at h
  · right; right; right; left
    have h := WaveGeometry.physical_preserves_inside inner
    rwa [xe,ye] at h
  · right; right; right; right
    have h := WaveGeometry.physical_preserves_inside outer
    rwa [xe,ye] at h

theorem no_three_actual {a b c d e f : O} (af : Ends a f) (be : Ends b e) (cd : Ends c d)
    (ab : a < b) (bc : b < c) (de : d < e) (ef : e < f) : False := by
  obtain ⟨x,xe⟩ := represents af
  obtain ⟨y,ye⟩ := represents be
  obtain ⟨z,ze⟩ := represents cd
  have left : WaveGeometry.Inside (WaveGeometry.physical z.span) (WaveGeometry.physical y.span) := by
    rw [ye,ze]; exact ⟨bc,de⟩
  have right : WaveGeometry.Inside (WaveGeometry.physical y.span) (WaveGeometry.physical x.span) := by
    rw [xe,ye]; exact ⟨ab,ef⟩
  exact WaveGeometry.no_three_nested (WaveGeometry.physical_reflects_inside left)
    (WaveGeometry.physical_reflects_inside right)

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleNativeAge

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleNativeAge.all_laminar
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleNativeAge.no_three_actual
