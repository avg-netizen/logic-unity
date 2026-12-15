import LogicUnity.CrossRepo.ReflectionNativeBracedChart

/-! The five ordinal pieces of the finite and infinite brackets. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FivePieceBraces

open Ordinal Order TaggedSumGame VaryingSumGame BracketGames
open AllFiniteScales PoweredCuts NativeBracedChart
open FiniteScaleGeometry FiniteScaleGrid
open FirstDoubleLimit (target source_lt)
open TripleLimitSource (triple target_lt_triple)
open TransfiniteWaveInduction (rho)
abbrev O := Ordinal.{0}

def lo (u v : O) : Fin 5 → O := ![0,u,u+1,v,v+1]
def hi (u v c : O) : Fin 5 → O := ![u,u+1,v,v+1,c]

def fiveCover {u v c : O} (uv : u+1<v) (vc : v+1<c) : Cover (Fin 5) c where
  lo := lo u v
  hi := hi u v c
  upper := by
    have u1 : u+1≤c := (uv.trans ((lt_add_one v).trans vc)).le
    have uc : u≤c := (lt_add_one u).le.trans u1
    have vv : v<c := (lt_add_one v).trans vc
    have vle := vv.le
    intro i
    fin_cases i <;> simp_all [hi]
  separated := by
    have vu : u≤v := ((lt_add_one u).trans uv).le
    have vu' : u<v := (lt_add_one u).trans uv
    have ux : u≤v+1 := vu.trans (lt_add_one _).le
    have uy : u+1≤v+1 := uv.le.trans (lt_add_one _).le
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [lo,hi]
  covers := by
    intro z zc
    by_cases zu : z<u
    · exact ⟨0,zero_le,zu⟩
    by_cases zz : z<u+1
    · exact ⟨1,le_of_not_gt zu,zz⟩
    by_cases zv : z<v
    · exact ⟨2,le_of_not_gt zz,zv⟩
    by_cases zv' : z<v+1
    · exact ⟨3,le_of_not_gt zv,zv'⟩
    · exact ⟨4,le_of_not_gt zv',zc⟩

theorem headPt {u v c : O} (uv : u+1<v) (vc : v+1<c)
    (x : Pos (Fiber (fiveCover uv vc))) : x.idx=1 ↔ (eval (fiveCover uv vc) x).val=u := by
  constructor
  · rintro h
    obtain ⟨i,x⟩ := x
    change i=1 at h
    subst i
    exact le_antisymm ((lt_add_one_iff).mp x.prop.2) x.prop.1
  · intro eq
    let y : Pos (Fiber (fiveCover uv vc)) := ⟨1,⟨u,le_rfl,lt_add_one _⟩⟩
    have e : x=y := eval_inj _ (Subtype.ext eq)
    exact congrArg Pos.idx e

theorem roofPt {u v c : O} (uv : u+1<v) (vc : v+1<c)
    (x : Pos (Fiber (fiveCover uv vc))) : x.idx=3 ↔ (eval (fiveCover uv vc) x).val=v := by
  constructor
  · rintro h
    obtain ⟨i,x⟩ := x
    change i=3 at h
    subst i
    exact le_antisymm ((lt_add_one_iff).mp x.prop.2) x.prop.1
  · intro eq
    let y : Pos (Fiber (fiveCover uv vc)) := ⟨3,⟨v,le_rfl,lt_add_one _⟩⟩
    have e : x=y := eval_inj _ (Subtype.ext eq)
    exact congrArg Pos.idx e

theorem limited_no_cross {k : ℕ} {q s : O} (ql : IsSuccLimit q) (eq : s=width k*q)
    (i : O) (l : low k i<s) : high k i<s := by
  rw [eq,low] at l
  have lt := (isNormal_mul_right (width_pos k)).strictMono.lt_iff_lt.mp l
  have h := ql.isSuccPrelimit.succ_lt lt
  rw [succ_eq_add_one,add_assoc,show (1:O)+1=2 by norm_num] at h
  rw [eq,high]
  exact (isNormal_mul_right (width_pos k)).strictMono h

theorem limited_not_head {k : ℕ} {q s : O} (ql : IsSuccLimit q) (eq : s=width k*q)
    (i : O) : low k i≠s := by
  intro h
  have e : 2*i+1=q := (isNormal_mul_right (width_pos k)).strictMono.injective (h.trans eq)
  have l : 2*i<q := e ▸ lt_add_one _
  have r := ql.isSuccPrelimit.succ_lt l
  rw [succ_eq_add_one,e] at r
  exact (lt_irrefl _) r

theorem limited_no_cross_succ {k : ℕ} {q s : O} (ql : IsSuccLimit q) (eq : s=width k*q)
    (i : O) (l : low k i<s+1) : high k i<s+1 := by
  have lt := lt_of_le_of_ne (lt_add_one_iff.mp l) (limited_not_head ql eq i)
  exact (limited_no_cross ql eq i lt).trans (lt_add_one _)

theorem finite_increasing {a b : O} (p : PairAtSomeScale a b) : a<b := by
  obtain ⟨k,i,rfl,rfl⟩ := p; exact low_lt_high _ _

theorem infinite_brace_nc (i : Fin 5) {a b : O}
    (al : a<lo limit target i) (p : PairAtSomeScale a b) : b<lo limit target i := by
  obtain ⟨k,j,rfl,rfl⟩ := p
  have e₁ : limit=width k*limit := (PostLimitUniform.width_mul_limit k).symm
  have e₂ : target=width k*target := by
    unfold target
    rw [mul_add,PostLimitUniform.width_mul_limit]
  fin_cases i
  · exact ((not_lt_of_ge zero_le) al).elim
  · exact limited_no_cross PostLimitUniform.limit_isLimit e₁ j al
  · exact limited_no_cross_succ PostLimitUniform.limit_isLimit e₁ j al
  · exact limited_no_cross ExceptionalScaleCore.target_limit e₂ j al
  · exact limited_no_cross_succ ExceptionalScaleCore.target_limit e₂ j al

theorem infinite_uv : limit+1<target :=
  (isNormal_add_right limit).strictMono (one_lt_omega0.trans_le (Ordinal.right_le_opow _ rho_gt_one))

theorem infinite_vc : target+1<triple :=
  (isNormal_add_right target).strictMono (one_lt_omega0.trans_le (Ordinal.right_le_opow _ rho_gt_one))

noncomputable abbrev infCover := fiveCover infinite_uv infinite_vc

noncomputable def infIso :
    RowIso (bracedRows (FiberRows infCover) 1 3) (OpenRows triple) :=
  bracedIso infCover (fun _ zc => PostInfiniteUniform.exact_below_triple zc)
    (fun p => finite_increasing p) infinite_brace_nc
    (headPt infinite_uv infinite_vc) (roofPt infinite_uv infinite_vc)

noncomputable def fHead (h : ℕ) := width h
noncomputable def fRoof (h : ℕ) := width h*2

theorem fRoof_add (h : ℕ) : fRoof h=fHead h+fHead h := by
  unfold fRoof fHead
  rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]

theorem finite_uv (h : ℕ) : fHead h+1<fRoof h := by
  rw [fRoof_add]
  exact (isNormal_add_right _).strictMono (UniformScaleCore.width_gt_one h)

theorem finite_vc (h : ℕ) : fRoof h+1<width (h+1) := by
  have less : (2:O)+1<rho := ((natCast_lt_omega0 3).trans_le (Ordinal.right_le_opow _ one_lt_omega0))
  rw [UniformScaleBands.width_step]
  have e : fRoof h+width h=width h*(2+1) := by rw [mul_add,mul_one,fRoof]
  exact ((isNormal_add_right _).strictMono (UniformScaleCore.width_gt_one h)).trans
    (e ▸ (isNormal_mul_right (width_pos h)).strictMono less)

noncomputable abbrev finCover (h : ℕ) := fiveCover (finite_uv h) ((finite_vc h).trans (width_lt_limit _))

theorem lo_le_end (h : ℕ) (i : Fin 5) : lo (fHead h) (fRoof h) i≤fRoof h+1 := by
  have uv := (finite_uv h).le
  have a : fHead h≤fRoof h+1 := ((lt_add_one _).le.trans uv).trans (lt_add_one _).le
  have b : fHead h+1≤fRoof h+1 := uv.trans (lt_add_one _).le
  fin_cases i <;> simp_all [lo]

theorem finite_brace_nc (h : ℕ) (i : Fin 5) {a b : O} (al : a<lo (fHead h) (fRoof h) i)
    (p : PairAtSomeScale a b ∧ ¬(a=fHead h ∧ b=fRoof h)) : b<lo (fHead h) (fRoof h) i := by
  obtain ⟨⟨k,j,rfl,rfl⟩,ne⟩ := p
  rcases lt_trichotomy k h with lt|rfl|gt
  · obtain ⟨t,e⟩ := width_factor lt
    have lq := width_limit t
    have rq : IsSuccLimit (width t*2) := by
      rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
      exact isSuccLimit_add _ lq
    have eb : fRoof h=width k*(width t*2) := by rw [fRoof,e,mul_assoc]
    fin_cases i
    · exact ((not_lt_of_ge zero_le) al).elim
    · exact limited_no_cross lq e j al
    · exact limited_no_cross_succ lq e j al
    · exact limited_no_cross rq eb j al
    · exact limited_no_cross_succ rq eb j al
  · have jn : j≠0 := by
      intro j0
      subst j
      exact ne ⟨by simp [low,fHead],by simp [high,fRoof]⟩
    have lg : fRoof k≤grid k j := by
      have g := (grid_normal k).strictMono.monotone (one_le_iff_pos.mpr (pos_iff_ne_zero.mpr jn))
      simpa [grid,fRoof] using g
    have ll : fRoof k+1≤low k j := add_one_le_iff.mpr
      (lg.trans_lt ((isNormal_mul_right (width_pos k)).strictMono (lt_add_one _)))
    exact ((not_lt_of_ge ll) (al.trans_le (lo_le_end k i))).elim
  · have ll : width k≤low k j := by
      simpa only [low,mul_one] using (isNormal_mul_right (width_pos k)).strictMono.monotone
        (show (1:O)≤2*j+1 from le_add_self)
    have ll' := ((finite_vc h).le.trans (AllFiniteScales.width_mono gt)).trans ll
    exact ((not_lt_of_ge ll') (al.trans_le (lo_le_end h i))).elim

noncomputable def finIso (h : ℕ) :
    RowIso (bracedRows (FiberRows (finCover h)) 1 3) (OpenRows limit) :=
  bracedIso (finCover h) (P:=fun a b => PairAtSomeScale a b ∧ ¬(a=fHead h ∧ b=fRoof h))
    (fun z zc xs l last => (exact_below_limit zc last).trans (by
      unfold ShapeAtSomeScale BarePairShape
      apply and_congr_right; intro _
      apply and_congr_right; intro _
      apply and_congr_right; intro _
      apply exists_congr
      intro a
      apply and_congr_right
      intro _
      constructor
      · intro p
        by_cases e : a=fHead h ∧ z=fRoof h
        · exact Or.inr e
        · exact Or.inl ⟨p,e⟩
      · rintro (⟨p,_⟩|⟨rfl,rfl⟩)
        · exact p
        · exact ⟨h,0,by simp [low,fHead],by simp [high,fRoof]⟩))
    (fun p => finite_increasing p.1) (finite_brace_nc h)
    (headPt (finite_uv h) _) (roofPt (finite_uv h) _)

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FivePieceBraces

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FivePieceBraces.infIso
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FivePieceBraces.finIso
