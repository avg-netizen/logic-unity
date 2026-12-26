-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeFirstPairBoundary; 225 of 259 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotRelativeFirstPair
import LogicUnity.CrossRepo.DotRelativeNoCrossShift
import LogicUnity.CrossRepo.DotWilkenHeightRelativeComponents

/-! # DotRelativeFirstPairBoundary

14 of the 14 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeFirstPairBoundary:
`ShortBefore`, `no_pair_through_omegaGrid`, `Witnessed`, `WitnessesCofinal`, `cofinal_shift_priors`,
`no_pair_before_firstTarget`.
-/

namespace LogicUnity.CrossRepo.DotRelativeFirstPairBoundary

open Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le rel1_refl rel2_spec rel2_le_rel1 proper_rel1_dvd Cof Cover)

open RnCarlson2016Part1Sec2

open DotRelativeNoCrossShift

open DotRelativeFirstPair

open DotWilkenHeight

open RelativeMinShift

open RnKappaIndex (Min1)

def Incoming (ρ a : O) : Prop := ∀ u<a, ∃ z, u<z ∧ z<a ∧ rel1 ρ z a

def ShortBefore (ρ d : O) : Prop :=
  ∀ y,0<y → y<d → ¬rel1 ρ (relRoot ρ y) (relRoot ρ y+relRoot ρ y)

/-- The vacuous incoming condition at zero is deliberately excluded.
A short component root cannot be the first positive limit of predecessors. -/
theorem no_incoming_below_short {ρ d : O} (p : 0<ρ) (H : ShortBefore ρ d) :
    ∀ a,0<a → a<d → ¬Incoming ρ a := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro ap ad C
    let r := relRoot ρ a
    have reach := relRoot_reaches ρ a
    have M := relRoot_minimal (b:=a) p
    have ra : r<a := by
      rcases (rel1_le reach).lt_or_eq with lt|eq
      · exact lt
      · obtain ⟨x,_,xa,h⟩ := C 0 ap
        exact (M _ (xa.trans_eq eq.symm) (eq.symm ▸ h)).elim
    have A : r+(a-r)=a := Ordinal.add_sub_cancel_of_le ra.le
    have ar : 0<a-r := (add_lt_add_iff_left r).1 (by rw [add_zero,A]; exact ra)
    have dd : ρ∣r := proper_rel1_dvd p ra reach
    have sh : a<r+r := lt_of_not_ge
      (fun big=> H a ap ad (relative_first_between le_self_add big reach))
    have lag : a-r<r := (add_lt_add_iff_left r).1 (A.trans_lt sh)
    have lt : a-r<a := lag.trans ra
    apply ih _ lt ar (lt.trans ad)
    intro u ua
    obtain ⟨z,uz,za,zr⟩ := C (r+u) (((add_lt_add_iff_left r).2 ua).trans_eq A)
    have rz : r<z := le_self_add.trans_lt uz
    have Z := Ordinal.add_sub_cancel_of_le rz.le
    have up : u<z-r := (add_lt_add_iff_left r).1 (uz.trans_eq Z.symm)
    have zp : 0<z-r := zero_le.trans_lt up
    have za' : z-r<a-r := (add_lt_add_iff_left r).1 (Z.trans_lt (za.trans_eq A.symm))
    have hr : rel1 ρ (r+(z-r)) (r+(a-r)) := by rwa [Z,A]
    exact ⟨z-r,up,za',(min1_shift p dd M (a-r) (z-r) zp).1.1 hr⟩

theorem incoming_project_of_prior_diag {ρ q a : O} (p : 0<ρ) (Q : ρ∣q)
    (diag : DiagonalBelow ρ (q+a)) (C : Incoming ρ (q+a)) : Incoming ρ a := by
  intro u ua
  obtain ⟨z,uz,za,r⟩ := C (q+u) ((add_lt_add_iff_left q).2 ua)
  have Z := Ordinal.add_sub_cancel_of_le (le_self_add.trans uz.le : q≤z)
  have u' : u<z-q := (add_lt_add_iff_left q).1 (uz.trans_eq Z.symm)
  have za' : z-q<a := (add_lt_add_iff_left q).1 (Z.trans_lt za)
  have r' : rel1 ρ (q+(z-q)) (q+a) := by rwa [Z]
  exact ⟨z-q,u',za',(first_shift_under_diag p Q a _ (zero_le.trans_lt u') diag).1 r'⟩

theorem no_incoming_at_grid_end {ρ q d : O} (p : 0<ρ) (D : ρ∣q) (d0 : 0<d)
    (M : Min1 (rel1 ρ) d) (diag : DiagonalBelow ρ (q+d)) : ¬Incoming ρ (q+d) := by
  intro h
  obtain ⟨z,_,zd,R⟩ := incoming_project_of_prior_diag p D diag h 0 d0
  exact M z zd R

/-- No positive point strictly below the limit grid can have cofinal
incoming edges when the earlier second-row columns are diagonal. -/
theorem no_incoming_below_omegaGrid {ρ d a : O} (p : 0<ρ) (d0 : 0<d) (D : ρ∣d)
    (M : Min1 (rel1 ρ) d) (short : ShortBefore ρ d)
    (ap : 0<a) (aS : a<d*ω) (before : DiagonalBelow ρ a) : ¬Incoming ρ a := by
  intro C
  let n := a/d
  let e := a%d
  have A : d*n+e=a := Ordinal.div_add_mod a d
  have ed : e<d := Ordinal.mod_lt a d0.ne'
  have quo : n<ω := (Ordinal.lt_mul_iff_div_lt d0.ne').1 aS
  have dvg : ρ∣d*n := D.trans (dvd_mul_right _ _)
  rcases eq_zero_or_pos e with eq|positive
  · have na : d*n=a := by simpa [eq] using A
    obtain ⟨k,ke⟩ := Ordinal.lt_omega0.1 quo
    cases k with
    | zero =>
      rw [ke,Nat.cast_zero,mul_zero] at na
      exact ap.ne' na.symm
    | succ k =>
      have E : d*(k:O)+d=a := by simpa [ke, Nat.cast_succ,mul_add] using na
      exact no_incoming_at_grid_end p (D.trans (dvd_mul_right _ _)) d0 M (E.symm ▸ before) (E.symm ▸ C)
  · exact no_incoming_below_short p short e positive ed
      (incoming_project_of_prior_diag p dvg (A.symm ▸ before) (A.symm ▸ C))

theorem firstTarget_gt_omegaGrid {ρ d a b : O} (p : 0<ρ) (d0 : 0<d) (D : ρ∣d)
    (M : Min1 (rel1 ρ) d) (short : ShortBefore ρ d)
    (pair : ProperPair ρ a b) (first : DiagonalBelow ρ b) : d*ω<b := by
  by_contra! fit
  exact no_incoming_below_omegaGrid p d0 D M short
    (strict_rel1_pos p pair.1 (rel2_le_rel1 pair.2)) (pair.1.trans_le fit)
    (fun x y xy y' => first x y xy (y'.trans pair.1))
    (fun _ h=>incoming_cofinal p pair h)

theorem firstSource_in_window {ρ d a b : O} (p : 0<ρ) (d0 : 0<d) (D : ρ∣d)
    (M : Min1 (rel1 ρ) d) (short : ShortBefore ρ d)
    (pair : ProperPair ρ a b) (first : DiagonalBelow ρ b) (fit : b≤d*(ω+1)) :
    a=d*ω := by
  let S := d*ω
  have ap := strict_rel1_pos p pair.1 (rel2_le_rel1 pair.2)
  have diag : DiagonalBelow ρ a := fun x y xy y'=>first x y xy (y'.trans pair.1)
  have inc : Incoming ρ a := fun _ h=>incoming_cofinal p pair h
  rcases lt_trichotomy a S with low|eq|high
  · exact (no_incoming_below_omegaGrid p d0 D M short ap low diag inc).elim
  · exact eq
  · have A := Ordinal.add_sub_cancel_of_le high.le
    have sd : ρ∣S := D.trans (dvd_mul_right _ _)
    have e0 : 0<a-S := (add_lt_add_iff_left S).1 (by rw [add_zero,A]; exact high)
    have ed : a-S<d := by
      apply (add_lt_add_iff_left S).1
      rw [A,←mul_add_one]
      exact pair.1.trans_le fit
    exact (no_incoming_below_short p short _ e0 ed
      (incoming_project_of_prior_diag p sd (A.symm ▸ diag) (A.symm ▸ inc))).elim

theorem no_pair_through_omegaGrid {ρ d : O} (p : 0<ρ) (d0 : 0<d) (D : ρ∣d)
    (M : Min1 (rel1 ρ) d) (short : ShortBefore ρ d) :
    ∀ a b,b≤d*ω → ¬ProperPair ρ a b := by
  intro a b
  induction b using WellFoundedLT.induction generalizing a with
  | ind b ih =>
    intro fit pair
    have diag : DiagonalBelow ρ b :=
      fun x y xy yb r=>ih y yb x (yb.le.trans fit) ⟨xy,r⟩
    exact (firstTarget_gt_omegaGrid p d0 D M short pair diag).not_ge fit

def Witnessed (ρ w : O) : Prop :=
  ∃ W : Finset O, w∈W ∧ (∀ x∈W,x≤w) ∧ IsRhoClosed ρ (↑W:Set O) ∧
    ∀ g, IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑W:Set O) g → w≤g w

def WitnessesCofinal (ρ d : O) : Prop := ∀ e<d, ∃ w, e≤w ∧ w<d ∧ Witnessed ρ w

/-- The finite witness can be put into any sufficiently late finite d-block
if the earlier second-row columns are diagonal. -/
theorem cofinal_shift_priors {ρ d : O} (p : 0<ρ) (d0 : 0<d) (D : ρ∣d)
    (diag : DiagonalBelow ρ (d*ω)) {W : Finset O}
    (cw : IsRhoClosed ρ (↑W:Set O)) (wb : ∀ z∈W,z<d) :
    Cof ρ (rel1 ρ) (rel2 ρ) ∅ W (d*ω) := by
  classical
  intro u uS
  have k : u/d<ω := (Ordinal.lt_mul_iff_div_lt d0.ne').1 uS
  obtain ⟨n,en⟩ := Ordinal.lt_omega0.1 k
  let c := d*((n:O)+1)
  have uc : u<c := (Ordinal.lt_mul_iff_div_lt d0.ne').2 (by rw [en]; exact lt_add_one _)
  have dc : ρ∣c := D.trans (dvd_mul_right _ _)
  have endC : c+d≤d*ω := by
    change d*((n:O)+1)+d≤d*ω
    rw [←mul_add_one]
    exact mul_le_mul_right ((Ordinal.lt_omega0.2 ⟨n.succ.succ,by simp only [Nat.cast_succ]⟩).le) _
  have below (y : O) (m : y∈W) : c+y<d*ω :=
    ((add_lt_add_iff_left c).2 (wb y m)).trans_le endC
  refine ⟨(c+·),⟨⟨by simpa using cw,⟨?_,?_⟩,?_⟩,by simp⟩,
    fun y ym=>⟨uc.trans_le le_self_add,below y ym⟩⟩
  · intro x xm y ym xy; exact (add_lt_add_iff_left c).2 xy
  · intro x xm y ym i ip
    rw [relative_fOp_shift_grid p dc,add_right_inj]
  · intro x xm y ym
    have ym' : y∈W := by simpa using ym
    refine ⟨?_,?_⟩
    · intro r
      rcases eq_zero_or_pos x with rfl|xp
      · rw [rel1_zero_eq p r]
        exact rel1_refl _ _
      · exact (first_shift_under_diag p dc y x xp
          (fun v z vz zz=>diag v z vz (zz.trans (below y ym')))).2 r
    · intro r
      rcases (rel2_le r).lt_or_eq with l|rfl
      · exact (diag _ _ l ((wb y ym').trans_le (by nth_rw 1 [←mul_one d]; exact mul_le_mul_right one_lt_omega0.le d)) r).elim
      · exact rel2_refl _ _

/-- A real cover into the final open block projects to a cover below its
offset cap. This uses the earlier diagonal columns, not a global restart. -/
theorem project_into_offset {ρ S e : O} (p : 0<ρ) (D : ρ∣S)
    (diag : DiagonalBelow ρ (S+e)) {W : Finset O} {g : O→O}
    (G : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑W:Set O) g)
    (src : ∀ y∈W,y<S+e) (fit : ∀ y∈W,S<g y ∧ g y<S+e) :
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑W:Set O) (fun y=>g y-S) := by
  have E (y : O) (m : y∈W) : S+(g y-S)=g y :=
    Ordinal.add_sub_cancel_of_le (fit y m).1.le
  have ap (y : O) (m : y∈W) : 0<g y-S := (add_lt_add_iff_left S).1
    (by rw [add_zero,E y m]; exact (fit y m).1)
  have ed (y : O) (m : y∈W) : g y-S<e := (add_lt_add_iff_left S).1
    ((E y m).trans_lt (fit y m).2)
  refine ⟨G.1,⟨?_,?_⟩,?_⟩
  · intro x xm y ym h
    apply (add_lt_add_iff_left S).1
    rw [E x xm,E y ym]
    exact G.2.1.1 xm ym h
  · intro x xm y ym i ip
    refine (G.2.1.2 x xm y ym i ip).trans ?_
    conv_lhs =>
      lhs
      rhs
      rw [←E x xm]
    rw [relative_fOp_shift_grid p D]
    conv_lhs =>
      rhs
      rw [←E y ym]
    rw [add_right_inj]
  · intro x xm y ym
    refine ⟨?_,?_⟩
    · intro r
      have r' := (G.2.2 x xm y ym).1 r
      have rel := (first_shift_under_diag p D (g y-S) (g x-S) (ap x xm)
        (fun v z vz hz=>diag v z vz (hz.trans ((add_lt_add_iff_left S).2 (ed y ym))))).1
      exact rel (by rwa [E x xm,E y ym])
    · intro r
      rcases (rel2_le r).lt_or_eq with l|rfl
      · exact (diag _ _ l (src y ym) r).elim
      · exact rel2_refl _ _

/-- The actual lower bound on the first pair from only the below-d wall
law and cofinal witnessed maxima. No small-block law is assumed. -/
theorem no_pair_before_firstTarget {ρ d : O} (p : 0<ρ) (d0 : 0<d) (D : ρ∣d)
    (M : Min1 (rel1 ρ) d) (short : ShortBefore ρ d) (wits : WitnessesCofinal ρ d) :
    DiagonalBelow ρ (d*(ω+1)) := by
  intro a b ab bb r
  induction b using WellFoundedLT.induction generalizing a with
  | ind b ih =>
    have pair : ProperPair ρ a b := ⟨ab,r⟩
    have first : DiagonalBelow ρ b := fun x y xy yb ryt=>ih y yb x xy (yb.trans bb) ryt
    let S := d*ω
    have Sb : S<b := firstTarget_gt_omegaGrid p d0 D M short pair first
    have A : a=S := firstSource_in_window p d0 D M short pair first bb.le
    have E := Ordinal.add_sub_cancel_of_le Sb.le
    have eB : b-S<d := (add_lt_add_iff_left S).1
      (E.trans_lt (by rw [←mul_add_one]; exact bb))
    have Db : ρ∣S := D.trans (dvd_mul_right _ _)
    obtain ⟨w,ew,wd,W,wm,mx,cw,least⟩ := wits _ eB
    have wb (y : O) (ym : y∈W) : y<d := (mx y ym).trans_lt wd
    have dS : d<S := by
      nth_rw 1 [←mul_one d]
      exact ((Ordinal.isNormal_mul_right d0).strictMono.lt_iff_lt).2 one_lt_omega0
    have C := cofinal_shift_priors p d0 D (fun x y xy ys=>first x y xy (ys.trans Sb)) cw wb
    obtain ⟨g,G,Gb⟩ := (rel2_spec.1 (A ▸ r)).2.1 ∅ W (by simp)
      (fun y ym=>(wb y ym).trans dS) ((lemma_2_2_3_f0 p).2 (by simp)) cw (by simp) C S Sb
    have G' : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑W:Set O) g := by simpa using G.1
    have P := project_into_offset p Db (E.symm ▸ first) G'
      (fun y ym=>(wb y ym).trans (dS.trans (Sb.trans_eq E.symm)))
      (fun y ym=>⟨(Gb y ym).1, (Gb y ym).2.trans_eq E.symm⟩)
    have small : g w-S<b-S := (add_lt_add_iff_left S).1
      ((Ordinal.add_sub_cancel_of_le (Gb w wm).1.le).trans_lt ((Gb w wm).2.trans_eq E.symm))
    exact (small.trans_le ew).not_ge (least _ P)

end LogicUnity.CrossRepo.DotRelativeFirstPairBoundary
