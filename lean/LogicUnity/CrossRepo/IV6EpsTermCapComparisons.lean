import LogicUnity.CrossRepo.IV6FiniteCapBrackets
import Proofs.Dec8.IV6FiniteEpsilonMoves

/-! Comparisons against a non-epsilon terminal cap require no
additional epsilon atoms. A shared normalized sum lives in the
same finite language as its summands. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

theorem epsTerm_shared_sum {ι : Type u} [LinearOrder ι] {f g : ι→O}
    (mf : StrictMono f) (mg : StrictMono g)
    (ef : ∀ i,(ω:O)^f i=f i) (eg : ∀ i,(ω:O)^g i=g i)
    (x y : EpsTerm ι)
    (xf : x.Valid f) (yf : y.Valid f) (xg : x.Valid g) (yg : y.Valid g) :
    ∃ z : EpsTerm ι, z.Valid f ∧ z.Valid g ∧ z.val f=x.val f+y.val f ∧ z.val g=x.val g+y.val g := by
  by_cases x0 : x=.zero
  · subst x
    exact ⟨y,yf,yg,by simp [EpsTerm.val],by simp [EpsTerm.val]⟩
  by_cases y0 : y=.zero
  · subst y
    exact ⟨x,xf,xg,by simp [EpsTerm.val],by simp [EpsTerm.val]⟩
  have XF := EpsTerm.view ef xf x0
  have XG := EpsTerm.view eg xg x0
  have YF := EpsTerm.view ef yf y0
  have YG := EpsTerm.view eg yg y0
  rcases lt_trichotomy (x.head.val f) (y.head.val f) with hl|he|hh
  · have H := (EpsTerm.lt_transport mf mg ef eg XF.head_ok YF.head_ok XG.head_ok YG.head_ok).mp hl
    have eq {v : ι→O} (X : EpsTerm.View v x) (Y : EpsTerm.View v y)
        (l : x.head.val v<y.head.val v) : y.val v=x.val v+y.val v :=
      ((isPrincipal_add_omega0_opow _ : IsPrincipal (·+·) _).add_eq_right_of_le
        (X.lt_pow l) Y.pow_le).symm
    exact ⟨y,yf,yg,eq XF YF hl,eq XG YG H⟩
  · let z := EpsTerm.node y.head (x.coeff+y.coeff) y.tail
    have H := (EpsTerm.eq_transport mf mg ef eg XF.head_ok YF.head_ok XG.head_ok YG.head_ok).mp he
    have term {v : ι→O} (X : EpsTerm.View v x) (Y : EpsTerm.View v y)
        (E : x.head.val v=y.head.val v) : z.Valid v ∧ z.val v=x.val v+y.val v := by
      have absorb : x.tail.val v+y.val v=y.val v :=
        (isPrincipal_add_omega0_opow _ : IsPrincipal (·+·) _).add_eq_right_of_le
          (E ▸ X.tail_lt) Y.pow_le
      refine ⟨⟨Y.head_ok,Y.tail_ok,Nat.add_pos_left X.coeff_pos _,Y.tail_lt,?_⟩,?_⟩
      · rintro ⟨_,e,_⟩
        have := X.coeff_pos
        have := Y.coeff_pos
        omega
      · change (ω:O)^y.head.val v*((x.coeff+y.coeff:ℕ):O)+y.tail.val v=x.val v+y.val v
        rw [X.shape,add_assoc,absorb,E,Y.shape,←add_assoc,←mul_add,←Nat.cast_add]
    obtain ⟨zf,tf⟩ := term XF YF he
    obtain ⟨zg,tg⟩ := term XG YG H
    exact ⟨z,zf,zg,tf,tg⟩
  · have H := (EpsTerm.lt_transport mf mg ef eg YF.head_ok XF.head_ok YG.head_ok XG.head_ok).mp hh
    obtain ⟨p,pf,pg,tf,tg⟩ := epsTerm_shared_sum mf mg ef eg x.tail y XF.tail_ok yf XG.tail_ok yg
    let z := EpsTerm.node x.head x.coeff p
    have term {v : ι→O} (ev : ∀ i,(ω:O)^v i=v i) (Yv : y.Valid v)
        (X : EpsTerm.View v x) (Y : EpsTerm.View v y) (pv : p.Valid v)
        (eq : p.val v=x.tail.val v+y.val v) (small : y.head.val v<x.head.val v) :
        z.Valid v ∧ z.val v=x.val v+y.val v := by
      have pp : 0<p.val v := by
        rw [eq]
        exact (EpsTerm.val_pos_of_ne_zero ev Yv y0).trans_le le_add_self
      have pl : p.val v<(ω:O)^x.head.val v := by
        rw [eq]
        exact (isPrincipal_add_omega0_opow _ : IsPrincipal (·+·) _) X.tail_lt (Y.lt_pow small)
      refine ⟨⟨X.head_ok,pv,X.coeff_pos,pl,?_⟩,?_⟩
      · rintro ⟨_,_,p0⟩
        rw [p0] at pp
        exact (lt_irrefl (0:O)) pp
      · change (ω:O)^x.head.val v*x.coeff+p.val v=x.val v+y.val v
        rw [X.shape,eq,add_assoc]
    obtain ⟨zf,eqf⟩ := term ef yf XF YF pf tf hh
    obtain ⟨zg,eqg⟩ := term eg yg XG YG pg tg H
    exact ⟨z,zf,zg,eqf,eqg⟩
termination_by x.weight
decreasing_by exact EpsTerm.tail_weight_lt x0

theorem epsTerm_non_epsilon_cap_compares {ι : Type u} [LinearOrder ι] {f g : ι→O}
    (mf : StrictMono f) (mg : StrictMono g)
    (ef : ∀ i,(ω:O)^f i=f i) (eg : ∀ i,(ω:O)^g i=g i)
    (x y : EpsTerm ι) (xf : x.Valid f) (yf : y.Valid f) (xg : x.Valid g) (yg : y.Valid g)
    (notAtom : ¬x.IsAtom) :
    y.val f≤nonEpsilonCap (x.val f) ↔ y.val g≤nonEpsilonCap (x.val g) := by
  cases x with
  | zero =>
    have H : nonEpsilonCap (0:O)=0 := by
      unfold nonEpsilonCap
      exact dif_neg fun ⟨u,_,E⟩=>(opow_pos u omega0_pos).ne' E.symm
    simpa only [EpsTerm.val,H,not_lt] using (EpsTerm.lt_transport mf mg ef eg xf yf xg yg).not
  | eps a=>exact (notAtom trivial).elim
  | node e n r =>
    rw [EpsTerm.node_cap_spec ef xf,EpsTerm.node_cap_spec eg xg]
    split
    · rename_i H
      have SF := (EpsTerm.trailingCode_spec ef e xf.1 (EpsTerm.val_pos_of_ne_zero ef xf.1 H.2.2)).1
      have SG := (EpsTerm.trailingCode_spec eg e xg.1 (EpsTerm.val_pos_of_ne_zero eg xg.1 H.2.2)).1
      obtain ⟨t,tf,tg,eqf,eqg⟩ :=
        epsTerm_shared_sum mf mg ef eg (EpsTerm.node e n r) e.trailingCode xf SF xg SG
      rw [←eqf,←eqg]
      simpa only [not_lt] using (EpsTerm.lt_transport mf mg ef eg tf yf tg yg).not
    · simpa only [not_lt] using (EpsTerm.lt_transport mf mg ef eg xf yf xg yg).not

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.epsTerm_non_epsilon_cap_compares
