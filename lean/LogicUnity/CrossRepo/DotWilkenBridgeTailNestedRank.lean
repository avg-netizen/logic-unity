import LogicUnity.CrossRepo.DotWilkenBridgeTailIntrinsicRank

namespace LogicUnity.CrossRepo.DotWilkenBridgeTailNestedRank
open Ordinal OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open RnKappaRecursion
open DotWilkenHeight
open RnCarlsonRecurrence (min1_shift_iff)
open RnCarlsonRecurrence (lhVal_add_opow)
open Alexander313.Carlson (coreBound)
open DotWilkenBridgeLeastPureTail (Tail4)
open DotWilkenBridgeTailIntrinsicRank
open RnTernaryVeblen (phiOmega00 omega0_opow_phiOmega00)
open RnCarlsonIncompressible (IsCovering)
open RnKappaIndex (laws)
open RnIndexOmegaOmega (idxBelow exists_lt_of_lt_idxBelow lt_root_of_canonical_lt
  succ_valueIndex_le_idxBelow idxBelow_lt_of_lt_root)
open RnDepthTwo (Ex Ex.lt Ex.le Ex.guard Ex.comp Ex.reflect opow_succ_dvd_of_cofinal)
open RnSerialCalibration (rows2_rows1)
open RnKappaIndex (root root_mem root_le)

noncomputable section
set_option maxHeartbeats 1600000

/-- Depth zero is the exact four-point tail. Each new layer has a
row-one roof strictly beyond a copy of the preceding demand. -/
def NestedTail (R : Rows) : Nat → O → O → Prop
  | 0,x,e => ∃ y z, Tail4 R x y z e
  | n+1,x,e => ∃ y d, x<y ∧ NestedTail R n y d ∧ d<e ∧ R 1 x e

theorem nested_lt {R : Rows} : ∀ {n x e}, NestedTail R n x e → x<e
  | 0,_,_,⟨_,_,T⟩=>T.1.trans (T.2.1.trans T.2.2.1)
  | _+1,_,_,⟨_,_,X,T,D,_⟩=>X.trans ((nested_lt T).trans D)

theorem tail_support {R : Rows} : ∀ {n x e}, NestedTail R n x e →
    ∃ S : Finset O, x∈S ∧ e∈S ∧ (∀ p∈S,x≤p ∧ p≤e) ∧
      ∀ f, IsCovering R S f → NestedTail R n (f x) (f e)
  | 0,x,e,⟨y,z,T⟩=>by
    let S : Finset O := {x,y,z,e}
    have X : x∈S := by simp [S]
    have Y : y∈S := by simp [S]
    have Z : z∈S := by simp [S]
    have E : e∈S := by simp [S]
    refine ⟨S,X,E,?_,fun f F=>⟨f y,f z,F.1 _ X _ Y T.1,F.1 _ Y _ Z T.2.1,
      F.1 _ Z _ E T.2.2.1,F.2.2 _ X _ Y T.2.2.2.1,F.2.2 _ X _ Z T.2.2.2.2.1,
      F.2.1 _ Y _ E T.2.2.2.2.2⟩⟩
    intro p P
    rcases (by simpa [S] using P : p=x ∨ p=y ∨ p=z ∨ p=e) with rfl|rfl|rfl|rfl
    · exact ⟨le_rfl,(T.1.trans (T.2.1.trans T.2.2.1)).le⟩
    · exact ⟨T.1.le,(T.2.1.trans T.2.2.1).le⟩
    · exact ⟨(T.1.trans T.2.1).le,T.2.2.1.le⟩
    · exact ⟨nested_lt (R:=R) (n:=0) ⟨y,z,T⟩ |>.le,le_rfl⟩
  | _+1,x,e,⟨y,d,X,T,D,R1⟩=>by
    obtain ⟨S,Y,Ds,B,CS⟩ := tail_support T
    let U := insert x (insert e S)
    have M : S⊆U := (Finset.subset_insert e _).trans (Finset.subset_insert x _)
    have XU : x∈U := by simp [U]
    have EU : e∈U := by simp [U]
    refine ⟨U,XU,EU,?_,fun f F=>⟨f y,f d,F.1 _ XU _ (M Y) X,
      CS f (F.mono_set M),F.1 _ (M Ds) _ EU D,F.2.1 _ XU _ EU R1⟩⟩
    intro p P
    rcases (by simpa [U] using P : p=x ∨ p=e ∨ p∈S) with rfl|rfl|pS
    · exact ⟨le_rfl,(X.trans ((nested_lt T).trans D)).le⟩
    · exact ⟨(X.trans ((nested_lt T).trans D)).le,le_rfl⟩
    · exact ⟨X.le.trans (B _ pS).1,(B _ pS).2.trans D.le⟩

theorem nested_source_rank {R : Rows} (hR : presents (·≤2) false R) :
    ∀ {n x e}, x<coreBound → NestedTail R n x e → (ω:O)^(phiOmega00+(n:O))∣idxBelow x := by
  intro n
  induction n with
  | zero =>
    intro x e X W
    obtain ⟨y,z,T⟩ := W
    simpa only [Nat.cast_zero,add_zero,omega0_opow_phiOmega00] using
      tail_source_index_divisible_by_ternary_limit hR X T
  | succ n IH =>
    intro x e X W
    obtain ⟨y,d,xy,T,D,R1⟩ := W
    rw [Nat.cast_succ,←add_assoc]
    apply opow_succ_dvd_of_cofinal
    intro a A
    obtain ⟨w,wx,aw⟩ := exists_lt_of_lt_idxBelow A
    let r := root (R 1) x
    have wr : w.1<r := lt_root_of_canonical_lt hR wx
    have rx : r≤x := root_le (laws hR) x
    have re : R 1 r e := (laws hR).trans (root_mem (laws hR) x) R1
    obtain ⟨S,yS,dS,B,CS⟩ := tail_support T
    let U := insert w.1 S
    have M : S⊆U := Finset.subset_insert _ _
    have BU (p : O) (P : p∈U) : p<e := by
      rcases Finset.mem_insert.1 P with eq|pS
      · exact eq ▸ (wx.trans (xy.trans ((nested_lt T).trans D)))
      · exact (B p pS).2.trans_lt D
    obtain ⟨f,L,Fx,Or,Rw,Rs⟩ := ((RnSignedCovering313.forward hR r e).1 re).2 U BU
    have G := CS f ((show IsCovering R U f from ⟨Or,Rw,Rs⟩).mono_set M)
    have vy : f y<r := L _ (M yS)
    have wU : w.1∈U := Finset.mem_insert_self _ _
    have wy : w.1<f y := Fx _ wU wr ▸ Or _ wU _ (M yS) (wx.trans xy)
    exact ⟨idxBelow (f y),aw.trans_le (succ_valueIndex_le_idxBelow wy),
      idxBelow_lt_of_lt_root hR X vy,IH (vy.trans_le rx |>.trans X) G⟩

/-- Any realized nested demand can be extended by an actual layer
inside the same fixed epsilon cut. The copy is translated into
a fresh native component and stays strictly below its new roof. -/
theorem extend_nested_below_fixed_epsilon {R : Rows}
    (hR : presents (·≤2) false R) {b : O} (bA : b<A)
    (E : (ω:O)^b=b) (K : kappaVal R b=b)
    {n : Nat} {x t : O} (X : 0<x) (T : NestedTail R n x t) (B : t<b) :
    ∃ x' t', 0<x' ∧ t'<b ∧ NestedTail R (n+1) x' t' := by
  have BL := NativeMuFirstLevel.eps_limit E (Wilken2021.one_lt_of_eps E).pos
  have tb : t+1<b := BL.add_one_lt B
  let i : O := (ω:O)^(t+1)
  have ib : i<b := ((isNormal_opow one_lt_omega0).strictMono tb).trans_eq E
  have iA := ib.trans bA
  let c := kappaVal R i
  let d := c+(t+1)
  have p : 0<c := (opow_pos _ omega0_pos).trans_le (le_kappaVal hR iA)
  have L : lhVal i=c+lhVal (t+1) := by
    simpa only [zero_add] using (lhVal_add_opow hR (γ:=0) (β:=t+1)
      (show (0:O)+ω^(t+1)<A by simpa only [zero_add] using iA))
  have dl : d≤lhVal i := (add_le_add_iff_left c).2
    ((le_kappaVal hR (tb.trans bA)).trans (kappaVal_le_lhVal hR (tb.trans bA))) |>.trans_eq L.symm
  have db : d<b := dl.trans_lt ((lhVal_lt_kappaVal_of_lt hR ib bA).trans_eq K)
  have R1 : R 1 c d := by
    let W := (kappaVal_spec hR iA).2.1
    exact (laws hR).between W.1 le_self_add dl
  obtain ⟨S,xS,tS,SB,CS⟩ := tail_support T
  have F : IsCovering R S (c+·) := by
    refine ⟨fun u _ v _ U=>(add_lt_add_iff_left c).2 U,?_,?_⟩
    · intro u U v V P
      exact ((min1_shift_iff hR (kappaVal_spec hR iA).1
        (X.trans_le (SB u U).1) (RnSerialCalibration.rows_le hR (by decide) P)).1).2 P
    · intro u U v V P
      exact ((min1_shift_iff hR (kappaVal_spec hR iA).1
        (X.trans_le (SB u U).1) (RnSerialCalibration.rows_le hR (by decide) P)).2).2 P
  refine ⟨c,d,p,db,c+x,c+t,lt_add_of_pos_right c X,CS _ F,?_,R1⟩
  exact (add_lt_add_iff_left _).2 (lt_add_one t)

open Wilken2021 (principal_of_eps epsMult₁₉ one_lt_of_eps)

/-- The extra rank is not vacuous: every fixed epsilon strictly above the
first ternary host contains real finite nested-tail demands of all depths. -/
theorem nested_tail_realized_below_each_later_fixed_epsilon {R : Rows}
    (hR : presents (·≤2) false R) {b : O} (bA : b<A)
    (E : (ω:O)^b=b) (K : kappaVal R b=b) (B : phiOmega00<b) :
    ∀ n, ∃ x e, 0<x ∧ e<b ∧ NestedTail R n x e := by
  intro n
  induction n with
  | zero =>
    obtain ⟨a,H,_,_,HE⟩ := DotWilkenBridgeLeastPureTail.least_tail_absolute_value_at_first_host hR
    have aT := (H.2 (DotWilkenBridgeTernaryCutoffExact.ternary_is_least_native_tail hR).1).antisymm
      ((DotWilkenBridgeTernaryCutoffExact.ternary_is_least_native_tail hR).2 H.1)
    subst a
    let a := phiOmega00
    let e := a*a^ω+a*(a*ω+1)+1
    have b1 := one_lt_of_eps E
    have wb : (ω:O)<b := by
      have P := (isNormal_opow one_lt_omega0).strictMono b1
      rwa [opow_one,E] at P
    have Pw : a^ω<b := by
      rw [←show (ω:O)^(a*ω)=a^ω from by rw [opow_mul,omega0_opow_phiOmega00]]
      exact ((isNormal_opow one_lt_omega0).strictMono ((epsMult₁₉ E).1 B wb)).trans_eq E
    have eb : e<b := principal_of_eps E
      (principal_of_eps E ((epsMult₁₉ E).1 B Pw)
        ((epsMult₁₉ E).1 B (principal_of_eps E ((epsMult₁₉ E).1 B wb) b1))) b1
    obtain ⟨x,y,z,F⟩ := HE.1
    have xp : 0<x := by
      by_contra! Q
      have X0 : x=0 := nonpos_iff_eq_zero.1 Q
      have R1 := rows2_rows1 hR F.2.2.2.1
      have W := (kappaVal_spec hR (zero_le.trans_lt bA)).2.1
      rw [kappaVal_zero hR,lhVal_zero] at W
      have Y : 0<y := X0 ▸ F.1
      have YY : R 1 0 y := X0 ▸ R1
      exact Y.not_ge (W.2 YY)
    exact ⟨x,e,xp,eb,y,z,F⟩
  | succ n IH =>
    obtain ⟨x,e,X,EB,T⟩ := IH
    exact extend_nested_below_fixed_epsilon hR bA E K X T EB

#print axioms tail_support
#print axioms nested_source_rank
#print axioms extend_nested_below_fixed_epsilon
#print axioms nested_tail_realized_below_each_later_fixed_epsilon
end
end LogicUnity.CrossRepo.DotWilkenBridgeTailNestedRank
