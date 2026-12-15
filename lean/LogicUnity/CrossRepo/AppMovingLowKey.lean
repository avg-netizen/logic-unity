import LogicUnity.CrossRepo.AppMovingRealizedSplit
import LogicUnity.CrossRepo.AppMovingSameCapLow

/-! The low half of the valuation block is the whole same-cap block.

`valBlock_iff_split` splits `ValBlock` into a high family (`2^pivot ∣ d`)
and a low family (`d` odd or twice odd). The low family cannot be settled
separately: it is already as strong as `SameCapBlock`. Indeed even its odd
part (cap word critical at `κ₀`) suffices.

The argument is a window lemma. In any `NumLess` descent of admissible keys,
three consecutive keys `z > y > x` give, at the stage of `x`,
`d_x < (transport of y) < (transport of z)`, so the transported depth of `z`
exceeds `d_x + 1`. One of `d_x`, `d_x + 1` is odd, and that odd depth is
again strictly below `z` and at least `d_x`. Taking every second window
gives a descent of odd valuation keys. No Laver-table arithmetic is used
beyond monotonicity of transport. -/
namespace LogicUnity.CrossRepo.AppMovingLowKey

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open RawMacroLeaves RawBLPWellFormed AppRibbonCopy
open AppDyadicCritical AppDyadicOutputBound
open AppMovingObserverBarrier AppSourceSupply AppMovingRawLift
open AppMovingCapFrontier AppMovingSameCapNumeric AppMovingSameCapSubsumes AppMovingSameCapLow
open AppMovingRealized AppMovingRealizedSplit
open AppFirstMovingCap (depth pivot)

variable {H : Leveled}

/-- Odd keys: valuation keys with odd reverse depth, i.e. cap word critical
at `κ₀` (`pow_dvd_depth_iff`). -/
def OddKey (H : Leveled) (r : ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  ValKey H r x ∧ x.2.2 % 2 = 1

theorem oddKey_lowKey {r : ℕ} {x : ℕ × ℕ × ℕ} (h : OddKey H r x) : LowKey H r x := by
  refine ⟨h.1,fun dv => ?_⟩
  have two : 2 ∣ x.2.2 :=
    (Dvd.intro_left _ (pow_succ 2 (kappa (canonicalAlgebra H) generator 1)).symm).trans dv
  have o := h.2
  omega

/-- Composition of two `NumLess` steps leaves a gap of at least two. -/
theorem numLess_gap {x y z : ℕ × ℕ × ℕ} (hy : 0<y.2.2) (hz : 0<z.2.2 ∧ z.2.2<2^z.2.1)
    (xy : NumLess H x y) (yz : NumLess H y z) :
    ∃ e, x.1=z.1+e ∧ x.2.1=topIter H z.1 z.2.1 e ∧
      x.2.2+1<depthIter H z.1 z.2.1 z.2.2 e := by
  obtain ⟨e,s1,t1,d1⟩ := xy
  obtain ⟨f,s2,t2,d2⟩ := yz
  refine ⟨f+e,by rw [s1,s2,Nat.add_assoc],?_,?_⟩
  · rw [t1,s2,t2,topIter_add]
  · rw [depthIter_add]
    have bound := depthIter_lt_pow (H:=H) (n:=z.1) hz.1 hz.2 f
    rw [s2,t2] at d1
    have m := depthIter_strictMono (H:=H) (n:=z.1+f) hy d2 bound e
    omega

/-- Replacing the larger key by a key at the same stage and top with a
depth at least as large preserves `NumLess`. -/
theorem numLess_of_le {x y y' : ℕ × ℕ × ℕ} (h : NumLess H x y) (s : y.1=y'.1)
    (t : y.2.1=y'.2.1) (le : y.2.2≤y'.2.2) (pos : 0<y.2.2) (lt : y'.2.2<2^y'.2.1) :
    NumLess H x y' := by
  obtain ⟨e,se,te,de⟩ := h
  refine ⟨e,by rw [←s]; exact se,by rw [←s,←t]; exact te,?_⟩
  rw [s,t] at de
  rcases lt_or_eq_of_le le with l|q
  · exact de.trans (depthIter_strictMono pos l lt e)
  · rw [←q]; exact de

/-- Every key of an admissible `NumLess` descent lies strictly above its
stage pivot (via the state-level `chain_outside_fixed`). -/
theorem descent_pivot_lt {r : ℕ} (w : ℕ → {x : ℕ × ℕ × ℕ // Admissible H r x})
    (step : ∀ i, NumLess H (w (i+1)).val (w i).val) (i : ℕ) :
    pivot H (w i).val.1<(w i).val.2.1 := by
  let S (j : ℕ) : AppMovingRawLift.State H := ofKey (w j).val (w j).prop.2.1 (w j).prop.2.2
  have kS (j : ℕ) : key (S j)=(w j).val := key_ofKey _ _ _
  have st : ∀ j, AppMovingCapDichotomy.SameCapLess (S (j+1)) (S j) := fun j => by
    rw [sameCapLess_iff,kS,kS]
    exact step j
  have c := (chain_outside_fixed S st i).1
  have e1 : (S i).stage=(w i).val.1 := congrArg (fun x => x.1) (kS i)
  have e2 : (S i).localCap.top=(w i).val.2.1 := congrArg (fun x => x.2.1) (kS i)
  rw [e1,e2] at c
  exact c

/-- **Window lemma.** Below the key `w i` of an admissible descent, and at
the stage of `w (i+2)` with depth at least that of `w (i+2)`, there is an
odd valuation key. -/
theorem odd_window {r : ℕ} (w : ℕ → {x : ℕ × ℕ × ℕ // Admissible H r x})
    (step : ∀ i, NumLess H (w (i+1)).val (w i).val) (i : ℕ) :
    ∃ u : {x : ℕ × ℕ × ℕ // OddKey H r x}, NumLess H u.val (w i).val ∧
      (w (i+2)).val.1=u.val.1 ∧ (w (i+2)).val.2.1=u.val.2.1 ∧
      (w (i+2)).val.2.2≤u.val.2.2 := by
  obtain ⟨e,s,t,gap⟩ := numLess_gap (w (i+1)).prop.2.1 ⟨(w i).prop.2.1,(w i).prop.2.2⟩
    (step (i+1)) (step i)
  let x := (w (i+2)).val
  let u : ℕ := if x.2.2 % 2=1 then x.2.2 else x.2.2+1
  have uo : u % 2=1 := by
    dsimp only [u]; split_ifs with h
    · exact h
    · omega
  have ul : x.2.2≤u := by dsimp only [u]; split_ifs <;> omega
  have uh : u<depthIter H (w i).val.1 (w i).val.2.1 (w i).val.2.2 e := by
    change x.2.2+1<_ at gap
    dsimp only [u]; split_ifs <;> omega
  have cap : depthIter H (w i).val.1 (w i).val.2.1 (w i).val.2.2 e<2^x.2.1 := by
    change x.2.1=_ at t
    rw [t]
    exact depthIter_lt_pow (w i).prop.2.1 (w i).prop.2.2 e
  have xa : Admissible H r x := (w (i+2)).prop
  have piv := descent_pivot_lt w step (i+2)
  refine ⟨⟨(x.1,x.2.1,u),⟨⟨xa.1,by change 0<u; omega,by change u<2^x.2.1; omega⟩,piv,
    fun dv => ?_⟩,uo⟩,?_,rfl,rfl,ul⟩
  · exfalso
    have two : 2 ∣ u :=
      (Dvd.intro_left _ (pow_succ 2 (kappa (canonicalAlgebra H) generator 1)).symm).trans dv
    omega
  · exact ⟨e,s,t,uh⟩

/-- **The odd block implies the whole same-cap block.** -/
theorem sameCapBlock_of_oddBlock
    (odd : ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // OddKey H r x}) => NumLess H x.val y.val)) :
    SameCapBlock H := by
  intro r
  refine ⟨fun s => ?_⟩
  by_contra no
  obtain ⟨w,_,step⟩ := not_acc_iff_exists_descending_chain.mp no
  choose u hu using odd_window w step
  let V (j : ℕ) := u (2*j)
  have desc (j : ℕ) : NumLess H (V (j+1)).val (V j).val := by
    change NumLess H (u (2*(j+1))).val (u (2*j)).val
    rw [show 2*(j+1)=2*j+2 by ring]
    obtain ⟨_,s1,t1,le1⟩ := hu (2*j)
    exact numLess_of_le (hu (2*j+2)).1 s1 t1 le1 (w (2*j+2)).prop.2.1
      (u (2*j)).prop.1.1.2.2
  exact (not_acc_iff_exists_descending_chain.mpr ⟨V,rfl,desc⟩) ((odd r).apply (V 0))

theorem oddBlock_of_lowBlock
    (low : ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // LowKey H r x}) => NumLess H x.val y.val))
    (r : ℕ) : WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // OddKey H r x}) => NumLess H x.val y.val) :=
  (InvImage.wf (fun x : {x : ℕ × ℕ × ℕ // OddKey H r x} =>
    (⟨x.val,oddKey_lowKey x.prop⟩ : {x : ℕ × ℕ × ℕ // LowKey H r x})) (low r)).mono
    (fun _ _ h => h)

/-- **The low half alone is the same-cap block.** -/
theorem sameCapBlock_of_lowBlock
    (low : ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // LowKey H r x}) => NumLess H x.val y.val)) :
    SameCapBlock H :=
  sameCapBlock_of_oddBlock (oddBlock_of_lowBlock low)

/-- `ValBlock`, `SameCapBlock`, the low half and the odd half are all
equivalent. In particular `ValBlock` is not strictly weaker than
`SameCapBlock`, and the low half implies the high half. -/
theorem valBlock_iff_sameCapBlock (H : Leveled) : ValBlock H ↔ SameCapBlock H :=
  ⟨fun b => sameCapBlock_of_lowBlock ((valBlock_iff_split H).mp b).2,
    valBlock_of_sameCapBlock⟩

theorem valBlock_iff_lowBlock (H : Leveled) :
    ValBlock H ↔
      ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // LowKey H r x}) => NumLess H x.val y.val) :=
  ⟨fun b => ((valBlock_iff_split H).mp b).2,
    fun low => valBlock_of_sameCapBlock (sameCapBlock_of_lowBlock low)⟩

theorem sameCapBlock_iff_oddBlock (H : Leveled) :
    SameCapBlock H ↔
      ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // OddKey H r x}) => NumLess H x.val y.val) := by
  refine ⟨fun b => oddBlock_of_lowBlock ((valBlock_iff_split H).mp
    (valBlock_of_sameCapBlock b)).2,sameCapBlock_of_oddBlock⟩

theorem highBlock_of_lowBlock
    (low : ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // LowKey H r x}) => NumLess H x.val y.val)) :
    ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // HighKey H r x}) => NumLess H x.val y.val) :=
  ((valBlock_iff_split H).mp ((valBlock_iff_lowBlock H).mpr low)).1

/-- Total F and the odd block (equivalently, the low block) give rank
existence. -/
theorem general_rank_of_F_and_oddBlock (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2^n)
    (odd : ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // OddKey (leveled_of_F h) r x}) =>
      NumLess (leveled_of_F h) x.val y.val)) :
    ∀ P, Valid P → Ranked P :=
  general_rank_of_F_and_block h (sameCapBlock_of_oddBlock odd)

#print axioms oddKey_lowKey
#print axioms numLess_gap
#print axioms numLess_of_le
#print axioms descent_pivot_lt
#print axioms odd_window
#print axioms sameCapBlock_of_oddBlock
#print axioms sameCapBlock_of_lowBlock
#print axioms valBlock_iff_sameCapBlock
#print axioms valBlock_iff_lowBlock
#print axioms sameCapBlock_iff_oddBlock
#print axioms highBlock_of_lowBlock
#print axioms general_rank_of_F_and_oddBlock

end LogicUnity.CrossRepo.AppMovingLowKey
