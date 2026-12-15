import LogicUnity.CrossRepo.AppMovingLowKey

/-! Two general laws around the low family.

1. **Residues below the pivot are frozen.** Transport at stage `n` keeps the
   reverse depth modulo `2^pivot n` (`depthMap_mod`). The translating row is
   divisible by `2^pivot`, so it projects to the top row of `A_pivot`, which
   is the identity. In particular the low family (`d` odd or twice odd) is
   transport-invariant (`lowKey_parity_step`).

2. **No bounded residue filter simplifies the same-cap block.** For every
   modulus `M ≥ 1` and residue `c < M`, `SameCapBlock` is equivalent to
   well-foundedness of `NumLess` on admissible keys with `d % M = c`
   (`sameCapBlock_iff_residueBlock`). An admissible descent of `M+1` keys
   leaves a window of `M` consecutive depths below the transported first key.
   The high family escapes this argument only because its modulus `2^pivot`
   is unbounded along the stages. -/
namespace LogicUnity.CrossRepo.AppMovingLowKeyResidue

open Proofs.III25 LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical AppDyadicOutputBound AppMovingObserver
open AppMovingSameCapNumeric AppMovingSameCapSubsumes AppMovingSameCapLow
open AppMovingRealized AppMovingRealizedSplit AppMovingLowKey
open AppFirstMovingCap (depth pivot)

variable {H : Leveled}

/-- Arithmetic core: equal positive residues of `φ ≤ A` and `y ≤ B` give
equal residues of `A-φ` and `B-y` when `M` divides `A` and `B`. -/
theorem sub_mod_of_residue {M A B φ y : ℕ} (MA : M ∣ A) (MB : M ∣ B)
    (φp : 0<φ) (φA : φ≤A) (yp : 0<y) (yB : y≤B)
    (h : PositiveResidue M φ=PositiveResidue M y) : (A-φ) % M=(B-y) % M := by
  have m1 : Nat.ModEq M (φ-1) (y-1) := by
    unfold PositiveResidue at h
    change (φ-1)%M=(y-1)%M
    omega
  have m2 : Nat.ModEq M φ y := by
    have := m1.add_right 1
    rwa [Nat.sub_add_cancel φp,Nat.sub_add_cancel yp] at this
  have z1 : Nat.ModEq M (A-φ+φ) 0 := by
    rw [Nat.sub_add_cancel φA]; exact (Nat.modEq_zero_iff_dvd).mpr MA
  have z2 : Nat.ModEq M (B-y+y) 0 := by
    rw [Nat.sub_add_cancel yB]; exact (Nat.modEq_zero_iff_dvd).mpr MB
  exact Nat.ModEq.add_right_cancel m2 (z1.trans z2.symm)

/-- **Transport keeps the reverse depth modulo `2^pivot`.** -/
theorem depthMap_mod {n k d : ℕ} (kc : pivot H n≤k) (dp : 0<d) (hd : d<2^k) :
    depthMap H n k d % 2^(pivot H n)=d % 2^(pivot H n) := by
  let t := tr H n
  let p := pivot H n
  let m := topMap H n k
  let a := evalL m t
  have crit : sig H t=p := by
    unfold t tr
    rw [←canonical_critical_read]
    exact crit_uWord (canonicalAlgebra H) generator (n+2)
  have km : k≤m := by
    unfold m topMap tr
    rw [←canonical_read_action]
    exact AppSourceSupply.le_act _ _ k
  have pm : p≤m := kc.trans km
  obtain ⟨ap,an⟩ := evalL_range m t
  have dv : 2^p ∣ a := (eval_dvd t pm).mpr ((sig_zero H _ p).mpr crit.ge)
  have first : FirstHit (2^m) a (2^k) := period_at_image H t k
  let y := 2^k-d
  have yp : 0<y := by omega
  have ym : y≤2^m := (Nat.sub_le _ _).trans first.2.1
  have pr := dyadic_projection p (pow_dvd_pow 2 pm) a y ap an yp ym
  rw [(positiveResidue_top_iff (Nat.two_pow_pos p) ap).mpr dv,
    (value_source _).top (positiveResidue_pos _ _) (positiveResidue_le (Nat.two_pow_pos p) _)] at pr
  have vr := value_range ap an yp ym
  have key := sub_mod_of_residue (pow_dvd_pow 2 pm) (pow_dvd_pow 2 kc) vr.1 vr.2.1 yp
    (Nat.sub_le _ _) pr
  have dd : 2^k-y=d := by omega
  rw [dd] at key
  exact key

/-- The low family is transport-invariant: an odd (resp. twice odd) depth
stays odd (resp. twice odd), since `4 ∣ 2^pivot`. -/
theorem lowKey_parity_step {n k d : ℕ} (two : 2≤pivot H n) (kc : pivot H n≤k)
    (dp : 0<d) (hd : d<2^k) : depthMap H n k d % 4=d % 4 := by
  have e := depthMap_mod (H:=H) kc dp hd
  have f : 4 ∣ 2^(pivot H n) := by
    have := pow_dvd_pow 2 two
    simpa using this
  rw [←Nat.mod_mod_of_dvd _ f,e,Nat.mod_mod_of_dvd _ f]

/-- Strict monotone transport spreads gaps: `D(d)+j ≤ D(d+j)`. -/
theorem depthIter_add_le {n k d : ℕ} (dp : 0<d) (j : ℕ) (hk : d+j<2^k) (e : ℕ) :
    depthIter H n k d e+j≤depthIter H n k (d+j) e := by
  induction j with
  | zero => simp
  | succ j ih =>
    have a := ih (by omega)
    have b := depthIter_strictMono (H:=H) (n:=n) (k:=k) (show 0<d+j by omega)
      (show d+j<d+(j+1) by omega) hk e
    omega

/-- An admissible descent of `j+1` keys leaves `j` consecutive depths below
the transported first key. -/
theorem chain_gap {r : ℕ} (w : ℕ → {x : ℕ × ℕ × ℕ // Admissible H r x})
    (step : ∀ i, NumLess H (w (i+1)).val (w i).val) (i j : ℕ) :
    ∃ e, (w (i+j)).val.1=(w i).val.1+e ∧
      (w (i+j)).val.2.1=topIter H (w i).val.1 (w i).val.2.1 e ∧
      (w (i+j)).val.2.2+j≤depthIter H (w i).val.1 (w i).val.2.1 (w i).val.2.2 e := by
  induction j with
  | zero => exact ⟨0,rfl,rfl,le_rfl⟩
  | succ j ih =>
    obtain ⟨e,s,t,g⟩ := ih
    obtain ⟨f,s2,t2,d2⟩ := step (i+j)
    have bound := depthIter_lt_pow (H:=H) (n:=(w i).val.1) (w i).prop.2.1 (w i).prop.2.2 e
    have hk : (w (i+j)).val.2.2+j<2^(w (i+j)).val.2.1 := by
      rw [t]; omega
    have spread := depthIter_add_le (H:=H) (n:=(w (i+j)).val.1) (k:=(w (i+j)).val.2.1)
      (w (i+j)).prop.2.1 j hk f
    have mono : depthIter H (w (i+j)).val.1 (w (i+j)).val.2.1 ((w (i+j)).val.2.2+j) f≤
        depthIter H (w (i+j)).val.1 (w (i+j)).val.2.1
          (depthIter H (w i).val.1 (w i).val.2.1 (w i).val.2.2 e) f := by
      rcases lt_or_eq_of_le g with l|q
      · exact (depthIter_strictMono (by have := (w (i+j)).prop.2.1; omega) l (by rw [t]; exact bound) f).le
      · rw [q]
    refine ⟨e+f,?_,?_,?_⟩
    · rw [show i+(j+1)=i+j+1 by omega,s2,s,Nat.add_assoc]
    · rw [show i+(j+1)=i+j+1 by omega,t2,s,t,topIter_add]
    · have ge : depthIter H (w i).val.1 (w i).val.2.1 (w i).val.2.2 (e+f)=
          depthIter H (w (i+j)).val.1 (w (i+j)).val.2.1
            (depthIter H (w i).val.1 (w i).val.2.1 (w i).val.2.2 e) f := by
        rw [depthIter_add,←s,←t]
      rw [show i+(j+1)=i+j+1 by omega,ge]
      omega

/-- Admissible keys in a fixed residue class. -/
def ResKey (H : Leveled) (M c r : ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  Admissible H r x ∧ x.2.2 % M=c

/-- **Residue window.** -/
theorem residue_window {r M c : ℕ} (hM : 0<M) (hc : c<M)
    (w : ℕ → {x : ℕ × ℕ × ℕ // Admissible H r x})
    (step : ∀ i, NumLess H (w (i+1)).val (w i).val) (i : ℕ) :
    ∃ u : {x : ℕ × ℕ × ℕ // ResKey H M c r x}, NumLess H u.val (w i).val ∧
      (w (i+M)).val.1=u.val.1 ∧ (w (i+M)).val.2.1=u.val.2.1 ∧
      (w (i+M)).val.2.2≤u.val.2.2 := by
  obtain ⟨e,s,t,g⟩ := chain_gap w step i M
  let x := (w (i+M)).val
  have xa : Admissible H r x := (w (i+M)).prop
  -- the least `u ≥ d_x` with `u % M = c`
  let u : ℕ := x.2.2+(c+M-x.2.2 % M) % M
  have ul : x.2.2≤u := Nat.le_add_right _ _
  have uh : u<x.2.2+M := by
    have := Nat.mod_lt (c+M-x.2.2 % M) hM
    dsimp only [u]; omega
  have uc : u % M=c := by
    obtain ⟨Q,hQ⟩ : ∃ Q, x.2.2=M*Q+x.2.2 % M := ⟨x.2.2/M,(Nat.div_add_mod _ _).symm⟩
    have h1 := Nat.mod_lt x.2.2 hM
    have e1 : u % M=(x.2.2+(c+M-x.2.2 % M)) % M := by
      dsimp only [u]; rw [Nat.add_mod,Nat.mod_mod,←Nat.add_mod]
    have e2 : x.2.2+(c+M-x.2.2 % M)=c+M*(Q+1) := by
      rw [mul_add,mul_one]; omega
    rw [e1,e2,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
  have cap : depthIter H (w i).val.1 (w i).val.2.1 (w i).val.2.2 e<2^x.2.1 := by
    change x.2.1=_ at t
    rw [t]
    exact depthIter_lt_pow (w i).prop.2.1 (w i).prop.2.2 e
  change x.2.2+M≤_ at g
  refine ⟨⟨(x.1,x.2.1,u),⟨⟨xa.1,by change 0<u; have := xa.2.1; omega,
    by change u<2^x.2.1; omega⟩,uc⟩⟩,⟨e,s,t,by change u<_; omega⟩,rfl,rfl,ul⟩

/-- **Any bounded residue class carries the whole same-cap block.** -/
theorem sameCapBlock_of_residueBlock {M c : ℕ} (hM : 0<M) (hc : c<M)
    (res : ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // ResKey H M c r x}) =>
      NumLess H x.val y.val)) :
    SameCapBlock H := by
  intro r
  refine ⟨fun s => ?_⟩
  by_contra no
  obtain ⟨w,_,step⟩ := not_acc_iff_exists_descending_chain.mp no
  choose u hu using residue_window hM hc w step
  let V (j : ℕ) := u (M*j)
  have desc (j : ℕ) : NumLess H (V (j+1)).val (V j).val := by
    change NumLess H (u (M*(j+1))).val (u (M*j)).val
    rw [show M*(j+1)=M*j+M by ring]
    obtain ⟨_,s1,t1,le1⟩ := hu (M*j)
    exact numLess_of_le (hu (M*j+M)).1 s1 t1 le1 (w (M*j+M)).prop.2.1
      (u (M*j)).prop.1.2.2
  exact (not_acc_iff_exists_descending_chain.mpr ⟨V,rfl,desc⟩) ((res r).apply (V 0))

theorem sameCapBlock_iff_residueBlock {M c : ℕ} (hM : 0<M) (hc : c<M) :
    SameCapBlock H ↔
      ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // ResKey H M c r x}) =>
        NumLess H x.val y.val) :=
  ⟨fun b r => (InvImage.wf (fun x : {x : ℕ × ℕ × ℕ // ResKey H M c r x} =>
      (⟨x.val,x.prop.1⟩ : {x : ℕ × ℕ × ℕ // Admissible H r x})) (b r)).mono
      (fun _ _ h => h),
    sameCapBlock_of_residueBlock hM hc⟩

#print axioms sub_mod_of_residue
#print axioms depthMap_mod
#print axioms lowKey_parity_step
#print axioms depthIter_add_le
#print axioms chain_gap
#print axioms residue_window
#print axioms sameCapBlock_of_residueBlock
#print axioms sameCapBlock_iff_residueBlock

end LogicUnity.CrossRepo.AppMovingLowKeyResidue
