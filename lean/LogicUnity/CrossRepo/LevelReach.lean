import LogicUnity.CrossRepo.LevelReachCarry
import LogicUnity.CrossRepo.LevelReachOps
import LogicUnity.CrossRepo.TransfiniteClosedTypesReach

/-! **The level-`n` reach test** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-LEVEL-REACH-draft.md`).

* `unit_iff n`: for a head `H` with levels `≥ n` tested by a `Fine` function `Φ`,
  `R₁(a, hv H a + a^(a+n)) ↔ a ∈ range (Lift n Φ)`.
  `n = 0` is closure (`unit0`); the step `n → n+1` is `TransfiniteCarry.rangeChart` over
  the coefficient of `a^(a+n)`, with the heads `H ++ [(n,c)]` as contexts.
* **`level_iff`**: for every `n` and epsilon `a`, `R₁(a, a^(a+n)) ↔ a ∈ range (Λ n)`.
* **`Λ_isLeast`**: `Λ n 0` is the least epsilon `x` with `R₁(x, x^(x+n))`.
* **`omega_isLeast`**: `sup_n Λ n 0` is the least epsilon `x` with `R₁(x, x^(x+ω))`.
* **`sup_Λ_lt_howard`**, **`sup_Lv_lt_howard`**: `sup_n Lv n 0 ≤ sup_n Λ n 0 ≤
  towerMinimum 2 < howardThreshold`.

`Λ 1 = Lv 1` (`LevelReachOps.Λ_one`); for `n ≥ 2` the levels `Lv n` of
`TransfiniteClosedTypesGain` are only a lower bound (`Lv_le_Λ`), and `Lv (n+2) 0 < Λ (n+2) 0`
(`Lv_lt_Λ`): `Lv (n+2) 0` does not reach `x^(x+n+2)` (`Lv_not_reach`). -/
namespace LogicUnity.CrossRepo.LevelReach

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo LogicUnity.CrossRepo.DepthHierarchy
open LogicUnity.CrossRepo.TransfiniteCarry
open LogicUnity.CrossRepo.ClosedTypesHowardScale
open LogicUnity.CrossRepo.LevelReachScale LogicUnity.CrossRepo.LevelReachHead
open LogicUnity.CrossRepo.LevelReachCarry LogicUnity.CrossRepo.LevelReachOps
open LogicUnity.CrossRepo.Gain2ClosedTypes LogicUnity.CrossRepo.TransfiniteClosedTypes
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem one_lt_e {a : O} (ea : (ω:O)^a=a) : (1:O)<a :=
  one_lt_omega0.trans (omega_lt_of_epsilon ea)

/-- **The unit step at level `n`.** -/
theorem unit_iff (hR : presents (· ≤ 1) true R) : ∀ n : ℕ,∀ {φ : O} {H : List (ℕ×O)},
    H≠[] → DecH H → BdH φ H → (∀ t∈H,n≤t.1) →
    ∀ {Φ : O → O},Fine Φ → (∀ {b : O},(ω:O)^b=b → φ<b → (R 1 b (hv H b)↔b∈Set.range Φ)) →
    ∀ {a : O},(ω:O)^a=a → φ<a → (R 1 a (hv H a+Pn n a)↔a∈Set.range (Lift n Φ))
  | 0 => by
    rename_i φ H
    intro ne dh bh _ Φ hΦ base a ea fa
    have c := hΦ.cal
    rw [unit0 hR ne dh bh c hΦ.2 base ea fa]
    change _ ↔ a∈Set.range (nextType Φ)
    rw [mem_range_nextType c]
    exact ⟨fun h=>⟨ea,h⟩,fun h=>h.2⟩
  | n+1 => by
    rename_i φ H
    intro ne dh bh lv Φ hΦ base a ea fa
    have hS := lift_good n
    let Y : O → O → O := fun c b=>hv H b+Pn n b*c
    have chart := rangeChart hR (S:=Lift n) (f:=Φ) (fun c=>(lv_fine hS hΦ c).1)
      (lv_rangeFix hS hΦ) (floor:=φ) (Y:=Y)
      (fun {b} _=>(isNormal_add_right _).comp (isNormal_mul_right (Pn_pos n b)))
      (fun {b} eb _ {c} _=>(source_lt_hv eb ne (fun t ht=>(bh t ht).1)).le.trans le_self_add)
      (fun {b} eb fb=>by
        simp only [Y,mul_one]
        exact unit_iff hR n ne dh bh (fun t ht=>(Nat.le_succ n).trans (lv t ht)) hΦ base eb fb)
      (fun {c} cp hyp {b} eb fb cb=>by
        have dec' : DecH (H++[(n,c)]) := List.pairwise_append.mpr ⟨dh,List.pairwise_singleton _ _,
          fun s hs t ht=>by rw [List.mem_singleton.mp ht]; exact lv s hs⟩
        have bd' : BdH (max φ c) (H++[(n,c)]) := by
          intro t ht
          rcases List.mem_append.mp ht with h|h
          · exact ⟨(bh t h).1,(bh t h).2.trans (le_max_left _ _)⟩
          · rw [List.mem_singleton.mp h]; exact ⟨cp,le_max_right _ _⟩
        have lv' : ∀ t∈H++[(n,c)],n≤t.1 := by
          intro t ht
          rcases List.mem_append.mp ht with h|h
          · exact (Nat.le_succ n).trans (lv t h)
          · rw [List.mem_singleton.mp h]
        have H' := unit_iff hR n (by simp) dec' bd' lv' (lv_fine hS hΦ c)
          (fun {x} ex fx=>by
            rw [hv_append]
            exact hyp ex ((le_max_left _ _).trans_lt fx) ((le_max_right _ _).trans_lt fx))
          eb (max_lt fb cb)
        have e : hv (H++[(n,c)]) b+Pn n b=Y (c+1) b := by
          simp only [Y,hv_append,mul_add,mul_one,add_assoc]
        rw [e] at H'
        exact H')
      a (Proofs.N61.epsilon_pos ea) a ea fa le_rfl
    have top : Y a a=hv H a+Pn (n+1) a := by simp only [Y,Pn_succ ea]
    rw [top] at chart
    rw [chart]
    exact (mem_range_Up hS hΦ a).symm

/-- **The level-`n` reach test:** `R₁(a, a^(a+n)) ↔ a ∈ range (Λ n)`. -/
theorem level_iff (hR : presents (· ≤ 1) true R) :
    ∀ n : ℕ,∀ {a : O},(ω:O)^a=a → (R 1 a (Pn n a)↔a∈Set.range (Λ n))
  | 0 => by
    rename_i a
    intro ea
    have h := TransfiniteClosedTypesReach.type_iff hR 0 ea (Proofs.N61.epsilon_pos ea)
    rw [add_zero,mul_one,TF_zero] at h
    rw [Pn_zero]
    exact h
  | n+1 => by
    rename_i a
    intro ea
    have hS := lift_good n
    have hΛ := Λ_fine n
    let Y : O → O → O := fun c b=>Pn n b*(1+c)
    have chart := rangeChart hR (S:=Lift n) (f:=Λ n) (fun c=>(lv_fine hS hΛ c).1)
      (lv_rangeFix hS hΛ) (floor:=0) (Y:=Y)
      (fun {b} _=>(isNormal_mul_right (Pn_pos n b)).comp (isNormal_add_right 1))
      (fun {b} eb _ {c} _=>by
        have B := mul_le_mul_right (le_self_add : (1:O)≤1+c) (Pn n b)
        rw [mul_one] at B
        exact (source_lt_Pn eb n).le.trans B)
      (fun {b} eb _=>by
        have H' := unit_iff hR n (φ:=1) (H:=[(n,1)]) (by simp) (List.pairwise_singleton _ _)
          (fun t ht=>by rw [List.mem_singleton.mp ht]; exact ⟨zero_lt_one,le_rfl⟩)
          (fun t ht=>by rw [List.mem_singleton.mp ht]) hΛ
          (fun {x} ex _=>by
            rw [hv_cons,hv_nil,mul_one,add_zero]
            exact level_iff hR n ex)
          eb (one_lt_e eb)
        have e : hv [(n,1)] b+Pn n b=Y 1 b := by
          simp only [Y,hv_cons,hv_nil,mul_one,add_zero,mul_add]
        rw [e] at H'
        exact H')
      (fun {c} cp hyp {b} eb _ cb=>by
        have cb' : 1+c<b := TransfinitePowers.one_add_lt eb cb
        have H' := unit_iff hR n (φ:=1+c) (H:=[(n,1+c)]) (by simp) (List.pairwise_singleton _ _)
          (fun t ht=>by
            rw [List.mem_singleton.mp ht]
            exact ⟨zero_lt_one.trans_le le_self_add,le_rfl⟩)
          (fun t ht=>by rw [List.mem_singleton.mp ht]) (lv_fine hS hΛ c)
          (fun {x} ex fx=>by
            rw [hv_cons,hv_nil,add_zero]
            exact hyp ex (Proofs.N61.epsilon_pos ex) (le_add_self.trans_lt fx))
          eb cb'
        have e : hv [(n,1+c)] b+Pn n b=Y (c+1) b := by
          simp only [Y,hv_cons,hv_nil,add_zero,← add_assoc,mul_add,mul_one]
        rw [e] at H'
        exact H')
      a (Proofs.N61.epsilon_pos ea) a ea (Proofs.N61.epsilon_pos ea) le_rfl
    have top : Y a a=Pn (n+1) a := by
      simp only [Y,one_add_of_omega0_le (omega_lt_of_epsilon ea).le,Pn_succ ea]
    rw [top] at chart
    rw [chart]
    exact (mem_range_Up hS hΛ a).symm

private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _

theorem level_iff_opow (n : ℕ) {a : O} (ea : (ω:O)^a=a) :
    Q 1 a (a^(a+(n:O)))↔a∈Set.range (Λ n) := by
  rw [← Pn_eq ea]; exact level_iff hQ n ea

/-- **`Λ n 0` is the least epsilon `x` reaching `x^(x+n)`.** -/
theorem Λ_isLeast (n : ℕ) : IsLeast {x : O | (ω:O)^x=x ∧ Q 1 x (x^(x+(n:O)))} (Λ n 0) := by
  have e := (Λ_fine n).2 0
  refine ⟨⟨e,(level_iff_opow n e).2 ⟨0,rfl⟩⟩,?_⟩
  rintro x ⟨ex,hx⟩
  obtain ⟨b,rfl⟩ := (level_iff_opow n ex).1 hx
  exact (Λ_normal n).monotone zero_le

theorem Λ_zero_mono {m k : ℕ} (h : m≤k) : Λ m 0≤Λ k 0 := by
  obtain ⟨b,hb⟩ := range_Λ_anti h ⟨0,rfl⟩
  rw [← hb]; exact (Λ_normal m).monotone zero_le

/-- **`towerMinimum 2` reaches every level.** -/
theorem towerMinimum_two_mem_Λ (n : ℕ) : towerMinimum 2∈Set.range (Λ n) := by
  have T := towerMinimum_least 2
  set t := towerMinimum 2
  have et : (ω:O)^t=t := T.1.1
  have tp := Proofs.N61.epsilon_pos et
  have hit : Q 1 t (bandTower t 2) := T.1.2
  have form : bandTower t 2=(ω:O)^(ω:O)^((ω:O)^(ω:O)^(t+1)) := rfl
  have tt : t+t<(ω:O)^(ω:O)^(t+1) := by
    have h1 : t+t<(ω:O)^(t+1) := by
      rw [opow_add,opow_one,et]
      have h := (isNormal_mul_right tp).strictMono (show (2:O)<ω from natCast_lt_omega0 2)
      rwa [show (2:O)=1+1 by norm_num,mul_add,mul_one] at h
    exact h1.trans_le (right_le_opow _ one_lt_omega0)
  let E : O := (ω:O)^((ω:O)^(ω:O)^(t+1))
  have kslt : ks t<E := (isNormal_opow one_lt_omega0).strictMono tt
  have PE : IsPrincipal (·+·) E := isPrincipal_add_omega0_opow _
  have kn_lt : kn n t<E := by
    have k2 : t*(n:O)≤ks t := by
      rw [ks_eq et]; exact mul_le_mul_right (nat_lt_eps et n).le t
    exact PE kslt (k2.trans_lt kslt)
  have up : Pn n t≤bandTower t 2 := by
    rw [form]
    exact ((isNormal_opow one_lt_omega0).strictMono kn_lt).le
  exact (level_iff hQ n et).1 (rowOne_between hQ le_rfl (source_lt_Pn et n).le up hit)

theorem Λ_le_towerMinimum (n : ℕ) : Λ n 0≤towerMinimum 2 := by
  obtain ⟨b,hb⟩ := towerMinimum_two_mem_Λ n
  rw [← hb]; exact (Λ_normal n).monotone zero_le

theorem sup_Λ_le_towerMinimum : (⨆ n : ℕ,Λ n 0)≤towerMinimum 2 :=
  Ordinal.iSup_le Λ_le_towerMinimum

theorem towerMinimum_two_lt_howard : towerMinimum 2<howardThreshold :=
  (towerMinimum_strictMono (show 2<3 by norm_num)).trans_le (Ordinal.le_iSup towerMinimum 3)

/-- **Every level of the reach test stays below BHO.** -/
theorem sup_Λ_lt_howard : (⨆ n : ℕ,Λ n 0)<howardThreshold :=
  sup_Λ_le_towerMinimum.trans_lt towerMinimum_two_lt_howard

/-- **The levels of `TransfiniteClosedTypesGain` stay below `towerMinimum 2`.** -/
theorem sup_Lv_le_towerMinimum :
    (⨆ n : ℕ,TransfiniteClosedTypesGain.Lv n 0)≤towerMinimum 2 :=
  Ordinal.iSup_le fun n=>(Lv_le_Λ n 0).trans (Λ_le_towerMinimum n)

theorem sup_Lv_lt_howard : (⨆ n : ℕ,TransfiniteClosedTypesGain.Lv n 0)<howardThreshold :=
  sup_Lv_le_towerMinimum.trans_lt towerMinimum_two_lt_howard

theorem iSup_mem_range {f : O → O} (hf : Order.IsNormal f) (u : ℕ → O)
    (hu : ∀ i,u i∈Set.range f) : (⨆ i,u i)∈Set.range f := by
  choose b hb using hu
  refine ⟨⨆ i,b i,?_⟩
  rw [hf.map_iSup Ordinal.bddAbove_of_small]
  simp only [hb]

theorem sup_mem_Λ (n : ℕ) : (⨆ m : ℕ,Λ m 0)∈Set.range (Λ n) := by
  have e : (⨆ m : ℕ,Λ m 0)=⨆ m : ℕ,Λ (n+m) 0 := by
    apply le_antisymm
    · exact Ordinal.iSup_le fun m=>(Λ_zero_mono (by omega : m≤n+m)).trans
        (Ordinal.le_iSup (fun m : ℕ=>Λ (n+m) 0) m)
    · exact Ordinal.iSup_le fun m=>Ordinal.le_iSup (fun m : ℕ=>Λ m 0) (n+m)
  rw [e]
  exact iSup_mem_range (Λ_normal n) _ fun m=>range_Λ_anti (by omega : n≤n+m) ⟨0,rfl⟩

theorem opow_add_omega_eq {x : O} (ex : (ω:O)^x=x) :
    x^(x+ω)=(ω:O)^(ks x+x*ω) := by
  rw [ks_eq ex]
  conv_lhs => rw [← ex]
  rw [← opow_mul,mul_add,ex]

/-- **`sup_n Λ n 0` is the least epsilon `x` reaching `x^(x+ω)`.** -/
theorem omega_isLeast :
    IsLeast {x : O | (ω:O)^x=x ∧ Q 1 x (x^(x+ω))} (⨆ n : ℕ,Λ n 0) := by
  set σ := ⨆ n : ℕ,Λ n 0
  have eσ : (ω:O)^σ=σ := (Λ_fine 0).eps_of_mem (sup_mem_Λ 0)
  have reach_iff {x : O} (ex : (ω:O)^x=x) : Q 1 x (x^(x+ω))↔∀ n : ℕ,x∈Set.range (Λ n) := by
    rw [opow_add_omega_eq ex]
    let N : O → O := fun i=>(ω:O)^(ks x+x*i)
    have NN : Order.IsNormal N :=
      (isNormal_opow one_lt_omega0).comp ((isNormal_add_right _).comp
        (isNormal_mul_right (Proofs.N61.epsilon_pos ex)))
    have Nn (n : ℕ) : N n=Pn n x := rfl
    have lowN (i : O) : x≤N i :=
      (source_lt_sp ex).le.trans ((isNormal_opow one_lt_omega0).monotone le_self_add)
    constructor
    · intro reach n
      refine (level_iff hQ n ex).1 ?_
      rw [← Nn]
      exact rowOne_between hQ le_rfl (lowN _)
        (NN.monotone (natCast_lt_omega0 n).le) reach
    · intro all
      have lm := NN.map_isSuccLimit isSuccLimit_omega0
      have strict : x<N ω := (lowN 1).trans_lt (NN.strictMono one_lt_omega0)
      apply rowOne_right_at_limit hQ le_rfl strict
        (fun _ h=>lm.isSuccPrelimit.lt_iff_exists_lt.mp h)
      intro d ad dl
      obtain ⟨c,cl,dc⟩ := (NN.lt_iff_exists_lt isSuccLimit_omega0).mp dl
      obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 cl
      have r := (level_iff hQ n ex).2 (all n)
      rw [← Nn] at r
      exact rowOne_between hQ le_rfl ad dc.le r
  refine ⟨⟨eσ,(reach_iff eσ).2 sup_mem_Λ⟩,?_⟩
  rintro x ⟨ex,hx⟩
  apply Ordinal.iSup_le
  intro n
  obtain ⟨b,rfl⟩ := (reach_iff ex).1 hx n
  exact (Λ_normal n).monotone zero_le

/-! ### `Lv n` is not the level-`n` test for `n ≥ 2` -/

/-- Points of `Lift m Φ` are closed over `Φ`. -/
theorem lift_sub_nextType : ∀ m : ℕ,∀ {Φ : O → O},Fine Φ →
    Set.range (Lift m Φ)⊆Set.range (nextType Φ)
  | 0,_,_ => le_rfl
  | m+1,Φ,hΦ => by
    intro w hw
    have hS := lift_good m
    have d := (mem_range_Up hS hΦ w).1 hw
    have one : (1:O)≤w :=
      Order.one_le_iff_pos.2 (Proofs.N61.epsilon_pos ((lift_good (m+1) Φ hΦ).1.eps_of_mem hw))
    have r := lv_range_anti hS hΦ one d
    rw [show (1:O)=0+1 by rw [zero_add],LogicUnity.Lanes.OpusA4.Lv_succ,
      LogicUnity.Lanes.OpusA4.Lv_zero] at r
    exact lift_sub_nextType m hΦ r

/-- **For `n ≥ 2` the levels `Lv n` of `TransfiniteClosedTypesGain` are strictly below the
reach levels:** `Lv (n+2) 0 ≤ deriv (Λ (n+1)) 0 < Λ (n+2) 0`. -/
theorem Lv_lt_Λ (n : ℕ) : TransfiniteClosedTypesGain.Lv (n+2) 0<Λ (n+2) 0 := by
  set w := Λ (n+2) 0
  set Φ := Λ (n+1)
  have hΦ := Λ_fine (n+1)
  have hw : w∈Set.range (nextType Φ) := lift_sub_nextType (n+2) hΦ ⟨0,rfl⟩
  have c := hΦ.cal
  have cl := (mem_range_nextType c w).1 hw
  have wp := Proofs.N61.epsilon_pos cl.1
  have hd : D 0 Φ w=w := cl.2 0 wp
  rw [D_zero] at hd
  change veblenWith Φ w 0=w at hd
  have hv := veblenWith_veblenWith_of_lt hΦ.1 (one_lt_e cl.1) 0
  rw [hd,show (1:O)=0+1 by rw [zero_add],veblenWith_add_one hΦ.1,veblenWith_zero] at hv
  have qw : deriv Φ 0<w := ((isNormal_deriv Φ).strictMono wp).trans_eq hv
  set q := deriv Φ 0
  have fq : Φ q=q := deriv_fp hΦ.1 0
  have q1 : q∈Set.range (Λ 1) := range_Λ_anti (by omega : 1≤n+1) ⟨q,fq⟩
  rw [Λ_one,TransfiniteClosedTypesGain.mem_range_Lv 0] at q1
  change f0 q=q at q1
  have le1 : TransfiniteClosedTypesGain.Lv (n+1) q≤q := (Lv_le_Λ (n+1) q).trans_eq fq
  have fix : f0 (TransfiniteClosedTypesGain.Lv (n+1) q)=q := by
    apply le_antisymm ((f0_normal.monotone le1).trans_eq q1)
    exact (TransfiniteClosedTypesGain.Lv_normal (n+1)).strictMono.le_apply.trans (le_f0 _)
  obtain ⟨μ,hμ⟩ := (TransfiniteClosedTypesGain.mem_range_Lv (n+1) q).2 fix
  calc TransfiniteClosedTypesGain.Lv (n+2) 0≤TransfiniteClosedTypesGain.Lv (n+2) μ :=
        (TransfiniteClosedTypesGain.Lv_normal (n+2)).monotone zero_le
    _ = q := hμ
    _ < w := qw

/-- Hence the reading `R₁(x, x^(x+n)) ↔ x ∈ range (Lv n)` fails for every `n ≥ 2`:
`Lv (n+2) 0` does not reach `x^(x+n+2)`. -/
theorem Lv_not_reach (n : ℕ) :
    ¬ Q 1 (TransfiniteClosedTypesGain.Lv (n+2) 0)
      ((TransfiniteClosedTypesGain.Lv (n+2) 0)^(TransfiniteClosedTypesGain.Lv (n+2) 0+((n+2 : ℕ):O))) := by
  intro h
  have e : (ω:O)^(TransfiniteClosedTypesGain.Lv (n+2) 0)=TransfiniteClosedTypesGain.Lv (n+2) 0 := by
    have m := (TransfiniteClosedTypesGain.mem_range_Lv (n+1) _).1 ⟨0,rfl⟩
    have t := TF_eps (TransfiniteClosedTypesGain.Lv (n+1) (TransfiniteClosedTypesGain.Lv (n+2) 0)) 0
    change (ω:O)^(f0 _)=f0 _ at t
    rwa [m] at t
  exact (Lv_lt_Λ n).not_ge ((Λ_isLeast (n+2)).2 ⟨e,h⟩)

end LogicUnity.CrossRepo.LevelReach

#print axioms LogicUnity.CrossRepo.LevelReach.unit_iff
#print axioms LogicUnity.CrossRepo.LevelReach.level_iff
#print axioms LogicUnity.CrossRepo.LevelReach.Λ_isLeast
#print axioms LogicUnity.CrossRepo.LevelReach.omega_isLeast
#print axioms LogicUnity.CrossRepo.LevelReach.sup_Λ_lt_howard
#print axioms LogicUnity.CrossRepo.LevelReach.sup_Lv_lt_howard
#print axioms LogicUnity.CrossRepo.LevelReach.Lv_lt_Λ
#print axioms LogicUnity.CrossRepo.LevelReach.Lv_not_reach
