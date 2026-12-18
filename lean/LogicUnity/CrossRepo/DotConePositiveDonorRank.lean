import LogicUnity.CrossRepo.DotConePositiveDonorReach
import LogicUnity.CrossRepo.DotConePositiveDonorType
import LogicUnity.CrossRepo.DotConeForestValuationSeparation
import LogicUnity.CrossRepo.RawRankCutCertificates

namespace LogicUnity.CrossRepo.DotConePositiveDonorRank
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer iter_one)
open DotConePositiveDonor DotConePositiveDonorType DotConeForestValue
open DotConeForestValuationCalibrate DotConeForestValuationSeparation
open DeepStem DeepRequestsValue DeepRequestsBound DeepRequestsLimit
open Gain2ClosedTypes TransfiniteClosedTypes
open scoped Ordinal

noncomputable def A (n : ℕ) : Op := fun s => inc n s + ω^s

theorem A_mono (n : ℕ) : Monotone (A (n+1)) := fun _ _ le =>
  add_le_add ((increment_strict n).monotone le) (opow_le_opow_right omega0_pos le)

theorem A_ge (n : ℕ) (s : O) : s≤A n s :=
  (right_le_opow _ one_lt_omega0).trans le_add_self

theorem actual_increment (n : ℕ) : incr (req n) [] = A n := by
  funext s
  change (ev (U n) [s]).val s + ω^(ev (.nil : Items) [s]).val s - s = A n s
  change (ev (D n) [s]).op s + ω^s - s = A n s
  rw [ev_pending]
  have e : s+inc n s=donorOp n s := Ordinal.add_sub_cancel_of_le ((donor_reg n).1.1 _).le
  unfold A
  rw [←e,add_assoc,Ordinal.add_sub_cancel]

theorem native_formula (n : ℕ) :
    rootValue (manyHeads n 1)=ω^ω^(pchain (A n) Delta (fun _=>0) 3 (donorOp (n+1)) 0) := by
  have e := rep_copy (.nil : Body) (req n) [] 3
  rw [actual_increment] at e
  change 0+ω^((0:O)+ω^((ev (.mark (D (n+1))
    (DotConeForest.Term.rep (fun b => .copy b (req n)) 4 .nil) : Forest) []).op 0))=_
  rw [zero_add,zero_add]
  change ω^ω^(it _ (ω^_) (ev (D (n+1)) []).op 0)=_
  rw [e.1,e.2,ev_pending,opow_zero,iter_one]
  rfl

theorem base_type (n : ℕ) : TypeAt (n:O) (donorOp (n+1)) := by
  cases n with
  | zero =>
    intro s
    rw [Nat.cast_zero,TF_zero,donorOp_one]
    simpa [Fk,hs,DeepRequestsBound.kfop_eq] using (Gain2ClosedTypes.inv 0).2 s
  | succ n =>
    intro s
    have h := donor_next_closed (donor_calibrates n) s
    have tf : TF (n:O)=bases n := (TF_nat n).trans (bases_eq_Fk n).symm
    rw [Nat.cast_succ]
    change nxt (TF ((n:O)+1)) s ≤ Hier (donorOp (n+2)) 1 s
    apply csInf_le'
    refine ⟨h.1.1,(range_TF_succ (n:O) _).2 ?_⟩
    rw [tf]
    exact h.1.2

theorem transfinite_read (n : ℕ) (hn : 1≤n) :
    f0 ((n:O)+factor (A n 0)) ≤ pchain (A n) Delta (fun _=>0) 3 (donorOp (n+1)) 0 := by
  let T := headWith (A n)
  let X := pchain (A n) Delta (fun _=>0) 1
  let g := donorOp (n+1)
  have G : TGood T := by
    obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
    exact head_good (A_mono k)
  have R : Raises T := head_raises _
  have realX : X = pStem (A n) T (fun _=>0) := pchain_succ .. 
  have GX : TGood X := by
    rw [realX]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
    -- Good is also obtained directly from the chain theorem in the valuation.
    exact pStem_good G R (pStem_trefl _ _ DeepRequestsBound.Delta_good (raises_B 0) DeepRequestsBound.Delta_refl) (A_mono k) monotone_const
  have RX : Raises X := pchain_raises _ (raises_B 0) _ _
  have hg : Good g := (donor_reg (n+1)).1
  have d0 : TypeAt ((n:O)+factor (A n 0)) (deepStem (A n 0) T 0 g) := by
    have H : Lifts T 1 := head_lifts (A_ge n)
    simpa only [one_mul] using H.deep one_pos G R (A n 0) 0 (n:O) g hg (base_type n)
  -- The full point-dependent outer head dominates the frozen head,
  -- provided its argument is at least the frozen initial increment.
  have dom : ∀ s, deepStem (A n 0) T 0 g s ≤ X g s := by
    intro s; rw [realX]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
    exact stem_mono R 0 hg.1 s _ (A_mono k zero_le)
  have tp := d0.promote (deepStem_good _ G R 0 g hg).2 dom
  have hxg := GX _ hg
  have hmain : Hier (X g) 1 0 ≤ T (X g) 0 := by
    change _ ≤ deepStem (A n 0) Delta 0 (X g) 0
    have le₀ : Delta (X g) 0≤deepStem 0 Delta 0 (X g) 0 := by
      rw [deepStem_zero,cp,←iter_one (T := Delta) (g := X g)]
      exact (it_strict (raises_B 0) hxg.1 0).monotone (Order.one_le_iff_pos.2 (opow_pos _ omega0_pos))
    have eq : Hier (X g) 1 0 = Delta (X g) 0 := by
      change _ = Hier (X g) (ω^(0:O)) 0; rw [opow_zero]
    exact (eq.trans_le le₀).trans (stem_mono (raises_B 0) 0 hxg.1 0 _ zero_le)
  have next := nextRange_nxt (TF_normal ((n:O)+factor (A n 0))) 0
  obtain ⟨i,e⟩ := next.1.2
  have f_le : f0 ((n:O)+factor (A n 0)) ≤ nxt (TF ((n:O)+factor (A n 0))) 0 := by
    rw [←e]; exact TF_zero_le _ _
  have XX : X (X g) 0≤pchain (A n) Delta (fun _=>0) 2 g 0 := by
    rw [pchain_succ]; exact twice_le (A n 0) RX 0 hg.1 0
  have B : T (X g) 0≤X (X g) 0 := by
    rw [realX]; exact (self_lt _ R hxg.1 _).le
  have tail : pchain (A n) Delta (fun _=>0) 2 g 0≤pchain (A n) Delta (fun _=>0) 3 g 0 := by
    rw [pchain_succ]; exact (self_lt _ (pchain_raises _ (raises_B 0) _ 2) hg.1 _).le
  exact f_le.trans ((tp 0).trans (hmain.trans (B.trans (XX.trans tail))))

#print axioms native_formula
#print axioms transfinite_read



theorem manyHeads_ok (n : ℕ) : (manyHeads n 1).Ok DotConeForest.Top 0 := by
  have p (k m : ℕ) (P : ℕ→Prop) : (DotConePositiveDonor.D k).Ok P m := by cases k with
    | zero => trivial
    | succ k => cases k <;> trivial
  change (root (DotConePositiveDonor.D (n+1)) (.copy (.copy (.copy (.copy .nil (req n)) (req n)) (req n)) (req n))).Ok
    DotConeForest.Top 0
  simp [DotConeForest.Term.Ok,DotConeForest.Top,p]

/-- A single four-head reachable branch lifts the closed type at a symbolic
grade, uniformly for all positive pending donor sizes. This is a lower bound,
not an exact evaluation of gain or a comparison with Carlson's O. -/
theorem gain_transfinite (n : ℕ) (hn : 1≤n) :
    f0 ((n:O)+factor (A n 0)) ≤ BOCutSeries.gain (n+2) := by
  obtain ⟨γ,m,r⟩ := RawRankCutCertificates.rank_below_reaches
    (BOGainLimit.compact_rank (n+1)) (positive_pending_many n hn 1)
  have t := lower_of_rank (manyHeads_ok n) r
  rw [native_formula] at t
  exact (transfinite_read n hn).trans
    ((right_le_opow _ one_lt_omega0).trans ((right_le_opow _ one_lt_omega0).trans (t.trans m)))

#print axioms gain_transfinite


theorem passes_all_finite_types (n : ℕ) (hn : 1≤n) :
    (⨆ k : ℕ, Fk k 0) < BOCutSeries.gain (n+2) := by
  have equ : f0 ω = ⨆ k : ℕ, Fk k 0 := by
    rw [←Ordinal.iSup_natCast,f0_normal.map_iSup Ordinal.bddAbove_of_small]
    simp [f0,TF_nat]
  have apos : (0:O)<A n 0 := by
    unfold A
    exact (opow_pos 0 omega0_pos).trans_le le_add_self
  have fac0 : factor 0=ω := by simp [factor]
  have fac : ω<(n:O)+factor (A n 0) :=
    (fac0 ▸ factor_normal.strictMono apos).trans_le le_add_self
  exact (equ ▸ f0_strictMono fac).trans_le (gain_transfinite n hn)

#print axioms passes_all_finite_types
end LogicUnity.CrossRepo.DotConePositiveDonorRank
