import LogicUnity.CrossRepo.DotConeForestValuationRank
import LogicUnity.CrossRepo.Gain2ClosedTypes

/-! Every donor operator lives over the next recursively closed
Veblen base. This calibrates the *sub-lawful* lower valuation, not
the exact rank. -/
namespace LogicUnity.CrossRepo.DotConeForestValuationCalibrate

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3
open LogicUnity.Lanes.AstraA5 LogicUnity.Lanes.OpusA4
open LogicUnity.CrossRepo DepthHierarchy DepthLimits DeepStem DeepCalibration
open DotConeForestValue
open scoped Ordinal

private theorem epsilon_limit {x : O} (e : (ω:O)^x=x) : IsSuccLimit x := by
  have nx : x≠0 := by intro h; subst x; simp at e
  exact e ▸ isSuccLimit_opow_left isSuccLimit_omega0 nx

def ClosedOver (f : Op) (z : O) : Prop := (ω:O)^z=z ∧ ∀ i<z,D i f z=z
noncomputable def rebase (f : Op) : Op := enumOrd {z | ClosedOver f z}

noncomputable def bases : ℕ→Op
  | 0 => Gain2Calibration.F0
  | n+1 => rebase (bases n)

noncomputable def bill (k : ℕ) (x : O) : O := ω^(donorOp (k+1) x-x)

theorem bill_ge (k : ℕ) (x : O) : x ≤ bill k x := by
  have g := (donor_reg (k+1)).2.1 x
  have hx : x≤donorOp (k+1) x := ((donor_reg (k+1)).1.1 x).le
  have e : x+(donorOp (k+1) x-x)=donorOp (k+1) x := Ordinal.add_sub_cancel_of_le hx
  have le : x≤donorOp (k+1) x-x := (add_le_add_iff_left x).1 (by rwa [e])
  exact (right_le_opow x one_lt_omega0).trans (opow_le_opow_right omega0_pos le)

theorem bill_limit (k : ℕ) (x : O) : IsSuccLimit (bill k x) := by
  apply isSuccLimit_opow_left isSuccLimit_omega0
  intro h
  have lt := (donor_reg (k+1)).1.1 x
  have e : x+(donorOp (k+1) x-x)=donorOp (k+1) x := Ordinal.add_sub_cancel_of_le lt.le
  rw [h,add_zero] at e
  exact lt.ne e

theorem donor_step_supE {n : ℕ} {f : Op} (c : Calibrates f (Delta (donorOp (n+1)))) (x : O) :
    donorOp (n+2) x=supE (bill n x) (Delta (donorOp (n+1))) x := by
  let g := donorOp (n+1)
  have eg : Exp g := (donor_reg (n+1)).1.1
  have l := bill_limit n x
  have one : (1:O)≤bill n x := (one_lt_of_isSuccLimit l).le
  change deepStem (g x-x) Delta 0 g x = _
  have e := deepStem_lit (g x-x) 0 eg
  rw [lit_zero,zero_add] at e
  rw [e]
  change lit (bill n x) g x=_
  rw [←lit_delta _ one g eg,(lit_E (bill n x) c).2 l]

theorem donor_next_spec {n : ℕ} {f : Op} (c : Calibrates f (Delta (donorOp (n+1)))) (x : O) :
    IsLeast {z : O | x<z ∧ ∀ i<bill n x,D i f z=z} (donorOp (n+2) x) := by
  rw [donor_step_supE c]
  exact supE_least_common c (bill_limit n x) x

private theorem delta_above {g : Op} (hg : Exp g) (x : O) :
    g x ≤ Hier (Delta g) 1 x := by
  have gd : g x<Delta g x := raises_B 0 g hg x
  rw [Hier_one]
  exact gd.le.trans (Ordinal.le_iSup (fun i : ℕ=>(Delta g)^[i] x) 1)

private theorem base_next_lt_closed {g f : Op} (c : Calibrates f (Delta g))
    {x z : O} (xz : x<z) (hz : ClosedOver f z) :
    Hier (Delta g) 1 x<z := by
  have lz := epsilon_limit hz.1
  have zp : 0<z := zero_le.trans_lt xz
  have e := hz.2 0 zp
  have normal := ((good_depth 0).cal c).normal
  obtain ⟨j,jz,xj⟩ := (normal.lt_iff_exists_lt lz).1 (xz.trans_eq e.symm)
  let b := max j 1
  have bz : b<z := max_lt jz (one_lt_of_isSuccLimit lz)
  have fit : x<D 0 f b := xj.trans_le (normal.monotone (le_max_left ..))
  have fix : f (D 0 f b)=D 0 f b := by
    rw [D_zero]
    have H := veblenWith_veblenWith_of_lt c.normal (show (0:O)<b from zero_lt_one.trans_le (le_max_right ..)) (0:O)
    simpa [diagonal] using H
  exact ((c.nextFixed x).2 ⟨fit,fix⟩).trans_lt ((normal.strictMono bz).trans_eq e)

theorem donor_lt_closed {n : ℕ} {f : Op} (c : Calibrates f (Delta (donorOp (n+1))))
    {x z : O} (xz : x<z) (hz : ClosedOver f z) : donorOp (n+2) x<z := by
  have gz : donorOp (n+1) x<z :=
    (delta_above (donor_reg (n+1)).1.1 x).trans_lt (base_next_lt_closed c xz hz)
  have low : donorOp (n+1) x-x<z := by
    have hx : x≤donorOp (n+1) x := ((donor_reg (n+1)).1.1 x).le
    exact (show donorOp (n+1) x-x≤donorOp (n+1) x from
      le_add_self.trans_eq (show x+(donorOp (n+1) x-x)=donorOp (n+1) x from Ordinal.add_sub_cancel_of_le hx)).trans_lt gz
  have bz : bill n x<z :=
    ((isNormal_opow one_lt_omega0).strictMono low).trans_eq hz.1
  have e := hz.2 _ bz
  have cn := (good_depth (bill n x)).cal c
  obtain ⟨j,jz,xj⟩ := (cn.normal.lt_iff_exists_lt (epsilon_limit hz.1)).1 (xz.trans_eq e.symm)
  have fixed := (range_limit (bill_limit n x) c (D (bill n x) f j)).1 ⟨j,rfl⟩
  exact ((donor_next_spec c x).2 ⟨xj,fixed⟩).trans_lt ((cn.normal.strictMono jz).trans_eq e)

/-- The least point closed at all depths below itself is reached by
ω-fold iteration of the next donor, not a fixed multiplicative step. -/
theorem donor_next_closed {n : ℕ} {f : Op} (c : Calibrates f (Delta (donorOp (n+1)))) (x : O) :
    IsLeast {z : O | x<z ∧ ClosedOver f z} (Hier (donorOp (n+2)) 1 x) := by
  let g := donorOp (n+2)
  let u : ℕ→O := fun i=>g^[i] x
  let L := ⨆ i,u i
  rw [Hier_one]
  change IsLeast _ L
  have exp := (donor_reg (n+2)).1.1
  have step : ∀ i,u i<u (i+1) := by
    intro i
    simp only [u,Function.iterate_succ_apply']
    exact exp _
  have uinc : StrictMono u := strictMono_nat_of_lt_succ step
  have above : x<L := (step 0).trans_le (Ordinal.le_iSup u 1)
  have fixed : ∀ i<L,D i f L=L := by
    intro i hi
    obtain ⟨j,ij⟩ := Ordinal.lt_iSup_iff.mp hi
    let c' := (good_depth i).cal c
    apply le_antisymm _ c'.normal.strictMono.le_apply
    rw [c'.normal.map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro m
    let k := max j m
    have ib : i<bill n (u k) :=
      ij.trans_le ((uinc.monotone (le_max_left j m)).trans (bill_ge n _))
    have fix := (donor_next_spec c (u k)).1.2 i ib
    have uk : u m≤u k := uinc.monotone (show m≤k from le_max_right j m)
    have le : u m≤g (u k) := uk.trans (show u k≤g (u k) from (exp _).le)
    have out : g (u k)≤L := by
      change g (g^[k] x)≤L
      have E : g (g^[k] x)=g^[k+1] x := (Function.iterate_succ_apply' g k x).symm
      exact E.symm ▸ Ordinal.le_iSup u (k+1)
    exact (c'.normal.monotone le).trans (fix.le.trans out)
  refine ⟨⟨above,⟨((good_depth 0).cal c).epsilon _ (fixed 0 (zero_le.trans_lt above)),fixed⟩⟩,?_⟩
  rintro z ⟨xz,hz⟩
  apply Ordinal.iSup_le
  intro i
  suffices h : u i<z by exact h.le
  induction i with
  | zero => exact xz
  | succ i ih =>
    change g^[i+1] x<z
    rw [Function.iterate_succ_apply']
    exact donor_lt_closed c ih hz

theorem closedOver_unbounded {n : ℕ} {f : Op} (c : Calibrates f (Delta (donorOp (n+1)))) :
    ¬ BddAbove {z | ClosedOver f z} := by
  rintro ⟨b,hb⟩
  obtain ⟨l,h⟩ := (donor_next_closed c b).1
  exact l.not_ge (hb h)

theorem closedOver_sSup {n : ℕ} {f : Op} (c : Calibrates f (Delta (donorOp (n+1)))) :
    ∀ t ⊆ {z | ClosedOver f z}, t.Nonempty → BddAbove t → ClosedOver f (sSup t) := by
  intro t ht ne bdd
  obtain ⟨u,ut⟩ := ne
  have pos : 0 < u := (epsilon_limit (ht ut).1).bot_lt
  refine ⟨Gain2Calibration.fixed_sSup (isNormal_opow one_lt_omega0) ⟨u,ut⟩ bdd
    (pos.trans_le (le_csSup bdd ut)) (fun _ hz _=>(ht hz).1),?_⟩
  intro i hi
  exact Gain2Calibration.fixed_sSup ((good_depth i).cal c).normal ⟨u,ut⟩ bdd hi
    (fun _ hz l=>(ht hz).2 _ l)

theorem rebase_range {n : ℕ} {f : Op} (c : Calibrates f (Delta (donorOp (n+1)))) :
    Set.range (rebase f) = {z | ClosedOver f z} := range_enumOrd (closedOver_unbounded c)

theorem rebase_normal {n : ℕ} {f : Op} (c : Calibrates f (Delta (donorOp (n+1)))) :
    Order.IsNormal (rebase f) :=
  isNormal_enumOrd (closedOver_sSup c) (closedOver_unbounded c)

theorem rebase_next_range {n : ℕ} {f : Op} (c : Calibrates f (Delta (donorOp (n+1)))) :
    NextRange (rebase f) (Hier (donorOp (n+2)) 1) := by
  intro s
  have h := donor_next_closed c s
  rw [rebase_range c]
  exact h

/-- The next-range calculation suffices for the Δ calibration.
Adapted from the concrete calibration of OM, without a special base. -/
theorem calibrates_delta_of_next_range {F H : Op} (nf : Order.IsNormal F)
    (pos : 0<F 0) (eps : ∀ θ,F θ=θ→ω^θ=θ)
    (exp : Exp H) (next : NextRange F (Hier H 1)) : Calibrates F (Delta H) := by
  have step (β : O) : Hier H 1 (F β)=F (β+1) := range_step nf next β
  have form {x : O} (hx : 1≤x) :
      ∃ b,F b=Hier H 1 x ∧ Delta H x=F (b+ω^ω^x) := by
    obtain ⟨b,hb⟩ := (next x).1.2
    refine ⟨b,hb,?_⟩
    have inf : ω≤(ω:O)^x := by simpa only [opow_one] using opow_le_opow_right omega0_pos hx
    have one : (1:O)≤ω^x := Order.one_le_iff_pos.2 (opow_pos _ omega0_pos)
    have e : Hier H (ω^x) x=Hier (Hier H 1) (ω^x) x := by
      rw [Hier_add exp 1 (ω^x) x,one_add_of_omega0_le inf]
    change Hier H (ω^x) x=_
    rw [e,←Hier_absorb (fun y=>lt_Hier exp _ _) _ one x,←hb]
    exact Hier_closed _ nf step _ _
  have at_zero : Delta H 0=Hier H 1 0 := by change Hier H (ω^(0:O)) 0=_; rw [opow_zero]
  have below : ∀ θ,F θ=θ→∀ x<θ,Hier H 1 x<θ := by
    intro θ hθ x hx
    obtain ⟨β,βθ,xβ⟩ := (nf.lt_iff_exists_lt (epsilon_limit (eps θ hθ))).1 (hx.trans_eq hθ.symm)
    exact ((next x).2 ⟨xβ,⟨β,rfl⟩⟩).trans_lt ((nf.strictMono βθ).trans_eq hθ)
  have expD : Exp (Delta H) := fun x=>lt_Hier exp _ _
  refine ⟨nf,pos,eps,expD,fun t=>?_⟩
  have L := Relative.lfp_of_bounds (f:=F) nf (o:=0) expD
    (fun x hx=>?_) (fun θ hθ x hx=>?_) t
  · simpa only [veblenWith_zero] using L
  · rw [veblenWith_zero]
    obtain ⟨b,_,e⟩ := form hx
    rw [e]
    have le : x≤ω^ω^x := (right_le_opow x one_lt_omega0).trans
      ((isNormal_opow one_lt_omega0).monotone (right_le_opow x one_lt_omega0))
    exact nf.monotone (le.trans le_add_self)
  · rw [veblenWith_zero] at hθ
    rcases eq_or_ne x 0 with rfl|x0
    · rw [at_zero]; exact below θ hθ 0 hx
    · obtain ⟨b,hb,e⟩ := form (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 x0))
      rw [e]
      have ep := eps θ hθ
      have bθ : b<θ := nf.strictMono.lt_iff_lt.1 ((hb ▸ below θ hθ x hx).trans_eq hθ.symm)
      have pw {y : O} (hy : y<θ) : ω^y<θ := ((isNormal_opow one_lt_omega0).strictMono hy).trans_eq ep
      have prin : IsPrincipal (·+·) θ := by rw [←ep];exact isPrincipal_add_omega0_opow _
      exact (nf.strictMono (prin bθ (pw (pw hx)))).trans_eq hθ

theorem donorOp_one : donorOp 1=DeepForestPointer.OM := DeepRequestsBound.kfop_eq

theorem donor_calibrates (n : ℕ) : Calibrates (bases n) (Delta (donorOp (n+1))) := by
  induction n with
  | zero => rw [bases,donorOp_one]; exact Gain2Calibration.calibrates_F0
  | succ n ih =>
    change Calibrates (rebase (bases n)) (Delta (donorOp (n+2)))
    have R := rebase_range ih
    have cls {z : O} (h : z∈Set.range (rebase (bases n))) : ClosedOver (bases n) z := by rwa [R] at h
    exact calibrates_delta_of_next_range (rebase_normal ih)
      ((epsilon_limit (cls ⟨0,rfl⟩).1).bot_lt)
      (fun θ h=> (cls ⟨θ,h⟩).1) (donor_reg (n+2)).1.1 (rebase_next_range ih)

theorem donor_epsilon (n : ℕ) (x : O) : ω^(donorOp (n+1) x)=donorOp (n+1) x := by
  cases n with
  | zero =>
    rw [donorOp_one]
    have h := (DeepForestPointer.OM_least x).1
    have c := LogicUnity.Lanes.AstraA.calibrates 0
    have pos : 0<ω^ω^x := opow_pos _ omega0_pos
    exact ((good_depth 0).cal c).epsilon _ (h.2 0 pos)
  | succ n =>
    have c := donor_calibrates n
    have h := (donor_next_spec c x).1
    exact ((good_depth 0).cal c).epsilon _ (h.2 0 (opow_pos _ omega0_pos))

/-- The mixed-owner recurrence is a succession of genuine closed-base
changes, each followed by a diagonal depth at the previous value. -/
theorem donor_zero_succ (n : ℕ) :
    donorOp (n+2) 0=D (donorOp (n+1) 0) (bases n) 0 := by
  let d := donorOp (n+1) 0
  have eq : bill n 0=d := by simp [bill,donor_epsilon,d]
  have lim : IsSuccLimit d := eq ▸ bill_limit n 0
  have c := donor_calibrates n
  have spec := (eq ▸ donor_next_spec c 0)
  have cal := (good_depth d).cal c
  have mem := (range_limit lim c (D d (bases n) 0)).1 ⟨0,rfl⟩
  apply le_antisymm (spec.2 ⟨cal.positive,mem⟩)
  obtain ⟨j,hj⟩ := (range_limit lim c _).2 spec.1.2
  exact hj ▸ cal.normal.monotone zero_le

theorem exact_lower_formula (n : ℕ) :
    D (donorOp (n+1) 0) (bases n) 0 ≤ BOCutSeries.gain (n+2) := by
  rw [←donor_zero_succ]
  have h := gain_lower (n+1)
  rwa [donor_epsilon (n+1),donor_epsilon (n+1)] at h

theorem bases_eq_Fk (n : ℕ) : bases n=Gain2ClosedTypes.Fk n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bases,ih,Gain2ClosedTypes.Fk]
    rfl

theorem interlace (n : ℕ) :
    bases n 0 < donorOp (n+2) 0 ∧ donorOp (n+2) 0 < bases (n+1) 0 := by
  have c := donor_calibrates n
  have t := (donor_next_spec c 0).1
  have fu := (good_depth 0).down c _ (t.2 0 (opow_pos _ omega0_pos))
  refine ⟨(c.normal.strictMono t.1).trans_eq fu,?_⟩
  have cl : ClosedOver (bases n) (bases (n+1) 0) := by
    change rebase (bases n) 0∈{z | ClosedOver (bases n) z}
    rw [←rebase_range c]
    exact ⟨0,rfl⟩
  exact donor_lt_closed c (epsilon_limit cl.1).bot_lt cl

theorem supremum_candidates :
    (⨆ n : ℕ,rootValue (LogicUnity.CrossRepo.DotConeForest.compactRoot (n+2)))=(⨆ n : ℕ, Gain2ClosedTypes.Fk n 0) := by
  have root (n : ℕ) : rootValue (LogicUnity.CrossRepo.DotConeForest.compactRoot (n+2))=donorOp (n+2) 0 := by
    rw [root_formula,donor_epsilon (n+1),donor_epsilon (n+1)]
  simp only [root]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    have u := interlace n
    simp only [bases_eq_Fk] at u
    exact u.2.le.trans (Ordinal.le_iSup (fun n:ℕ=>Gain2ClosedTypes.Fk n 0) (n+1))
  · apply Ordinal.iSup_le
    intro n
    have l := (interlace n).1
    rw [bases_eq_Fk] at l
    exact l.le.trans (Ordinal.le_iSup (fun n:ℕ=>donorOp (n+2) 0) n)

/-- **Calibration obstruction.** Iterating this genuine two-owner
lower valuation over *all* compact floors still does not reach gain 2. -/
theorem all_candidates_lt_gain_two :
    (⨆ n : ℕ,rootValue (LogicUnity.CrossRepo.DotConeForest.compactRoot (n+2))) < BOCutSeries.gain 2 := by
  rw [supremum_candidates]
  exact Gain2ClosedTypes.sup_F_lt_gain

theorem candidate_strict_at_every_floor (n : ℕ) :
    rootValue (LogicUnity.CrossRepo.DotConeForest.compactRoot (n+2)) < BOCutSeries.gain (n+2) := by
  have gain : BOCutSeries.gain 2≤BOCutSeries.gain (n+2) :=
    BOGainLimit.positive_gains_mono (by omega)
  exact ((Ordinal.le_iSup (fun n:ℕ=>rootValue (LogicUnity.CrossRepo.DotConeForest.compactRoot (n+2))) n).trans_lt
    all_candidates_lt_gain_two).trans_le gain

#print axioms bases_eq_Fk
#print axioms interlace
#print axioms supremum_candidates
#print axioms all_candidates_lt_gain_two
#print axioms candidate_strict_at_every_floor

#print axioms donor_next_closed
#print axioms donor_calibrates
#print axioms donor_zero_succ
#print axioms exact_lower_formula
end LogicUnity.CrossRepo.DotConeForestValuationCalibrate
