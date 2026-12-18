import LogicUnity.CrossRepo.TransfiniteClosedTypes
import LogicUnity.CrossRepo.DotConeForestValuationCalibrate

namespace LogicUnity.CrossRepo.DotConePositiveDonorType
open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer iter_one iter_zero)
open LogicUnity.Lanes.AstraA5 (NextRange)
open DeepStem DeepRequestsValue DeepRequestsBound DeepRequestsLimit
open Gain2ClosedTypes TransfiniteClosedTypes DepthHierarchy DepthLimits DeepCalibration Gain2Calibration
open scoped Ordinal

def TypeAt (a : O) (g : Op) := ∀ s, nxt (TF a) s ≤ Hier g 1 s

theorem next_antitone {a b : O} (h : a≤b) (s : O) : nxt (TF a) s ≤ nxt (TF b) s := by
  have a' := (nextRange_nxt (TF_normal b) s).1
  exact csInf_le' ⟨a'.1,range_TF_anti h a'.2⟩

theorem next_limit {l : O} (hl : IsSuccLimit l) (s y : O)
    (H : ∀ b<l, nxt (TF b) s ≤ y) : nxt (TF l) s ≤ y := by
  have pos : (0:O)<l := pos_iff_ne_zero.2 hl.ne_bot
  haveI : Nonempty (Set.Iio l) := ⟨⟨0,pos⟩⟩
  let w := ⨆ b : Set.Iio l, nxt (TF b.1) s
  have mem : w ∈ Set.range (TF l) := by
    rw [range_TF_limit hl]
    intro b hb
    have eq : w = ⨆ k : Set.Iio l, nxt (TF (max b k.1)) s := by
      apply le_antisymm
      · exact Ordinal.iSup_le fun k : Set.Iio l => (next_antitone (le_max_right b k.1) s).trans
          (Ordinal.le_iSup (fun k : Set.Iio l => nxt (TF (max b k.1)) s) k)
      · exact Ordinal.iSup_le fun k : Set.Iio l =>
          Ordinal.le_iSup (fun k : Set.Iio l => nxt (TF k.1) s) ⟨max b k.1,max_lt hb k.2⟩
    rw [eq]
    exact iSup_mem _ fun k => range_TF_anti (le_max_left b k.1)
      (nextRange_nxt (TF_normal (max b k.1)) s).1.2
  have sw : s<w := (nextRange_nxt (TF_normal 0) s).1.1.trans_le
    (Ordinal.le_iSup (fun k : Set.Iio l => nxt (TF k.1) s) (⟨0,pos⟩ : Set.Iio l))
  have c : nxt (TF l) s ≤ w := csInf_le' (show w ∈ {z : O | s<z ∧ z∈Set.range (TF l)} from ⟨sw,mem⟩)
  exact c.trans (Ordinal.iSup_le fun k : Set.Iio l => H k.1 k.2)

theorem TypeAt.limit {l : O} (hl : IsSuccLimit l) {h : Op} (H : ∀ a<l, TypeAt a h) :
    TypeAt l h := fun s => next_limit hl s _ fun a al => H a al s

theorem TypeAt.demote {a b : O} {g : Op} (h : TypeAt b g) (ab : a≤b) : TypeAt a g :=
  fun s => (next_antitone ab s).trans (h s)

theorem TypeAt.promote {a : O} {g h : Op} (hg : Monotone g)
    (e : ∀ s, g s ≤ h s) (t : TypeAt a g) : TypeAt a h := by
  intro s; refine (t s).trans ?_
  rw [hier_one_eq,hier_one_eq]
  apply Ordinal.iSup_le
  intro k
  have j : g^[k] s ≤ h^[k] s := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (hg ih).trans (e _)
  exact j.trans (Ordinal.le_iSup _ k)

def Lifts (T : Transformer) (b : O) := ∀ a g, Good g → TypeAt a g → TypeAt (a+b) (T g)

noncomputable def headWith (A : Op) : Transformer := pStem A Delta (fun _ => 0)

theorem head_good {A : Op} (hA : Monotone A) : TGood (headWith A) :=
  pStem_good DeepRequestsBound.Delta_good (raises_B 0) DeepRequestsBound.Delta_refl hA monotone_const

theorem head_raises (A : Op) : Raises (headWith A) := pStem_raises A (raises_B 0) _

theorem head_lifts {A : Op} (hA : ∀ s, s≤A s) : Lifts (headWith A) 1 := by
  intro a h hh ht
  have c := TF_cal a
  have good : Exp (headWith A h) := fun s => (hh.1 s).trans (head_raises A h hh.1 s)
  have step (s : O) (hs : 0<s) : supE (ω^s) (Delta (nxt (TF a))) s ≤ headWith A h s := by
    have lo : (s:O)≤A s := hA s
    have N := nxt_good c.normal
    have lim := Gain2ExactClosed1.omega_opow_limit hs
    have one : (1:O)≤ω^s := (Ordinal.one_lt_of_isSuccLimit lim).le
    have hD : Exp (Delta h) := fun t => lt_Hier hh.1 _ t
    have e1 : supE (ω^s) (Delta (nxt (TF a))) s = deepStem s Delta 0 (nxt (TF a)) s := by
      have e := deepStem_lit s 0 N.1
      rw [lit_zero,zero_add] at e
      rw [e,←lit_delta (ω^s) one (nxt (TF a)) N.1,(lit_E (ω^s) c).2 lim]
    have e2 : deepStem s Delta 0 (Delta h) s = deepStem s Delta 0 h s := by
      have e := deepStem_lit s 0 hD
      have e' := deepStem_lit s 0 hh.1
      rw [lit_zero,zero_add] at e e'
      rw [e,e',lit_delta (ω^s) one h hh.1]
    have le : LeFrom 0 (nxt (TF a)) (Delta h) := fun t _ =>
      (ht t).trans (Hier_idx_mono hh.1 t (Order.one_le_iff_pos.2 (opow_pos t omega0_pos)))
    rw [e1]
    calc deepStem s Delta 0 (nxt (TF a)) s ≤ deepStem s Delta 0 (Delta h) s :=
      deepStem_le le_rfl DeepRequestsBound.Delta_good (raises_B 0) (raises_B 0) (Delta_le 0)
          le_rfl (nxt (TF a)) (Delta h) N hD le s zero_le
      _ = deepStem s Delta 0 h s := e2
      _ ≤ headWith A h s := stem_mono (raises_B 0) 0 hh.1 s (A s) lo
  intro s
  obtain ⟨sz,cl⟩ := closedType_of_hier c good step s
  exact csInf_le' ⟨sz,(range_TF_succ a _).2 cl⟩

#print axioms TypeAt.limit
#print axioms head_lifts


theorem Lifts.iterates {T : Transformer} {β : O} (G : TGood T) (H : Lifts T β) :
    ∀ (n : ℕ) a g, Good g → TypeAt a g →
      Good (T^[n] g) ∧ TypeAt (a+β*(n:O)) (T^[n] g) := by
  intro n
  induction n with
  | zero => intro a g hg ht; simpa using And.intro hg ht
  | succ n ih =>
    intro a g hg ht
    obtain ⟨g₁,t₁⟩ := ih a g hg ht
    rw [Function.iterate_succ_apply']
    refine ⟨G _ g₁,?_⟩
    rw [Nat.cast_succ,mul_add,mul_one,←add_assoc]
    exact H _ _ g₁ t₁

/-- A one-argument closure rule for any cofinal family of ordinal grades. -/
theorem Lifts.cofinal {ι : Type u} [Small.{0} ι] [Nonempty ι] {T : Transformer} {w : ι→O}
    {l : O} (lim : IsSuccLimit l) (cof : l≤⨆ i,w i)
    (f : ι→Transformer) (G : ∀ i,TGood (f i)) (H : ∀ i,Lifts (f i) (w i))
    (dom : ∀ i g, Good g → ∀ s,f i g s≤T g s) :
    Lifts T l := by
  intro a g hg ht
  apply TypeAt.limit (isSuccLimit_add _ lim)
  intro b hb
  have large : b<⨆ i, a+w i := by
    rw [←(isNormal_add_right a).map_iSup Ordinal.bddAbove_of_small]
    exact hb.trans_le ((isNormal_add_right a).monotone cof)
  obtain ⟨i,hi⟩ := Ordinal.lt_iSup_iff.mp large
  exact ((H i a g hg ht).promote (G i g hg).2 (dom i g hg)).demote hi.le

theorem Lifts.cp {T : Transformer} {β : O} (pos : 0<β)
    (G : TGood T) (R : Raises T) (H : Lifts T β) (v : O) :
    Lifts (DeepStem.cp T v) (β*ω) := by
  have M := isNormal_mul_right pos
  have lim := isSuccLimit_mul_right pos isSuccLimit_omega0
  have cof : β*ω≤⨆ n : ℕ,β*(n:O) := by
    rw [←M.map_iSup Ordinal.bddAbove_of_small,Ordinal.iSup_natCast]
  refine Lifts.cofinal lim cof (fun n g => T^[n] g) ?_ ?_ ?_
  · intro n g hg
    change Good (T^[n] g)
    induction n with
    | zero => exact hg
    | succ n ih => rw [Function.iterate_succ_apply']; exact G _ ih
  · intro n a g hg ht
    exact (H.iterates G n a g hg ht).2
  · intro n g hg s
    rw [DeepStem.cp,←Gain2ClosedTypes.it_nat]
    have hz : 1≤v+ω^s := Order.one_le_iff_pos.2
      ((opow_pos s omega0_pos).trans_le le_add_self)
    have hw : (ω:O)≤ω^(v+ω^s) := by
      simpa only [opow_one] using opow_le_opow_right omega0_pos hz
    exact (it_strict R hg.1 s).monotone ((natCast_lt_omega0 n).le.trans hw)

#print axioms Lifts.cp


noncomputable def factor (a : O) : O := ω^(ω^a)

theorem factor_normal : IsNormal factor := (isNormal_opow one_lt_omega0).comp (isNormal_opow one_lt_omega0)

theorem factor_gt (a : O) : 1<factor a := one_lt_opow.mpr ⟨one_lt_omega0,(opow_pos a omega0_pos).ne'⟩

theorem factor_succ (a : O) : factor (a+1)=(factor a)^ω := by
  unfold factor
  rw [←opow_mul,opow_add,opow_one]

theorem Lifts.deep {T : Transformer} {β : O} (pos : 0<β)
    (G : TGood T) (R : Raises T) (H : Lifts T β) (a : O) (v : O) :
    Lifts (deepStem a T v) (β*factor a) := by
  induction a using WellFoundedLT.induction generalizing T β v with
  | ind a ih =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨a,rfl⟩|limit
    · simpa [factor,deepStem_zero] using H.cp pos G R v
    · rw [Order.succ_eq_add_one,factor_succ]
      have allGood : ∀ n, TGood (chain a T v n) := by
        intro n; induction n with
        | zero => exact deepStem_good a G R v
        | succ n l => rw [chain_succ]; exact deepStem_good a l (chain_raises a R v n) 0
      have ca (n : ℕ) : Lifts (chain a T v n) (β*(factor a)^((n:O)+1)) := by
        induction n with
        | zero =>
          simpa [chain_zero] using ih a (Order.lt_succ a) pos G R H v
        | succ n step =>
          have p : 0<β*(factor a)^((n:O)+1) :=
            mul_pos pos (opow_pos _ ((zero_lt_one : (0:O)<1).trans (factor_gt a)))
          have g := allGood n
          have fixed := ih a (Order.lt_succ a) p g (chain_raises a R v n) step 0
          rw [chain_succ,Nat.cast_succ,opow_add,opow_one,←mul_assoc]
          exact fixed
      have lim := isSuccLimit_mul_right pos (isSuccLimit_opow (factor_gt a) isSuccLimit_omega0)
      have Z : IsNormal (fun x : O => β*(factor a)^x) :=
        (isNormal_mul_right pos).comp (isNormal_opow (factor_gt a))
      have cof : β*(factor a)^ω≤⨆ n : ℕ,β*(factor a)^((n:O)+1) := by
        rw [←Ordinal.iSup_natCast,Z.map_iSup Ordinal.bddAbove_of_small]
        exact Ordinal.iSup_le fun n => (Z.monotone (lt_add_one (n:O)).le).trans (Ordinal.le_iSup _ n)
      refine Lifts.cofinal lim cof (chain a T v) allGood ca ?_
      intro n g hg s; rw [deepStem_succ]; exact Ordinal.le_iSup _ n
    · have nz : (0:O)<a := pos_iff_ne_zero.2 limit.ne_bot
      haveI : Nonempty (Set.Iio a) := ⟨⟨0,nz⟩⟩
      have F : IsNormal (fun j : O => β * factor j) := (isNormal_mul_right pos).comp factor_normal
      have il : IsSuccLimit (β*factor a) := F.map_isSuccLimit limit
      have cof : β*factor a ≤ ⨆ j : Set.Iio a, β * factor j.1 := by
        apply le_of_not_gt
        intro h
        obtain ⟨j,ja,hd⟩ := (F.lt_iff_exists_lt limit).mp h
        exact hd.not_ge (Ordinal.le_iSup (fun j : Set.Iio a => β * factor j.1) ⟨j,ja⟩)
      refine Lifts.cofinal il cof (fun j : Set.Iio a => deepStem j.1 T v) ?_ ?_ ?_
      · intro j; exact deepStem_good j.1 G R v
      · intro j; exact ih j.1 j.2 pos G R H v
      · intro j g hg s; rw [deepStem_limit limit]; exact Ordinal.le_iSup _ j

#print axioms Lifts.deep

end LogicUnity.CrossRepo.DotConePositiveDonorType
