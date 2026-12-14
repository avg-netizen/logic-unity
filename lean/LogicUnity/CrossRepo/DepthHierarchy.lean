import LogicUnity.Lanes.OpusA4.General

/-! The hierarchy of good pairs at every ordinal depth (note A-R970).

`OpusA4.General` builds the pairs `(Sd d, B (d+1))` for finite `d` by the
successor step `good_succ`. Here the recursion runs through all ordinals:

* `D 0 = diagonal`, `E 0 = B 1`;
* `D (a+1) = Sx (D a)`, `E (a+1) = Tx (E a)`;
* at a limit `l`, `D l F` enumerates the common fixed points of the `D j F`,
  `j < l`, and `E l G = Delta (nextCommon …)`, where `nextCommon` is the next
  such common fixed point, written with the action side only.

`good_depth : ∀ a, Good (D a) (E a)`. The limit step follows the treatment of
limit levels inside one depth (`calibrationG`, `calibrate_next`). At a limit
depth it is the range of `D l f`, not its set of fixed points, that equals the
set of common fixed points (`range_limit`). -/
namespace LogicUnity.CrossRepo.DepthHierarchy

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA5
open LogicUnity.Lanes.OpusA4

abbrev Tr := Op → Op

/-- Closed under the next-fixed-point functions `Hier (N j) 1` of the earlier depths. -/
def Closed (l : O) (N : ∀ j, j<l → Op) (z : O) : Prop :=
  ∀ j (h : j<l),∀ s<z,Hier (N j h) 1 s≤z

/-- The least closed point above `t`. -/
noncomputable def nextCommon (l : O) (N : ∀ j, j<l → Op) (t : O) : O :=
  sInf {z | t<z ∧ Closed l N z}

noncomputable def pair (a : O) : Tr×Tr :=
  Ordinal.limitRecOn a (diagonal,B 1) (fun _ p=>(Sx p.1,Tx p.2))
    (fun l _ ih=>(fun F=>derivFamily fun j : Set.Iio l=>(ih j.1 j.2).1 F,
      fun G=>Delta (nextCommon l fun j h=>(ih j h).2 G)))

noncomputable def D (a : O) : Tr := (pair a).1
noncomputable def E (a : O) : Tr := (pair a).2

theorem D_zero : D 0=diagonal := by unfold D pair; rw [limitRecOn_zero]
theorem E_zero : E 0=B 1 := by unfold E pair; rw [limitRecOn_zero]
theorem D_succ (a : O) : D (a+1)=Sx (D a) := by unfold D pair; rw [limitRecOn_add_one]
theorem E_succ (a : O) : E (a+1)=Tx (E a) := by unfold E pair; rw [limitRecOn_add_one]

theorem D_limit {l : O} (hl : IsSuccLimit l) (F : Op) :
    D l F=derivFamily fun j : Set.Iio l=>D j.1 F := by
  unfold D pair; rw [limitRecOn_limit _ _ _ _ hl]

theorem E_limit {l : O} (hl : IsSuccLimit l) (G : Op) :
    E l G=Delta (nextCommon l fun j _=>E j G) := by
  unfold E pair; rw [limitRecOn_limit _ _ _ _ hl]

/-- Closed points exist above every ordinal, for any family of operators. -/
theorem closed_exists (l : O) (N : ∀ j, j<l → Op) (t : O) : ∃ z,t<z ∧ Closed l N z := by
  let step : O → O := fun u=>⨆ j : Set.Iio l,⨆ s : Set.Iio (u+1),Hier (N j.1 j.2) 1 s.1
  let u : ℕ → O := fun n=>Nat.rec (t+1) (fun _ x=>max x (step x)) n
  have us (n : ℕ) : u (n+1)=max (u n) (step (u n)) := rfl
  refine ⟨⨆ n,u n,(lt_add_one t).trans_le (Ordinal.le_iSup u 0),?_⟩
  intro j h s hs
  obtain ⟨n,hn⟩ := (Ordinal.lt_iSup_iff).1 hs
  have un := us n
  generalize u n=v at hn un
  have sv : s<v+1 := hn.trans (lt_add_one v)
  have inner : Hier (N j h) 1 s≤⨆ s : Set.Iio (v+1),Hier (N j h) 1 s.1 :=
    Ordinal.le_iSup (fun s : Set.Iio (v+1)=>Hier (N j h) 1 s.1) ⟨s,sv⟩
  have outer : (⨆ s : Set.Iio (v+1),Hier (N j h) 1 s.1)≤step v :=
    Ordinal.le_iSup (fun j : Set.Iio l=>⨆ s : Set.Iio (v+1),Hier (N j.1 j.2) 1 s.1) ⟨j,h⟩
  have top : step v≤⨆ n,u n :=
    (le_max_right _ _).trans (un.symm.trans_le (Ordinal.le_iSup u (n+1)))
  exact (inner.trans outer).trans top

theorem nextCommon_mem (l : O) (N : ∀ j, j<l → Op) (t : O) :
    t<nextCommon l N t ∧ Closed l N (nextCommon l N t) :=
  csInf_mem (s:={z | t<z ∧ Closed l N z}) (closed_exists l N t)

/-- For normal functions whose next fixed points are given by `Hier (N j) 1`, a
positive ordinal is closed exactly when it is a common fixed point. -/
theorem closed_iff {l : O} {N : ∀ j, j<l → Op} {F : ∀ j, j<l → Op}
    (normal : ∀ j h,IsNormal (F j h))
    (next : ∀ j h t,IsLeast {θ : O | t<θ ∧ F j h θ=θ} (Hier (N j h) 1 t))
    {z : O} (hz : 0<z) : Closed l N z ↔ ∀ j h,F j h z=z := by
  constructor
  · intro cl j h
    rcases zero_or_succ_or_isSuccLimit z with rfl|⟨s,rfl⟩|lim
    · exact (lt_irrefl _ hz).elim
    · have le := cl j h s (Order.lt_succ s)
      have m := (next j h s).1
      have eq : Hier (N j h) 1 s=Order.succ s := le_antisymm le (Order.succ_le_of_lt m.1)
      rw [←eq]
      exact m.2
    · apply le_antisymm _ (normal j h).strictMono.le_apply
      rw [(normal j h).le_iff_forall_le lim]
      intro s hs
      have m := (next j h s).1
      exact ((normal j h).monotone m.1.le).trans (m.2.le.trans (cl j h s hs))
  · intro fix j h s hs
    exact (next j h s).2 ⟨hs,fix j h⟩

/-- The limit step of the hierarchy of good pairs. -/
theorem good_limit {l : O} (hl : IsSuccLimit l) (ih : ∀ j<l,Good (D j) (E j)) :
    Good (D l) (E l) := by
  have h0 : (0 : O)<l := pos_iff_ne_zero.2 hl.ne_bot
  -- facts over a calibrated pair
  have facts {f g : Op} (c : Calibrates f g) :
      IsNormal (D l f) ∧ (∀ z,z∈Set.range (D l f) ↔ ∀ j<l,D j f z=z) ∧
        NextRange (D l f) (nextCommon l fun j _=>E j g) := by
    have cj (j : O) (h : j<l) : Calibrates (D j f) (E j g) := (ih j h).cal c
    have hnorm : ∀ j : Set.Iio l,IsNormal (D j.1 f) := fun j=>(cj j.1 j.2).normal
    have range (z : O) : z∈Set.range (D l f) ↔ ∀ j<l,D j f z=z := by
      rw [D_limit hl,mem_range_derivFamily hnorm]
      exact Subtype.forall
    have normal : IsNormal (D l f) := by
      rw [D_limit hl]
      exact isNormal_derivFamily _
    have ci {z : O} (hz : 0<z) :
        Closed l (fun j _=>E j g) z ↔ ∀ j (_ : j<l),D j f z=z :=
      closed_iff (F:=fun j _=>D j f) (fun j h=>(cj j h).normal) (fun j h t=>(cj j h).nextFixed t) hz
    refine ⟨normal,range,fun t=>?_⟩
    have m := nextCommon_mem l (fun j _=>E j g) t
    refine ⟨⟨m.1,(range _).2 ((ci (zero_le.trans_lt m.1)).1 m.2)⟩,?_⟩
    rintro z ⟨tz,hz⟩
    exact csInf_le' ⟨tz,(ci (zero_le.trans_lt tz)).2 ((range z).1 hz)⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro f g c
    obtain ⟨normal,range,next⟩ := facts c
    rw [E_limit hl]
    refine calibrate_next normal ?_ ?_ next
    · apply pos_iff_ne_zero.2
      intro e
      have fix := (range 0).1 ⟨0,e⟩ 0 h0
      exact ((ih 0 h0).cal c).positive.ne' fix
    · intro z hz
      exact ((ih 0 h0).cal c).epsilon z ((range z).1 ⟨z,hz⟩ 0 h0)
  · intro g hg
    rw [E_limit hl,E_limit hl]
    have e : (fun (j : O) (_ : j<l)=>E j (Delta g))=fun j _=>E j g := by
      funext j h
      exact (ih j h).delta hg
    rw [e]
  · intro g hg s
    rw [E_limit hl]
    have m := nextCommon_mem l (fun j _=>E j g) s
    have expN : Exp (nextCommon l fun j _=>E j g) := fun x=>(nextCommon_mem l _ x).1
    have expE : Exp (E 0 g) := fun x=>(hg x).trans ((ih 0 h0).raises g hg x)
    have a := (ih 0 h0).raises g hg s
    have b : E 0 g s≤Hier (E 0 g) 1 s := by
      have := Hier_idx_mono expE s (zero_le : (0:O)≤1)
      rwa [Hier_zero] at this
    have cc := m.2 0 h0 s m.1
    have d : nextCommon l (fun j _=>E j g) s≤Delta (nextCommon l fun j _=>E j g) s := by
      have := Hier_idx_mono expN s (zero_le : (0:O)≤ω^s)
      rwa [Hier_zero] at this
    exact a.trans_le (b.trans (cc.trans d))
  · intro f
    rw [D_limit hl,derivFamily_zero]
    exact ((ih 0 h0).zero f).trans
      (foldr_le_nfpFamily (fun j : Set.Iio l=>D j.1 f) 0 [⟨0,h0⟩])
  · intro f g c s
    obtain ⟨normal,range,next⟩ := facts c
    rw [E_limit hl]
    have expN : Exp (nextCommon l fun j _=>E j g) := fun x=>(next x).1.1
    obtain ⟨b,hb⟩ := (next s).1.2
    have form : Delta (nextCommon l fun j _=>E j g) s=D l f (b+ω^(ω^s)) := by
      change Hier _ (ω^s) s=_
      rw [←Hier_absorb expN _ (Order.one_le_iff_pos.2 (opow_pos _ omega0_pos)) s,←hb]
      exact Hier_closed _ normal (range_step normal next) _ _
    rw [form]
    exact (ih 0 h0).down c _ ((range _).1 ⟨_,rfl⟩ 0 h0)
  · intro f g c z hz
    obtain ⟨_,range,_⟩ := facts c
    exact (ih 0 h0).down c z ((range z).1 ⟨z,hz⟩ 0 h0)

/-- Every depth carries a good pair. -/
theorem good_depth (a : O) : Good (D a) (E a) := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [D_zero,E_zero]; exact good_base
  | add_one a ih => rw [D_succ,E_succ]; exact good_succ ih
  | limit l hl ih => exact good_limit hl ih

/-- The finite depths are the ones of `OpusA4.General`. -/
theorem D_nat (d : ℕ) : D d=Sd d := by
  induction d with
  | zero => rw [Nat.cast_zero,D_zero]; rfl
  | succ d ih => rw [Nat.cast_succ,D_succ,ih]; rfl

theorem E_nat (d : ℕ) : E d=B (d+1) := by
  induction d with
  | zero => simpa using E_zero
  | succ d ih => rw [Nat.cast_succ,E_succ,ih]; rfl

/-- At a limit depth the range is the set of common fixed points of the earlier depths. -/
theorem range_limit {l : O} (hl : IsSuccLimit l) {f g : Op} (c : Calibrates f g) (z : O) :
    z∈Set.range (D l f) ↔ ∀ j<l,D j f z=z := by
  rw [D_limit hl,mem_range_derivFamily fun j : Set.Iio l=>((good_depth j.1).cal c).normal]
  exact Subtype.forall

/-- Depth ω: the least element of the range over the scale `ω^·` is the least ordinal
fixed by every finite depth. -/
theorem depth_omega_least {f g : Op} (c : Calibrates f g) :
    IsLeast {z : O | ∀ d : ℕ,Sd d f z=z} (D ω f 0) := by
  have r := range_limit isSuccLimit_omega0 c
  have nat (z : O) : (∀ j<ω,D j f z=z) ↔ ∀ d : ℕ,Sd d f z=z := by
    constructor
    · intro h d
      rw [←D_nat]
      exact h d (natCast_lt_omega0 d)
    · intro h j hj
      obtain ⟨d,rfl⟩ := lt_omega0.1 hj
      rw [D_nat]
      exact h d
  refine ⟨(nat _).1 ((r _).1 ⟨0,rfl⟩),fun z hz=>?_⟩
  obtain ⟨b,rfl⟩ := (r z).2 ((nat z).2 hz)
  exact ((good_depth ω).cal c).normal.monotone zero_le

#print axioms good_depth
#print axioms depth_omega_least
end LogicUnity.CrossRepo.DepthHierarchy
