import LogicUnity.Lanes.OpusA4.Level3

/-! All ranks P_d at once: an abstract calibration step.

A pair (S, T) of a "step" S on normal functions and an operator transformer T is
`Good` when T transfers calibrations along S (plus four bookkeeping facts). From a good
pair the transfinite T-iteration gives a good pair (S⁺, T⁺) with
  T⁺ g s = it T (ω^ω^s) g s,    S⁺ f a = Lv S f (ω·a) 0,
where `Lv S f` is the transfinite S-hierarchy over f (common fixed points at limits).
(diagonal, B 1) is good, and T⁺ of B d is B (d+1) by definition, so (Sd d, B (d+1)) is
good for every d, with Sd 0 = diagonal, Sd (d+1) = (Sd d)⁺.

Main theorem (`P_least_common`): for every d,
  P_{d+2} = B (d+2) g₀ 0 = Lv (Sd d) (ω^·) ω 0
          = the least common fixed point of the functions (Sd d)ⁿ(ω^·), n ∈ ℕ.
d = 0: Λ, the least common fixed point of scale n (cf. `sibling_least`);
d = 1: P₃, the least common fixed point of fam n (cf. `P3_least_common`). -/
namespace LogicUnity.Lanes.OpusA4

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA5

structure Good (S : Op → Op) (T : Op → Op) : Prop where
  cal : ∀ {f g : Op}, Calibrates f g → Calibrates (S f) (T g)
  delta : ∀ {g : Op}, Exp g → T (Delta g) = T g
  raises : Raises T
  zero : ∀ f : Op, f 0 ≤ S f 0
  fixT : ∀ {f g : Op}, Calibrates f g → ∀ s, f (T g s) = T g s
  down : ∀ {f g : Op}, Calibrates f g → ∀ z, S f z = z → f z = z

noncomputable def Lv (S : Op → Op) (f : Op) (a : O) : Op :=
  Ordinal.limitRecOn a f (fun _ F => S F)
    (fun l _ ih => derivFamily fun j : Set.Iio l => ih j.1 j.2)

section
variable (S : Op → Op) (f : Op)
theorem Lv_zero : Lv S f 0 = f := by unfold Lv; rw [limitRecOn_zero]
theorem Lv_succ (a : O) : Lv S f (a+1) = S (Lv S f a) := by
  unfold Lv; rw [limitRecOn_add_one]
theorem Lv_limit {l : O} (hl : IsSuccLimit l) :
    Lv S f l = derivFamily (fun j : Set.Iio l => Lv S f j.1) := by
  unfold Lv; rw [limitRecOn_limit _ _ _ _ hl]
theorem Lv_nat (n : ℕ) : Lv S f n = S^[n] f := by
  induction n with
  | zero => exact Lv_zero S f
  | succ n ih => rw [Nat.cast_succ,Lv_succ,ih,Function.iterate_succ_apply']
end

open scoped Classical in
noncomputable def wrkG (T : Op → Op) (g : Op) (a : O) : Op :=
  if IsSuccLimit a then Delta (it T a g) else it T a g

variable {S T : Op → Op} {f g : Op}

theorem stgG_succ_wrk (G : Good S T) (hg : Exp g) (a : O) :
    it T (a+1) g = T (wrkG T g a) := by
  rw [iter_succ]
  unfold wrkG
  split_ifs
  · rw [G.delta (it_exp G.raises hg a)]
  · rfl

theorem stgG_le_wrk (G : Good S T) (hg : Exp g) (a s : O) : it T a g s ≤ wrkG T g a s := by
  unfold wrkG
  split_ifs
  · change it T a g s ≤ Hier (it T a g) (ω^s) s
    have H := Hier_idx_mono (it_exp G.raises hg a) s (zero_le : 0 ≤ ω^s)
    rwa [Hier_zero] at H
  · exact le_rfl

theorem calibrationG (G : Good S T) (c : Calibrates f g) (a : O) :
    Calibrates (Lv S f a) (wrkG T g a) ∧ (IsSuccLimit a → NextRange (Lv S f a) (it T a g)) ∧
    (∀ z, Lv S f a z = z → ∀ j ≤ a, Lv S f j z = z) := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    have h : ¬ IsSuccLimit (0 : O) := fun h => h.ne_bot rfl
    have w : wrkG T g 0 = g := by unfold wrkG; rw [if_neg h,iter_zero]
    rw [w,Lv_zero]
    refine ⟨c,fun hl => (h hl).elim,fun z hz j hj => ?_⟩
    rw [le_zero_iff.1 hj,Lv_zero]; exact hz
  | add_one a ih =>
    obtain ⟨ca,_,down⟩ := ih
    have w : wrkG T g (a+1) = T (wrkG T g a) := by
      unfold wrkG; rw [if_neg (not_limit_succ a)]; exact stgG_succ_wrk G c.expansive a
    rw [w,Lv_succ]
    refine ⟨G.cal ca,fun hl => (not_limit_succ a hl).elim,?_⟩
    intro z hz j hj
    rcases hj.lt_or_eq with hlt | rfl
    · exact down z (G.down ca z hz) j (Order.lt_add_one_iff.1 hlt)
    · rw [Lv_succ]; exact hz
  | limit l hl ih =>
    have hnorm : ∀ j : Set.Iio l, IsNormal (Lv S f j.1) := fun j => (ih j.1 j.2).1.normal
    have range : ∀ z, z ∈ Set.range (Lv S f l) ↔ ∀ j < l, Lv S f j z = z := by
      intro z; rw [Lv_limit _ _ hl,mem_range_derivFamily hnorm]; exact Subtype.forall
    have down : ∀ z, Lv S f l z = z → ∀ j ≤ l, Lv S f j z = z := by
      intro z hz j hj
      rcases hj.lt_or_eq with h | rfl
      · exact (range z).1 ⟨z,hz⟩ j h
      · exact hz
    have normal : IsNormal (Lv S f l) := by rw [Lv_limit _ _ hl]; exact isNormal_derivFamily _
    have pos : 0 < Lv S f l 0 := by
      apply pos_iff_ne_zero.2; intro e
      have fix := (range 0).1 ⟨0,e⟩ 0 (pos_iff_ne_zero.2 hl.ne_bot)
      rw [Lv_zero] at fix
      exact c.positive.ne' fix
    have eps : ∀ z, Lv S f l z = z → ω^z = z := by
      intro z hz
      have := down z hz 0 zero_le
      rw [Lv_zero] at this
      exact c.epsilon _ this
    have next : NextRange (Lv S f l) (it T l g) := by
      intro s
      refine ⟨⟨it_exp G.raises c.expansive l s,(range _).2 ?_⟩,?_⟩
      · intro j hj
        have hn : IsNormal (Lv S f j) := (ih j hj).1.normal
        haveI : Nonempty (Set.Iio l) := ⟨⟨j,hj⟩⟩
        apply le_antisymm _ hn.strictMono.le_apply
        rw [iter_limit _ _ hl,hn.map_iSup Ordinal.bddAbove_of_small]
        apply Ordinal.iSup_le
        intro i
        let k := max i.1 j
        have hk : k < l := max_lt i.2 hj
        obtain ⟨ck,_,downk⟩ := ih k hk
        have hnext : Lv S f k (it T (k+1) g s) = it T (k+1) g s := by
          rw [stgG_succ_wrk G c.expansive]; exact G.fixT ck s
        have hfix := downk _ hnext j (le_max_right _ _)
        have hle := (iter_normal G.raises c.expansive s).monotone
          ((le_max_left i.1 j).trans (lt_add_one k).le)
        exact (hn.monotone hle).trans (hfix.le.trans
          (Ordinal.le_iSup (fun i : Set.Iio l => it T i.1 g s) ⟨k+1,hl.add_one_lt hk⟩))
      · rintro z ⟨hz,hz'⟩
        have fix := (range z).1 hz'
        rw [iter_limit _ _ hl]
        apply Ordinal.iSup_le
        intro i
        have ci := (ih i.1 i.2).1
        have le := Hier_idx_mono ci.expansive s (zero_le : (0 : O) ≤ 1)
        rw [Hier_zero] at le
        exact (stgG_le_wrk G c.expansive _ _).trans (le.trans ((ci.nextFixed s).2 ⟨hz,fix _ i.2⟩))
    refine ⟨?_,fun _ => next,down⟩
    have w : wrkG T g l = Delta (it T l g) := by unfold wrkG; rw [if_pos hl]
    rw [w]
    exact calibrate_next normal pos eps next

theorem range_Lv_limit (G : Good S T) (c : Calibrates f g) {l z : O} (hl : IsSuccLimit l) :
    z ∈ Set.range (Lv S f l) ↔ ∀ j < l, Lv S f j z = z := by
  rw [Lv_limit _ _ hl,mem_range_derivFamily (fun j : Set.Iio l => (calibrationG G c j.1).1.normal)]
  exact Subtype.forall

theorem Lv_least_common (G : Good S T) (c : Calibrates f g) {l : O} (hl : IsSuccLimit l) :
    IsLeast {z : O | ∀ j < l, Lv S f j z = z} (Lv S f l 0) := by
  refine ⟨(range_Lv_limit G c hl).1 ⟨0,rfl⟩,fun z hz => ?_⟩
  obtain ⟨b,rfl⟩ := (range_Lv_limit G c hl).2 hz
  exact (calibrationG G c l).1.normal.monotone zero_le

/-- The successor transformer. -/
noncomputable def Tx (T : Op → Op) (g : Op) (s : O) : O := it T (ω^ω^s) g s
/-- The successor step. -/
noncomputable def Sx (S : Op → Op) (f : Op) (a : O) : O := Lv S f (ω*a) 0

theorem opow_limit (s : O) : IsSuccLimit (ω^ω^s) :=
  isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne'

theorem Tx_next (G : Good S T) (c : Calibrates f g) (s : O) :
    IsLeast {z : O | s < z ∧ ∀ j < ω^ω^s, Lv S f j z = z} (Tx T g s) := by
  have h := (calibrationG G c (ω^ω^s)).2.1 (opow_limit s) s
  exact ⟨⟨h.1.1,(range_Lv_limit G c (opow_limit s)).1 h.1.2⟩,
    fun z hz => h.2 ⟨hz.1,(range_Lv_limit G c (opow_limit s)).2 hz.2⟩⟩

theorem Tx_zero (G : Good S T) (c : Calibrates f g) : Tx T g 0 = Lv S f ω 0 := by
  change it T (ω^ω^(0 : O)) g 0 = _
  rw [opow_zero,opow_one]
  have h := (calibrationG G c ω).2.1 isSuccLimit_omega0 0
  apply h.unique
  refine ⟨⟨(calibrationG G c ω).1.positive,⟨0,rfl⟩⟩,?_⟩
  rintro z ⟨_,⟨b,rfl⟩⟩
  exact (calibrationG G c ω).1.normal.monotone zero_le

def JointG (S : Op → Op) (f : Op) (z : O) : Prop := 0 < z ∧ ∀ j < z, Lv S f j z = z

theorem Lv_epsilon (G : Good S T) (c : Calibrates f g) {a z : O} (hz : Lv S f a z = z) :
    ω^z = z := by
  have h := (calibrationG G c a).2.2 z hz 0 zero_le
  rw [Lv_zero] at h
  exact c.epsilon _ h

theorem Tx_below (G : Good S T) (c : Calibrates f g) {s z : O} (hz : JointG S f z) (hs : s < z) :
    Tx T g s < z := by
  have eps : ω^z = z := Lv_epsilon G c (hz.2 0 hz.1)
  have pw {y : O} (h : y < z) : ω^y < z := ((isNormal_opow one_lt_omega0).strictMono h).trans_eq eps
  let v := ω^ω^s
  have fix := hz.2 v (pw (pw hs))
  have h1 : 1 < z := by simpa using pw hz.1
  have princ : IsPrincipal (· + ·) z := by rw [← eps]; exact isPrincipal_add_omega0_opow _
  have hn := (calibrationG G c v).1.normal
  have above : s < Lv S f v (s+1) := (lt_add_one s).trans_le hn.strictMono.le_apply
  have range := (range_Lv_limit G c (opow_limit s)).1
    (show Lv S f v (s+1) ∈ Set.range (Lv S f v) from ⟨_,rfl⟩)
  exact ((Tx_next G c s).2 ⟨above,range⟩).trans_lt ((hn.strictMono (princ hs h1)).trans_eq fix)

theorem Tx_hier_least (G : Good S T) (c : Calibrates f g) (s : O) :
    IsLeast {z : O | s < z ∧ JointG S f z} (Hier (Tx T g) 1 s) := by
  let d := Tx T g
  let u := fun n : ℕ => d^[n] s
  have step (n : ℕ) : u (n+1) = d (u n) := Function.iterate_succ_apply' ..
  have exp : Exp d := fun x => (Tx_next G c x).1.1
  have mono : StrictMono u := strictMono_nat_of_lt_succ fun n => by rw [step]; exact exp _
  have sup : Hier d 1 s = ⨆ n, u n := Hier_one _ _
  have inc : s < Hier d 1 s := lt_Hier exp _ _
  refine ⟨⟨inc,zero_le.trans_lt inc,?_⟩,?_⟩
  · intro j hj
    rw [sup] at hj
    obtain ⟨k,hk⟩ := Ordinal.lt_iSup_iff.1 hj
    have hn := (calibrationG G c j).1.normal
    apply le_antisymm _ hn.strictMono.le_apply
    rw [sup,hn.map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    let m := max n k
    have bound : j < ω^ω^(u m) :=
      ((hk.trans_le (mono.monotone (le_max_right n k))).trans_le (right_le_opow _ one_lt_omega0)).trans_le
        (right_le_opow _ one_lt_omega0)
    have fixed : Lv S f j (u (m+1)) = u (m+1) := by
      rw [step]; exact (Tx_next G c (u m)).1.2 j bound
    exact (hn.monotone (mono.monotone ((le_max_left n k).trans (Nat.le_succ m)))).trans
      (fixed.le.trans (Ordinal.le_iSup u (m+1)))
  · rintro z ⟨hs,hz⟩
    rw [sup]
    apply Ordinal.iSup_le
    intro n
    have bound : u n < z := by
      induction n with
      | zero => exact hs
      | succ n ih => rw [step]; exact Tx_below G c hz ih
    exact bound.le

theorem Lv_zero_mono (G : Good S T) (c : Calibrates f g) {j a : O} (h : j ≤ a) :
    Lv S f j 0 ≤ Lv S f a 0 := by
  induction a using Ordinal.limitRecOn generalizing j with
  | zero => rw [le_zero_iff.1 h]
  | add_one a ih =>
    rcases h.lt_or_eq with hlt | rfl
    · rw [Lv_succ]
      exact (ih (Order.lt_add_one_iff.1 hlt)).trans (G.zero _)
    · exact le_rfl
  | limit l hl _ =>
    rcases h.lt_or_eq with hlt | rfl
    · have fix := (range_Lv_limit G c hl).1 ⟨0,rfl⟩ j hlt
      exact ((calibrationG G c j).1.normal.monotone zero_le).trans fix.le
    · exact le_rfl

theorem Lv_limit_le (G : Good S T) (c : Calibrates f g) {l z : O} (hl : IsSuccLimit l)
    (hz : ∀ j < l, Lv S f j z = z) : Lv S f l 0 ≤ z :=
  (Lv_least_common G c hl).2 hz

theorem Sx_zero : Sx S f 0 = f 0 := by rw [Sx,mul_zero,Lv_zero]

theorem Sx_lt_succ (G : Good S T) (c : Calibrates f g) (a : O) : Sx S f a < Sx S f (a+1) := by
  have hl : IsSuccLimit (ω*a+ω) := isSuccLimit_add _ isSuccLimit_omega0
  have e : ω*(a+1) = ω*a+ω := mul_add_one ω a
  rw [Sx,Sx,e]
  have lt : ω*a < ω*a+ω := (lt_add_iff_pos_right _).2 omega0_pos
  have le := Lv_zero_mono G c lt.le
  refine lt_of_le_of_ne le fun eq => ?_
  have fix := (range_Lv_limit G c hl).1 ⟨0,rfl⟩ (ω*a) lt
  rw [← eq] at fix
  have := (calibrationG G c (ω*a)).1.normal.strictMono.injective fix
  exact (calibrationG G c (ω*a)).1.positive.ne' this

theorem Sx_strict (G : Good S T) (c : Calibrates f g) : StrictMono (Sx S f) := by
  intro a b hab
  exact (Sx_lt_succ G c a).trans_le (Lv_zero_mono G c
    ((isNormal_mul_right omega0_pos).strictMono.monotone (Order.add_one_le_of_lt hab)))

theorem Sx_normal (G : Good S T) (c : Calibrates f g) : IsNormal (Sx S f) := by
  refine isNormal_iff.2 ⟨Sx_strict G c,fun o ho x hx => ?_⟩
  haveI : Nonempty (Set.Iio o) := ⟨⟨0,pos_iff_ne_zero.2 ho.ne_bot⟩⟩
  let s := ⨆ b : Set.Iio o, Sx S f b.1
  have hlo : IsSuccLimit (ω*o) := isSuccLimit_mul_right omega0_pos ho
  have fixed : ∀ j < ω*o, Lv S f j s = s := by
    intro j hj
    obtain ⟨b0,hb0,hj0⟩ := (lt_mul_iff_of_isSuccLimit ho).1 hj
    have hn := (calibrationG G c j).1.normal
    apply le_antisymm _ hn.strictMono.le_apply
    rw [hn.map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro b
    let m := max b.1 b0 + 1
    have hm : m < o := ho.add_one_lt (max_lt b.2 hb0)
    have hlm : IsSuccLimit (ω*m) := by
      rw [show ω*m = ω*(max b.1 b0)+ω from mul_add_one ω _]
      exact isSuccLimit_add _ isSuccLimit_omega0
    have jm : j < ω*m := hj0.trans_le ((isNormal_mul_right omega0_pos).strictMono.monotone
      ((le_max_right b.1 b0).trans (lt_add_one _).le))
    have fx := (range_Lv_limit G c hlm).1 ⟨0,rfl⟩ j jm
    exact (hn.monotone ((Sx_strict G c).monotone ((le_max_left b.1 b0).trans (lt_add_one _).le))).trans
      (fx.le.trans (Ordinal.le_iSup (fun b : Set.Iio o => Sx S f b.1) ⟨m,hm⟩))
  exact (Lv_limit_le G c hlo fixed).trans (Ordinal.iSup_le fun b => hx b.1 b.2)

theorem Sx_fixed_iff (G : Good S T) (c : Calibrates f g) (z : O) :
    Sx S f z = z ↔ JointG S f z := by
  constructor
  · intro e
    have hz : 0 < z := (c.positive.trans_eq Sx_zero.symm).trans_le
      (((Sx_strict G c).monotone zero_le).trans e.le)
    have hl : IsSuccLimit (ω*z) := isSuccLimit_mul_left isSuccLimit_omega0 hz
    have fix := (range_Lv_limit G c hl).1 ⟨0,e⟩
    exact ⟨hz,fun j hj => fix j (hj.trans_le (isNormal_mul_right omega0_pos).strictMono.le_apply)⟩
  · intro hz
    have eps : ω^z = z := Lv_epsilon G c (hz.2 0 hz.1)
    have big := large_of_epsilon hz.1 eps
    have hw : ω ≤ z := by
      have : ω ≤ ω^(2 : O) := by
        nth_rw 1 [← opow_one ω]
        exact opow_le_opow_right omega0_pos (by norm_num)
      exact this.trans big.2.le
    have mz : ω*z = z := by
      nth_rw 2 [← eps]; nth_rw 1 [← eps]
      rw [← opow_one_add,one_add_of_omega0_le hw]
    have hl : IsSuccLimit z := eps ▸ isSuccLimit_opow_left isSuccLimit_omega0 hz.1.ne'
    apply le_antisymm
    · rw [Sx,mz]; exact Lv_limit_le G c hl hz.2
    · exact (Sx_strict G c).le_apply

theorem Tx_raises (G : Good S T) : Raises (Tx T) := by
  intro g hg s
  have H := it_strict G.raises hg s (opow_pos (ω^s) omega0_pos)
  change it T 0 g s < it T _ g s at H
  rwa [iter_zero] at H

theorem Tx_delta (G : Good S T) {g : Op} (hg : Exp g) : Tx T (Delta g) = Tx T g := by
  have hd : Exp (Delta g) := fun s => lt_Hier hg _ _
  funext s
  change it T (ω^ω^s) (Delta g) s = it T (ω^ω^s) g s
  have e : 1 + ω^ω^s = ω^ω^s := one_add_of_omega0_le (omega0_le_of_isSuccLimit (opow_limit s))
  have k {h : Op} (hh : Exp h) : it T (ω^ω^s) h = it T (ω^ω^s) (T h) := by
    rw [← iter_one T h,iter_add G.raises hh,e]
  rw [k hd,k hg,G.delta hg]

/-- The step of the hierarchy of good pairs. -/
theorem good_succ (G : Good S T) : Good (Sx S) (Tx T) where
  cal := fun {f g} c => by
    refine ⟨Sx_normal G c,c.positive.trans_eq Sx_zero.symm,
      fun z hz => Lv_epsilon G c (((Sx_fixed_iff G c z).1 hz).2 0 ((Sx_fixed_iff G c z).1 hz).1),
      fun x => (Tx_next G c x).1.1,fun t => ?_⟩
    have H := Tx_hier_least G c t
    exact ⟨⟨H.1.1,(Sx_fixed_iff G c _).2 H.1.2⟩,fun z hz => H.2 ⟨hz.1,(Sx_fixed_iff G c _).1 hz.2⟩⟩
  delta := Tx_delta G
  raises := Tx_raises G
  zero := fun _ => Sx_zero.ge
  fixT := fun {f g} c s => by
    have h := (Tx_next G c s).1.2 0 (opow_pos _ omega0_pos)
    rwa [Lv_zero] at h
  down := fun {f g} c z hz => by
    have h := ((Sx_fixed_iff G c z).1 hz)
    have h0 := h.2 0 h.1
    rwa [Lv_zero] at h0

/-- The base pair: (diagonal, push = B 1). -/
theorem good_base : Good diagonal (B 1) where
  cal := fun c => push_calibrates c
  delta := fun hg => push_delta hg
  raises := raises_B 1
  zero := fun f => by change f 0 ≤ veblenWith f 0 0; rw [veblenWith_zero]
  fixT := fun {f g} c s => by
    have h := (push_value c s).1.2 0 (opow_pos _ omega0_pos)
    rwa [veblenWith_zero] at h
  down := fun {f g} c θ e => by
    have hθ : 0 < θ := lt_of_lt_of_eq (veblenWith_pos c.normal c.positive) e
    have he := veblenWith_veblenWith_of_lt c.normal hθ (0 : O)
    change veblenWith f 0 (diagonal f θ) = diagonal f θ at he
    rwa [veblenWith_zero,e] at he

/-- Sd 0 = diagonal, Sd (d+1) = Sx (Sd d). -/
noncomputable def Sd : ℕ → Op → Op
  | 0 => diagonal
  | d+1 => Sx (Sd d)

theorem good_all : ∀ d : ℕ, Good (Sd d) (B (d+1))
  | 0 => good_base
  | d+1 => good_succ (good_all d)

theorem B_succ_eq_Tx (d : ℕ) : B (d+2) = Tx (B (d+1)) := rfl

/-- **Main theorem.** For every d, P_{d+2} = B (d+2) g₀ 0 is the ω-th level at 0 of the
(Sd d)-hierarchy over ω^·, i.e. the least common fixed point of the functions
(Sd d)ⁿ(ω^·), n ∈ ℕ. -/
theorem P_eq_Lv (d : ℕ) : B (d+2) (action 0) 0 = Lv (Sd d) (scale 0) ω 0 :=
  Tx_zero (good_all d) (calibrates 0)

theorem P_least_common (d : ℕ) :
    IsLeast {z : O | ∀ n : ℕ, ((Sd d)^[n] (scale 0)) z = z} (B (d+2) (action 0) 0) := by
  rw [P_eq_Lv]
  have H := Lv_least_common (good_all d) (calibrates 0) isSuccLimit_omega0
  refine ⟨fun n => ?_,fun z hz => H.2 fun j hj => ?_⟩
  · rw [← Lv_nat]; exact H.1 n (natCast_lt_omega0 n)
  · obtain ⟨n,rfl⟩ := lt_omega0.1 hj
    rw [Lv_nat]; exact hz n

/-- The B (d+2)-step over any calibrated pair at level d. -/
theorem B_next (d : ℕ) {f g : Op} (c : Calibrates f g) (s : O) :
    IsLeast {z : O | s < z ∧ ∀ j < ω^ω^s, Lv (Sd d) f j z = z} (B (d+2) g s) :=
  Tx_next (good_all d) c s

/-- Consistency checks with the d = 0, 1 developments. -/
theorem Sd_zero_iter (n : ℕ) : (Sd 0)^[n] (scale 0) = scale n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl

theorem Lv_diagonal : Lv diagonal = lev := rfl
theorem Sx_diagonal : Sx diagonal = jcal := rfl
theorem Sd_one : Sd 1 = jcal := rfl

end LogicUnity.Lanes.OpusA4

#print axioms LogicUnity.Lanes.OpusA4.calibrationG
#print axioms LogicUnity.Lanes.OpusA4.good_succ
#print axioms LogicUnity.Lanes.OpusA4.good_base
#print axioms LogicUnity.Lanes.OpusA4.good_all
#print axioms LogicUnity.Lanes.OpusA4.P_eq_Lv
#print axioms LogicUnity.Lanes.OpusA4.P_least_common
#print axioms LogicUnity.Lanes.OpusA4.B_next
#print axioms LogicUnity.Lanes.OpusA4.Sd_zero_iter
#print axioms LogicUnity.Lanes.OpusA4.Sd_one
