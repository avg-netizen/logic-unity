import LogicUnity.CrossRepo.DeepItemsRank
import LogicUnity.CrossRepo.DeepTermCompare
import LogicUnity.CrossRepo.FiniteArityVeblenArith

/-! # Computable comparison of DeepItems terms with marker bodies (component 6, step 2)

`DeepTermCompare` compares the fragment whose forests are node-only (values below `ζ₀`),
through `EffectiveFiniteVeblen`. This file enlarges the fragment and moves the normal
form into the finitary notation `FiniteArityVeblenCode`:

**The fragment `InF2`.** `nil`, `node`, `unit` as before, and additionally the marker
`mark nil b` whose body `b` is node-only (built from `nil` and `node`, kids in the
fragment). Markers may carry further nodes (`node (mark nil b) k …`) and sit under any
unit, and items nest freely. A body of value `v ≥ 1` gives the forest operator
`MH (action 0) (ω^v)`, the marker iterated `ω^v` times: unit values reach
`φ(ω^v, ·)` for every `v` in the fragment, so the fragment passes `φ(ω,0)` and is
cofinal in `Γ₀` (CONJECTURE for the exact supremum; only `≤` is used here).

**Closed forms.** Every forest operator of the fragment is one of
* `Hier (action 0) c` (node-only forests),
* `Hier (Delta (action 0)) c` (marker with empty body, then nodes),
* `Hier (MH (action 0) (ω^v)) c` with `v ≥ 1` (marker with body of value `v`).
In each case a "least operator" `g` at a Veblen level `o` (`o = 1`, `2`, `ω^v`) with
`g t` = least common fixed point of `φ_j`, `j < o`, above `t` (from `calibrates 0` and
`Relative.relative_main`) gives, by `TrackA.closed_form`,
`Hier g c x = φ_o(ι_o(x) + ω^c)` for `c ≥ 1` and `g x = φ_o(ι_o(x))`, where `ι_o(x)` is
the least index with `x < φ_o(ι_o(x))`. Both are computable in the notation
(`iotaAt`, `phiAt`). There is no threshold here because every marker has the empty
forest `nil` before it; markers after nonempty forests (`mark l b`, `l ≠ nil`) need the
threshold form `max(x, c)` and stay outside (CONJECTURE, see the draft). -/
namespace LogicUnity.CrossRepo.DeepTermCompare2

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.FiniteArityVeblenCode (Code less plus power one two pred1 phiAt iotaAt
  plus_spec power_spec one_spec two_spec pred1_spec phiAt_spec iotaAt_least good_zero
  less_spec eq_spec eval_zero eval_eq_zero_iff pre_of_good)

/-- The value of a notation. -/
scoped notation "cv" => LogicUnity.CrossRepo.FiniteArityVeblenCode.eval

/-! ## 1. Least operators and their closed form -/

/-- `g t` is the least common fixed point of `φ_j`, `j < o`, above `t`. -/
def Least (o : O) (g : O → O) : Prop := ∀ t, IsLeast (FPc o t) (g t)

theorem least_form {o : O} (ho : o ≠ 0) {g : O → O} (hg : Least o g) {x ι : O}
    (hι : IsLeast {β | x < veblen o β} ι) :
    g x = veblen o ι ∧ ∀ c, 1 ≤ c → Hier g c x = veblen o (ι + ω ^ c) := by
  obtain ⟨β, gx, -, -⟩ := closed_form ho hg (le_refl (1 : O)) x
  have mem : veblen o ι ∈ FPc o x := ⟨hι.1, fun j hj => veblen_veblen_of_lt hj _⟩
  have βι : β = ι := by
    apply le_antisymm
    · have := (hg x).2 mem
      rw [gx] at this
      exact veblen_le_veblen_iff_right.1 this
    · apply hι.2
      change x < veblen o β
      rw [← gx]
      exact (hg x).1.1
  subst βι
  refine ⟨gx, fun c hc => ?_⟩
  obtain ⟨β', gx', -, h⟩ := closed_form ho hg hc x
  rw [gx] at gx'
  rw [h, ← veblen_inj.1 gx']

theorem a0_exp : ∀ x : O, x < action 0 x :=
  fun x => lt_add_of_pos_right x (opow_pos _ omega0_pos)

private theorem opow_normal : IsNormal (fun x : O => ω ^ x) := isNormal_opow one_lt_omega0

/-- Level 1: the next ε-number. -/
theorem least_one : Least 1 (Hier (action 0) 1) := by
  intro t
  have h := (calibrates 0).nextFixed t
  have e : FPc 1 t = {θ | t < θ ∧ scale 0 θ = θ} := by
    ext θ
    rw [← zero_add (1 : O), fpc_succ, veblen_zero_apply]
    rfl
  rw [e]
  exact h

private theorem points_eq (o t : O) :
    LogicUnity.Lanes.AstraA.Relative.Points (fun x : O => ω ^ x) o t = FPc o t := rfl

/-- Level 2: one marker, then the hierarchy. -/
theorem least_two : Least 2 (Hier (Delta (action 0)) 1) := by
  intro t
  have h := (LogicUnity.Lanes.AstraA.Relative.relative_main opow_normal a0_exp
    (fun _ h => h) (calibrates 0).nextFixed 1).1
    (fun hl => lt_irrefl (1 : O) (by simpa using hl.succ_lt zero_lt_one)) t
  rw [points_eq, MH_one] at h
  have e : (1 : O) + 1 = 2 := by norm_num
  rwa [e] at h

/-- Level `ω^v`, `v ≥ 1`: the marker iterated `ω^v` times. -/
theorem least_pow {v : O} (hv : v ≠ 0) : Least (ω ^ v) (MH (action 0) (ω ^ v)) := by
  intro t
  have lim : IsSuccLimit ((ω : O) ^ v) := isSuccLimit_opow_left isSuccLimit_omega0 hv
  have h := (LogicUnity.Lanes.AstraA.Relative.relative_main opow_normal a0_exp
    (fun _ h => h) (calibrates 0).nextFixed (ω ^ v)).2 lim t
  rw [points_eq] at h
  have big : (ω : O) ≤ ω ^ v := by
    calc (ω : O) = ω ^ (1 : O) := (opow_one _).symm
      _ ≤ ω ^ v := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hv))
  rwa [one_add_of_omega0_le big] at h

/-! ## 2. The computable closed forms -/

/-- `Hier g c x` for a least operator `g` at level `o`. -/
def stepAt (o c x : Code) : Code :=
  if c = .zero then phiAt o (iotaAt o x) else phiAt o (plus (iotaAt o x) (power c))

theorem stepAt_spec {o c x : Code} (ho : o.Good) (o0 : o ≠ .zero) (hc : c.Good) (hx : x.Good)
    {g : O → O} (hg : Least (cv o) g) :
    (stepAt o c x).Good ∧ cv (stepAt o c x) = Hier g (cv c) (cv x) := by
  have opos : cv o ≠ 0 := (FiniteArityVeblenCode.eval_pos_good ho o0).ne'
  have il := iotaAt_least ho o0 hx
  have gi := (FiniteArityVeblenCode.iotaAt_spec ho o0 x hx).1
  obtain ⟨gx, hier⟩ := least_form opos hg il
  unfold stepAt
  split
  next c0 =>
    subst c0
    obtain ⟨g1, v1⟩ := phiAt_spec ho o0 gi
    refine ⟨g1, ?_⟩
    rw [v1, eval_zero, Hier_zero, gx]
  next c0 =>
    obtain ⟨pg, pv⟩ := power_spec hc
    obtain ⟨sg, sv⟩ := plus_spec _ _ gi pg
    obtain ⟨g1, v1⟩ := phiAt_spec ho o0 sg
    refine ⟨g1, ?_⟩
    have cpos : 1 ≤ cv c := Order.one_le_iff_pos.2 (FiniteArityVeblenCode.eval_pos_good hc c0)
    rw [v1, sv, pv, hier _ cpos]

/-- `Hier (action 0) c x`. -/
def hA (c x : Code) : Code :=
  if c = .zero then plus x (power x) else stepAt one (pred1 c) x

theorem hA_spec {c x : Code} (hc : c.Good) (hx : x.Good) :
    (hA c x).Good ∧ cv (hA c x) = Hier (action 0) (cv c) (cv x) := by
  unfold hA
  split
  next c0 =>
    subst c0
    obtain ⟨pg, pv⟩ := power_spec hx
    obtain ⟨g, v⟩ := plus_spec x (power x) hx pg
    refine ⟨g, ?_⟩
    rw [v, pv, eval_zero, Hier_zero]
    rfl
  next c0 =>
    obtain ⟨g1, e1, -⟩ := pred1_spec hc c0
    have l1 : Least (cv one) (Hier (action 0) 1) := by rw [one_spec.2]; exact least_one
    obtain ⟨g, v⟩ := stepAt_spec one_spec.1 FiniteArityVeblenCode.one_ne_zero' g1 hx l1
    refine ⟨g, ?_⟩
    rw [v, ← e1, Hier_add a0_exp]

/-! ## 3. Forest operators -/

/-- Symbolic forest operators of the fragment. -/
inductive FOp
  /-- `Hier (action 0) c` -/
  | A (c : Code)
  /-- `Hier (Delta (action 0)) c` -/
  | B (c : Code)
  /-- `Hier (MH (action 0) (ω^v)) c`, `v ≥ 1` -/
  | C (v c : Code)
  deriving Repr

noncomputable def FOp.sem : FOp → O → O
  | .A c => Hier (action 0) (cv c)
  | .B c => Hier (Delta (action 0)) (cv c)
  | .C v c => Hier (MH (action 0) (ω ^ cv v)) (cv c)

def FOp.Good : FOp → Prop
  | .A c => c.Good
  | .B c => c.Good
  | .C v c => v.Good ∧ v ≠ .zero ∧ c.Good

def FOp.add : FOp → Code → FOp
  | .A c, k => .A (plus c k)
  | .B c, k => .B (plus c k)
  | .C v c, k => .C v (plus c k)

def FOp.apply : FOp → Code → Code
  | .A c, x => hA c x
  | .B c, x => if c = .zero then hA (power x) x else stepAt two (pred1 c) x
  | .C v c, x => stepAt (power v) c x

theorem delta_exp : ∀ x : O, x < Delta (action 0) x := by
  intro x
  rw [← MH_one]
  exact lt_MH a0_exp 1 x

theorem mh_exp (i : O) : ∀ x : O, x < MH (action 0) i x := lt_MH a0_exp i

theorem FOp.add_spec {f : FOp} {k : Code} (hf : f.Good) (hk : k.Good) :
    (f.add k).Good ∧ (f.add k).sem = fun x => Hier f.sem (cv k) x := by
  cases f with
  | A c =>
    obtain ⟨g, v⟩ := plus_spec c k hf hk
    refine ⟨g, funext fun x => ?_⟩
    simp only [FOp.add, FOp.sem, v]
    exact (Hier_add a0_exp _ _ _).symm
  | B c =>
    obtain ⟨g, v⟩ := plus_spec c k hf hk
    refine ⟨g, funext fun x => ?_⟩
    simp only [FOp.add, FOp.sem, v]
    exact (Hier_add delta_exp _ _ _).symm
  | C w c =>
    obtain ⟨gw, w0, gc⟩ := hf
    obtain ⟨g, v⟩ := plus_spec c k gc hk
    refine ⟨⟨gw, w0, g⟩, funext fun x => ?_⟩
    simp only [FOp.add, FOp.sem, v]
    exact (Hier_add (mh_exp _) _ _ _).symm

theorem FOp.apply_spec {f : FOp} {x : Code} (hf : f.Good) (hx : x.Good) :
    (f.apply x).Good ∧ cv (f.apply x) = f.sem (cv x) := by
  cases f with
  | A c => exact hA_spec hf hx
  | B c =>
    simp only [FOp.apply, FOp.sem]
    split
    next c0 =>
      subst c0
      obtain ⟨pg, pv⟩ := power_spec hx
      obtain ⟨g, v⟩ := hA_spec pg hx
      refine ⟨g, ?_⟩
      rw [v, pv, eval_zero, Hier_zero]
      rfl
    next c0 =>
      obtain ⟨g1, e1, -⟩ := pred1_spec hf c0
      have l2 : Least (cv two) (Hier (Delta (action 0)) 1) := by rw [two_spec.2]; exact least_two
      obtain ⟨g, v⟩ := stepAt_spec two_spec.1 FiniteArityVeblenCode.two_ne_zero' g1 hx l2
      refine ⟨g, ?_⟩
      rw [v, ← e1, Hier_add delta_exp]
  | C w c =>
    obtain ⟨gw, w0, gc⟩ := hf
    obtain ⟨pg, pv⟩ := power_spec gw
    have p0 : power w ≠ .zero := by
      intro e
      cases w <;> simp [FiniteArityVeblenCode.power] at e
    have wne : cv w ≠ 0 := (FiniteArityVeblenCode.eval_pos_good gw w0).ne'
    have lp : Least (cv (power w)) (MH (action 0) (ω ^ cv w)) := by rw [pv]; exact least_pow wne
    exact stepAt_spec pg p0 gc hx lp

/-! ## 4. The fragment and its normal form -/

/-- The fragment: `nil`, `node`, `unit`, and markers `mark nil b` with node-only bodies. -/
def InF2 : Term z → Bool
  | .nil => true
  | .node i k => InF2 i && InF2 k
  | .unit i l => InF2 i && InF2 l
  | .mark .nil b => InF2 b
  | _ => false

/-- Value and (for forests) symbolic operator. -/
def nfp : Term z → Code × FOp
  | .nil => (.zero, .A .zero)
  | .node i k => (plus (nfp i).1 (power (nfp k).1), (nfp i).2.add (power (nfp k).1))
  | .unit i l => ((nfp l).2.apply (nfp i).1, .A .zero)
  | .mark _ b => (.zero, if (nfp b).1 = .zero then .B .zero else .C (nfp b).1 .zero)
  | _ => (.zero, .A .zero)

/-- The normal form of a fragment term. -/
def nf2 (t : Term z) : Code := (nfp t).1

/-- **Value theorem.** On the fragment, `nf2` is a normal form with the term's value; the
stem is the marker `Delta`; a forest's operator is the semantics of its symbol. -/
theorem nfp_spec : ∀ {z} (t : Term z), InF2 t = true →
    (nfp t).1.Good ∧ cv (nfp t).1 = t.eval.val ∧ t.eval.stem = Delta ∧
      (z = .forest → (nfp t).2.Good ∧ t.eval.op = (nfp t).2.sem) := by
  intro z t
  induction t with
  | nil =>
    intro _
    refine ⟨good_zero, eval_zero, rfl, fun _ => ⟨good_zero, ?_⟩⟩
    change action 0 = Hier (action 0) (cv .zero)
    rw [eval_zero, Hier_zero]
  | node i k hi hk =>
    intro h
    simp only [InF2, Bool.and_eq_true] at h
    obtain ⟨gi, vi, si, oi⟩ := hi h.1
    obtain ⟨gk, vk, -, -⟩ := hk h.2
    obtain ⟨pg, pv⟩ := power_spec gk
    obtain ⟨g, v⟩ := plus_spec _ _ gi pg
    refine ⟨g, ?_, si, fun hz => ?_⟩
    · change cv (plus (nfp i).1 (power (nfp k).1)) = i.eval.val + ω ^ k.eval.val
      rw [v, pv, vi, vk]
    · obtain ⟨fg, fo⟩ := oi hz
      obtain ⟨ag, ao⟩ := FOp.add_spec fg pg
      refine ⟨ag, ?_⟩
      change Hier i.eval.op (ω ^ k.eval.val) = ((nfp i).2.add (power (nfp k).1)).sem
      rw [ao, fo, pv, vk]
  | unit i l hi hl =>
    intro h
    simp only [InF2, Bool.and_eq_true] at h
    obtain ⟨gi, vi, si, -⟩ := hi h.1
    obtain ⟨gl, vl, -, ol⟩ := hl h.2
    obtain ⟨fg, fo⟩ := ol rfl
    obtain ⟨g, v⟩ := FOp.apply_spec fg gi
    refine ⟨g, ?_, si, fun hz => absurd hz (by decide)⟩
    change cv ((nfp l).2.apply (nfp i).1) = l.eval.op i.eval.val
    rw [v, fo, vi]
  | mark l b hl hb =>
    intro h
    cases l with
    | nil =>
      simp only [InF2] at h
      obtain ⟨gb, vb, sb, -⟩ := hb h
      refine ⟨good_zero, eval_zero, rfl, fun _ => ?_⟩
      have op : (Term.mark .nil b).eval.op = MH (action 0) (ω ^ b.eval.val) := by
        change it b.eval.stem (ω ^ b.eval.val) (action 0) = _
        rw [sb]
        rfl
      change (if (nfp b).1 = .zero then FOp.B .zero else FOp.C (nfp b).1 .zero).Good ∧
        (Term.mark .nil b).eval.op =
          (if (nfp b).1 = .zero then FOp.B .zero else FOp.C (nfp b).1 .zero).sem
      rw [op]
      split
      next b0 =>
        refine ⟨good_zero, ?_⟩
        rw [← vb, b0, eval_zero, opow_zero, MH_one]
        simp only [FOp.sem, eval_zero, Hier_zero]
      next b0 =>
        refine ⟨⟨gb, b0, good_zero⟩, ?_⟩
        simp only [FOp.sem, eval_zero, Hier_zero, vb]
    | _ => simp [InF2] at h
  | copy => intro h; simp [InF2] at h
  | omega => intro h; simp [InF2] at h
  | om => intro h; simp [InF2] at h
  | kf => intro h; simp [InF2] at h

theorem nf2_good {t : Term z} (h : InF2 t = true) : (nf2 t).Good := (nfp_spec t h).1
theorem nf2_val {t : Term z} (h : InF2 t = true) : cv (nf2 t) = t.eval.val := (nfp_spec t h).2.1

/-! ## 5. The comparison -/

/-- **The computable comparison** of two fragment terms. -/
def cmp2 (t u : Term z) : Ordering := FiniteArityVeblenCode.cmp (nf2 t) (nf2 u)

/-- Comparison on all terms of a zone, `none` outside the fragment. -/
def cmp2? (t u : Term z) : Option Ordering :=
  if InF2 t && InF2 u then some (cmp2 t u) else none

/-- **Correctness.** On the fragment, `cmp2` is the comparison of values. -/
theorem cmp2_spec {t u : Term z} (ht : InF2 t = true) (hu : InF2 u = true) :
    cmp2 t u = compare t.eval.val u.eval.val := by
  unfold cmp2
  rw [FiniteArityVeblenCode.cmp_spec (nf2_good ht) (nf2_good hu), nf2_val ht, nf2_val hu]

theorem cmp2?_spec (t u : Term z) :
    cmp2? t u = if InF2 t && InF2 u then some (compare t.eval.val u.eval.val) else none := by
  unfold cmp2?
  by_cases h : (InF2 t && InF2 u) = true
  · rw [if_pos h, if_pos h]
    simp only [Bool.and_eq_true] at h
    rw [cmp2_spec h.1 h.2]
  · rw [if_neg h, if_neg h]

/-- `cmp2` decides how the exact ranks of the literal patterns of fragment roots compare. -/
theorem cmp2_rank {t u : Roots} (ht : InF2 t = true) (hu : InF2 u = true) {α β : O}
    (ha : LogicUnity.TrackA.Raw.HasRankRaw t.rows α)
    (hb : LogicUnity.TrackA.Raw.HasRankRaw u.rows β) :
    cmp2 t u = compare α β := by
  rw [(Term.rank_iff t α).1 ha, (Term.rank_iff u β).1 hb]
  exact cmp2_spec ht hu

/-- The old fragment is contained in the new one. -/
theorem inF_sub : ∀ {z} (t : Term z), LogicUnity.CrossRepo.DeepTermCompare.InF t = true → InF2 t = true := by
  intro z t
  induction t with
  | nil => intro _; rfl
  | node i k hi hk =>
    intro h
    simp only [LogicUnity.CrossRepo.DeepTermCompare.InF, Bool.and_eq_true] at h
    simp only [InF2, Bool.and_eq_true]
    exact ⟨hi h.1, hk h.2⟩
  | unit i l hi hl =>
    intro h
    simp only [LogicUnity.CrossRepo.DeepTermCompare.InF, Bool.and_eq_true] at h
    simp only [InF2, Bool.and_eq_true]
    exact ⟨hi h.1, hl h.2⟩
  | mark => intro h; simp [LogicUnity.CrossRepo.DeepTermCompare.InF] at h
  | copy => intro h; simp [LogicUnity.CrossRepo.DeepTermCompare.InF] at h
  | omega => intro h; simp [LogicUnity.CrossRepo.DeepTermCompare.InF] at h
  | om => intro h; simp [LogicUnity.CrossRepo.DeepTermCompare.InF] at h
  | kf => intro h; simp [LogicUnity.CrossRepo.DeepTermCompare.InF] at h

/-- Every fragment value lies below the small Veblen ordinal. -/
theorem val_lt_svo {t : Term z} (h : InF2 t = true) :
    t.eval.val < LogicUnity.Lanes.AstraA6.smallVeblenOrdinal := by
  rw [← nf2_val h]
  exact FiniteArityVeblenCode.eval_lt_svo _ (nf2_good h)

end LogicUnity.CrossRepo.DeepTermCompare2

#print axioms LogicUnity.CrossRepo.DeepTermCompare2.least_pow
#print axioms LogicUnity.CrossRepo.DeepTermCompare2.nfp_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare2.cmp2_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare2.cmp2_rank
#print axioms LogicUnity.CrossRepo.DeepTermCompare2.val_lt_svo
