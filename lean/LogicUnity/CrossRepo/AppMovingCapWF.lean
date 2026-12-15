import LogicUnity.CrossRepo.AppMovingIterationInterface
import LogicUnity.CrossRepo.RawMCompletionGrowth

/-! Branch (i) of the moving-order obstruction: transported caps.

Transport from stage `s` across `d` stages is the `d`-th iterate of
the single map `e_s = act (u_(s+2))` (from `u_(n+1) = u_n · u_n`).
So `CapLT` is exactly the direct-limit order of the critical levels
along the self-application iteration. Its well-foundedness splits
into one condition per band between consecutive generator critical
points (`BandWF`); the part below the moving pivot is always
well-founded, and so is the top point of every rail. The band
conditions are also necessary for Dot's root-accessibility input. A
bottom gap recurring at infinitely many stages, or a single
overtaking `e_s y < e_(s+k) y`, refutes a band. -/
namespace LogicUnity.CrossRepo.AppMovingCapWF

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppDyadicOutputBound
open AppMovingObserverBarrier AppMovingRawLift AppMovingCapDichotomy AppMovingCapFrontier
open AppMovingIterationInterface AppHigherMovingShoulder AppSourceSupply
open AppFirstMovingCap AppRibbonCopy RawMacroLeaves RawBLPWellFormed RawCallOrder

section Pure

variable (E : EmbeddingAlgebra ℕ) (g : E.A)

/-- The one-stage transport map `e_s`. -/
def step (s : ℕ) : ℕ → ℕ := E.act (transition E g s)

theorem step_mono (s : ℕ) : StrictMono (step E g s) := E.act_strictMono _

/-- `e_(s+1) ∘ e_s = e_s ∘ e_s`. -/
theorem step_succ_step (s x : ℕ) :
    step E g (s+1) (step E g s x) = step E g s (step E g s x) := by
  unfold step
  rw [transition_iterates, E.act_app]

theorem iterate_succ_step (s d x : ℕ) :
    (step E g (s+1))^[d] (step E g s x) = step E g s ((step E g s)^[d] x) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, step_succ_step,
      Function.iterate_succ_apply' (f := step E g s)]

/-- The transported-cap order on (stage, level) pairs: the direct
limit of `ℕ` along the maps `e_s`. -/
def DLim (X Y : ℕ × ℕ) : Prop := ∃ d, X.1=Y.1+d ∧ X.2<(step E g Y.1)^[d] Y.2

theorem step_kappa {s m : ℕ} (h : s+2≤m) : step E g s (kappa E g m)=kappa E g (m+1) := by
  unfold step transition
  rw [orbit_shift, if_neg (by omega)]

theorem iterate_kappa {s m : ℕ} (h : s+2≤m) (d : ℕ) :
    (step E g s)^[d] (kappa E g m)=kappa E g (m+d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, step_kappa E g (by omega)]
    rfl

theorem step_fix {s x : ℕ} (h : x<kappa E g (s+2)) : step E g s x=x := by
  unfold step
  apply E.crit_fix
  unfold transition
  rw [crit_uWord]
  exact h

theorem exists_above (s x : ℕ) : ∃ j, x<kappa E g (s+2+j) :=
  ⟨x, lt_of_lt_of_le (show x<s+2+x by omega) ((kappa_strictMono E g).id_le (s+2+x))⟩

/-- `0` below the pivot, `b+1` in the `b`-th band. -/
noncomputable def cls (p : ℕ × ℕ) : ℕ := Nat.find (exists_above E g p.1 p.2)

theorem cls_spec (p : ℕ × ℕ) : p.2<kappa E g (p.1+2+cls E g p) :=
  Nat.find_spec (exists_above E g p.1 p.2)

theorem cls_le {p : ℕ × ℕ} {j : ℕ} (h : p.2<kappa E g (p.1+2+j)) : cls E g p≤j :=
  Nat.find_min' (exists_above E g p.1 p.2) h

/-- The band index never increases along the order. -/
theorem cls_mono {p q : ℕ × ℕ} (h : DLim E g q p) : cls E g q≤cls E g p := by
  obtain ⟨d, hs, hx⟩ := h
  apply cls_le
  have t := (step_mono E g p.1).iterate d (cls_spec E g p)
  rw [iterate_kappa E g (by omega)] at t
  rw [hs]
  calc q.2<_ := hx
    _<kappa E g (p.1+2+cls E g p+d) := t
    _=kappa E g (p.1+d+2+cls E g p) := by congr 1; omega

def Band (b : ℕ) (p : ℕ × ℕ) : Prop :=
  kappa E g (p.1+2+b)≤p.2 ∧ p.2<kappa E g (p.1+2+(b+1))

theorem band_of_cls {b : ℕ} {p : ℕ × ℕ} (h : cls E g p=b+1) : Band E g b p := by
  refine ⟨?_, h ▸ cls_spec E g p⟩
  by_contra lt
  push Not at lt
  have := cls_le E g lt
  omega

theorem cls_of_band {b : ℕ} {p : ℕ × ℕ} (h : Band E g b p) : cls E g p=b+1 := by
  apply le_antisymm (cls_le E g h.2)
  by_contra lt
  push Not at lt
  have s := cls_spec E g p
  have m := (kappa_strictMono E g).monotone (show p.1+2+cls E g p≤p.1+2+b by omega)
  have := h.1
  omega

/-- The blocking condition: the direct limit is well-founded on the
`b`-th band `[κ(s+2+b), κ(s+3+b))`. -/
def BandWF (b : ℕ) : Prop :=
  WellFounded (fun X Y : {p : ℕ × ℕ // Band E g b p} => DLim E g X.1 Y.1)

/-- Below the moving pivot everything is fixed: always accessible. -/
theorem acc_fixed : ∀ x s, x<kappa E g (s+2) → Acc (DLim E g) (s,x) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro s hx
    constructor
    rintro ⟨s', x'⟩ ⟨d, hs, lt⟩
    have fx : (step E g s)^[d] x=x := Function.iterate_fixed (step_fix E g hx) d
    simp only at hs lt
    rw [fx] at lt
    have m := (kappa_strictMono E g).monotone (show s+2≤s'+2 by omega)
    exact ih x' lt s' (by omega)

theorem rail_down (r : ℕ) {p q : ℕ × ℕ} (h : DLim E g q p)
    (hp : p.2≤kappa E g (p.1+2+r)) : q.2≤kappa E g (q.1+2+r) := by
  obtain ⟨d, hs, hx⟩ := h
  have t := ((step_mono E g p.1).iterate d).monotone hp
  rw [iterate_kappa E g (by omega)] at t
  rw [hs, show p.1+d+2+r=p.1+2+r+d by omega]
  omega

/-- Bands below the rail suffice for accessibility of every point
on the rail; the top point of the rail needs nothing. -/
theorem acc_of_bands (r : ℕ) (hb : ∀ b<r, BandWF E g b) :
    ∀ p : ℕ × ℕ, p.2≤kappa E g (p.1+2+r) → Acc (DLim E g) p := by
  suffices main : ∀ c p, cls E g p=c → p.2≤kappa E g (p.1+2+r) → Acc (DLim E g) p from
    fun p hp => main _ p rfl hp
  intro c
  induction c using Nat.strong_induction_on with
  | _ c IH =>
    intro p hc hp
    cases c with
    | zero =>
      have s := cls_spec E g p
      rw [hc] at s
      exact acc_fixed E g p.2 p.1 s
    | succ b =>
      have band := band_of_cls E g hc
      by_cases br : b<r
      · have key : ∀ Z : {p : ℕ × ℕ // Band E g b p},
            Acc (fun X Y : {p : ℕ × ℕ // Band E g b p} => DLim E g X.1 Y.1) Z →
            Z.1.2≤kappa E g (Z.1.1+2+r) → Acc (DLim E g) Z.1 := by
          intro Z a
          induction a with
          | intro z _ ih =>
            intro hz
            constructor
            intro q hq
            have qr := rail_down E g r hq hz
            have le := cls_mono E g hq
            rw [cls_of_band E g z.2] at le
            rcases Nat.lt_or_eq_of_le le with lt|eq
            · exact IH _ lt q rfl qr
            · exact ih ⟨q, band_of_cls E g eq⟩ hq qr
        exact key ⟨p, band⟩ ((hb b br).apply _) hp
      · -- the top point of the rail
        have rb : r≤b := by omega
        have m := (kappa_strictMono E g).monotone (show p.1+2+r≤p.1+2+b by omega)
        have top : p.2=kappa E g (p.1+2+r) := le_antisymm hp (m.trans band.1)
        constructor
        intro q hq
        have qlt : q.2<kappa E g (q.1+2+r) := by
          obtain ⟨d, hs, hx⟩ := hq
          rw [top, iterate_kappa E g (by omega)] at hx
          rw [hs, show p.1+d+2+r=p.1+2+r+d by omega]
          exact hx
        have cq := cls_le E g qlt
        exact IH _ (by omega) q rfl qlt.le

theorem dlim_wf_of_bands (hb : ∀ b, BandWF E g b) : WellFounded (DLim E g) :=
  ⟨fun p => acc_of_bands E g p.2 (fun b _ => hb b) p
    (le_trans (show p.2≤p.1+2+p.2 by omega) ((kappa_strictMono E g).id_le _))⟩

theorem bands_of_dlim_wf (wf : WellFounded (DLim E g)) (b : ℕ) : BandWF E g b :=
  InvImage.wf Subtype.val wf

theorem dlim_wf_iff_bands : WellFounded (DLim E g) ↔ ∀ b, BandWF E g b :=
  ⟨bands_of_dlim_wf E g, dlim_wf_of_bands E g⟩

/-- A gap right above the bottom of band `b` at stage `s`: the point
`κ(s+3+b)+1` of the next band is new (missed by `e_s`). -/
def BottomGap (b s : ℕ) : Prop :=
  kappa E g (s+2+b)+1<kappa E g (s+3+b) ∧
    kappa E g (s+3+b)+1<step E g s (kappa E g (s+2+b)+1)

/-- Recurring bottom gaps give an infinite transported-cap descent. -/
theorem not_bandWF_of_gaps (b : ℕ) (gaps : ∀ N, ∃ s≥N, BottomGap E g b s) :
    ¬BandWF E g b := by
  classical
  intro wf
  choose q qN qgap using gaps
  let f : ℕ → ℕ := fun i => Nat.rec (q 0) (fun _ j => q (j+1)) i
  have fs (i : ℕ) : f (i+1)=q (f i+1) := rfl
  have fgap (i : ℕ) : BottomGap E g b (f i) := by
    cases i with
    | zero => exact qgap 0
    | succ i => exact qgap (f i+1)
  let pt (i : ℕ) : {p : ℕ × ℕ // Band E g b p} :=
    ⟨(f i, kappa E g (f i+2+b)+1), by
      have g0 := (fgap i).1
      refine ⟨Nat.le_succ _, ?_⟩
      change _<kappa E g (f i+2+(b+1))
      rw [show f i+2+(b+1)=f i+3+b by omega]
      exact g0⟩
  have down (i : ℕ) : DLim E g (pt (i+1)).1 (pt i).1 := by
    have ge : f i+1≤f (i+1) := by rw [fs]; exact qN _
    obtain ⟨d', hd⟩ : ∃ d', f (i+1)=f i+1+d' := ⟨f (i+1)-(f i+1), by omega⟩
    refine ⟨d'+1, by change f (i+1)=f i+(d'+1); omega, ?_⟩
    change kappa E g (f (i+1)+2+b)+1<(step E g (f i))^[d'+1] (kappa E g (f i+2+b)+1)
    rw [Function.iterate_succ_apply]
    have gp := (fgap i).2
    have F := (step_mono E g (f i)).iterate d'
    have k := iterate_kappa E g (s:=f i) (m:=f i+3+b) (by omega) d'
    have a1 := F (show kappa E g (f i+3+b)<kappa E g (f i+3+b)+1 by omega)
    have a2 := F (show kappa E g (f i+3+b)+1<kappa E g (f i+3+b)+2 by omega)
    have a3 := F.monotone (show kappa E g (f i+3+b)+2≤step E g (f i) (kappa E g (f i+2+b)+1) by omega)
    rw [k] at a1
    rw [hd, show f i+1+d'+2+b=f i+3+b+d' by omega]
    omega
  exact (not_acc_iff_exists_descending_chain.mpr ⟨pt, rfl, down⟩) (wf.apply (pt 0))

/-! ### Self-similarity: `e_s` intertwines the later stages -/

/-- `t_s · t_(s+k) = t_(s+k+1)`. -/
theorem app_transition (s k : ℕ) :
    E.app (transition E g s) (transition E g (s+k))=transition E g (s+k+1) := by
  induction k with
  | zero => exact (transition_iterates E g s).symm
  | succ k ih =>
    rw [show s+(k+1)=s+k+1 from rfl, transition_iterates E g (s+k), E.ld, ih,
      ← transition_iterates]

/-- `e_(n+1) ∘ e_s = e_s ∘ e_n` for every `n ≥ s`. -/
theorem step_intertwine (s k x : ℕ) :
    step E g (s+k+1) (step E g s x)=step E g s (step E g (s+k) x) := by
  unfold step
  rw [← app_transition, E.act_app]

/-- If some later transport map overtakes an earlier one at a single
level, `e_s y < e_(s+k) y`, then pushing the pair forward by `e_s`
repeats it forever: an infinite transported-cap descent. -/
theorem shift_up_chain (s k y : ℕ) (h : step E g s y<step E g (s+k) y) (j : ℕ) :
    (step E g s)^[j+1] y<step E g (s+k+j) ((step E g s)^[j] y) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply' (n:=j+1), Function.iterate_succ_apply' (n:=j),
      show s+k+(j+1)=s+(k+j)+1 by omega, step_intertwine,
      show s+(k+j)=s+k+j by omega]
    rw [Function.iterate_succ_apply'] at ih
    exact step_mono E g s ih

theorem shift_up_dlim (s k y : ℕ) (h : step E g s y<step E g (s+k) y) (j : ℕ) :
    DLim E g (s+k+(j+1), (step E g s)^[j+1] y) (s+k+j, (step E g s)^[j] y) :=
  ⟨1, by simp only; omega, by simpa using shift_up_chain E g s k y h j⟩

theorem band_push {b s n x : ℕ} (sn : s≤n) (hb : Band E g b (n, x)) :
    Band E g b (n+1, step E g s x) := by
  obtain ⟨lo, hi⟩ := hb
  have l := (step_mono E g s).monotone lo
  have r := step_mono E g s hi
  simp only at l r ⊢
  rw [step_kappa E g (by omega)] at l r
  exact ⟨by rw [show n+1+2+b=n+2+b+1 by omega]; exact l,
    by rw [show n+1+2+(b+1)=n+2+(b+1)+1 by omega]; exact r⟩

/-- Overtaking refutes the band containing the overtaken level. -/
theorem not_bandWF_of_shift_up (b s k y : ℕ) (hb : Band E g b (s+k, y))
    (h : step E g s y<step E g (s+k) y) : ¬BandWF E g b := by
  intro wf
  have mem (j : ℕ) : Band E g b (s+k+j, (step E g s)^[j] y) := by
    induction j with
    | zero => simpa using hb
    | succ j ih =>
      rw [Function.iterate_succ_apply', show s+k+(j+1)=s+k+j+1 by omega]
      exact band_push E g (by omega) ih
  let z (j : ℕ) : {p : ℕ × ℕ // Band E g b p} := ⟨_, mem j⟩
  exact (not_acc_iff_exists_descending_chain.mpr
    ⟨z, rfl, fun j => shift_up_dlim E g s k y h j⟩) (wf.apply (z 0))

/-- Necessary law: under a well-founded direct limit, the transport
maps are pointwise non-increasing along the iteration. -/
theorem step_antitone_of_wf (wf : WellFounded (DLim E g)) (s k y : ℕ) :
    step E g (s+k) y≤step E g s y := by
  by_contra lt
  push Not at lt
  have b := band_of_cls E g (p:=(s+k, y)) (b:=cls E g (s+k, y)-1) (by
    have c := cls_spec E g (s+k, y)
    by_contra z
    have z0 : cls E g (s+k, y)=0 := by omega
    rw [z0] at c
    have f := step_fix E g (s:=s+k) (x:=y) (by simpa using c)
    rw [f] at lt
    exact absurd lt (not_lt.mpr (StrictMono.id_le (step_mono E g s) y)))
  exact not_bandWF_of_shift_up E g _ s k y b lt (bands_of_dlim_wf E g wf _)

end Pure

section States

variable {H : Leveled}

theorem future_succ (S : State H) (d : ℕ) : S.future (d+1)=S.next.future d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (S.future (d+1)).next=(S.next.future d).next
    rw [ih]

/-- Transport across `d` stages is the `d`-th iterate of the single
map `e_s` of the starting stage. -/
theorem top_future (d : ℕ) : ∀ S : State H,
    (S.future d).localCap.top=(step (canonicalAlgebra H) generator S.stage)^[d] S.localCap.top := by
  induction d with
  | zero => intro S; rfl
  | succ d ih =>
    intro S
    rw [future_succ, ih S.next, Function.iterate_succ_apply']
    exact iterate_succ_step (canonicalAlgebra H) generator S.stage d S.localCap.top

def key (S : State H) : ℕ × ℕ := (S.stage, S.localCap.top)

theorem capLT_iff {X Y : State H} :
    CapLT X Y ↔ DLim (canonicalAlgebra H) generator (key X) (key Y) := by
  unfold CapLT DLim key
  simp only [State.future_stage, top_future]

/-- Any level above `κ₀` carries a state (with the generator as word). -/
noncomputable def lift (s x : ℕ) (h : kappa (canonicalAlgebra H) generator 0<x) : State H :=
  ⟨s, ⟨x, generator, h⟩⟩

theorem acc_dlim_of_acc (S : State H) (a : Acc (CapLT (H:=H)) S) :
    Acc (DLim (canonicalAlgebra H) generator) (key S) := by
  induction a with
  | intro S _ ih =>
    constructor
    rintro ⟨s', x'⟩ hq
    by_cases hx : x'≤kappa (canonicalAlgebra H) generator 0
    · exact acc_fixed _ _ x' s'
        (lt_of_le_of_lt hx (kappa_strictMono _ _ (show 0<s'+2 by omega)))
    · exact ih (lift s' x' (by omega)) (capLT_iff.mpr hq)

/-- `CapLT` is well-founded exactly when the direct limit of the
critical levels along the self-application iteration is. -/
theorem capLT_wf_iff :
    WellFounded (CapLT (H:=H)) ↔ WellFounded (DLim (canonicalAlgebra H) generator) := by
  constructor
  · intro wf
    refine ⟨fun p => ?_⟩
    rcases p with ⟨s, x⟩
    by_cases hx : x≤kappa (canonicalAlgebra H) generator 0
    · exact acc_fixed _ _ x s (lt_of_le_of_lt hx (kappa_strictMono _ _ (show 0<s+2 by omega)))
    · exact acc_dlim_of_acc (lift s x (by omega)) (wf.apply _)
  · intro wf
    exact Subrelation.wf (fun {_ _} h => capLT_iff.mp h) (InvImage.wf key wf)

theorem capLT_wf_iff_bands :
    WellFounded (CapLT (H:=H)) ↔ ∀ b, BandWF (canonicalAlgebra H) generator b :=
  capLT_wf_iff.trans (dlim_wf_iff_bands _ _)

/-- On one fixed orbit rail, the bands strictly below the rail
suffice. -/
theorem rail_wf_of_bands (r : ℕ) (hb : ∀ b<r, BandWF (canonicalAlgebra H) generator b) :
    WellFounded (fun (X Y : {S : State H // Under r S}) => CapLT X.val Y.val) := by
  refine ⟨fun X => ?_⟩
  have a := acc_of_bands _ _ r hb (key X.val) X.2
  exact Subrelation.accessible (fun {_ _} h => capLT_iff.mp h)
    (InvImage.accessible (fun Z : {S : State H // Under r S} => key Z.val) a)

/-- Conversely the rail one above a band detects that band. -/
theorem band_of_rail_wf (b : ℕ)
    (wf : WellFounded (fun (X Y : {S : State H // Under (b+1) S}) => CapLT X.val Y.val)) :
    BandWF (canonicalAlgebra H) generator b := by
  let A := canonicalAlgebra H
  have pos (Z : {p : ℕ × ℕ // Band A generator b p}) : kappa A generator 0<Z.1.2 :=
    lt_of_lt_of_le (kappa_strictMono _ _ (show 0<Z.1.1+2+b by omega)) Z.2.1
  let toRail (Z : {p : ℕ × ℕ // Band A generator b p}) : {S : State H // Under (b+1) S} :=
    ⟨lift Z.1.1 Z.1.2 (pos Z), Z.2.2.le⟩
  exact Subrelation.wf (fun {Z W} h => show CapLT (toRail Z).val (toRail W).val from
    capLT_iff.mpr h) (InvImage.wf toRail wf)

theorem rails_wf_iff_bands :
    (∀ r, WellFounded (fun (X Y : {S : State H // Under r S}) => CapLT X.val Y.val)) ↔
      ∀ b, BandWF (canonicalAlgebra H) generator b :=
  ⟨fun h b => band_of_rail_wf b (h (b+1)), fun h r => rail_wf_of_bands r (fun b _ => h b)⟩

/-- Recurring bottom gaps refute the transported-cap half on a
single rail. -/
theorem rail_not_wf_of_gaps (b : ℕ)
    (gaps : ∀ N, ∃ s≥N, BottomGap (canonicalAlgebra H) generator b s) :
    ¬WellFounded (fun (X Y : {S : State H // Under (b+1) S}) => CapLT X.val Y.val) :=
  fun wf => not_bandWF_of_gaps _ _ b gaps (band_of_rail_wf b wf)

/-- `general_i1` from the band conditions and the same-cap half. -/
theorem general_rank_of_bands (H : Leveled)
    (hb : ∀ b, BandWF (canonicalAlgebra H) generator b)
    (readOrder : ∀ r, WellFounded
      (fun (X Y : {S : State H // Under r S}) => SameCapLess X.val Y.val)) :
    ∀ P, Valid P → Ranked P :=
  general_rank_of_two_bounded H (fun r => rail_wf_of_bands r (fun b _ => hb b)) readOrder

/-- A falling transported cap is already one step of the moving order. -/
theorem below_of_capLT {X Y : State H} (h : CapLT X Y) : Below X Y := by
  obtain ⟨d, s, lt⟩ := h
  exact ⟨d, s, .single (Or.inl lt)⟩

/-- Point `(s,x)` of band `b` lies below the stage-0 root of height
`κ(b+4)`. -/
theorem band_below_root (b : ℕ) {p : ℕ × ℕ} (hp : Band (canonicalAlgebra H) generator b p) :
    DLim (canonicalAlgebra H) generator p (0, kappa (canonicalAlgebra H) generator (b+4)) := by
  refine ⟨p.1, by simp, ?_⟩
  change p.2<(step (canonicalAlgebra H) generator 0)^[p.1] (kappa (canonicalAlgebra H) generator (b+4))
  rw [iterate_kappa _ _ (by omega)]
  have m := kappa_strictMono (canonicalAlgebra H) generator (show p.1+2+(b+1)<b+4+p.1 by omega)
  exact hp.2.trans m

/-- The band conditions are also necessary for the moving route:
accessibility of the realized roots (Dot's sufficient input to
`general_i1`) already forces every band to be well-founded. -/
theorem bands_of_accessible_roots (H : Leveled)
    (wf : ∀ (S : State H) P, Realized S P → Acc Below S) :
    ∀ b, BandWF (canonicalAlgebra H) generator b := by
  intro b
  let P := RawMCompletionGrowth.roots (b+1)
  obtain ⟨S, st, top, ⟨R⟩⟩ := init_exact H (RawMCompletionGrowth.roots_valid (b+1))
  have acc : Acc (CapLT (H:=H)) S :=
    Subrelation.accessible (fun {_ _} h => below_of_capLT h) (wf S P R)
  have root := acc_dlim_of_acc S acc
  have len : 1+(RawMCompletionGrowth.roots (b+1)).length=b+4 := by
    rw [RawMCompletionGrowth.roots_len]
    omega
  have e : key S=(0, kappa (canonicalAlgebra H) generator (b+4)) := by
    unfold key
    rw [st, top, len]
  rw [e] at root
  refine ⟨fun Z => ?_⟩
  exact InvImage.accessible Subtype.val (root.inv (band_below_root b Z.2))

theorem bands_of_moving_wf (wf : WellFounded (Below (H:=H))) :
    ∀ b, BandWF (canonicalAlgebra H) generator b :=
  bands_of_accessible_roots H (fun S _ _ => wf.apply S)

/-- Hence Dot's root-accessibility input forces the pointwise law
`act (u_(s+k+2)) ≤ act (u_(s+2))` on all critical levels. -/
theorem step_antitone_of_accessible_roots (H : Leveled)
    (wf : ∀ (S : State H) P, Realized S P → Acc Below S) (s k y : ℕ) :
    step (canonicalAlgebra H) generator (s+k) y≤step (canonicalAlgebra H) generator s y :=
  step_antitone_of_wf _ _ (dlim_wf_of_bands _ _ (bands_of_accessible_roots H wf)) s k y

end States

#print axioms iterate_succ_step
#print axioms cls_mono
#print axioms acc_of_bands
#print axioms dlim_wf_iff_bands
#print axioms not_bandWF_of_gaps
#print axioms step_intertwine
#print axioms not_bandWF_of_shift_up
#print axioms step_antitone_of_wf
#print axioms top_future
#print axioms capLT_iff
#print axioms capLT_wf_iff
#print axioms capLT_wf_iff_bands
#print axioms rail_wf_of_bands
#print axioms rails_wf_iff_bands
#print axioms rail_not_wf_of_gaps
#print axioms general_rank_of_bands
#print axioms bands_of_accessible_roots
#print axioms bands_of_moving_wf
#print axioms step_antitone_of_accessible_roots

end LogicUnity.CrossRepo.AppMovingCapWF
