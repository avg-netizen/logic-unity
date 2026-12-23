import LogicUnity.CrossRepo.RoadCrossRootWqoXops
/-!
# CROSS-ROOT: the ranks of the class over the wider blocks as a least set

The closing steps (`CloW S`), for a set `S` of ordinals:
* 0, ω and the seed; sum and power;
* `ε_c` for a sum `c` of powers `ω^e` with `e` in `S` and `e < ε₀` or `e` from the seed on (`Sums S c`);
* the points `c` of the steps with stage `i`, position `p` and coefficient `q`, both epsilon numbers of `S` from the seed on, for infinite such sums `c`, where `q` and `c` are smaller than the point;
* the first point of such a step, if `p` and `q` are printable at stage `i` (`Pri`) and `q` is smaller than the point.

**`rankW_least`**: the ranks of `OrdW` are the least such set. `not_eps_closed`: `ε₀` is a rank and `ε_(ε₀)` is not, so the condition on the digits matters.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix)
namespace Wide
variable {x y : O} {i j : ℕ} {t c e r : Tm} {a p q : At}

/-! ## Printable epsilon numbers -/

mutual
/-- The epsilon numbers with an expression that a letter at stage `i` can hold. -/
inductive Pri : ℕ → O → Prop
  | seed (i : ℕ) : Pri i coreBound
  | point {i j : ℕ} {p q c : O} (h : i ≤ j) (hp : Pri j p) (hq : Pri j q) (hc : PriS j c)
      (lq : q < sectionAfter (stage εF j) p q c) (lc : c < sectionAfter (stage εF j) p q c) :
      Pri i (sectionAfter (stage εF j) p q c)
/-- Sums of `ω^(w+f)` with such `w` and `f < ε₀`. -/
inductive PriS : ℕ → O → Prop
  | zero (j : ℕ) : PriS j 0
  | add {j : ℕ} {w f c : O} (hw : Pri j w) (hf : f < ε₀) (hc : PriS j c) : PriS j ((ω:O)^(w+f) + c)
end

theorem pr_ge : ∀ {a : At} {i : ℕ}, a.Nf → prA i a = true → coreBound ≤ a.val
  | .sd, _, _, _ => by rw [At.val]
  | .ix c, _, _, h => by rw [prA] at h; cases h
  | .mv j p q c, _, n, _ => n.2.2.2.1.trans (At.mv_gt j p q c).le

mutual
theorem pr_att : ∀ (a : At) {i : ℕ}, a.Nf → prA i a = true → attA a = true
  | .sd, _, _, _ => by rw [attA]
  | .ix c, _, _, h => by rw [prA] at h; cases h
  | .mv j p q c, i, n, h => by
    rw [prA,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨_,⟨hp,hq⟩,hc⟩ := h
    have lq : large (.at q .z) = true := by rw [large_iff (nf_atom n.2.1),vat]; exact pr_ge n.2.1 hq
    obtain ⟨d,z⟩ := prT_dig c n.2.2.1 hc
    rw [attA,pr_att p n.1 hp,pr_att q n.2.1 hq,lq,d]
    split_ifs with k
    · subst k; rw [hp,hq]; rfl
    · have w := z k
      have : cmpT c omT ≠ .lt := by
        rw [ne_eq,cmpT_lt n.2.2.1 om_spec.1,om_spec.2,not_lt]
        exact (om_e0.trans_le e0_core).le.trans w
      simpa using this
theorem prT_dig : ∀ (c : Tm) {i : ℕ}, c.Nf → prT i c = true → digT c = true ∧ (c ≠ .z → coreBound ≤ c.val)
  | .z, _, _, _ => ⟨by rw [digT],fun h => absurd rfl h⟩
  | .at a r, i, n, h => by
    rw [prT,Bool.and_eq_true] at h
    have g := pr_ge n.1 h.1
    have l : large (.at a .z) = true := by rw [large_iff (nf_atom n.1),vat]; exact g
    exact ⟨by rw [digT,pr_att a n.1 h.1,l,(prT_dig r n.2.1 h.2).1]; rfl,fun _ => by rw [Tm.val]; exact g.trans le_self_add⟩
  | .pw (.at w f) r, i, n, h => by
    rw [prT,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨⟨hw,hf⟩,hr⟩ := h
    have nw := n.1.1
    have nf := n.1.2.1
    have g := pr_ge nw hw
    have g' : coreBound ≤ (Tm.at w f).val := by rw [Tm.val]; exact g.trans le_self_add
    have l : large (.at w f) = true := (large_iff n.1).mpr g'
    exact ⟨by rw [digT,attT,pr_att w nw hw,att_small nf ((small_iff nf).mp hf),l,(prT_dig r n.2.1 hr).1]; simp,
      fun _ => by rw [Tm.val]; exact (g'.trans (right_le_opow _ one_lt_omega0)).trans le_self_add⟩
  | .pw .z r, _, _, h => by rw [prT] at h; cases h; simp
  | .pw (.pw _ _) r, _, _, h => by rw [prT] at h; cases h; simp
end

mutual
theorem pri_of : ∀ (a : At) {i : ℕ}, a.Nf → prA i a = true → Pri i a.val
  | .sd, i, _, _ => by rw [At.val]; exact .seed i
  | .ix c, _, _, h => by rw [prA] at h; cases h
  | .mv j p q c, i, n, h => by
    rw [prA,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨hj,⟨hp,hq⟩,hc⟩ := h
    rw [At.val]
    exact .point (of_decide_eq_true hj) (pri_of p n.1 hp) (pri_of q n.2.1 hq) (priS_of c n.2.2.1 hc) n.2.2.2.2.1 n.2.2.2.2.2
theorem priS_of : ∀ (c : Tm) {i : ℕ}, c.Nf → prT i c = true → PriS i c.val
  | .z, i, _, _ => by rw [vz]; exact .zero i
  | .at a r, i, n, h => by
    rw [prT,Bool.and_eq_true] at h
    have q := PriS.add (pri_of a n.1 h.1) (epsilon_pos 0) (priS_of r n.2.1 h.2)
    rw [add_zero,a.val_eps] at q
    rw [Tm.val]; exact q
  | .pw (.at w f) r, i, n, h => by
    rw [prT,Bool.and_eq_true,Bool.and_eq_true] at h
    have q := PriS.add (pri_of w n.1.1 h.1.1) ((small_iff n.1.2.1).mp h.1.2) (priS_of r n.2.1 h.2)
    rw [Tm.val,Tm.val]; exact q
  | .pw .z r, _, _, h => by rw [prT] at h; cases h; simp
  | .pw (.pw _ _) r, _, _, h => by rw [prT] at h; cases h; simp
end

/-- A term for a small ordinal. -/
theorem small_term (h : x < ε₀) : ∃ f : Tm, f.Nf ∧ f.val = x := by
  obtain ⟨t,n,_,e⟩ := ordW_ranks.mp (rankW_small h)
  exact ⟨t,n,e⟩

mutual
theorem Pri.term : ∀ {i : ℕ} {x : O}, Pri i x → ∃ a : At, a.Nf ∧ prA i a = true ∧ a.val = x
  | i, _, .seed _ => ⟨.sd,sd_nf,by rw [prA],by rw [At.val]⟩
  | i, _, .point (j:=j) h hp hq hc lq lc => by
    obtain ⟨p,np,kp,rfl⟩ := hp.term
    obtain ⟨q,nq,kq,rfl⟩ := hq.term
    obtain ⟨c,nc,kc,rfl⟩ := hc.term
    exact ⟨.mv j p q c,⟨np,nq,nc,pr_ge np kp,lq,lc⟩,by rw [prA,kp,kq,kc,decide_eq_true h]; rfl,by rw [At.val]⟩
theorem PriS.term : ∀ {i : ℕ} {x : O}, PriS i x → ∃ c : Tm, c.Nf ∧ prT i c = true ∧ c.val = x
  | i, _, .zero _ => ⟨.z,nz_z,by rw [prT],vz⟩
  | i, _, .add hw hf hc => by
    obtain ⟨w,nw,kw,rfl⟩ := hw.term
    obtain ⟨d,nd,kd,rfl⟩ := hc.term
    obtain ⟨f,nf,rfl⟩ := small_term hf
    obtain ⟨u,v⟩ := add_spec (nf_atom nw) nf
    obtain ⟨u',v'⟩ := place_spec u nd
    exact ⟨_,u',pr_place nw (pr_ge nw kw) nf hf kw kd,by rw [v',v,vat]⟩
end

/-- **The two readings of printable agree.** -/
theorem pri_iff : Pri i x ↔ ∃ a : At, a.Nf ∧ prA i a = true ∧ a.val = x :=
  ⟨Pri.term,fun ⟨a,n,h,e⟩ => e ▸ pri_of a n h⟩

/-! ## The least set -/

/-- Finite sums of powers `ω^e` with `e` in `S`, below `ε₀` or from the seed on. -/
inductive Sums (S : O → Prop) : O → Prop
  | zero : Sums S 0
  | add {e c : O} (h : S e) (l : e < ε₀ ∨ coreBound ≤ e) (k : Sums S c) : Sums S ((ω:O)^e + c)

/-- The closing steps. -/
structure CloW (S : O → Prop) : Prop where
  zero : S 0
  om : S ω
  seed : S coreBound
  add : ∀ x y, S x → S y → S (x+y)
  pow : ∀ x y, S x → S y → S (x^y)
  index : ∀ c, Sums S c → S (ε_ c)
  point : ∀ (i : ℕ) (p q c : O), S p → S q → (ω:O)^p = p → (ω:O)^q = q → coreBound ≤ p → coreBound ≤ q → Sums S c → ω ≤ c →
    q < sectionAfter (stage εF i) p q c → c < sectionAfter (stage εF i) p q c → S (sectionAfter (stage εF i) p q c)
  first : ∀ (i : ℕ) (p q : O), Pri i p → Pri i q → q < sectionAfter (stage εF i) p q 0 → S (sectionAfter (stage εF i) p q 0)

theorem Sums.mem {S : O → Prop} (h : CloW S) (k : Sums S x) : S x := by
  induction k with
  | zero => exact h.zero
  | add a _ _ ih => exact h.add _ _ (h.pow _ _ h.om a) ih

theorem Sums.term (h : Sums RankW x) : ∃ c : Tm, c.Nf ∧ digT c = true ∧ c.val = x := by
  induction h with
  | zero => exact ⟨.z,nz_z,by rw [digT],vz⟩
  | add a l _ ih =>
    obtain ⟨d,nd,kd,rfl⟩ := ih
    obtain ⟨e,ne,ke,rfl⟩ := ordW_ranks.mp a
    obtain ⟨u,v⟩ := place_spec ne nd
    refine ⟨_,u,dig_place ne ?_ kd,v⟩
    rw [dgE,ke]
    rcases l with l|l
    · rw [(small_iff ne).mpr l]; rfl
    · rw [(large_iff ne).mpr l]; simp

theorem rankW_om : RankW ω := rankW_small om_e0
theorem rankW_at (n : a.Nf) (h : attA a = true) : RankW a.val := (rankW_eps a.val_eps).mpr ⟨a,n,h,rfl⟩

theorem rankW_sums (h : Sums RankW x) : RankW x := by
  induction h with
  | zero => exact rankW_small (epsilon_pos 0)
  | add a _ _ ih => exact (rankW_om.pow a).add ih

/-- **The ranks are closed under these steps.** -/
theorem rankW_clo : CloW RankW where
  zero := rankW_small (epsilon_pos 0)
  om := rankW_om
  seed := by
    have h := rankW_at sd_nf (by rw [attA])
    rwa [At.val] at h
  add _ _ := RankW.add
  pow _ _ := RankW.pow
  index c h := by
    obtain ⟨d,n,k,rfl⟩ := h.term
    by_cases f : ε_ d.val = d.val
    · rw [f]; exact rankW_sums h
    · have g := rankW_at (a:=.ix d) ⟨n,f⟩ (by rw [attA]; exact k)
      rwa [At.ix_fix] at g
  point i p q c hp hq ep eq lp lq hc om l m := by
    obtain ⟨p,np,kp,rfl⟩ := (rankW_eps ep).mp hp
    obtain ⟨q,nq,kq,rfl⟩ := (rankW_eps eq).mp hq
    obtain ⟨c,nc,kc,rfl⟩ := hc.term
    have ne : c ≠ .z := by rintro rfl; rw [vz] at om; exact absurd om (not_le.mpr omega0_pos)
    have w : cmpT c omT ≠ .lt := by rw [ne_eq,cmpT_lt nc om_spec.1,om_spec.2,not_lt]; exact om
    have g := rankW_at (a:=.mv i p q c) ⟨np,nq,nc,lp,l,m⟩ (by
      rw [attA,kp,kq,kc,(large_iff (nf_atom nq)).mpr (by rw [vat]; exact lq),if_neg ne]; simpa using w)
    rwa [At.val] at g
  first i p q hp hq l := by
    obtain ⟨p,np,kp,rfl⟩ := hp.term
    obtain ⟨q,nq,kq,rfl⟩ := hq.term
    have v : (At.mv i p q .z).val = sectionAfter (stage εF i) p.val q.val 0 := by rw [At.val,vz]
    have g := rankW_at (a:=.mv i p q .z) ⟨np,nq,nz_z,pr_ge np kp,by rw [vz]; exact l,by rw [← At.val]; exact At.val_pos _⟩ (by
      rw [attA,pr_att p np kp,pr_att q nq kq,(large_iff (nf_atom nq)).mpr (by rw [vat]; exact pr_ge nq kq),if_pos rfl,kp,kq,digT]; rfl)
    rwa [v] at g

mutual
theorem least_at {S : O → Prop} (h : CloW S) : ∀ a : At, a.Nf → attA a = true → S a.val
  | .sd, _, _ => by rw [At.val]; exact h.seed
  | .ix c, n, k => by
    rw [attA] at k
    rw [At.ix_fix]; exact h.index _ (least_sum h c n.1 k)
  | .mv i p q c, n, k => by
    rw [attA,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at k
    obtain ⟨⟨⟨kp,kq⟩,lq⟩,kc,w⟩ := k
    obtain ⟨np,nq,nc,lp,l,m⟩ := n
    rw [large_iff (nf_atom nq),vat] at lq
    split_ifs at w with z
    · subst z
      rw [Bool.and_eq_true] at w
      rw [vz] at l
      rw [At.val,vz]
      exact h.first i _ _ (pri_of p np w.1) (pri_of q nq w.2) l
    · have om : ω ≤ c.val := by
        have w : cmpT c omT ≠ .lt := by simpa using w
        rwa [ne_eq,cmpT_lt nc om_spec.1,om_spec.2,not_lt] at w
      rw [At.val]
      exact h.point i _ _ _ (least_at h p np kp) (least_at h q nq kq) p.val_eps q.val_eps lp lq (least_sum h c nc kc) om l m
theorem least_tm {S : O → Prop} (h : CloW S) : ∀ t : Tm, t.Nf → attT t = true → S t.val
  | .z, _, _ => by rw [vz]; exact h.zero
  | .pw e r, n, k => by
    rw [attT,Bool.and_eq_true] at k
    rw [Tm.val]; exact h.add _ _ (h.pow _ _ h.om (least_tm h e n.1 k.1)) (least_tm h r n.2.1 k.2)
  | .at a r, n, k => by
    rw [attT,Bool.and_eq_true] at k
    rw [Tm.val]; exact h.add _ _ (least_at h a n.1 k.1) (least_tm h r n.2.1 k.2)
theorem least_sum {S : O → Prop} (h : CloW S) : ∀ t : Tm, t.Nf → digT t = true → Sums S t.val
  | .z, _, _ => by rw [vz]; exact .zero
  | .pw e r, n, k => by
    rw [digT,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true] at k
    rw [Tm.val]
    exact .add (least_tm h e n.1 k.1.1) (k.1.2.imp (small_iff n.1).mp (large_iff n.1).mp) (least_sum h r n.2.1 k.2)
  | .at a r, n, k => by
    rw [digT,Bool.and_eq_true,Bool.and_eq_true] at k
    have l := k.1.2
    rw [large_iff (nf_atom n.1),vat] at l
    have q := Sums.add (least_at h a n.1 k.1.1) (.inr l) (least_sum h r n.2.1 k.2)
    rw [a.val_eps] at q
    rw [Tm.val]; exact q
end

/-- **The ranks of the class are the least set with these closing steps.** -/
theorem rankW_least : CloW RankW ∧ ∀ S : O → Prop, CloW S → ∀ x, RankW x → S x := by
  refine ⟨rankW_clo,fun S h x k => ?_⟩
  obtain ⟨t,n,b,rfl⟩ := ordW_ranks.mp k
  exact least_tm h t n b

/-! ## The condition on the digits is needed -/

/-- **The ranks are not closed under `x ↦ ε_x`**: `ε₀` is a rank, `ε_(ε₀)` is not. The digit `ε₀` lies between the two allowed ranges. -/
theorem not_eps_closed : RankW ε₀ ∧ ¬ RankW (ε_ (ε₀ : O)) := by
  have inj := epsilon_jump.normal.strictMono.injective
  have e0 : (ε₀:O) ≠ 0 := (epsilon_pos 0).ne'
  have nofix : ∀ y : O, ε_ y = y → y ≠ ε_ (ε₀ : O) := by
    intro y f q
    have h : y = ε₀ := inj (f.trans q)
    have g : (ε₀:O) = 0 := by rw [h] at f; exact inj f
    exact e0 g
  constructor
  · have h := rankW_clo.index 0 .zero
    exact h
  · intro h
    obtain ⟨a,n,k,e⟩ := (rankW_eps (eps_fix _)).mp h
    cases a with
    | sd => exact nofix _ At.sd_fix e
    | mv i p q c => exact nofix _ (At.mv_fix i p q c) e
    | ix c =>
      rw [At.ix_fix] at e
      have v : c.val = ε₀ := inj e
      have m : (At.ix .z).Nf := ix0_nf
      have q : c = .at (.ix .z) .z := Tm.inj _ _ n.1 (nf_atom m) (by rw [v,vat,At.ix_fix,vz])
      rw [attA,q,digT,Bool.and_eq_true,Bool.and_eq_true] at k
      have l := k.1.2
      rw [large_iff (nf_atom m),vat,At.ix_fix,vz] at l
      have w : (coreBound : O) = ε₀ := le_antisymm l e0_core
      have g : (ε₀:O) = 0 := inj (by rw [← w]; exact core_fixed.trans w)
      exact e0 g

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
