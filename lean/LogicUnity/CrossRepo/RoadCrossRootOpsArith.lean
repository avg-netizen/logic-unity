import LogicUnity.CrossRepo.RoadCrossRootOpsCanon

/-!
# CROSS-ROOT: sum, product and power on the joint class

`plusZ`, `mulZ`, `powZ` take two tapes of `OrdZ` and write a tape. **For all pairs** the tape is valid and has the rank
`x+y`, `x*y`, `x^y` (`plusZ_rank`, `mulZ_rank`, `powZ_rank`). The sum is always in `OrdZ` (`plusZ_in`). The product and the power
are in `OrdZ` exactly if some tape of `OrdZ` has this rank (`mulZ_iff`, `powZ_iff`), and a run on terms decides this. In numbers:
* **`mul_rank_iff`**: `x*y` is a rank in `OrdZ` iff `x < powerLimit`, or each exponent `e` of `y` is finite or absorbs the leading
  exponent `a` of `x` (`a+e = e`).
* **`pow_rank_big`**: for `powerLimit ≤ x`, `x^y` is a rank in `OrdZ` iff `y = 0`, `y = 1`, or `y` is an attained epsilon number above `x`.
* `pow_rank_low`: for `x, y < powerLimit` it is always one. `square_out`: `x*x` is not, for `powerLimit ≤ x`.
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
variable {U V W P Q R P' Q' : Pat} {D E : Desc} {x y z a b : O} {n k : ℕ} {t s e r : Te Ix}

/-! ## Ranks of the class as ordinals -/

/-- `x` is the rank of a tape of `OrdZ`. -/
def RankIn (x : O) : Prop := ∃ P, OrdZ P ∧ HasRankRaw P x

theorem rankIn_term : RankIn x ↔ ∃ t : Te Ix, Nz t ∧ InZ t ∧ vl t = x := ordZ_ranks

theorem rankIn_low (h : x < powerLimit) : RankIn x := rankIn_term.mpr (low_term h)

theorem rankIn_dig (h : Dig x) : RankIn ((ω:O)^x) := by
  rcases h with h|⟨D,ok,h,n,rfl⟩
  · exact rankIn_low (powerLimit_omega h)
  · refine rankIn_term.mpr ⟨Te.pow (.ep ⟨D,ok⟩ (numT n)),(Te.pow_spec (nz_rank_add ⟨D,ok⟩ n)).1,?_,?_⟩
    · refine inz_cons.mpr ⟨.inr ⟨D,ok,h,n,?_⟩,trivial⟩
      rw [vl_ep,(numT_spec n).2]
    · rw [vl,(Te.pow_spec (nz_rank_add ⟨D,ok⟩ n)).2]
      change (ω:O)^vl (.ep ⟨D,ok⟩ (numT n)) = _
      rw [vl_ep,(numT_spec n).2]

/-- The leading exponent of a rank of the class satisfies `Dig`. -/
theorem RankIn.lead (h : RankIn x) (p : 0 < x) : ∃ a, Dig a ∧ (ω:O)^a ≤ x ∧ x < (ω:O)^(a+1) := by
  obtain ⟨t,n,i,rfl⟩ := rankIn_term.mp h
  obtain ⟨_,l,u⟩ := Te.lead_spec n p
  exact ⟨_,inz_lead i,l,u⟩

/-! ## Products -/

/-- The exponents of a term. -/
def exps : Te Ix → List (Te Ix)
  | .z => []
  | .pw e r => e :: exps r
  | .ep D r => .ep D .z :: exps r

theorem inz_exps : ∀ {t : Te Ix}, InZ t ↔ ∀ e ∈ exps t, Dig (vl e)
  | .z => by simp [exps,InZ]
  | .pw e r => by rw [exps,List.forall_mem_cons,InZ,inz_exps]
  | .ep D r => by rw [exps,List.forall_mem_cons,InZ,inz_exps,vl_atom]

/-- **When a sum of two exponents that occur occurs.** -/
theorem dig_add (ha : Dig a) (he : Dig b) : Dig (a+b) ↔ a < powerLimit ∨ b < ω ∨ a + b = b := by
  constructor
  · intro h
    by_contra c
    push Not at c
    obtain ⟨c1,c2,c3⟩ := c
    rcases ha with ha|⟨D,_,_,m,rfl⟩
    · exact absurd ha (not_lt.mpr c1)
    have up : D.rank + (m:O) < (ω:O)^(D.rank+1) := by
      rw [← D.rank_eps]
      exact (Ot.digit_lt ((natCast_lt_omega0 m).trans_le (by
        conv_lhs => rw [← opow_one ω]
        exact opow_le_opow_right omega0_pos le_add_self)) : _).trans_eq (by rw [D.rank_eps])
    have bl : b < (ω:O)^(D.rank+1) := by
      by_contra l
      exact c3 (Ordinal.add_of_omega0_opow_le up (not_lt.mp l))
    rcases h with h|⟨E,_,_,k,q⟩
    · exact absurd (lt_of_le_of_lt le_self_add h) (not_lt.mpr c1)
    have l : E.rank < (ω:O)^(D.rank+1) := by
      refine lt_of_le_of_lt ?_ (isPrincipal_add_omega0_opow _ up bl)
      change E.rank ≤ D.rank + m + b
      rw [q]; exact le_self_add
    rw [← E.rank_eps] at l
    have l := Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp l)
    have : D.rank + ω ≤ D.rank + k := calc
      D.rank + ω ≤ D.rank + (m + b) := add_le_add_right (c2.trans le_add_self) _
      _ = E.rank + k := by rw [← add_assoc,q]
      _ ≤ D.rank + k := add_le_add_left l _
    exact absurd ((add_le_add_iff_left _).mp this) (not_le.mpr (natCast_lt_omega0 k))
  · rintro (h|h|h)
    · rcases he with l|⟨E,ok,i,k,rfl⟩
      · exact .inl (powerLimit_add h l)
      · by_cases l : E.rank < powerLimit
        · exact .inl (powerLimit_add h (powerLimit_add l ((natCast_lt_omega0 k).trans (omega0_lt_epsilon _))))
        · refine .inr ⟨E,ok,i,k,?_⟩
          rw [← add_assoc,Ordinal.add_of_omega0_opow_le (h.trans_le ((not_lt.mp l).trans_eq E.rank_eps.symm)) E.rank_eps.le]
    · obtain ⟨k,rfl⟩ := lt_omega0.mp h
      clear he h
      induction k with
      | zero => rwa [Nat.cast_zero,add_zero]
      | succ k ih => rw [Nat.cast_succ,← add_assoc]; exact ih.succ
    · rwa [h]

theorem add_pow (f w : Te Ix) : Te.add (Te.pow f) w = Te.place f w := by
  unfold Te.pow Te.cons
  split
  · rfl
  · rfl

theorem lead_low (n : Nz t) (p : 0 < vl t) : vl (Te.lead t) < powerLimit ↔ vl t < powerLimit := by
  obtain ⟨_,l,u⟩ := Te.lead_spec n p
  constructor
  · intro h
    exact u.trans (powerLimit_omega (powerLimit_add h (one_lt_omega0.trans (omega0_lt_epsilon _))))
  · exact fun h => ((right_le_opow _ one_lt_omega0).trans l).trans_lt h

/-- One digit of a product with an infinite factor on the right. -/
theorem mulT_digit (n : Nz t) (p : 0 < vl t) (ne : Nz e) (z : e ≠ .z) {w : Te Ix} (nw : Nz w)
    (h : ∃ y, vl w = vl t * y ∧ y < (ω:O)^(vl e+1)) :
    InZ (Te.add (Te.mulPow t e) w) ↔ Dig (vl (Te.lead t) + vl e) ∧ InZ w := by
  obtain ⟨nl,_⟩ := Te.lead_spec n p
  obtain ⟨nf,vf⟩ := Te.add_spec nl ne
  have mp : Te.mulPow t e = Te.pow (Te.add (Te.lead t) e) := by unfold Te.mulPow; rw [if_neg z]
  have v := (Te.mulPow_spec n ne p).2
  rw [mp,(Te.pow_spec nf).2,vf] at v
  have b : vl w < (ω:O)^(Te.val Ix.pos (Te.add (Te.lead t) e)+1) := by
    obtain ⟨y,h,l⟩ := h
    rw [opow_add_one] at l
    obtain ⟨c,hc,l⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp l
    rw [h,vf,opow_add_one,v,mul_assoc]
    refine lt_of_lt_of_le ((mul_lt_mul_iff_right₀ p).mpr l) ?_
    exact mul_le_mul_right (mul_le_mul_right hc.le _) _
  have q : Te.place (Te.add (Te.lead t) e) w = Te.cons (Te.add (Te.lead t) e) w :=
    Te.val_inj (Te.place_spec nf nw).1 (Te.nf_cons nf nw b) (by rw [(Te.place_spec nf nw).2,Te.val_cons])
  rw [mp,add_pow,q,inz_cons,vl,vf]

theorem mulGo_inz (n : Nz t) (i : InZ t) (p : 0 < vl t) : ∀ {s : Te Ix}, Nz s →
    (InZ (Te.mulGo t s) ↔ ∀ e ∈ exps s, Dig (vl (Te.lead t) + vl e))
  | .z, _ => by simp [Te.mulGo,exps,InZ]
  | .ep D r, k => by
    obtain ⟨a,b⟩ := Te.mulGo_spec n p k.1
    rw [Te.mulGo,exps,List.forall_mem_cons,← mulGo_inz n i p k.1]
    refine mulT_digit n p (atom_nz D) (by rintro h; cases h) a ⟨_,b,?_⟩
    have := k.2
    rwa [D.rank_eq,← vl_atom D] at this
  | .pw e r, k => by
    obtain ⟨a,b⟩ := Te.mulGo_spec n p k.2.1
    rw [Te.mulGo,exps,List.forall_mem_cons,← mulGo_inz n i p k.2.1]
    by_cases z : e = .z
    · subst z
      have l0 : Dig (vl (Te.lead t) + vl .z) := by
        change Dig (_ + 0)
        rw [add_zero]; exact inz_lead i
      have small : ∀ d ∈ exps r, Dig (vl (Te.lead t) + vl d) := by
        have key : ∀ {u : Te Ix}, vl u < ω → ∀ d ∈ exps u, vl d = 0 := by
          have one : ∀ {c : O}, (ω:O)^c < ω → c = 0 := by
            intro c h
            conv_rhs at h => rw [← opow_one ω]
            exact Order.lt_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp h)
          intro u
          induction u with
          | z => intro _ d m; cases m
          | pw e r _ ih =>
            intro h d m
            rcases List.mem_cons.mp m with rfl|m
            · exact one (lt_of_le_of_lt le_self_add h)
            · exact ih (lt_of_le_of_lt le_add_self h) d m
          | ep D r ih =>
            intro h d m
            rw [vl_ep] at h
            have : ω ≤ D.d.rank := by rw [← D.rank_eq]; exact (omega0_lt_epsilon _).le
            exact absurd (lt_of_le_of_lt (this.trans le_self_add) h) (lt_irrefl _)
        have lr : vl r < ω := by
          have := k.2.2.1
          rwa [show Te.val Ix.pos (.z : Te Ix) = 0 from rfl,zero_add,opow_one] at this
        intro d m
        rw [key lr d m,add_zero]; exact inz_lead i
      have m0 : Te.mulPow t .z = t := by unfold Te.mulPow; rw [if_pos rfl]
      rw [m0]
      have w := (mulGo_inz n i p k.2.1).mpr small
      exact iff_of_true (inz_add i w) ⟨l0,w⟩
    · exact mulT_digit n p k.1 z a ⟨_,b,k.2.2.1⟩

/-- **When the product of two terms occurs.** -/
theorem mulT_inz (n : Nz t) (i : InZ t) (m : Nz s) (j : InZ s) : InZ (Te.mulT t s) ↔
    vl t < powerLimit ∨ ∀ e ∈ exps s, vl e < ω ∨ vl (Te.lead t) + vl e = vl e := by
  unfold Te.mulT
  split_ifs with z
  · subst z; exact iff_of_true trivial (.inl (epsilon_pos _))
  have p : 0 < vl t := pos_iff_ne_zero.mpr fun e => z (Te.val_eq_zero e)
  rw [mulGo_inz n i p m,← lead_low n p]
  have q : ∀ e ∈ exps s, (Dig (vl (Te.lead t) + vl e) ↔
      vl (Te.lead t) < powerLimit ∨ vl e < ω ∨ vl (Te.lead t) + vl e = vl e) :=
    fun e h => dig_add (inz_lead i) (inz_exps.mp j e h)
  constructor
  · intro h
    by_cases c : vl (Te.lead t) < powerLimit
    · exact .inl c
    · exact .inr fun e he => ((q e he).mp (h e he)).resolve_left c
  · rintro (h|h) e he
    · exact (q e he).mpr (.inl h)
    · exact (q e he).mpr (.inr (h e he))

/-! ## The programs on tapes -/

/-- **Sum, product and power of two tapes of `OrdZ`.** -/
def plusZ (P : Pat) (p : OrdZ P) (Q : Pat) (q : OrdZ Q) : Pat := tapeZ (Te.add (termZ P p) (termZ Q q))
def mulZ (P : Pat) (p : OrdZ P) (Q : Pat) (q : OrdZ Q) : Pat := tapeZ (Te.mulT (termZ P p) (termZ Q q))
def powZ (P : Pat) (p : OrdZ P) (Q : Pat) (q : OrdZ Q) : Pat := tapeZ (Te.opowT (termZ P p) (termZ Q q))

/-- **The sum**: valid, with rank `x+y`, and in `OrdZ`. -/
theorem plusZ_rank (p : OrdZ P) (q : OrdZ Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    Valid (plusZ P p Q q) ∧ HasRankRaw (plusZ P p Q q) (x+y) := by
  obtain ⟨a,b⟩ := termZ_spec p
  obtain ⟨c,d⟩ := termZ_spec q
  have t := tapeZ_rank (Te.add (termZ P p) (termZ Q q))
  rw [vl,(Te.add_spec a c).2] at t
  rw [hasRankRaw_unique hx b.2,hasRankRaw_unique hy d.2]
  exact t

theorem plusZ_in (p : OrdZ P) (q : OrdZ Q) : OrdZ (plusZ P p Q q) := by
  obtain ⟨a,b,_⟩ := termZ_spec p
  obtain ⟨c,d,_⟩ := termZ_spec q
  exact tapeZ_in (Te.add_spec a c).1 (inz_add b d)

/-- **The product**: valid, with rank `x*y`, for every pair. -/
theorem mulZ_rank (p : OrdZ P) (q : OrdZ Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    Valid (mulZ P p Q q) ∧ HasRankRaw (mulZ P p Q q) (x*y) := by
  obtain ⟨a,b⟩ := termZ_spec p
  obtain ⟨c,d⟩ := termZ_spec q
  have t := tapeZ_rank (Te.mulT (termZ P p) (termZ Q q))
  rw [vl,(Te.mulT_spec a c).2] at t
  rw [hasRankRaw_unique hx b.2,hasRankRaw_unique hy d.2]
  exact t

/-- **The power**: valid, with rank `x^y`, for every pair. -/
theorem powZ_rank (p : OrdZ P) (q : OrdZ Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    Valid (powZ P p Q q) ∧ HasRankRaw (powZ P p Q q) (x^y) := by
  obtain ⟨a,b⟩ := termZ_spec p
  obtain ⟨c,d⟩ := termZ_spec q
  have t := tapeZ_rank (Te.opowT (termZ P p) (termZ Q q))
  rw [vl,(Te.opowT_spec a c).2] at t
  rw [hasRankRaw_unique hx b.2,hasRankRaw_unique hy d.2]
  exact t

theorem tape_rankIn (n : Nz t) (h : HasRankRaw (tapeZ t) x) :
    (OrdZ (tapeZ t) ↔ RankIn x) ∧ (OrdZ (tapeZ t) ↔ inzB t = true) := by
  obtain rfl := hasRankRaw_unique h (tapeZ_rank t).2
  rw [tapeZ_iff n,inzB_iff n]
  exact ⟨inz_iff n,Iff.rfl⟩

/-- **The product lies in `OrdZ` exactly if `x*y` is a rank there**; `inzB` decides this. -/
theorem mulZ_iff (p : OrdZ P) (q : OrdZ Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    (OrdZ (mulZ P p Q q) ↔ RankIn (x*y)) ∧
      (OrdZ (mulZ P p Q q) ↔ inzB (Te.mulT (termZ P p) (termZ Q q)) = true) :=
  tape_rankIn (Te.mulT_spec (termZ_spec p).1 (termZ_spec q).1).1 (mulZ_rank p q hx hy).2

/-- **The power lies in `OrdZ` exactly if `x^y` is a rank there**; `inzB` decides this. -/
theorem powZ_iff (p : OrdZ P) (q : OrdZ Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    (OrdZ (powZ P p Q q) ↔ RankIn (x^y)) ∧
      (OrdZ (powZ P p Q q) ↔ inzB (Te.opowT (termZ P p) (termZ Q q)) = true) :=
  tape_rankIn (Te.opowT_spec (termZ_spec p).1 (termZ_spec q).1).1 (powZ_rank p q hx hy).2

/-- The results depend only on the canonical tapes, and are canonical where they lie in `OrdZ`. -/
theorem ops_canon (p : OrdZ P) (q : OrdZ Q) :
    (∀ h, canonZ (plusZ P p Q q) h = plusZ P p Q q) ∧ (∀ h, canonZ (mulZ P p Q q) h = mulZ P p Q q) ∧
      (∀ h, canonZ (powZ P p Q q) h = powZ P p Q q) := by
  have a := (termZ_spec p).1
  have b := (termZ_spec q).1
  exact ⟨canonZ_tape (Te.add_spec a b).1,canonZ_tape (Te.mulT_spec a b).1,canonZ_tape (Te.opowT_spec a b).1⟩

/-! ## Which products and powers are ranks of the class -/

/-- **The products**, for the ranks of two tapes of `OrdZ`. The exponents are those of the normal term of `Q`. -/
theorem mul_rank_iff (p : OrdZ P) (q : OrdZ Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) : RankIn (x*y) ↔
    x < powerLimit ∨ ∀ e ∈ exps (termZ Q q), vl e < ω ∨ vl (Te.lead (termZ P p)) + vl e = vl e := by
  obtain ⟨a,b,c⟩ := termZ_spec p
  obtain ⟨a',b',_⟩ := termZ_spec q
  have h := mulT_inz a b a' b'
  rw [← hasRankRaw_unique hx c] at h
  rw [← h,← (mulZ_iff p q hx hy).1]
  exact tapeZ_iff (Te.mulT_spec a a').1

theorem mul_rank_low (h : RankIn x) (k : RankIn y) (l : x < powerLimit) : RankIn (x*y) := by
  obtain ⟨P,p,hx⟩ := h
  obtain ⟨Q,q,hy⟩ := k
  exact (mul_rank_iff p q hx hy).mpr (.inl l)

/-- With `y` below `ω^ω` the product is always a rank of the class. -/
theorem mul_rank_fin (h : RankIn x) (l : y < (ω:O)^(ω:O)) : RankIn (x*y) := by
  have k : RankIn y := rankIn_low (l.trans_le base_step.normal.strictMono.le_apply)
  obtain ⟨P,p,hx⟩ := h
  obtain ⟨Q,q,hy⟩ := k
  refine (mul_rank_iff p q hx hy).mpr (.inr ?_)
  have key : ∀ {u : Te Ix}, vl u < (ω:O)^(ω:O) → ∀ d ∈ exps u, vl d < ω := by
    intro u
    induction u with
    | z => intro _ d m; cases m
    | pw e r _ ih =>
      intro h d m
      rcases List.mem_cons.mp m with rfl|m
      · exact (opow_lt_opow_iff_right one_lt_omega0).mp (lt_of_le_of_lt le_self_add h)
      · exact ih (lt_of_le_of_lt le_add_self h) d m
    | ep D r ih =>
      intro h d m
      rw [vl_ep] at h
      rcases List.mem_cons.mp m with rfl|m
      · rw [vl_atom]
        refine (opow_lt_opow_iff_right one_lt_omega0).mp ?_
        rw [D.d.rank_eps]; exact lt_of_le_of_lt le_self_add h
      · exact ih (lt_of_le_of_lt le_add_self h) d m
  intro e m
  refine .inl (key ?_ e m)
  rwa [← hasRankRaw_unique hy (termZ_spec q).2.2]

theorem opow_low (h : x < powerLimit) (k : y < powerLimit) : x^y < powerLimit := by
  calc x^y ≤ ((ω:O)^x)^y := opow_le_opow_left _ (right_le_opow _ one_lt_omega0)
    _ = (ω:O)^(x*y) := (opow_mul _ _ _).symm
    _ < powerLimit := powerLimit_omega (powerLimit_mul h k)

/-- **Powers of ranks below `powerLimit`.** -/
theorem pow_rank_low (h : x < powerLimit) (k : y < powerLimit) : RankIn (x^y) := rankIn_low (opow_low h k)

theorem eps_mul (p : 0 < a) (h : a < D.rank) : a * D.rank = D.rank := by
  have e : (ω:O)^((ω:O)^D.rank) = D.rank := by rw [D.rank_eps,D.rank_eps]
  have := Ordinal.mul_omega0_opow_opow p (b:=D.rank) (by rwa [e])
  rwa [e] at this

/-- **Powers with a large base**: `x^y` is a rank of the class only for `y = 0`, `y = 1` and the attained epsilon numbers above `x`. -/
theorem pow_rank_big (h : RankIn x) (l : powerLimit ≤ x) :
    RankIn (x^y) ↔ y = 0 ∨ y = 1 ∨ ∃ D : Desc, D.Ok ∧ Att D ∧ y = D.rank ∧ x < y := by
  have px : 0 < x := (epsilon_pos _).trans_le l
  obtain ⟨a,da,lo,hi⟩ := h.lead px
  have la : powerLimit ≤ a := by
    by_contra c
    exact absurd l (not_le.mpr (hi.trans (powerLimit_omega
      (powerLimit_add (not_le.mp c) (one_lt_omega0.trans (omega0_lt_epsilon _))))))
  have wa : ω ≤ a := (omega0_lt_epsilon _).le.trans la
  have pa : 0 < a := omega0_pos.trans_le wa
  constructor
  · intro r
    by_cases y0 : y = 0
    · exact .inl y0
    by_cases y1 : y = 1
    · exact .inr (.inl y1)
    refine .inr (.inr ?_)
    have two : 2 ≤ y := by
      have : 1 < y := lt_of_le_of_ne (Order.one_le_iff_ne_zero.mpr y0) (Ne.symm y1)
      have := Order.add_one_le_of_lt this
      rwa [one_add_one_eq_two] at this
    obtain ⟨c,dc,lc,hc⟩ := r.lead (opow_pos _ px)
    have g1 : a*y ≤ c := by
      have : (ω:O)^(a*y) < (ω:O)^(c+1) := by
        rw [opow_mul]; exact (opow_le_opow_left _ lo).trans_lt hc
      exact Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp this)
    have g2 : c ≤ (a+1)*y := by
      have : (ω:O)^c ≤ (ω:O)^((a+1)*y) := by
        rw [opow_mul]; exact lc.trans (opow_le_opow_left _ hi.le)
      exact (opow_le_opow_iff_right one_lt_omega0).mp this
    rcases dc with dc|⟨D,ok,i,n,rfl⟩
    · exact absurd dc (not_lt.mpr (la.trans ((Ordinal.le_mul_left a (zero_lt_one.trans_le (one_le_two.trans two))).trans g1)))
    have aD : a < D.rank := by
      by_contra c
      have c := not_lt.mp c
      have : D.rank + ω ≤ D.rank + n := calc
        D.rank + ω ≤ a + a := add_le_add c wa
        _ = a*2 := by rw [← one_add_one_eq_two,mul_add,mul_one]
        _ ≤ a*y := mul_le_mul_right two _
        _ ≤ _ := g1
      exact absurd ((add_le_add_iff_left _).mp this) (not_le.mpr (natCast_lt_omega0 n))
    have a1 : a+1 < D.rank := (rank_limit D).add_one_lt aD
    have yD : D.rank ≤ y := by
      by_contra c
      have e : (ω:O)^((ω:O)^D.rank) = D.rank := by rw [D.rank_eps,D.rank_eps]
      have q := isPrincipal_mul_omega0_opow_opow D.rank (by rwa [e] : a+1 < _) (by rw [e]; exact not_le.mp c)
      rw [e] at q
      exact absurd (le_self_add.trans g2) (not_le.mpr q)
    obtain ⟨m,rfl⟩ : ∃ m, D.rank + m = y := ⟨y - D.rank,Ordinal.add_sub_cancel_of_le yD⟩
    rw [mul_add,eps_mul pa aD,add_le_add_iff_left] at g1
    have m0 : m = 0 := by
      by_contra c
      exact absurd ((wa.trans (Ordinal.le_mul_left a (pos_iff_ne_zero.mpr c))).trans g1) (not_le.mpr (natCast_lt_omega0 n))
    subst m0
    refine ⟨D,ok,i,add_zero _,?_⟩
    rw [add_zero]
    refine hi.trans ?_
    rw [← D.rank_eps]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr a1
  · rintro (rfl|rfl|⟨D,ok,i,rfl,l⟩)
    · rw [opow_zero]
      exact rankIn_low (one_lt_omega0.trans (omega0_lt_epsilon _))
    · rwa [opow_one]
    · have aD : a < D.rank := ((right_le_opow _ one_lt_omega0).trans lo).trans_lt l
      have q := Te.opow_lead lo hi pa (px.trans l)
      rw [D.rank_eps,eps_mul pa aD,D.rank_eps] at q
      rw [q]
      have := rankIn_dig ((dig_rank ok).mpr i)
      rwa [D.rank_eps] at this

/-- **The square of a rank from `powerLimit` on is not a rank of the class.** -/
theorem square_out (h : RankIn x) (l : powerLimit ≤ x) : ¬ RankIn (x*x) := by
  intro r
  have e : x*x = x^(2:O) := by rw [← one_add_one_eq_two,opow_add,opow_one]
  have w : ω < x := (omega0_lt_epsilon _).trans_le l
  rw [e] at r
  rcases (pow_rank_big h l).mp r with h|h|⟨D,_,_,_,h⟩
  · exact two_ne_zero h
  · exact absurd h (by norm_num)
  · exact absurd (h.trans (by exact_mod_cast natCast_lt_omega0 2)) (not_lt.mpr w.le)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.mul_rank_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.pow_rank_big
