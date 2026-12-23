import LogicUnity.CrossRepo.RoadCrossRootBasesCopy
import LogicUnity.CrossRepo.RoadCrossRootOpsNoteRun
import LogicUnity.CrossRepo.RoadCrossRootOpsFundEx

/-!
# Runs with `k+1` copies: lists, orders, Hardy functions, tapes

* `chain_fast`, `chainA_fast`: for lists the greatest value lies between the values of `F` one after the other from `k` and from `k+1`.
* **`order_only`**: among all orders of the names only the increasing one gives the greatest value. `order_strict`, `orderA_strict`: two names.
* **`copy_hardy`**: below `ε₀`, every play ends at most at `H_s(k)`, `s` the natural sum of the `ω^u`; under convention B before `H_s(k+1)`.
* **`tapes_greatest`**, **`tape_greatest`**: the same on tapes of the chain cones.
* `copies_omega`, `omega_zero`, `order_ex`: values at rank `ω`.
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
open Order (IsSuccLimit)
open Function (iterate_succ_apply iterate_succ_apply')
open CNam

variable {u v w x y a b p : CNam} {i j k m n : ℕ} {s t : Multiset CNam} {P Q : Pat} {f : CNam → ℕ → ℕ}

/-! ## Against `F` at the names and `H` at the natural sum of the powers -/

/-- **Lists, convention A**: between the values of `F` one after the other from `k` and from `k+1`. -/
theorem chain_fast : ∀ (l : List CNam) (k : ℕ), chainV fast l k ≤ chainV hyd l k ∧ chainV hyd l k < chainV fast l (k+1)
  | [],k => ⟨le_rfl,Nat.lt_succ_self k⟩
  | u::l,k => by
    have m : ∀ (l : List CNam) {a b : ℕ}, a ≤ b → chainV fast l a ≤ chainV fast l b := fun l => by
      induction l with
      | nil => exact fun h => h
      | cons u l ih => exact fun h => ih ((fast_strict u).monotone h)
    exact ⟨(m l (hyd_between u k).1).trans (chain_fast l _).1,(chain_fast l _).2.trans_le (m l (hyd_between u k).2)⟩
/-- **Lists, convention B**: the same bounds. -/
theorem chainA_fast : ∀ (l : List CNam) (k : ℕ), chainV fast l k ≤ chainV hydA l k ∧ chainV hydA l k < chainV fast l (k+1)
  | [],k => ⟨le_rfl,Nat.lt_succ_self k⟩
  | u::l,k => by
    have m : ∀ (l : List CNam) {a b : ℕ}, a ≤ b → chainV fast l a ≤ chainV fast l b := fun l => by
      induction l with
      | nil => exact fun h => h
      | cons u l ih => exact fun h => ih ((fast_strict u).monotone h)
    exact ⟨(m l (hydA_between u k).1).trans (chainA_fast l _).1,(chainA_fast l _).2.trans_le (m l (hydA_between u k).2)⟩
/-- **No other order of the names gives more**, for both conventions. -/
theorem order_best {l l' : List CNam} (h : l'.Pairwise (· ≤ ·)) (e : l.Perm l') (k : ℕ) : chainV hyd l k ≤ chainV hyd l' k ∧ chainV hydA l k ≤ chainV hydA l' k :=
  ⟨copy_le (run_play l k) h (Multiset.coe_eq_coe.mpr e),all_le (all_play l k) h (Multiset.coe_eq_coe.mpr e)⟩

/-! ## Two names: the wrong order is strictly worse -/

namespace GoodV
variable (g : GoodV f)
include g
theorem strictL : ∀ (l : List CNam) {a b : ℕ}, a < b → chainV f l a < chainV f l b
  | [],_,_,h => h
  | u::l,_,_,h => strictL l (g.strict u h)
theorem order_copies (K : ℕ) (kK : k < K) (hx : Down (K+1) w x) (ha : Down (K+1) w a) : f a ((f x)^[k+1] (k+1)) < (f w)^[K+1] (K+1) := by
  have e : f a ((f x)^[k+1] (k+1)) = chainV f (List.replicate (k+1) x++[a]) (k+1) := by rw [chainV_append,chainV_rep]; rfl
  rw [e]
  refine (g.strictL _ (Nat.succ_lt_succ kK)).trans_le ((g.swallow (w:=w) _ le_rfl fun t m => ?_).trans ?_)
  · rcases List.mem_append.mp m with m|m
    · rw [List.eq_of_mem_replicate m]; exact hx
    · rw [List.mem_singleton.mp m]; exact ha
  · rw [List.length_append,List.length_replicate,List.length_singleton]
    obtain ⟨r,hr⟩ : ∃ r, K+1 = r+(k+1+1) := ⟨K-k-1,by omega⟩
    have : ∀ c, (f w)^[k+1+1] c ≤ (f w)^[r+(k+1+1)] c := fun c => by
      rw [Function.iterate_add_apply (f w) r (k+1+1)]; exact (Nat.le_add_right _ r).trans (iter_ge (g.grow w) r _)
    exact (this _).trans (by rw [← hr])
end GoodV
/-- **The larger of two names first is strictly worse**, convention B, for every counter. -/
theorem orderA_strict (h : a < b) (k : ℕ) : hydA a (hydA b k) < hydA b (hydA a k) := by
  have g := good_hydA
  have z : b ≠ 0 := fun e => absurd (e ▸ h) (not_lt.mpr (zero_le' _))
  have kK := lt_hydA a k
  rw [hydA_call z k,hydA_call z (hydA a k)]
  exact g.order_copies _ kK ((down_inner (step_up z kK.le) (fs_lt z k)).mono (Nat.le_succ _))
    ((down_inner (down_norm h.le ((g.rows a k).trans (Nat.le_succ _))) h).mono (Nat.le_succ _))
/-- **The larger of two names first is strictly worse**, convention A, for every counter. -/
theorem order_strict (h : a < b) (k : ℕ) : hyd a (hyd b k) < hyd b (hyd a k) := by
  have g := good_hyd
  have kK := lt_hyd a k
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    have d := down_norm h.le ((g.rows a k).trans (Nat.le_succ _))
    cases c : b.kindC with
    | zero => rw [zero_iff.mp c] at h; exact absurd h (not_lt.mpr (zero_le' _))
    | succ =>
      obtain ⟨w,rfl⟩ := succ_iff.mp c
      rw [hyd_succ,hyd_succ]
      have := down_inner d h
      rw [fs_succ] at this
      exact g.order_copies _ kK .refl (this.mono (Nat.le_succ _))
    | limit =>
      have z := (limit_iff.mp c).1
      rw [hyd_limit c k]
      rcases lt_or_ge a (fs b k) with l|l
      · exact (ih _ (fs_lt z k) l).trans_le (g.down (step_up z kK.le))
      · have a1 : hyd a (hyd (fs b k) k) ≤ hyd a (hyd a k) := (hyd_strict a).monotone (g.down (down_fs l h k))
        refine a1.trans_lt (lt_of_lt_of_le ?_ (g.down (down_norm_next h (g.rows a k))))
        rw [hyd_succ,iterate_succ_apply]
        exact (hyd_strict a (Nat.lt_succ_self _)).trans_le ((Nat.le_add_right _ _).trans (iter_ge (lt_hyd a) _ _))

theorem sorted_or (l : List CNam) : l.Pairwise (· ≤ ·) ∨ ∃ A b a B, l = A++b::a::B ∧ a < b := by
  induction l with
  | nil => exact .inl .nil
  | cons x l ih =>
    rcases ih with h|⟨A,b,a,B,rfl,h⟩
    · cases l with
      | nil => exact .inl (List.pairwise_singleton _ _)
      | cons y l =>
        rcases le_or_gt x y with q|q
        · refine .inl (List.pairwise_cons.mpr ⟨fun t m => ?_,h⟩)
          rcases List.mem_cons.mp m with rfl|m
          exacts [q,q.trans ((List.pairwise_cons.mp h).1 t m)]
        · exact .inr ⟨[],x,y,l,rfl,q⟩
    · exact .inr ⟨x::A,b,a,B,rfl,h⟩
/-- **Among all orders of the names only the increasing one gives the greatest value**, for both conventions. -/
theorem order_only {l l' : List CNam} (h : l'.Pairwise (· ≤ ·)) (e : l.Perm l') (k : ℕ) (q : chainV hyd l k = chainV hyd l' k ∨ chainV hydA l k = chainV hydA l' k) : l = l' := by
  rcases sorted_or l with s|⟨A,b,a,B,rfl,ab⟩
  · exact e.eq_of_pairwise (fun _ _ _ _ => le_antisymm) s h
  · exfalso
    have e' : (A++a::b::B).Perm l' := ((List.Perm.swap b a B).append_left A).trans e
    obtain ⟨m1,m2⟩ := order_best h e' k
    rcases q with q|q
    · rw [← q,chainV_append,chainV_append] at m1
      exact absurd m1 (not_le.mpr (good_hyd.strictL B (order_strict ab _)))
    · rw [← q,chainV_append,chainV_append] at m2
      exact absurd m2 (not_le.mpr (good_hydA.strictL B (orderA_strict ab _)))

/-- **`hyd` at `u` is at most the Hardy function at `ω^u`**, below `ε₀`, at the same counter. -/
theorem hyd_le_hardy (h : u.ord < ε₀) (hp : p.ord = ω^u.ord) (n : ℕ) : hyd u n ≤ hardy p n := by
  induction u using WellFoundedLT.induction generalizing p n with
  | ind u ih =>
    cases k : u.kindC with
    | zero =>
      obtain rfl := zero_iff.mp k
      obtain rfl : p = 1 := ord_inj (by rw [hp,ord_zero,opow_zero,ord_one])
      rw [hyd_zero,hardy_one]
    | succ =>
      obtain ⟨v,rfl⟩ := succ_iff.mp k
      have a : v < v+1 := lt_succ.mpr le_rfl
      obtain ⟨g,hg⟩ := ord_onto (x:=ω^v.ord) ((opow_le_opow_right omega0_pos (le_ord.mp a.le)).trans_lt (hp ▸ p.ord_lt))
      have ig : Indec g := indec_pow.mpr ⟨_,hg⟩
      obtain rfl : p = g.mulW := ord_inj (by rw [ord_mulW,hp,hg,ord_add,ord_one,opow_add_one])
      have i := ih v a ((lt_ord.mp a).trans h) hg
      have gr : ∀ n, n < hardy g n := fun n => (lt_hyd v n).trans_le (i n)
      rw [hyd_succ,hardy_mulW ig]
      have two : n+2 ≤ 2^(n+1) := by have : n+1 < 2^(n+1) := Nat.lt_two_pow_self; omega
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le two
      rw [hr,Nat.add_comm (n+2) r,Function.iterate_add_apply (hardy g) r (n+2) n]
      refine (iter_le i (hardy_strict g).monotone (n+1) (Nat.succ_le_of_lt (gr n))).trans ?_
      rw [← iterate_succ_apply]
      exact (Nat.le_add_right _ _).trans (iter_ge gr r _)
    | limit =>
      have l := (u.kindC_spec _).mp k
      have lp : p.kindC = .limit := (p.kindC_spec _).mpr (by change IsSuccLimit p.ord; rw [hp]; exact pow_lim (lim_ne l))
      have q : S0 u.ord n < u.ord := sys0.lt h l _
      obtain ⟨v,hv⟩ := ord_onto (q.trans u.ord_lt)
      have vu : v < u := lt_ord.mpr (by rw [hv]; exact q)
      have i := ih v vu ((lt_ord.mp vu).trans h) (p:=fs p n) (by rw [fs_pow_lim h l hp,hv]) n
      rw [hardy_limit lp,hyd_limit k]
      exact le_trans (good_hyd.down (down_entry h l (fs_mathlib h k n) hv (Nat.add_le_add_left (shift_le_late _) _) n)) i

/-- `ps` are names of the powers `ω^u` for the names `u` of `l`, all below `ε₀`. -/
abbrev PowsL (l ps : List CNam) : Prop := List.Forall₂ (fun u p => u.ord < ε₀ ∧ p.ord = ω^u.ord) l ps
/-- **Lists, convention A: at most `H` at the natural sum of the powers, at the same counter.** -/
theorem chain_hardy {l ps : List CNam} (h : PowsL l ps) : ∀ k, chainV hyd l k ≤ hardy (nsumL ps) k := by
  induction h with
  | nil => intro k; rw [nsumL,List.foldr_nil,hardy_zero]; rfl
  | @cons u p l ps h _ ih =>
    intro k
    rw [chainV_cons,nsumL,List.foldr_cons,← nsumL]
    exact ((ih _).trans ((hardy_strict _).monotone (hyd_le_hardy h.1 h.2 k))).trans (left_le p _ k)
/-- **Lists, convention B: below `H` at the natural sum of the powers, at the next counter.** -/
theorem chainA_hardy {l ps : List CNam} (h : PowsL l ps) : ∀ k, chainV hydA l k < hardy (nsumL ps) (k+1) := by
  induction h with
  | nil => intro k; rw [nsumL,List.foldr_nil,hardy_zero]; exact Nat.lt_succ_self k
  | @cons u p l ps h _ ih =>
    intro k
    rw [chainV_cons,nsumL,List.foldr_cons,← nsumL]
    exact ((ih _).trans_le ((hardy_strict _).monotone ((Nat.succ_le_of_lt (hydA_between u k).2).trans (fast_le_hardy0 h.1 h.2 _)))).trans_le (left_le p _ _)
/-- **Every strategy with `k+1` copies against the counter without copies**: below `ε₀` a play from the names of `l` ends at most at `H_s(k)`, and under convention B before `H_s(k+1)`; `s` is the natural sum of the `ω^u`. -/
theorem copy_hardy {l ps : List CNam} (h : PowsL l ps) (k : ℕ) :
    (∀ n, PlayH (l : Multiset CNam) k n → n ≤ hardy (nsumL ps) k) ∧ ∀ n, PlayA (l : Multiset CNam) k n → n < hardy (nsumL ps) (k+1) := by
  have srt := incr_sorted (l : Multiset CNam)
  have e := incr_coe (l : Multiset CNam)
  obtain ⟨qs,h',pq⟩ : ∃ qs, PowsL (incr (l : Multiset CNam)) qs ∧ ps.Perm qs := by
    obtain ⟨qs,a,b⟩ := List.perm_comp_forall₂ (Multiset.coe_eq_coe.mp e) h
    exact ⟨qs,a,b.symm⟩
  have es : nsumL qs = nsumL ps := (List.Perm.foldr_eq (f:=nsum) (lcomm:=⟨fun a b c => by rw [← nsum_assoc,nsum_comm a b,nsum_assoc]⟩) pq 0).symm
  exact ⟨fun n p => (copy_le p srt e.symm).trans (es ▸ chain_hardy h' k),fun n p => (all_le p srt e.symm).trans_lt (es ▸ chainA_hardy h' k)⟩

/-! ## On tapes -/

/-- Convention B on tapes: a tape at rule 1 is taken away; rules 3 and 4 put back `k+1` copies of the call and raise the counter; rules 2 and 5 put back one tape, and the counter stays. -/
inductive HydB : Multiset Pat → ℕ → ℕ → Prop
  | done (k : ℕ) : HydB 0 k k
  | zero {P : Pat} {s : Multiset Pat} {k n : ℕ} : Raw.case P = .zero → HydB s (k+1) n → HydB (P ::ₘ s) k n
  | call {P : Pat} {s : Multiset Pat} {k n : ℕ} : Raw.case P = .successor ∨ Raw.case P = .limit → HydB (Multiset.replicate (k+1) (rstep 0 0 (P,k)).1+s) (k+1) n → HydB (P ::ₘ s) k n
  | other {P : Pat} {s : Multiset Pat} {k n : ℕ} : Raw.case P = .M ∨ Raw.case P = .del → HydB ((rstep 0 0 (P,k)).1 ::ₘ s) k n → HydB (P ::ₘ s) k n

theorem HydB.names {s : Multiset Pat} (p : HydB s k n) : ∀ {t}, Multiset.Rel Cn s t → PlayA t k n := by
  induction p with
  | done k => intro t r; rw [Multiset.rel_zero_left.mp r]; exact .done k
  | zero c _ ih =>
    intro t r
    obtain ⟨u,t,h,r',rfl⟩ := Multiset.rel_cons_left.mp r
    rw [cn_zero h c]; exact .zero (ih r')
  | @call P s k n c _ ih =>
    intro t r
    obtain ⟨u,t,h,r',rfl⟩ := Multiset.rel_cons_left.mp r
    obtain ⟨v,cv,g⟩ := cn_step h (by rcases c with c|c <;> rw [c] <;> decide) k
    have rr : Multiset.Rel Cn (Multiset.replicate (k+1) (rstep 0 0 (P,k)).1) (Multiset.replicate (k+1) v) := rel_copies cv _
    have go := ih (rr.add r')
    rcases g with ⟨-,-,e⟩|⟨e,-⟩|⟨ku,e,-⟩
    · rcases c with c|c <;> rw [c] at e <;> rcases e with e|e <;> cases e
    · rw [e]; exact .call (succ_ne v) (by rw [fs_succ]; exact go)
    · rw [e] at go; exact .call (limit_iff.mp ku).1 go
  | @other P s k n c _ ih =>
    intro t r
    obtain ⟨u,t,h,r',rfl⟩ := Multiset.rel_cons_left.mp r
    obtain ⟨v,cv,g⟩ := cn_step h (by rcases c with c|c <;> rw [c] <;> decide) k
    have go := ih (.cons cv r')
    rcases g with ⟨e,-⟩|⟨-,-,e⟩|⟨-,-,-,e⟩
    · rwa [e] at go
    all_goals rcases c with c|c <;> rw [c] at e <;> cases e
theorem HydB.comp {s t : Multiset Pat} (p : HydB s k m) (q : HydB t m n) : HydB (s+t) k n := by
  induction p with
  | done k => rwa [zero_add]
  | zero c _ ih => rw [Multiset.cons_add]; exact .zero c (ih q)
  | call c _ ih => rw [Multiset.cons_add]; have := ih q; rw [add_assoc] at this; exact .call c this
  | other c _ ih => rw [Multiset.cons_add]; have := ih q; rw [Multiset.cons_add] at this; exact .other c this
theorem hydB_play (h : Cn P u) (k : ℕ) : HydB {P} k (hydA u k) := by
  have acc := raw_calls_accessible h.2
  induction acc generalizing u k with
  | intro P _ ih =>
    by_cases c : Raw.case P = .zero
    · rw [cn_zero h c,hydA_zero]; exact .zero c (.done _)
    obtain ⟨v,cv,g⟩ := cn_step h c k
    have ih := fun k' => ih _ (rstep_call (t:=0) (d:=0) ⟨_,h.2⟩ c k) cv k'
    have copies : ∀ m j, HydB (Multiset.replicate m (rstep 0 0 (P,k)).1) j ((hydA v)^[m] j) := by
      intro m
      induction m with
      | zero => exact fun j => .done j
      | succ m jh => intro j; rw [Multiset.replicate_succ,← Multiset.singleton_add,iterate_succ_apply]; exact (ih j).comp (jh _)
    rcases g with ⟨e,-,f⟩|⟨e,-,f⟩|⟨ku,e,-,f⟩
    · refine .other f ?_
      rw [← e]; exact ih k
    · refine .call (.inl f) ?_
      rw [add_zero,e,hydA_succ]; exact copies _ _
    · refine .call (.inr f) ?_
      rw [add_zero,hydA_call (limit_iff.mp ku).1,← e]; exact copies _ _
/-- **Tapes of the chain cones whose ranks `l` are in increasing order: the greatest final counter over all strategies**, for both conventions. -/
theorem tapes_greatest {Ps : List Pat} {l : List CNam} (r : List.Forall₂ Cn Ps l) (h : l.Pairwise (· ≤ ·)) (k : ℕ) :
    IsGreatest {n | HydT (Ps : Multiset Pat) k n} (chainV hyd l k) ∧ IsGreatest {n | HydB (Ps : Multiset Pat) k n} (chainV hydA l k) := by
  have rel : Multiset.Rel Cn (Ps : Multiset Pat) (l : Multiset CNam) := by
    clear h
    induction r with
    | nil => exact .zero
    | cons a _ ih => exact .cons a ih
  refine ⟨⟨?_,fun n p => copy_le (p.names rel) h rfl⟩,⟨?_,fun n p => all_le (p.names rel) h rfl⟩⟩
  · clear rel h
    induction r generalizing k with
    | nil => exact .done k
    | cons a _ ih => exact (hydT_play a k).comp (ih _)
  · clear rel h
    induction r generalizing k with
    | nil => exact .done k
    | cons a _ ih => exact (hydB_play a k).comp (ih _)
/-- **One tape of a chain cone with rank `u`, any**: the greatest final counters are `hyd u k` and `hydA u k`, both at least `F_u(k)` and below `F_u(k+1)`. -/
theorem tape_greatest (h : Cn P u) (k : ℕ) :
    (IsGreatest {n | HydT {P} k n} (hyd u k) ∧ IsGreatest {n | HydB {P} k n} (hydA u k)) ∧
    fast u k ≤ hyd u k ∧ hyd u k ≤ hydA u k ∧ hydA u k < fast u (k+1) :=
  ⟨tapes_greatest (Ps:=[P]) (l:=[u]) (.cons h .nil) (List.pairwise_singleton _ _) k,(hyd_between u k).1,hyd_le_hydA u k,(hydA_between u k).2⟩

/-! ## Examples -/

theorem hydA_nat : ∀ i, hydA (i • 1) = hydN i
  | 0 => funext fun n => by rw [zero_nsmul,hydA_zero]; rfl
  | i+1 => funext fun n => by rw [succ_nsmul,hydA_succ,hydA_nat i]; rfl
theorem omega_limit : (1:CNam).mulW.kindC = .limit := kind_mulW (ord_ne.mpr (by rw [ord_one]; exact one_ne_zero))
/-- **Rank `ω`**: convention A gives `hydN` at the rank `2^(n+1)`, convention B at the rank `2^(n+1)+1`. -/
theorem copies_omega (n : ℕ) : hyd (1:CNam).mulW n = hydN (2^(n+1)) n ∧ hydA (1:CNam).mulW n = hydN (2^(n+1)+1) n := by
  constructor
  · rw [hyd_limit omega_limit,fs_omega,hyd_nat]
  · rw [(hydA_limit omega_limit n).1,fs_omega,← succ_nsmul,hydA_nat]
/-- **At `ω` and `k = 0`**: 4 under convention A, 14 under convention B, and `H` at `ω^ω` is 10. So under convention B the bound by `H` needs the next counter. -/
theorem omega_zero : hyd (1:CNam).mulW 0 = 4 ∧ hydA (1:CNam).mulW 0 = 14 ∧ hardy omW 0 = 10 := by
  rw [(copies_omega 0).1,(copies_omega 0).2,hardy_omW]; decide
/-- **The order counts**: the ranks 1 and `ω` from the counter 0. Rank `ω` first ends at 10, rank 1 first at `hydN 8 2`, which is more. -/
theorem order_ex : chainV hyd [(1:CNam).mulW,1] 0 = 10 ∧ chainV hyd [1,(1:CNam).mulW] 0 = hydN 8 2 ∧ 10 < hydN 8 2 := by
  have one : hyd (1:CNam) = hydN 1 := by have := hyd_nat 1; rwa [one_nsmul] at this
  refine ⟨?_,?_,?_⟩
  · change hyd 1 (hyd _ 0) = 10; rw [omega_zero.1,one,hydN_one]
  · change hyd _ (hyd 1 0) = _; rw [one,hydN_one,(copies_omega _).1,show 2*0+2 = 2 from rfl,show 2^(2+1) = 8 from rfl]
  · have := hydN_mono (show 2 ≤ 8 by omega) 2
    have := hydN_two 2
    omega

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
