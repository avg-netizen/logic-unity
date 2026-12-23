import LogicUnity.CrossRepo.RoadCrossRootOpsEdgeCount
import LogicUnity.CrossRepo.RoadCrossRootOpsGrowRate
import LogicUnity.CrossRepo.RoadCrossRootBasesZeta
/-!
# CROSS-ROOT: the number of names with `k` rows grows exponentially exactly below the seed

`numU θ k` is the number of names below `θ` with `k` rows, `C = coreBound` the rank of `B B R N3 K4 F5 K6 N6`. `pairR b`: the tape `B B R N3 K4` with `b` pairs `F5`, `K`.
* `pair_core`: `pairR b` satisfies the law with the bound `b+1`; **`pair_count`**: at most `(b+9)^(2k)` names with `k` rows below its rank. `pair_cover`: these ranks are cofinal in `C`.
* **`exp_below`**: for `θ < C` there is an `a` with `numU θ k ≤ a^k` for all `k`.
* `setup_low`: the tapes with many heads have ranks below `C`; **`fast_core`**, **`low_core`**: `numU C k` is above every `a^k` from some `k` on, and `k^k ≤ (numU C k)^2604` for large `k`.
* **`growth_iff`**, **`growth_least`**: `C` is the least `θ` for which `numU θ` has no exponential bound. **`growth_gap`**: there is no rate in between. `no_common`: no single `a` serves all `θ < C`.
* **`labels_le`**: below the rank of `pairR b` a row `S t z` has at most `b+1` possible labels `t` for each `z`. `zeta_low`, **`zeta_count`**: the first fixed point `ζ_0` of `ε` is at most the rank of `pairR 1`, so below it there are at most `10^(2k)` names with `k` rows.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA hiding S F K
open Ordinal LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Shape (Kd TameL)
open Shape.Kd
variable {x y z θ : O} {i j k m n b c s t : ℕ} {P Q A : Pat} {u v : CNam} {g h : ℕ → Kd}

/-! ## Below the seed -/

theorem pairK_good (n : ℕ) : Shape.Good pairK (n+1) := (pairs_in (n+2) (by omega)).good.mono (by omega)
theorem pairK_run (b : ℕ) : Shape.RunL pairK 5 b := fun j _ => ⟨pairK_F (by omega) (by omega),by rw [pairK_K (by omega) (by omega)]; congr 1; omega⟩
theorem pairK_lev : Shape.Lev pairK 5 1 := .one (y:=4) (a:=3) rfl rfl
theorem core_five {w : ℕ} (one : 1 ≤ w) : Shape.CoreL w pairK 5 := by
  have five : ∀ m, 1 ≤ m → m ≤ 5 → pairK m = B ∧ m ≤ 2 ∨ pairK m = R ∧ m = 3 ∨ pairK m = N 3 ∧ m = 4 ∨ pairK m = K 4 ∧ m = 5 := by decide
  refine ⟨pairK_good 5,fun m a b => ?_,fun m z a b e i i1 i2 => ?_,fun m z a b e i i1 i2 _ => ?_,fun m t z a b e => ?_,fun q t a b e _ => ?_,fun q t a b e _ => ?_,fun t p l a b L r => ?_⟩
  · rcases five m a b with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> exact fun h => by cases h
  · rcases five m a b with ⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩ <;> rw [f] at e <;> cases e <;> omega
  · rcases five m a b with ⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩ <;> rw [f] at e <;> cases e; omega
  · rcases five m a b with ⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩ <;> rw [f] at e <;> cases e
  · rcases five q a (by omega) with ⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩ <;> rw [f] at e <;> cases e
  · rcases five q a (by omega) with ⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩ <;> rw [f] at e <;> cases e
  · obtain ⟨y,e⟩ := L.isK
    rcases five t (by omega) (by omega) with ⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨f,g⟩ <;> rw [f] at e <;> cases e
    subst g
    rw [L.unique pairK_lev]; omega

/-- `B B R N3 K4` and `b` pairs `F5`, `K`. -/
def pairR (b : ℕ) : Pat := Shape.tape pairK (5+2*b)
theorem pairR_in (b : ℕ) : ∃ i, Reaches (family epsStep i) (pairR b) := (pairs_in (5+2*b) (by omega)).cone
/-- **The law holds with the bound `b+1`.** -/
theorem pair_core (b : ℕ) : TameL (b+1) pairK (5+2*b) :=
  .inl ((core_five (w:=b+1) (by omega)).pairs (p:=b) (l:=1) (pairK_good _) (by omega) (pairK_run b) pairK_lev (by omega))

/-- **At most `(b+9)^(2k)` names with `k` rows below the rank of `pairR b`.** -/
theorem pair_count (r : HasRankRaw (pairR b) x) (k : ℕ) : numU x k ≤ (b+9)^(2*k) := by
  classical
  have ex : ∀ u : CNam, u.ord < x → ∃ h m, CNam.leastT u = Shape.tape h m ∧ TameL (b+1) h m ∧ h 0 = pairK 0 := fun u l => by
    obtain ⟨N,wP,wu⟩ := CNam.cone_two (pairR_in b) (CNam.leastT_early u).cone
    obtain ⟨hN,_⟩ := rootAt epsilon_jump N
    obtain ⟨_,rN⟩ := hN.ranked
    exact (pair_core b).reach (cone_chain (raw_calls_accessible rN) hN wu wP (CNam.leastT_rank u) r l)
  let f : CNam → ℕ → Kd := fun u => if l : u.ord < x then (ex u l).choose else pairK
  have fs : ∀ u, u.ord < x → CNam.rowsC u = k → CNam.leastT u = Shape.tape (f u) k ∧ TameL (b+1) (f u) k ∧ f u 0 = pairK 0 := fun u l e => by
    have e1 : f u = (ex u l).choose := dif_pos l
    obtain ⟨m,p,q⟩ := (ex u l).choose_spec
    have : m = k := by rw [← e,CNam.rowsC,p,Shape.tape_length]
    subst this; rw [e1]; exact ⟨p,q⟩
  exact (Shape.tame_count (W:=b+1) (n:=k) (A:={u : CNam | u.ord < x ∧ CNam.rowsC u = k}) (f:=f) (fun u h => (fs u h.1 h.2).2.1) (fun u h => (fs u h.1 h.2).2.2)
    fun u hu v hv E => CNam.ord_inj (hasRankRaw_unique (CNam.leastT_rank u) (by
      rw [(fs u hu.1 hu.2).1,← tape_det (fs u hu.1 hu.2).2.1.good fun i _ l => (E i l).symm,← (fs v hv.1 hv.2).1]; exact CNam.leastT_rank v))).2

/-! ## The seed -/

theorem seed_tape : stem++factorRows = Shape.tape Shape.rootKd 8 := by decide
theorem seedTape_rank : HasRankRaw (Shape.tape Shape.rootKd 8) coreBound := seed_tape ▸ factor_block.rank
theorem seed_root : Root (Shape.tape Shape.rootKd 8) := seed_tape ▸ factor_block.root
theorem seed_in : Reaches (family epsStep 0) (Shape.tape Shape.rootKd 8) := by
  refine reach_pre (rootAt epsilon_jump 0).1 ?_ (by simp)
  have e : family epsStep 0 = Shape.tape Shape.rootKd (Shape.tape Shape.rootKd 8 ++ (family epsStep 0).drop 8).length := by decide
  rw [show family epsStep 0 = Shape.tape Shape.rootKd 8 ++ (family epsStep 0).drop 8 by decide]
  exact List.prefix_append _ _
/-- **The calls of the seed tape** are the tapes `pairR`. -/
theorem seed_calls (n : ℕ) : rawStep (Shape.tape Shape.rootKd 8) n = some (pairR (2^(n+1))) := by
  have G8 : Shape.Good Shape.rootKd (7+1+1) := fun _ a _ => Shape.root_law a
  have E : ∀ i ≤ 7, pairK i = Shape.rootKd i := by decide
  have G : Shape.Good pairK (5+2*1+1) := Shape.Good.congr (G8.mono (by omega)) fun i l => E i (by omega)
  obtain ⟨e,_⟩ := pairK_rounds (n+1) G le_rfl
  have cs : Raw.case (Shape.tape Shape.rootKd 8) = .limit := by decide
  unfold rawStep; rw [cs]; dsimp only
  rw [show (8:ℕ) = 7+1 from rfl,Shape.tape_succ,Shape.row_N (g:=Shape.rootKd) (n:=7+1) (a:=6) rfl,E_concat,← Shape.tape_old (G8.mono (by omega)) E]
  rw [Nat.one_mul] at e; exact e

/-- **The ranks of the tapes `pairR` are cofinal in `C`.** -/
theorem pair_cover (h : x < coreBound) : ∃ b y, HasRankRaw (pairR b) y ∧ x ≤ y := by
  obtain ⟨Q,w,r⟩ := (literal_rank_spectrum seedTape_rank).mpr h.le
  rcases reach_cases w with e|⟨c,⟨j,e⟩,w⟩
  · subst e; exact absurd (hasRankRaw_unique r seedTape_rank) h.ne
  · rw [seed_calls] at e
    obtain rfl := Option.some.inj e
    obtain ⟨y,ry⟩ := (seed_root.child (seed_calls j)).ranked
    obtain ⟨x',l,rx⟩ := reach_rank w ry
    exact ⟨_,y,ry,hasRankRaw_unique rx r ▸ l⟩
theorem pair_low (r : HasRankRaw (pairR b) x) : x < coreBound := by
  -- `pairR b` is a proper prefix of a call
  have e := seed_calls b
  obtain ⟨y,ry⟩ := (seed_root.child e).ranked
  have ly : y < coreBound := by
    refine (seed_root.strict_iff e seedTape_rank ry).mpr ?_
    rw [show Raw.case (Shape.tape Shape.rootKd 8) = .limit by decide]; exact fun h => by cases h
  have lt : b < 2^(b+1) := (Nat.lt_two_pow_self (n:=b)).trans (Nat.pow_lt_pow_right (by omega) (by omega))
  have p : pairR b <+: pairR (2^(b+1)) := by
    unfold pairR; rw [← Shape.tape_take (g:=pairK) (m:=5+2*b) (n:=5+2*2^(b+1)) (by omega)]; exact List.take_prefix _ _
  exact ((prefix_lt (seed_root.child e) ry r p (by simp [pairR]; omega)).1).trans_lt ly

/-- **Below `C` the growth is at most exponential.** -/
theorem exp_below (h : θ < coreBound) : ∃ a, ∀ k, numU θ k ≤ a^k := by
  obtain ⟨b,y,r,l⟩ := pair_cover h
  exact ⟨(b+9)^2,fun k => by rw [← pow_mul]; exact (numU_le_of l k).trans (pair_count r k)⟩

/-! ## The tapes with many heads are below the seed -/

theorem levels_low (b : ℕ) : ∀ m, ∃ g T n, HeadLvl g (T (m+1)) n (2*b+1) ∧ HeadLab g T (m+1) (n-1) ∧ n ≤ 7+4*(b+m)+m*(8*(b+m)+8) ∧
    (∀ i ≤ 8, g i = pairK i) ∧ (1 ≤ m → 9 ≤ n) := by
  intro m
  induction m generalizing b with
  | zero =>
    have F1 : ∀ c, pairK (5+1+2*c) = F 5 := fun c => pairK_F (by omega) (by omega)
    refine ⟨pairK,fun _ => 5,5+2*(2*b+1),⟨pairs_in _ (by omega),rfl,show 3 ≤ 5 by omega,⟨4,rfl⟩,fun c _ => F1 c,fun c _ => ?_⟩,
      ⟨fun _ _ _ => by omega,⟨4,3,rfl,rfl,by omega⟩,fun i a b => by omega⟩,by omega,fun _ _ => rfl,by omega⟩
    show pairK (5+2+2*c) = K (5+1+2*c)
    rw [pairK_K (by omega) (by omega)]; congr 1; omega
  | succ m ih =>
    obtain ⟨g,T,n,H,L,le,low,_⟩ := ih (b+1)
    obtain ⟨h,t',n',H',le',old,y,a0,e1,e2,e3,l1,l2⟩ := HeadLvl.up (b:=2*b+1) (by rw [show 2*b+1+2 = 2*(b+1)+1 by omega]; exact H)
    have ln := H.len; have ln' := H'.len; have t3 := H.three
    have n1 : t' ≤ n'-1 := by omega
    have nn : n ≤ n' := by
      by_contra q
      have := L.le (m+1) (by omega) le_rfl
      have c1 : g t' = K y := by rw [← old _ (by omega)]; exact e1
      have c2 : g y = S (T (m+1)) a0 := by rw [← old _ (by omega)]; exact e2
      rcases Nat.lt_or_ge y (T (m+1)) with q|q
      · omega
      obtain ⟨c,hc⟩ : ∃ c, y = T (m+1)+1+2*c ∨ y = T (m+1)+2+2*c := ⟨(y-T (m+1)-1)/2,by omega⟩
      rcases hc with hc|hc
      · rw [hc,H.isF c (by omega)] at c2; cases c2
      · rw [hc,H.nxK c (by omega)] at c2; cases c2
    let T' : ℕ → ℕ := fun i => if i ≤ m+1 then T i else t'
    have T1 : ∀ i ≤ m+1, T' i = T i := fun i l => if_pos l
    have T2 : T' (m+1+1) = t' := if_neg (by omega)
    refine ⟨h,T',n',T2 ▸ H',⟨fun i a b => ?_,?_,fun i a b => ?_⟩,?_,fun i l => by rw [old i (by omega)]; exact low i l,fun _ => by omega⟩
    · rcases Nat.lt_or_ge (m+1) i with q|q
      · obtain rfl : i = m+1+1 := by omega
        rw [T2]; exact n1
      · rw [T1 i q]; have := L.le i a q; omega
    · obtain ⟨y,x,p,q,r⟩ := L.one
      have := L.le 1 le_rfl (by omega)
      exact ⟨y,x,by rw [T1 1 (by omega),old _ (by omega)]; exact p,by rw [old _ (by omega)]; exact q,by omega⟩
    · rcases Nat.lt_or_ge i (m+1) with q|q
      · obtain ⟨y,x,p1,p2,p3,p4,p5⟩ := L.succ i a q
        have := L.le (i+1) (by omega) (by omega)
        rw [T1 (i+1) (by omega),T1 i (by omega)]
        exact ⟨y,x,by rw [old _ (by omega)]; exact p1,by rw [old _ (by omega)]; exact p2,by rw [old _ (by omega)]; exact p3,p4,p5⟩
      · obtain rfl : i = m+1 := by omega
        rw [T2,T1 _ le_rfl]
        exact ⟨y,a0,e1,e2,e3,l1,l2⟩
    · have e : (m+1)*(8*(b+(m+1))+8) = m*(8*(b+1+m)+8)+(8*(b+1+m)+8) := by ring
      omega

/-- The tapes of `setup`, which begin like the tapes `pairR`. -/
theorem setup_low (m : ℕ) (two : 2 ≤ m) : ∃ g T n, 8 ≤ n ∧ n ≤ 8*m^2+8 ∧ HeadLab g T m n ∧ Nx g n (S (T m) n) ∧ ∀ i ≤ 8, g i = pairK i := by
  obtain ⟨m,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
  obtain ⟨g,T,n,H,L,le,low,nine⟩ := levels_low 0 m
  have := nine (by omega)
  refine ⟨g,T,n-1,by omega,?_,L,HeadLvl.stop (b:=0) H,low⟩
  have : 8*(m+1)^2+8 = 7+4*(0+m)+m*(8*(0+m)+8)+(4*m+9) := by ring
  omega

/-- **A tape that begins with `B B R N3 K4 F5 K6 F5` has a rank below `C`.** -/
theorem low_of_start (n8 : 8 ≤ n) (H : Nx g n k') (E : ∀ i ≤ 8, g i = pairK i) (r : HasRankRaw (Shape.tape g n) x) : x < coreBound := by
  have C := H.inC (by omega)
  -- the prefix with 8 rows is below `C`
  have t8 : Shape.tape g 8 = Shape.tape pairK 8 := Shape.tape_old (pairK_good 8) E
  obtain ⟨i,wA⟩ := (pairs_in 8 (by omega)).cone
  obtain ⟨a,ra⟩ := name_of_cone wA
  have la : a.ord < coreBound := by
    obtain ⟨j,wR⟩ := pairR_in 2
    obtain ⟨y,ry⟩ := ((rootAt epsilon_jump j).1.reached wR).ranked
    refine lt_of_le_of_lt (prefix_lt ((rootAt epsilon_jump j).1.reached wR) ry ra ?_ (by simp)).1 (pair_low ry)
    unfold pairR; rw [← Shape.tape_take (g:=pairK) (m:=8) (n:=5+2*2) (by omega)]; exact List.take_prefix _ _
  -- the tape with one more row is at most `C`
  obtain ⟨j,w⟩ := H.cone
  have tn : Shape.tape (ext g n k') n = Shape.tape g n := Shape.tape_old C.good fun i l => ext_old l
  have hW := (rootAt epsilon_jump j).1.reached w
  obtain ⟨y,ry⟩ := hW.ranked
  have pn : Shape.tape g n <+: Shape.tape (ext g n k') (n+1) := by rw [Shape.tape_succ,tn]; exact List.prefix_append _ _
  have ne : Shape.tape g n ≠ Shape.tape (ext g n k') (n+1) := fun q => by have := congrArg List.length q; simp at this
  have xy := (prefix_lt hW ry r pn (by simp; omega)).2 ne
  refine xy.trans_le ?_
  by_contra! c
  obtain ⟨M,wM,wC⟩ := CNam.cone_two ⟨j,w⟩ ⟨0,seed_in⟩
  have p8 : Shape.tape pairK 8 <+: Shape.tape (ext g n k') (n+1) := by
    refine List.IsPrefix.trans ?_ pn
    rw [← t8,← Shape.tape_take (g:=g) (m:=8) (n:=n) n8]; exact List.take_prefix _ _
  exact absurd (prefix_max (rootAt epsilon_jump M).1 wM ry p8 ra wC seedTape_rank c (by simp)) (not_le.mpr la)

theorem numU_ge {X : ℕ} {f : Fin X → ℕ → Kd} (n8 : 8 ≤ n) (F : ∀ x, ∃ k, Nx (f x) n k) (E : ∀ x, ∀ i ≤ 8, f x i = pairK i)
    (I : ∀ x y, (∀ i, 1 ≤ i → i ≤ n → f x i = f y i) → x = y) : X ≤ numU coreBound n := by
  choose k hk using F
  choose u e r using fun x => name_of_nx (by omega) (hk x)
  have inj : Function.Injective u := fun x y h => I x y fun i a b =>
    tape_shape ((hk x).inC (by omega)).good ((hk y).inC (by omega)).good (by rw [← e x,← e y,h]) a b
  have := Set.ncard_le_ncard (s:=Set.range u) (t:={u | u.ord < coreBound ∧ CNam.rowsC u = n})
    (by rintro _ ⟨x,rfl⟩; exact ⟨low_of_start n8 (hk x) (E x) (by rw [← e x]; exact CNam.leastT_rank _),r x⟩) (numU_fin _ n)
  rwa [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin] at this

theorem core_succ (l : x < coreBound) : x+1 < coreBound := by
  have : Order.IsSuccLimit (coreBound : O) := by
    have e : (coreBound : O) = ω^(coreBound : O) := by
      conv_lhs => rw [← core_fixed]
      exact (omega0_opow_epsilon _).symm.trans (by rw [show ε_ (coreBound : O) = coreBound from core_fixed])
    rw [e]
    exact isSuccLimit_opow_left isSuccLimit_omega0 ((zero_le.trans_lt l).ne')
  have := this.succ_lt l; rwa [Order.succ_eq_add_one] at this

/-- **At least `s^(s²)` names below `C` have `217s²` rows.** -/
theorem many_core (s : ℕ) (one : 1 ≤ s) : s^(s^2) ≤ numU coreBound (217*s^2) := by
  obtain ⟨g,T,n,n8,le,H,q,low⟩ := setup_low (s+1+(2*s+1)) (by omega)
  obtain ⟨f,p,I⟩ := branch_all (T:=T) (z:=n) (s:=s) (m:=s+1+(2*s+1)) (2*s+1) le_rfl g n ⟨by omega,H,q⟩
  have A := numU_ge (n:=n+(2*s+1)^2) (by omega) (fun x => ⟨_,(p x).2.2.2⟩) (fun x i l => by rw [(p x).1 i (by omega)]; exact low i l) fun x y h => I x y fun i l => by
    rcases Nat.eq_zero_or_pos i with rfl|c
    · rw [(p x).1 0 (by omega),(p y).1 0 (by omega)]
    · exact h i c l
  have E : s^2 ≤ ∑ d ∈ Finset.range (2*s+1), d := by
    have := Finset.sum_range_id_mul_two (2*s+1)
    rw [Nat.add_sub_cancel] at this; nlinarith
  refine (Nat.pow_le_pow_right one E).trans (A.trans (numU_mono (fun _ => core_succ) ?_))
  nlinarith

/-- **`numU C` grows faster than every exponential function.** -/
theorem fast_core (a : ℕ) : ∃ K, ∀ k, K ≤ k → a^k < numU coreBound k := CNam.beats_exp (by omega) (numU_mono fun _ => core_succ) many_core a

/-- **`numU C k` is at least `k^(k/2604)`.** -/
theorem low_core (h : 217*868^2 ≤ k) : k^k ≤ (numU coreBound k)^2604 := by
  obtain ⟨s,s1,s2⟩ : ∃ s, 217*s^2 ≤ k ∧ k < 217*(s+1)^2 := by
    refine ⟨Nat.sqrt (k/217),?_,?_⟩
    · have := Nat.sqrt_le' (k/217); omega
    · have := Nat.lt_succ_sqrt' (k/217); rw [Nat.succ_eq_add_one] at this; omega
  have qs : 868 ≤ s := by
    by_contra c
    have : (s+1)^2 ≤ 868^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have ks : k ≤ 868*s^2 := by nlinarith
  have k3 : k ≤ s^3 := ks.trans (by rw [show s^3 = s*s^2 by ring]; exact Nat.mul_le_mul_right _ qs)
  calc k^k ≤ (s^3)^k := Nat.pow_le_pow_left k3 k
    _ ≤ (s^3)^(868*s^2) := Nat.pow_le_pow_right (by positivity) ks
    _ = (s^(s^2))^2604 := by rw [← pow_mul,← pow_mul]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_left ((many_core s (by omega)).trans (numU_mono (fun _ => core_succ) s1)) _

/-! ## The limit of exponential growth -/

/-- **There is an exponential bound exactly below `C`.** -/
theorem growth_iff : (∃ a, ∀ k, numU θ k ≤ a^k) ↔ θ < coreBound := by
  refine ⟨fun ⟨a,h⟩ => ?_,exp_below⟩
  by_contra! c
  obtain ⟨K,q⟩ := fast_core a
  exact absurd (q K le_rfl) (not_lt.mpr ((numU_le_of c K).trans (h K)))
/-- **`C` is the least rank below which the number of names has no exponential bound.** -/
theorem growth_least : IsLeast {θ : O | ¬ ∃ a, ∀ k, numU θ k ≤ a^k} coreBound :=
  ⟨fun h => lt_irrefl _ (growth_iff.mp h),fun _ h => not_lt.mp fun l => h (growth_iff.mpr l)⟩
/-- **No rate in between**: an exponential bound, or `k^k ≤ (numU θ k)^2604` for all large `k`; always `numU θ k ≤ k^(2k)`. -/
theorem growth_gap (θ : O) : ((∃ a, ∀ k, numU θ k ≤ a^k) ∨ ∀ k, 217*868^2 ≤ k → k^k ≤ (numU θ k)^2604) ∧ ∀ k, numU θ k ≤ k^(2*k) := by
  refine ⟨?_,fun k => (numU_le_all θ k).trans (numC_high k)⟩
  rcases lt_or_ge θ coreBound with c|c
  · exact .inl (exp_below c)
  · exact .inr fun k h => (low_core h).trans (Nat.pow_le_pow_left (numU_le_of c k) _)

/-- **No common base**: the bounds `a^k` of the ranks below `C` need larger and larger `a`. -/
theorem no_common (a : ℕ) : ∃ θ < (coreBound : O), ∃ k, a^k < numU θ k := by
  obtain ⟨K,q⟩ := fast_core a
  have fin := numU_fin (coreBound : O) K
  obtain ⟨θ,l,h⟩ : ∃ θ < (coreBound : O), ∀ u : CNam, u.ord < coreBound → CNam.rowsC u = K → u.ord < θ := by
    rcases Set.eq_empty_or_nonempty {u : CNam | u.ord < (coreBound : O) ∧ CNam.rowsC u = K} with e|e
    · have := q K le_rfl
      unfold numU at this; rw [e,Set.ncard_empty] at this; omega
    · obtain ⟨m,m1,m2⟩ := Set.exists_max_image _ CNam.ord fin e
      exact ⟨m.ord+1,core_succ m1.1,fun u a b => (m2 u ⟨a,b⟩).trans_lt (lt_add_one _)⟩
  exact ⟨θ,l,K,(q K le_rfl).trans_le (Set.ncard_le_ncard (fun u w => ⟨h u w.1 w.2,w.2⟩) (numU_fin θ K))⟩

/-! ## The labels -/

/-- **Below the rank of `pairR b` at most `b+1` labels `t` are possible in a row `S t z`**, for each tape and each `z`. -/
theorem labels_le (r : HasRankRaw (pairR b) x) (g : ℕ → Kd) (n z : ℕ) (two : 2 ≤ n) :
    {t | Nx g n (S t z) ∧ ∃ y < x, HasRankRaw (Shape.tape (ext g n (S t z)) (n+1)) y}.ncard ≤ b+1 := by
  let G : ℕ → Kd := fun i => if i = 0 then pairK 0 else g i
  have key : ∀ t ∈ {t | Nx g n (S t z) ∧ ∃ y < x, HasRankRaw (Shape.tape (ext g n (S t z)) (n+1)) y}, ∃ j < b+1, ∃ s, Shape.Bs G z s ∧ Shape.AncL G s j t := by
    rintro t ⟨H,y,l,ry⟩
    obtain ⟨N,wP,wu⟩ := CNam.cone_two (pairR_in b) H.cone
    obtain ⟨hN,_⟩ := rootAt epsilon_jump N
    obtain ⟨_,rN⟩ := hN.ranked
    obtain ⟨h,m,e,T,h0⟩ := (pair_core b).reach (cone_chain (raw_calls_accessible rN) hN wu wP ry r l)
    obtain rfl : n+1 = m := by have := congrArg List.length e; simpa using this
    have E : ∀ i, 1 ≤ i → i ≤ n+1 → ext g n (S t z) i = h i := fun i a b => tape_shape H.good T.good e a b
    have hn : h (n+1) = S t z := by rw [← E _ (by omega) le_rfl,ext_new]
    have C := T.cnt
    obtain ⟨j,jl,s,w1,w2⟩ := C.lab (n+1) t z (by omega) le_rfl hn
    have rf := Shape.ref_S C.good (by omega) le_rfl hn
    have G' : Shape.Good h (n+1) := C.good.mono (by omega)
    have E' : ∀ i ≤ n, G i = h i := fun i l => by
      rcases Nat.eq_zero_or_pos i with rfl|c
      · exact h0.symm
      · rw [← E i c (by omega),ext_old l]; exact if_neg (by omega)
    have lt := w1.lt G' (by omega) (by omega)
    exact ⟨j,jl,s,w1.old G' E' (by omega) (by omega),w2.old G' E' (by omega) (by omega)⟩
  choose! f f1 s f2 f3 using key
  have := Set.ncard_le_ncard_of_injOn f (t:=(Finset.range (b+1) : Set ℕ)) (fun t h => by simpa using f1 t h) (fun t h t' h' e => by
    have a := f3 t h; have b := f3 t' h'
    rw [(f2 t h).unique (f2 t' h'),show f t = f t' from e] at a
    exact a.unique b) (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset,Finset.card_range] at this

/-- The first fixed point `ζ_0` of `ε` is at most the rank of `pairR 1`. -/
theorem zeta_low (r : HasRankRaw (pairR 1) x) : deriv (fun a : O => ε_ a) 0 ≤ x := by
  obtain ⟨i,w⟩ := pairR_in 1
  have q : Reaches (pairR 1) (stem++zetaRows) := clips_reach (ks:=[7,7,7,7]) ((rootAt epsilon_jump i).1.reached w) (by decide)
  obtain ⟨y,l,ry⟩ := reach_rank q r
  exact hasRankRaw_unique ry zeta_rank.rank ▸ l
/-- **At most `10^(2k)` names with `k` rows below `ζ_0`.** -/
theorem zeta_count (k : ℕ) : numU (deriv (fun a : O => ε_ a) 0) k ≤ 10^(2*k) := by
  obtain ⟨i,w⟩ := pairR_in 1
  obtain ⟨x,r⟩ := ((rootAt epsilon_jump i).1.reached w).ranked
  exact (numU_le_of (zeta_low r) k).trans (pair_count r k)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.growth_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.growth_least
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.growth_gap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.labels_le
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.zeta_count
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.no_common
