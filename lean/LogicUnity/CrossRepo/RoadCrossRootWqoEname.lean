import LogicUnity.CrossRepo.RoadCrossRootWqoEterm
import LogicUnity.CrossRepo.RoadCrossRootBasesNext

/-!
# CROSS-ROOT: the sequences of the names at epsilon numbers

`fs u n` is the rank of call `n` of every limit tape of rank `u.ord` in a chain cone (`fs_any`). Here `N = 2^(n+1)`.
* **`fs_eps0`**: `ε₀[n]` is a tower of `N+1` numbers ω.
* **`Frame.lim`, `Frame.succ`**: if a chain cone holds the tape of a base `U` of rank `ε_α` with the letters below a block `B` of rank `b`, then for `0 < x < b`: `ε_(α+x)[n] = ε_(α+x[n])` for limits `x`, and `ε_(α+x+1)[n]` is the tower of `N+1` powers of ω with top `ε_(α+x)·2`.
* **`fs_eps_low`, `fs_eps_low_succ`**: this for `α = 0`, all `x < ω^ω`. **`fs_eps_ww`**: `ε_(ω^ω)[n] = ε_(ω^(N-1))`.
* **`fs_eps_up`, `fs_eps_up_succ`**: this above the fixed points `z_m = zr m` of ε (`z_0 = C`): `α` runs through `i_0 = z_m`, `i_(k+1) = i_k+ε_(i_k)`, and `x < ε_(i_k)`; `walk_cover`: these reach all indices up to the next fixed point.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te posBase posBase_block posBase_len posBase_succ)
open LogicUnity.Lanes.AstraA6.BlockAmplification RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
open Order (IsSuccLimit)
variable {U V W X P Q D B : Pat} {a b c d x y z α : O} {n m k i : ℕ} {u v w : CNam}

/-- `P` lies in a chain cone. -/
def InCone (P : Pat) : Prop := ∃ m, Reaches (family epsStep m) P

theorem InCone.path (h : InCone P) (r : Reaches P Q) : InCone Q := h.imp fun _ w => w.trans r
theorem InCone.place (h : InCone (stem++V)) (k : Block V b) (d : InPlace V W) : InCone (stem++W) := h.path (d.reaches k)

/-- **A call gives the sequence of the name.** -/
theorem CallAt.name (h : CallAt P n y) (p : InCone P) (r : HasRankRaw P u.ord) : (CNam.fs u n).ord = y := by
  induction h with
  | here c e q => exact hasRankRaw_unique (CNam.fs_any p c r e) q
  | copy c e _ ih =>
    obtain ⟨Q',e',q⟩ := rank_m c r
    obtain rfl := Option.some.inj (e.symm.trans e')
    exact ih (p.path (.call ⟨0,by simp [rawStep,c,e]⟩)) q

theorem Call.name (h : Call V n y) (p : InCone (stem++V)) (k : Block V b) (e : u.ord = b) : (CNam.fs u n).ord = y :=
  h.callAt.name p (by rw [e]; exact k.rank)

/-! ## One letter -/

/-- **A limit letter.** -/
theorem letter_lim (p : InCone (stem++(U++placed epsStep X (slot U)))) (q : InCone (stem++X)) (h : Block U (ε_ a)) (l : 0 < U.length)
    (k : Block X x) (ev : v.ord = x) (eu : u.ord = ε_ (a+x)) (lx : 1 < x) (n : ℕ) : (CNam.fs u n).ord = ε_ (a+(CNam.fs v n).ord) := by
  have g := epsilon_jump
  have ne : X ≠ [] := by rintro rfl; exact lx.ne (hasRankRaw_unique unit.rank k.rank)
  have bu := g.advances.index k h l
  rcases later_or_first k ne with ⟨f,L⟩|⟨d,L⟩
  · rw [((L.letter g.advances h l k).call n).name p bu eu,(L.call n).name q k ev]
  · rw [((L.letter g.advances h l k).call n).name p bu eu,(First.callAt L n).name q (by rw [ev]; exact k.rank)]

/-- **A letter of rank 1.** -/
theorem letter_one (p : InCone (stem++(U++placed epsStep [] (slot U)))) (h : Block U (ε_ a)) (l : 0 < U.length)
    (eu : u.ord = ε_ (a+1)) (n : ℕ) : (CNam.fs u n).ord = tw (2^(n+1)+1) (ε_ a*2) := by
  have bu := epsilon_jump.advances.index unit h l
  rw [placed_nil] at p bu
  exact ((eps_calls h l).call n).name p bu eu

/-! ## The last letter of an index -/

/-- **Every index below a letter in place ends with a letter in place.** -/
theorem last_letter {T : ℕ → Pat} {F : O → O} (s : Advances T F) : ∀ (x : O), x ≠ 0 → ∀ {B : Pat} {b : O}, Block B b → x < b → ∀ {U : Pat} {a : O}, Block U (F a) → 0 < U.length →
    ∃ (U' X : Pat) (c e : O), Block U' (F (a+c)) ∧ 0 < U'.length ∧ Block X (ω^e) ∧ InPlace B X ∧ x = c+ω^e ∧ ω^e ∣ c ∧
      InPlace (U++placed T B (slot U)) (U'++placed T X (slot U')) := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro nz B b hB l U a hU lU
    have qb : (ω:O)^(Ordinal.log ω x) < b := (opow_log_le_self _ nz).trans_lt l
    obtain ⟨X,hX,dX⟩ := carries hB qb
    set q : O := (ω:O)^(Ordinal.log ω x) with hq
    have q0 : q ≠ 0 := (opow_pos _ omega0_pos).ne'
    obtain ⟨k,r⟩ := Ordinal.lt_omega0.mp (div_opow_log_lt x one_lt_omega0)
    have eq : q*(k:O)+x%q = x := by rw [← r]; exact Ordinal.div_add_mod x q
    by_cases z : x%q = 0
    · have k0 : k ≠ 0 := by rintro rfl; rw [z] at eq; exact nz (by rw [← eq]; simp)
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero k0
      obtain ⟨p,m,d⟩ := digit_step s hU lU hB hX dX j
      refine ⟨_,X,q*(j:O),_,p,m,hX,dX.forget,?_,dvd_mul_right _ _,d⟩
      rw [z,add_zero] at eq
      rw [← hq,← mul_add_one,← Nat.cast_succ]; exact eq.symm
    · obtain ⟨p,m,d⟩ := digit_step s hU lU hB hX dX k
      have lt : x%q < q := Ordinal.mod_lt x q0
      obtain ⟨U',Y,c,e,h1,h2,h3,h4,h5,h6,h7⟩ := ih (x%q) (lt.trans_le (opow_log_le_self _ nz)) z hX lt p m
      refine ⟨U',Y,q*(k:O)+c,e,by rw [← add_assoc]; exact h1,h2,h3,dX.forget.trans h4,by rw [add_assoc,← h5]; exact eq.symm,?_,d.trans h7⟩
      have le : (ω:O)^e ≤ q := (le_add_self.trans_eq h5.symm).trans lt.le
      have : (ω:O)^e ∣ q := opow_dvd_opow _ ((opow_le_opow_iff_right one_lt_omega0).mp le)
      exact dvd_add (this.mul_right _) h6

/-! ## Sums of names -/

theorem sum_dvd {e : O} : ∀ {l : List CNam}, CNam.IsParts l → (ω:O)^e ∣ l.sum.ord → ∀ p ∈ l, (ω:O)^e ≤ p.ord
  | [], _, _, _, m => by cases m
  | p::t, h, d, q, m => by
    obtain ⟨a,pa⟩ := CNam.indec_pow.mp (h.2 p List.mem_cons_self)
    rw [List.sum_cons,CNam.ord_add] at d
    rcases lt_or_ge a e with l|l
    · exfalso
      have lp : p.ord < (ω:O)^e := by rw [pa]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr l
      have pr := isPrincipal_add_omega0_opow e
      have all : ∀ {l : List CNam}, (∀ q ∈ l, q.ord < (ω:O)^e) → l.sum.ord < (ω:O)^e := by
        intro l
        induction l with
        | nil => intro _; rw [List.sum_nil,CNam.ord_zero]; exact opow_pos e omega0_pos
        | cons q l ih => intro h; rw [List.sum_cons,CNam.ord_add]; exact pr (h q List.mem_cons_self) (ih fun r m => h r (List.mem_cons_of_mem _ m))
      have lt : p.ord+t.sum.ord < (ω:O)^e := pr lp (all fun q m => (CNam.le_ord.mp ((List.pairwise_cons.mp h.1).1 q m)).trans_lt lp)
      obtain ⟨r,hr⟩ := d
      have nz : r ≠ 0 := by
        rintro rfl
        rw [mul_zero,pa] at hr
        exact ((opow_pos a omega0_pos).trans_le le_self_add).ne' hr
      rw [hr] at lt
      exact absurd lt (not_lt.mpr (Ordinal.le_mul_left _ (pos_iff_ne_zero.mpr nz)))
    · rcases List.mem_cons.mp m with rfl|m
      · rw [pa]; exact (opow_le_opow_iff_right one_lt_omega0).mpr l
      · refine sum_dvd ⟨(List.pairwise_cons.mp h.1).2,fun p m => h.2 p (List.mem_cons_of_mem _ m)⟩ ?_ q m
        exact (Ordinal.dvd_add_iff (by rw [pa]; exact opow_dvd_opow _ l)).mp d

/-- `(c+ω^e)[n] = c+ω^e[n]` if `ω^e` divides `c`. -/
theorem fs_split {e : O} (ew : w.ord = c+ω^e) (dv : (ω:O)^e ∣ c) (ne : 1 < (ω:O)^e) (ev : v.ord = ω^e) (n : ℕ) :
    (CNam.fs w n).ord = c+(CNam.fs v n).ord := by
  obtain ⟨t,ht⟩ := CNam.ord_onto (x:=c) ((le_self_add.trans_eq ew.symm).trans_lt w.ord_lt)
  obtain rfl : w = t+v := CNam.ord_inj (by rw [CNam.ord_add,ht,ev,ew])
  have iv : CNam.Indec v := CNam.indec_pow.mpr ⟨e,ev⟩
  have e0 : e ≠ 0 := by rintro rfl; rw [opow_zero] at ne; exact lt_irrefl _ ne
  have hv : v.kindC = .limit := (v.kindC_spec _).mpr (by show IsSuccLimit _; rw [ev]; exact isSuccLimit_opow_left isSuccLimit_omega0 e0)
  rw [CNam.fs_add hv (fun p m => ?_),CNam.ord_add,ht]
  rw [iv.2,CNam.le_ord,ev]
  exact sum_dvd (CNam.parts_is t) (by rw [CNam.parts_sum,ht]; exact dv) p m

/-! ## The law of a placed base -/

/-- The hypotheses: a base of rank `ε_α`, a block `B` of rank `b`, and the base with this letter in a chain cone. -/
structure Frame (U : Pat) (α : O) (B : Pat) (b : O) : Prop where
  base : Block U (ε_ α)
  len : 0 < U.length
  room : Block B b
  cone : InCone (stem++(U++placed epsStep B (slot U)))
  low : InCone (stem++B)

theorem pow_kind (e : O) : (ω:O)^e = 1 ∨ 1 < (ω:O)^e ∧ IsSuccLimit ((ω:O)^e) := by
  rcases eq_or_ne e 0 with rfl|h
  · exact .inl (opow_zero _)
  · exact .inr ⟨one_lt_opow.mpr ⟨one_lt_omega0,h⟩,isSuccLimit_opow_left isSuccLimit_omega0 h⟩

/-- **The law, limits**: `ε_(α+x)[n] = ε_(α+x[n])`. -/
theorem Frame.lim (h : Frame U α B b) (l : IsSuccLimit w.ord) (lt : w.ord < b) (eu : u.ord = ε_ (α+w.ord)) (n : ℕ) :
    (CNam.fs u n).ord = ε_ (α+(CNam.fs w n).ord) := by
  have g := epsilon_jump
  obtain ⟨U',X,c,e,h1,h2,h3,h4,h5,h6,h7⟩ := last_letter g.advances _ (by intro z; rw [z] at l; exact l.1 isMin_bot) h.room lt h.base h.len
  have b1 := g.advances.index h.room h.base h.len
  have lx : 1 < (ω:O)^e := by
    refine ((pow_kind e).resolve_left fun q => ?_).1
    rw [h5,q,← Order.succ_eq_add_one] at l
    exact Order.not_isSuccLimit_succ _ l
  obtain ⟨v,ev⟩ := CNam.ord_onto (x:=ω^e) ((le_add_self.trans_eq h5.symm).trans_lt w.ord_lt)
  rw [letter_lim (h.cone.place b1 h7) (h.low.place h.room h4) h1 h2 h3 ev (by rw [add_assoc,← h5]; exact eu) lx n,fs_split h5 h6 lx ev n,add_assoc]

/-- **The law, successors**: `ε_(α+x+1)[n]` is a tower with top `ε_(α+x)·2`. -/
theorem Frame.succ (h : Frame U α B b) (lt : x+1 < b) (eu : u.ord = ε_ (α+x+1)) (n : ℕ) :
    (CNam.fs u n).ord = tw (2^(n+1)+1) (ε_ (α+x)*2) := by
  have g := epsilon_jump
  obtain ⟨U',X,c,e,h1,h2,h3,h4,h5,h6,h7⟩ := last_letter g.advances (x+1) (by rw [← Order.succ_eq_add_one]; exact Order.succ_ne_bot _) h.room lt h.base h.len
  have b1 := g.advances.index h.room h.base h.len
  have q : (ω:O)^e = 1 := by
    refine (pow_kind e).resolve_right fun q => ?_
    have : IsSuccLimit (c+(ω:O)^e) := Ordinal.isSuccLimit_add c q.2
    rw [← h5,← Order.succ_eq_add_one] at this
    exact Order.not_isSuccLimit_succ _ this
  rw [q] at h3 h5
  obtain rfl : X = [] := by
    by_contra ne
    exact (h3.large (List.length_pos_iff.mpr ne)).ne rfl
  obtain rfl : x = c := by
    rw [← Order.succ_eq_add_one,← Order.succ_eq_add_one] at h5; exact Order.succ_injective h5
  exact letter_one (h.cone.place b1 h7) h1 h2 eu n

/-! ## Below `ε_(ω^ω)` -/

theorem factor_cone : InCone (stem++factorRows) :=
  ⟨0,reached_of_inplace epsilon_jump 0 (.pre (pb_factor epsStep 0) (.refl _))⟩

theorem zero_cone : InCone (stem++rootZero) :=
  factor_cone.place factor_block (.pre ⟨[([5,6,7,8],1),nodeRow 6 8],rfl⟩ (.refl _))

/-- **`ε₀[n]`** is a tower of `2^(n+1)+1` numbers ω. -/
theorem fs_eps0 (e : u.ord = ε₀) (n : ℕ) : (CNam.fs u n).ord = tw (2^(n+1)+1) 1 := by
  have c : CallAt (stem++rootZero) n (tw (2^(n+1)+1) 1) := .copy (by decide) (by decide) (eps0_calls.call n).callAt
  exact c.name zero_cone (by rw [e]; exact rootZero_block.rank)

theorem finite_cone (k : ℕ) : InCone (stem++finitePowerBlocks k) := by
  have c1 : InCone (stem++layer 1 atomRows atomRows) :=
    zero_cone.place rootZero_block (.pre ⟨[BOGainLimit.rooted 6],rfl⟩ (inplace_stub atom_block (by decide) (.refl _)))
  have b := atom_block.opow atom_block (by decide)
  have at4 : stem.length+1 = 4 := rfl
  have bd := valid_suffix_bounds atom_block.root.valid rfl at4
  have call : E (stem++(atomRows++[nodeRow 4 (slot atomRows)])) (k+1) = some (stem++finitePowerBlocks (2^(k+1))) := by
    rw [← List.append_assoc,E_suffix at4 (by decide) (by decide) bd,layout_copies _ _ (by decide) bd]; rfl
  have m := sequence_mono (U:=[]) (V:=atomRows) (Nat.lt_two_pow_self (n:=k+1)).le
  have p : finitePowerBlocks k <+: finitePowerBlocks (2^(k+1)) := by
    have q := sequence_mono (U:=[]) (V:=atomRows) ((Nat.le_succ k).trans (Nat.lt_two_pow_self (n:=k+1)).le)
    exact q
  exact c1.place b (.node (D:=atomRows) (p:=4) (by decide) (by decide) call (.pre p (.refl _)))

theorem low_frame (k : ℕ) : Frame rootZero 0 (finitePowerBlocks k) (ω^(k:O)) :=
  ⟨rootZero_block,by decide,finitePowerBlocks_rank k,factor_cone.place factor_block (fixedPair_covers k),finite_cone k⟩

theorem below_ww (h : x < (ω:O)^(ω:O)) : ∃ k : ℕ, x < (ω:O)^(k:O) := by
  obtain ⟨c,hc,l⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).mp h
  obtain ⟨k,rfl⟩ := Ordinal.lt_omega0.mp hc
  exact ⟨k,l⟩

/-- **`ε_x[n] = ε_(x[n])`** for limits `x < ω^ω`. -/
theorem fs_eps_low (l : IsSuccLimit w.ord) (lt : w.ord < (ω:O)^(ω:O)) (e : u.ord = ε_ w.ord) (n : ℕ) :
    (CNam.fs u n).ord = ε_ (CNam.fs w n).ord := by
  obtain ⟨k,h⟩ := below_ww lt
  have := (low_frame k).lim l h (by rw [zero_add]; exact e) n
  rwa [zero_add] at this

/-- **`ε_(x+1)[n]`**, `x < ω^ω`, is a tower of `2^(n+1)+1` powers of ω with top `ε_x·2`. -/
theorem fs_eps_low_succ (lt : x < (ω:O)^(ω:O)) (e : u.ord = ε_ (x+1)) (n : ℕ) :
    (CNam.fs u n).ord = tw (2^(n+1)+1) (ε_ x*2) := by
  have lim : IsSuccLimit ((ω:O)^(ω:O)) := isSuccLimit_opow_left isSuccLimit_omega0 omega0_ne_zero
  obtain ⟨k,h⟩ := below_ww (lim.succ_lt lt)
  have := (low_frame k).succ (x:=x) (u:=u) (by rw [← Order.succ_eq_add_one]; exact h) (by rw [zero_add]; exact e) n
  rwa [zero_add] at this

theorem fixed_calls : Later fixedPair (fun n => ε_ ((ω:O)^((ix n : ℕ) : O))) := by
  refine closed_calls (U:=ready rootZero) (V:=[nodeRow 7 8]) rootZero_block.next (by decide) (by decide) fun n => ?_
  rw [← ix_succ,← power_copies]
  have := epsilon_jump.advances.index (finitePowerBlocks_rank (ix n)) (a:=0) rootZero_block (by decide)
  rwa [zero_add] at this

theorem fixed_block : Block fixedPair (ε_ ((ω:O)^(ω:O))) := by
  obtain ⟨b,h⟩ : ∃ b, Block fixedPair b := (InPlace.under (pivot:=0) unit fixedPair_place factor_block (by rw [lay_nil]; exact factor_block.root)).2
  suffices b = ε_ ((ω:O)^(ω:O)) from this ▸ h
  have c : Raw.case (stem++fixedPair) = .limit := by decide
  have calls : ∀ n, Call fixedPair n (ε_ ((ω:O)^((ix n : ℕ) : O))) := fun n => fixed_calls.call n
  have lim : IsSuccLimit ((ω:O)^(ω:O)) := isSuccLimit_opow_left isSuccLimit_omega0 omega0_ne_zero
  apply le_antisymm
  · refine le_of_forall_lt fun y ly => ?_
    obtain ⟨n,A,a,e,ra,l⟩ := calls_sup c h.rank ly
    have := (CallAt.here c e ra).seq ⟨b,h.rank⟩
    rw [hasRankRaw_unique this ((calls n).seq ⟨b,h.rank⟩)] at l
    exact l.trans (epsilon_jump.normal.strictMono ((opow_lt_opow_iff_right one_lt_omega0).mpr (Ordinal.natCast_lt_omega0 _)))
  · refine (epsilon_jump.normal.le_iff_forall_le lim).mpr fun y ly => ?_
    obtain ⟨k,hk⟩ := below_ww ly
    have kx : k ≤ ix k := by have := Nat.lt_two_pow_self (n:=k+1); unfold ix; omega
    refine le_trans (epsilon_jump.normal.strictMono.monotone (hk.le.trans ?_)) ((calls k).lt h).le
    exact (opow_le_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast kx)

/-- **At `ω^ω` the numbers are shifted**: `ε_(ω^ω)[n] = ε_(ω^(N-1))`, while `(ω^ω)[n] = ω^N`. -/
theorem fs_eps_ww (e : u.ord = ε_ ((ω:O)^(ω:O))) (n : ℕ) : (CNam.fs u n).ord = ε_ ((ω:O)^((2^(n+1)-1 : ℕ) : O)) :=
  (fixed_calls.call n).name (factor_cone.place factor_block fixedPair_place) fixed_block e

/-! ## Above a fixed point of ε -/

theorem zr_fix : ∀ m, ε_ (Calc.zr εF m) = Calc.zr εF m
  | 0 => core_epsilon
  | m+1 => zr_fixed epsilon_jump m

/-- The bases over the fixed point `z_m`. -/
def upB (m k : ℕ) : Pat := Product.sequence (posBase epsStep m) (feed epsStep (slot (posBase epsStep m))) k
/-- Their indices: `i_0 = z_m`, `i_(k+1) = i_k+ε_(i_k)`. -/
noncomputable def upI (m k : ℕ) : O := walkIndex εF (Calc.zr εF m) k

theorem upI_zero (m : ℕ) : upI m 0 = Calc.zr εF m := rfl
theorem upI_succ (m k : ℕ) : upI m (k+1) = upI m k+ε_ (upI m k) := walk_next _ _ _

theorem upB_block (m k : ℕ) : Block (upB m k) (ε_ (upI m k)) :=
  epsilon_jump.advances.feeds (a:=Calc.zr εF m) (by rw [zr_fix]; exact posBase_block epsilon_jump m) (posBase_len _ m) k

theorem upB_len (m k : ℕ) : 0 < (upB m k).length := by
  unfold upB Product.sequence; rw [List.length_append]; exact Nat.add_pos_left (posBase_len _ m) _

theorem upB_succ (m k : ℕ) : upB m (k+1) = upB m k ++ feed epsStep (slot (upB m k)) :=
  epsilon_jump.toSegment.feed.repeat_step (posBase_len _ m) k

theorem upB_cone (m k : ℕ) : InCone (stem++upB m k) := by
  have g := epsilon_jump
  refine ⟨0,reached_of_inplace g m ?_⟩
  rw [posBase_succ g]
  refine .pre ((List.prefix_append_right_inj _).mpr (upgrade_move epsStep _)) ?_
  rw [upgrade,cap_eq]
  have b1 := upB_block m 1
  rw [upB_succ,show upB m 0 = posBase epsStep m from sequence_zero ..] at b1
  refine inplace_close b1 (g.toSegment.feed.pos (slot_gt (posBase_len _ m))) (posBase_len _ m) k ?_
  exact .pre (sequence_mono ((Nat.le_succ k).trans (Nat.lt_two_pow_self (n:=k+1)).le)) (.refl _)

theorem up_frame (m k : ℕ) : Frame (upB m k) (upI m k) (upB m k) (ε_ (upI m k)) := by
  have b := upB_block m k
  have b1 := upB_block m (k+1)
  have c := upB_cone m (k+1)
  rw [upB_succ] at b1 c
  exact ⟨b,upB_len m k,b,c.place b1 (fed_inplace epsilon_jump b (omega0_opow_epsilon _) (upB_len m k) (.refl _)),upB_cone m k⟩

/-- **Limits above a fixed point**: for `α = i_k` and limits `0 < x < ε_α`: `ε_(α+x)[n] = ε_(α+x[n])`. -/
theorem fs_eps_up (m k : ℕ) (l : IsSuccLimit w.ord) (lt : w.ord < ε_ (upI m k)) (e : u.ord = ε_ (upI m k+w.ord)) (n : ℕ) :
    (CNam.fs u n).ord = ε_ (upI m k+(CNam.fs w n).ord) := (up_frame m k).lim l lt e n

/-- The last index: `x = ε_α`. -/
theorem fs_eps_up_top (m k : ℕ) (ew : w.ord = ε_ (upI m k)) (e : u.ord = ε_ (upI m (k+1))) (n : ℕ) :
    (CNam.fs u n).ord = ε_ (upI m k+(CNam.fs w n).ord) := by
  have f := up_frame m k
  exact letter_lim f.cone f.low f.base f.len f.room ew (by rw [← upI_succ]; exact e) (one_lt_omega0.trans (omega0_lt_epsilon _)) n

/-- **Successors above a fixed point**, also for `x = 0`. -/
theorem fs_eps_up_succ (m k : ℕ) (lt : x < ε_ (upI m k)) (e : u.ord = ε_ (upI m k+x+1)) (n : ℕ) :
    (CNam.fs u n).ord = tw (2^(n+1)+1) (ε_ (upI m k+x)*2) := by
  refine (up_frame m k).succ ?_ e n
  have l : IsSuccLimit (ε_ (upI m k)) := by
    rw [← omega0_opow_epsilon (upI m k)]; exact isSuccLimit_opow_left isSuccLimit_omega0 (epsilon_pos _).ne'
  rw [← Order.succ_eq_add_one]; exact l.succ_lt lt

/-- **These bases reach all indices up to the next fixed point.** -/
theorem walk_cover (m : ℕ) (gt : Calc.zr εF m < x) (h : ∀ y, Calc.zr εF m < y → y ≤ x → ε_ y ≠ y) :
    ∃ k, upI m k < x ∧ x ≤ upI m (k+1) := by
  have g := epsilon_jump
  have ex : ∃ k, x ≤ upI m k := by
    by_contra no
    simp only [not_exists,not_le] at no
    obtain ⟨ξ,hξ⟩ := (mem_range_deriv g.normal).mpr (zr_fix m)
    have s := g.eps.fix g.normal ξ
    rw [hξ] at s
    refine h (deriv εF (ξ+1)) ?_ ?_ (deriv_fp g.normal _)
    · rw [← hξ]; exact (isNormal_deriv εF).strictMono (lt_add_one ξ)
    · rw [← s]; exact Ordinal.iSup_le fun k => (no k).le
  have h1 := Nat.find_spec ex
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (n:=Nat.find ex) (by
    intro z; rw [z,upI_zero] at h1; exact absurd gt (not_lt.mpr h1))
  rw [hk] at h1
  exact ⟨k,not_le.mp (Nat.find_min ex (by omega)),h1⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fs_eps0
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Frame.lim
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Frame.succ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fs_eps_low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fs_eps_low_succ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fs_eps_ww
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fs_eps_up
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fs_eps_up_succ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fs_eps_up_top
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.walk_cover
