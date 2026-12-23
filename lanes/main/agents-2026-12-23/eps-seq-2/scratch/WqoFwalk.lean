import LogicUnity.CrossRepo.RoadCrossRootWqoFseg

/-!
# CROSS-ROOT: the sequences at `ε_x` from a base up to the next fixed point of ε

`FreeBase Z z`: a block `Z` of rank `ε_z` such that chain cones hold all `freeB Z k`, that is `Z` with `2^k-1` rounds of `feedTwo` (hypothesis; bases are in `WqoFzeta`).
`stair z 0 = z`, `stair z (k+1) = stair z k + ε_(stair z k)`; `freeB Z k` has the rank `ε_(stair z k)`.

* `stair_cover`: every `x > z` with no fixed point of ε in `(z,x]` is `stair z k + y` with `0 < y ≤ ε_(stair z k)`.
* For such `x` and `z = 0` or `ε_z = z`: **`FreeBase.succ`**, **`FreeBase.keep`** (`ε_x[n] = ε_(x[n])`), and the two exceptions **`FreeBase.drop`** (last term `ω^ω`)
  and **`FreeBase.jump`** (`x = ε_(stair z j)·ω`).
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
open LogicUnity.CrossRepo.DotCrossRootGapScalar LogicUnity.CrossRepo.DotCrossRootGapLift LogicUnity.CrossRepo.DotCrossRootGapEmit
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (feedTwo feedTwo_segment)
open BOGainMultiplication (stub)
open Order (IsSuccLimit)
variable {U V W X P Q D B Z : Pat} {a b c d e p x y z q r : O} {n m k i j : ℕ} {u v w : CNam} {g : ℕ → O}

/-! ## Calls above a prefix -/

/-- If a block has a prefix of smaller rank `p`, all its calls have ranks above `p`. -/
theorem Later.above (l : Later X g) (k : Block X b) (hU : Block U p) (pre : U <+: X) (lt : p < b) (n : ℕ) : p*ω ≤ g n := by
  obtain ⟨D,R,c,h,nr,_,kD,_,t,m⟩ := l.keeps k n
  have kt := m.block k
  have pr : stem++U <+: stem++(D++[t]) :=
    keep k.root m.reaches ((List.prefix_append_right_inj _).mpr pre) hU.rank kt.rank lt
  have pU : U <+: D := by
    rcases List.prefix_concat_iff.mp ((List.prefix_append_right_inj _).mp pr) with e|e
    · rw [e] at hU; exact absurd (hasRankRaw_unique hU.rank kt.rank) lt.ne
    · exact e
  obtain ⟨S,rfl⟩ := pU
  rw [List.append_assoc] at h
  obtain ⟨a,ka,g1⟩ := block_grow h (by simp [nr])
  rwa [hasRankRaw_unique ka.rank hU.rank] at g1

/-- **The calls of `ω^e`, `s+1 < e`, absorb everything below `ω^(s+1)`**, if a block of rank `ω^s` is a prefix of a chain block that is not smaller. -/
theorem calls_over (hB : Block (U++W) r) (q : InCone (stem++(U++W))) (hU : Block U (ω^d)) (le : (ω:O)^e ≤ r) (l : d+1 < e)
    (ev : v.ord = ω^e) (lt : c < ω^(d+1)) (n : ℕ) : c+(CNam.fs v n).ord = (CNam.fs v n).ord := by
  have pl : (ω:O)^d < ω^e := (opow_lt_opow_iff_right one_lt_omega0).mpr ((lt_add_one d).trans l)
  obtain ⟨X,k,dX⟩ : ∃ X, Block X (ω^e) ∧ InPlace (U++W) X := by
    rcases le.eq_or_lt with h|h
    · exact ⟨_,h ▸ hB,.refl _⟩
    · obtain ⟨X,k,t⟩ := carries hB h; exact ⟨X,k,t.forget⟩
  have pre : U <+: X := (List.prefix_append_right_inj _).mp
    (keep hB.root (dX.reaches hB) ((List.prefix_append_right_inj _).mpr (List.prefix_append U W)) hU.rank k.rank pl)
  have cX := q.place hB dX
  have ne : X ≠ [] := by
    rintro rfl
    have : (1:O) ≤ ω^d := Order.one_le_iff_pos.mpr (opow_pos d omega0_pos)
    exact (this.trans_lt pl).ne (hasRankRaw_unique unit.rank k.rank)
  rcases later_or_first k ne with ⟨f,L⟩|⟨t,L⟩
  · rw [(L.call n).name cX k ev]
    have ab := L.above k hU pre pl n
    obtain ⟨_,_,_,_,_,r⟩ := id L
    obtain ⟨_,_,bX⟩ := r n
    obtain ⟨s,hs⟩ := block_pow bX
    rw [hs] at ab ⊢
    exact Ordinal.add_of_omega0_opow_le (lt.trans_le (by rw [opow_add_one]; exact ab)) le_rfl
  · obtain ⟨D,m,bD⟩ := id L
    have rk : (ω:O)^e = t*ω := hasRankRaw_unique (m.block k).rank bD.first.rank
    obtain ⟨s,rfl⟩ := block_pow bD
    rw [← opow_add_one] at rk
    obtain rfl := (opow_right_inj one_lt_omega0).mp rk
    rw [(First.callAt L n).name cX (by rw [ev]; exact k.rank)]
    have ds : d+1 ≤ s := by rw [← Order.succ_eq_add_one s] at l; exact Order.lt_succ_iff.mp l
    exact Ordinal.add_of_omega0_opow_le (lt.trans_le ((opow_le_opow_iff_right one_lt_omega0).mpr ds)) (Ordinal.le_mul_left _ (by exact_mod_cast Nat.two_pow_pos _))

/-! ## A base that feeds itself -/

/-- The two rows `feedTwo` over a base of rank `ε_a`: rank `ε_(a+ε_a)`, and the base itself as an absorbed letter in place. -/
theorem feed_ok (h : Block U (ε_ a)) (l : 0 < U.length) :
    Block (U++feedTwo (slot U)) (ε_ (a+ε_ a)) ∧ InPlace (U++feedTwo (slot U)) (U++seg U (slot U)) := by
  have base : Block (ready U) ((ε_ a)^(ε_ a)) := h.diagonal_rank l
  have w := lift_rank h h l
  have t : U++feedTwo (slot U) = (U++[stub (slot U)])++[back (slot U) (slot (U++[stub (slot U)]))] := by
    simp [feedTwo,slot_add,List.append_assoc]
  have ip : InPlace (U++feedTwo (slot U)) (U++seg U (slot U)) := by
    rw [t,shift_eq]
    exact inplace_back h base l (by simp) (.refl _)
  refine ⟨?_,ip⟩
  have sq : phi a (ε_ a) = ε_ (a+ε_ a) := by
    conv_lhs => rw [← Compose.omega_eps a]
    exact phi_mul (epsilon_pos a)
  rw [sq] at w
  rw [shift_eq] at w
  have g := slot_gt l
  have e : slot U < slot (U++[stub (slot U)]) := by rw [slot_add]; simp
  have c : copied (stem++(U++[stub (slot U)])++[back (slot U) (slot (U++[stub (slot U)]))]) =
      some (lay (slot U-3) (ready U) U) := copy_back h.root.valid base.root.valid l (by simp)
  rw [t]
  exact transient_rank base (back_upper g e) (back_at g e) (back_stable l base.root.stable ⟨[],rfl⟩ _) c w.root w.rank

/-- `k` rounds. -/
def freeB (Z : Pat) (k : ℕ) : Pat := Product.sequence Z (feedTwo (slot Z)) k
theorem freeB_zero (Z : Pat) : freeB Z 0 = Z := sequence_zero ..
theorem freeB_len (l : 0 < Z.length) (k : ℕ) : 0 < (freeB Z k).length := by
  unfold freeB Product.sequence; rw [List.length_append]; exact Nat.add_pos_left l _
theorem freeB_succ (l : 0 < Z.length) (k : ℕ) : freeB Z (k+1) = freeB Z k ++ feedTwo (slot (freeB Z k)) := feedTwo_segment.repeat_step l k

/-- The hypotheses: a block of rank `ε_z` such that all rounds of `feedTwo` over it are in a chain cone. -/
structure FreeBase (Z : Pat) (z : O) : Prop where
  block : Block Z (ε_ z)
  len : 0 < Z.length
  cone : ∀ k, InCone (stem++freeB Z k)

/-- One closing row is enough. -/
theorem FreeBase.of_close (h : Block Z (ε_ z)) (l : 0 < Z.length) (c : InCone (stem++closeAt Z (feedTwo (slot Z)))) (b : Block (closeAt Z (feedTwo (slot Z))) x) : FreeBase Z z :=
  ⟨h,l,fun k => c.place b (inplace_close (feed_ok h l).1 (by simp [feedTwo]) l k (.pre (sequence_mono (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))) (.refl _)))⟩

/-- The indices of the rounds: `i_0 = z`, `i_(k+1) = i_k+ε_(i_k)`. -/
noncomputable def stair (z : O) (k : ℕ) : O := walkIndex εF z k
theorem stair_zero : stair z 0 = z := rfl
theorem stair_succ : stair z (k+1) = stair z k+ε_ (stair z k) := walk_next _ _ _
theorem stair_lt : stair z k < stair z (k+1) := by
  rw [stair_succ]; conv_lhs => rw [← add_zero (stair z k)]
  exact (add_lt_add_iff_left _).mpr (epsilon_pos _)

theorem FreeBase.rank (h : FreeBase Z z) : ∀ k, Block (freeB Z k) (ε_ (stair z k))
  | 0 => by rw [freeB_zero]; exact h.block
  | k+1 => by rw [freeB_succ h.len,stair_succ]; exact (feed_ok (h.rank k) (freeB_len h.len k)).1

theorem FreeBase.frame (h : FreeBase Z z) (k : ℕ) : SegFrame (freeB Z k) (stair z k) (freeB Z k) (ε_ (stair z k)) := by
  have b := h.rank k
  have b1 := h.rank (k+1)
  have c := h.cone (k+1)
  rw [freeB_succ h.len] at b1 c
  exact ⟨b,freeB_len h.len k,by rw [Compose.omega_eps]; exact b,c.place b1 (feed_ok b (freeB_len h.len k)).2,h.cone k⟩

/-- **These rounds reach all indices up to the next fixed point of ε.** -/
theorem stair_cover (gt : z < x) (nf : ∀ y, z < y → y ≤ x → ε_ y ≠ y) : ∃ k y, y ≠ 0 ∧ y ≤ ε_ (stair z k) ∧ x = stair z k+y := by
  have g := epsilon_jump
  have ex : ∃ k, x ≤ stair z k := by
    by_contra no
    simp only [not_exists,not_le] at no
    set s : O := ⨆ k, stair z k with hs
    have le : s ≤ x := Ordinal.iSup_le fun k => (no k).le
    have zs : z < s := lt_of_lt_of_le (stair_lt (z:=z) (k:=0)) (Ordinal.le_iSup (stair z) 1)
    refine nf s zs le (le_antisymm ?_ g.normal.strictMono.le_apply)
    have : ε_ s = ⨆ k, ε_ (stair z k) := g.normal.map_iSup bddAbove_of_small
    rw [this]
    refine Ordinal.iSup_le fun k => ?_
    have := Ordinal.le_iSup (stair z) (k+1)
    rw [stair_succ] at this
    exact le_add_self.trans this
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (n:=Nat.find ex) (by
    intro e; have h1 := Nat.find_spec ex; rw [e,stair_zero] at h1; exact absurd gt (not_lt.mpr h1))
  have h1 := Nat.find_spec ex
  rw [hk,stair_succ] at h1
  have h2 : stair z k < x := not_le.mp (Nat.find_min ex (by omega))
  have e := Ordinal.add_sub_cancel_of_le h2.le
  refine ⟨k,x-stair z k,fun q => ?_,?_,e.symm⟩
  · rw [q,add_zero] at e; exact h2.ne e
  · exact (add_le_add_iff_left (stair z k)).mp (by rw [e]; exact h1)

/-! ## The law -/

theorem eps_pow (a : O) : (ω:O)^ε_ a = ε_ a := omega0_opow_epsilon a
theorem stair_le (z : O) (k : ℕ) : stair z k ≤ ε_ (stair z k) := epsilon_jump.normal.strictMono.le_apply

/-- A power that divides `ω^d` divides the next index, `d = ε_(i_k)`. -/
theorem stair_dvd (h : (ω:O)^e ∣ ω^ε_ (stair z k)) : (ω:O)^e ∣ stair z (k+1) := by
  rw [stair_succ]
  rcases (stair_le z k).lt_or_eq with l|l
  · rw [← eps_pow (stair z k)] at l ⊢
    rwa [Ordinal.add_of_omega0_opow_le l le_rfl]
  · rw [← l] at h ⊢
    have : (ω:O)^stair z k = stair z k := by conv_lhs => rw [l,eps_pow]
                                             exact l.symm
    rw [this] at h; exact dvd_add h h

theorem stair_small : stair z (k+1) < (ω:O)^(ε_ (stair z k)+1) := by
  have p := isPrincipal_add_omega0_opow (ε_ (stair z k)+1)
  have l : ε_ (stair z k) < (ω:O)^(ε_ (stair z k)+1) := by
    conv_lhs => rw [← eps_pow]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one _)
  rw [stair_succ]; exact p ((stair_le z k).trans_lt l) l

/-- Either `ω^e` divides the index `i_k`, or `i_k` vanishes before `ω^e`. -/
theorem stair_kinds (zz : z = 0 ∨ ε_ z = z) (y : (ω:O)^e ≤ ε_ (stair z k)) :
    (ω:O)^e ∣ stair z k ∨ ∃ j, k = j+1 ∧ ε_ (stair z j)+1 ≤ e := by
  rcases k with _|j
  · left
    rcases zz with rfl|f
    · exact dvd_zero _
    · rw [stair_zero] at y ⊢
      rw [f] at y
      have w : (ω:O)^z = z := by conv_lhs => rw [← f,eps_pow]
                                 exact f
      rw [← w] at y ⊢
      exact opow_dvd_opow _ ((opow_le_opow_iff_right one_lt_omega0).mp y)
  · rcases le_or_gt e (ε_ (stair z j)) with l|l
    · exact .inl (stair_dvd (opow_dvd_opow _ l))
    · exact .inr ⟨j,rfl,by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt l⟩

/-- A nonzero multiple of `ω^e` stays one after any summand. -/
theorem dvd_after (h : (ω:O)^e ∣ c) (c0 : c ≠ 0) (a : O) : (ω:O)^e ∣ a+c := by
  have p : (ω:O)^e ≠ 0 := (opow_pos e omega0_pos).ne'
  obtain ⟨m,rfl⟩ := h
  have lt : a%(ω:O)^e < ω^e := Ordinal.mod_lt a p
  have m0 : m ≠ 0 := by rintro rfl; exact c0 (mul_zero _)
  have ab : a%(ω:O)^e+ω^e*m = ω^e*m := Ordinal.add_of_omega0_opow_le lt (Ordinal.le_mul_left _ (pos_iff_ne_zero.mpr m0))
  rw [← Ordinal.div_add_mod a (ω^e),add_assoc,ab,← mul_add]
  exact dvd_mul_right _ _

theorem FreeBase.succ (h : FreeBase Z z) (ge : z ≤ y) (nf : ∀ r, z < r → r ≤ y+1 → ε_ r ≠ r) (eu : u.ord = ε_ (y+1)) (n : ℕ) :
    (CNam.fs u n).ord = tw (2^(n+1)+1) (ε_ y*2) := by
  obtain ⟨k,r,r0,le,e⟩ := stair_cover (ge.trans_lt (lt_add_one y)) nf
  have ky : stair z k ≤ y := by
    rw [← Order.lt_succ_iff,Order.succ_eq_add_one,e]
    conv_lhs => rw [← add_zero (stair z k)]
    exact (add_lt_add_iff_left _).mpr (pos_iff_ne_zero.mpr r0)
  obtain ⟨s,rfl⟩ : ∃ s, y = stair z k+s := ⟨y-stair z k,(Ordinal.add_sub_cancel_of_le ky).symm⟩
  rw [add_assoc] at e
  obtain rfl := (add_right_inj _).mp e
  exact (h.frame k).succ le eu n

/-- **The first exception**: a last term `ω^ω` gives `ω^(N-1)`, while `x[n]` has `ω^N` (`drop_value`). -/
theorem FreeBase.drop (h : FreeBase Z z) (zz : z = 0 ∨ ε_ z = z) (gt : z < x) (nf : ∀ r, z < r → r ≤ x → ε_ r ≠ r) (t : LastTerm x c ω) (eu : u.ord = ε_ x) (n : ℕ) :
    (CNam.fs u n).ord = ε_ (c+ω^((2^(n+1)-1 : ℕ) : O)) := by
  obtain ⟨k,y,y0,le,rfl⟩ := stair_cover gt nf
  obtain ⟨_,_,c',e,_,_,_,s,_⟩ := (h.frame k).letter y0 le
  have ey : (ω:O)^e ≤ y := le_add_self.trans_eq s.1.symm
  have key : (ω:O)^e ∣ stair z k+c' → c = stair z k+c' ∧ ω = e := fun d => t.unique ⟨by rw [add_assoc,← s.1],d⟩
  have fin : (ω:O)^e ∣ stair z k+c' → (CNam.fs u n).ord = ε_ (c+ω^((2^(n+1)-1 : ℕ) : O)) := fun d => by
    obtain ⟨rfl,rfl⟩ := key d
    rw [(h.frame k).drop le s eu n,add_assoc]
  by_cases c0 : c' = 0
  · subst c0
    rcases stair_kinds zz (ey.trans le) with d|⟨j,rfl,l⟩
    · exact fin (by rwa [add_zero])
    · exfalso
      have s1 := s.1
      rw [zero_add] at s1
      have := t.unique (d:=0) (q:=e) ⟨by
        rw [s1,zero_add]
        exact Ordinal.add_of_omega0_opow_le (stair_small.trans_le ((opow_le_opow_iff_right one_lt_omega0).mpr l)) le_rfl,dvd_zero _⟩
      rw [← this.2] at l
      exact absurd ((lt_add_one _).trans_le l) (not_lt.mpr ((omega0_lt_epsilon _).le))
  · exact fin (dvd_after s.2 c0 _)

/-- **The rule at limits**: `ε_x[n] = ε_(x[n])`, unless the last term of `x` is `ω^ω` or `x = ε_(i_j)·ω`. -/
theorem FreeBase.keep (h : FreeBase Z z) (zz : z = 0 ∨ ε_ z = z) (gt : z < x) (nf : ∀ r, z < r → r ≤ x → ε_ r ≠ r) (t : LastTerm x c e) (e0 : e ≠ 0) (ne : e ≠ ω)
    (nj : ∀ j, x ≠ ε_ (stair z j)*ω) (ew : w.ord = x) (eu : u.ord = ε_ x) (n : ℕ) : (CNam.fs u n).ord = ε_ (CNam.fs w n).ord := by
  obtain ⟨k,y,y0,le,rfl⟩ := stair_cover gt nf
  obtain ⟨_,_,c',f,_,_,_,s,_⟩ := (h.frame k).letter y0 le
  have ey : (ω:O)^f ≤ y := le_add_self.trans_eq s.1.symm
  obtain ⟨r,hr⟩ := CNam.ord_onto (x:=y) ((le_add_self.trans_eq ew.symm).trans_lt w.ord_lt)
  obtain ⟨_,p,_,hp⟩ := names_for (ew ▸ w.ord_lt) t
  have fin : (ω:O)^f ∣ stair z k+c' → (CNam.fs u n).ord = ε_ (CNam.fs w n).ord := fun d => by
    obtain ⟨rfl,rfl⟩ := t.unique ⟨by rw [add_assoc,← s.1],d⟩
    rw [(h.frame k).keep le s e0 ne hr eu n,fs_split (ew.trans t.1) t.2 (last_lim e0) hp n,fs_split (hr.trans s.1) s.2 (last_lim e0) hp n,add_assoc]
  by_cases c0 : c' = 0
  · subst c0
    rcases stair_kinds zz (ey.trans le) with d|⟨j,rfl,l⟩
    · exact fin (by rwa [add_zero])
    · have s1 := s.1
      rw [zero_add] at s1
      have xe : stair z (j+1)+y = ω^f := by
        rw [s1]
        exact Ordinal.add_of_omega0_opow_le (stair_small.trans_le ((opow_le_opow_iff_right one_lt_omega0).mpr l)) le_rfl
      obtain ⟨rfl,rfl⟩ := t.unique (d:=0) (q:=f) ⟨by rw [zero_add]; exact xe,dvd_zero _⟩
      have l' : ε_ (stair z j)+1 < e := by
        refine lt_of_le_of_ne l fun q => nj j ?_
        rw [xe,← q,opow_add_one,eps_pow]
      obtain rfl : r = p := CNam.ord_inj (by rw [hr,hp,s1])
      obtain rfl : w = r := CNam.ord_inj (by rw [ew,hp,xe])
      rw [(h.frame (j+1)).keep le s e0 ne hr eu n]
      have b := h.rank (j+1)
      have q := h.cone (j+1)
      rw [freeB_succ h.len] at b q
      rw [calls_over b q ((eps_pow (stair z j)).symm ▸ h.rank j) (s1 ▸ le) l' hp stair_small n]
  · exact fin (dvd_after s.2 c0 _)

/-- **The second exception**: at `x = ε_(i_j)·ω` the index `i_(j+1)` is not absorbed: `ε_x[n] = ε_(i_(j+1)+ε_(i_j)·N)`, while `x[n] = ε_(i_j)·N`. -/
theorem FreeBase.jump (h : FreeBase Z z) (j : ℕ) (ew : w.ord = ε_ (stair z j)*ω) (eu : u.ord = ε_ (ε_ (stair z j)*ω)) (n : ℕ) :
    (CNam.fs u n).ord = ε_ (stair z (j+1)+ε_ (stair z j)*((2^(n+1) : ℕ) : O)) ∧ (CNam.fs w n).ord = ε_ (stair z j)*((2^(n+1) : ℕ) : O) := by
  have xp : ε_ (stair z j)*ω = ω^(ε_ (stair z j)+1) := by rw [opow_add_one,eps_pow]
  have fw : (CNam.fs w n).ord = ε_ (stair z j)*((2^(n+1) : ℕ) : O) := by
    obtain ⟨p,hp⟩ := CNam.ord_onto (x:=ε_ (stair z j)) (lt_of_le_of_lt (Ordinal.le_mul_left _ omega0_pos) (ew ▸ w.ord_lt))
    obtain rfl : w = p.mulW := CNam.ord_inj (by rw [CNam.ord_mulW,ew,hp])
    rw [CNam.fs_mulW_indec (CNam.indec_pow.mpr ⟨_,hp.trans (eps_pow _).symm⟩),CNam.ord_nsmul,hp]
  refine ⟨?_,fw⟩
  have g := epsilon_jump
  have lt : ε_ (stair z j)+1 < ε_ (stair z (j+1)) := by
    have l : IsSuccLimit (ε_ (stair z (j+1))) := by
      rw [← eps_pow]; exact isSuccLimit_opow_left isSuccLimit_omega0 (epsilon_pos _).ne'
    rw [← Order.succ_eq_add_one]; exact l.succ_lt (g.normal.strictMono stair_lt)
  have le : ε_ (stair z j)*ω ≤ ε_ (stair z (j+1)) := by
    rw [xp]; conv_rhs => rw [← eps_pow]
    exact (opow_le_opow_iff_right one_lt_omega0).mpr lt.le
  have ab : stair z (j+1)+ε_ (stair z j)*ω = ε_ (stair z j)*ω := by
    rw [xp]; exact Ordinal.add_of_omega0_opow_le stair_small le_rfl
  have r := (h.frame (j+1)).keep le (c:=0) (e:=ε_ (stair z j)+1) ⟨by rw [zero_add]; exact xp,dvd_zero _⟩ (by rw [← Order.succ_eq_add_one]; exact Order.succ_ne_bot _)
    (((omega0_lt_epsilon _).trans (lt_add_one _)).ne') ew (by rw [ab]; exact eu) n
  rw [r,fw]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.calls_over
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.stair_cover
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.FreeBase.frame
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.FreeBase.succ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.FreeBase.drop
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.FreeBase.keep
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.FreeBase.jump
