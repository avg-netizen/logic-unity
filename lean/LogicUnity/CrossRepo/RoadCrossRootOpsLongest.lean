import LogicUnity.CrossRepo.RoadCrossRootOpsRowNorm
import LogicUnity.CrossRepo.RoadCrossRootOpsIndex

/-!
# CROSS-ROOT: the longest run for a number of rows

`longest t d ρ L k`: the largest final counter of a run from `k`, over all tapes of all chain cones with at most `L` rows and rank below `ρ`. (`longest_max`: a maximum.)
* `TopRows ρ L M`: `M` is the largest rank of such a tape. **`top_eps0`**: below `ε₀` it is the tower `tt (L-2)`. **`top_low`**: below `ε_(ω^ω)` it is `ε_(ω^(L-8))`, for `L ≥ 8`.
  `top_all`: without a bound it is the rank of the first `L` rows of the chain roots.
* **`longest_name`**: if only rule 3 counts, `longest = H_M k` for `k ≥ L-2`. `longest_fast`: the same for `fastT` and `F_M`.
* **`longest_all`**: every step counted, all `k`, `M ≥ ω`: `H_M k ≤ longest` and `longest + 4 ≤ F_M (S+4)`, `S = m²+3m`, `m = max k L`.
* **`longest_tower`**: below `ε₀`, `L = n+3 ≥ 5`: `F_(tt n) k ≤ longest` and `2^(longest+4) ≤ F_(tt n) (2^(S+4))`: the same tower `tt (L-3)` on both sides.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Order (IsSuccLimit)
open Function (iterate_succ_apply iterate_succ_apply')
open Tm
open RawFrozenSuffixCopy RawIsolatedProduct
variable {a b ρ x y : O} {d i j k m n t L : ℕ} {A P Q W : Pat}

/-! ## The maximum -/

/-- A tape of a chain cone with rank `x < ρ` and at most `L` rows. -/
def InRows (ρ : O) (L : ℕ) (P : Pat) (x : O) : Prop := (∃ i, Reaches (family epsStep i) P) ∧ HasRankRaw P x ∧ x < ρ ∧ P.length ≤ L

/-- **The largest final counter.** -/
noncomputable def longest (t d : ℕ) (ρ : O) (L k : ℕ) : ℕ := sSup {m | ∃ P x, ∃ h : InRows ρ L P x, m = runK t d P ⟨x,h.2.1⟩ k}

theorem base_cone (i : ℕ) : Reaches (family epsStep i) base := by
  have h := (rootAt epsilon_jump i).1
  exact reach_pre h h.valid.starts (by decide)
theorem longest_bdd (t d : ℕ) (ρ : O) (L k : ℕ) : BddAbove {m | ∃ P x, ∃ h : InRows ρ L P x, m = runK t d P ⟨x,h.2.1⟩ k} := by
  classical
  let f : Pat → ℕ := fun P => if r : Ranked P then runK t d P r k else 0
  refine (((finite_tapes L).image f).subset ?_).bddAbove
  rintro m ⟨P,x,h,rfl⟩
  obtain ⟨i,w⟩ := h.1
  refine ⟨P,⟨((rootAt epsilon_jump i).1.reached w).valid,h.2.2.2⟩,?_⟩
  exact dif_pos (⟨x,h.2.1⟩ : Ranked P)
/-- `longest` is attained, and no run is longer. -/
theorem longest_max (hρ : 0 < ρ) (hL : 2 ≤ L) (t d k : ℕ) :
    (∃ P x, ∃ h : InRows ρ L P x, longest t d ρ L k = runK t d P ⟨x,h.2.1⟩ k) ∧ ∀ P x (h : InRows ρ L P x), runK t d P ⟨x,h.2.1⟩ k ≤ longest t d ρ L k := by
  have b : InRows ρ L base 0 := ⟨⟨0,base_cone 0⟩,.zero (by decide),hρ,hL⟩
  exact ⟨Nat.sSup_mem (s:={m | ∃ P x, ∃ h : InRows ρ L P x, m = runK t d P ⟨x,h.2.1⟩ k}) ⟨_,base,0,b,rfl⟩ (longest_bdd t d ρ L k),fun P x h => le_csSup (longest_bdd t d ρ L k) ⟨P,x,h,rfl⟩⟩

/-! ## The largest rank -/

/-- `M` is the largest rank of a tape of a chain cone with at most `L` rows and rank below `ρ`. -/
def TopRows (ρ : O) (L : ℕ) (M : CNam) : Prop := (∃ P, InRows ρ L P M.ord) ∧ ∀ P x, InRows ρ L P x → x ≤ M.ord

/-- **A chain of prefixes in all cones with ranks up to `ρ`** gives the largest ranks. -/
theorem top_chain {A : ℕ → Pat} {a : ℕ → O} (hw : ∀ i n, Reaches (family epsStep i) (A n)) (ha : ∀ n, HasRankRaw (A n) (a n)) (pre : ∀ n, A n <+: A (n+1))
    (mono : StrictMono a) (lt : ∀ n, a n < ρ) (sup : ∀ x < ρ, ∃ n, x < a n) {M : CNam} (hM : M.ord = a n) (hL : (A n).length = L) : TopRows ρ L M := by
  subst hL
  refine ⟨⟨A n,⟨0,hw 0 n⟩,hM ▸ ha n,hM ▸ lt n,le_rfl⟩,fun P x ⟨⟨i,w⟩,r,l,len⟩ => ?_⟩
  have up : ∀ {m k}, m ≤ k → A m <+: A k := fun {m k} h => by
    induction h with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (pre _)
  obtain ⟨m,hm⟩ := sup x l
  rw [hM]
  exact prefix_max (rootAt epsilon_jump i).1 (hw i (max m n)) (ha _) (up (le_max_right _ _)) (ha n) w r (hm.trans_le (mono.monotone (le_max_left _ _))) len

/-- The tapes of the towers. -/
def towerT : ℕ → Pat
  | 0 => stem
  | m+1 => stem ++ tow none m
theorem tv_none : ∀ m, tv none m = tt (m+1)
  | 0 => by simp [tv,bv,tt]
  | m+1 => by
    rw [tv,tv_none m]
    cases m with
    | zero => simp [tt]
    | succ m =>
      have : tt (m+1)+tt (m+2) = tt (m+2) := add_of_omega0_opow_le ((opow_lt_opow_iff_right one_lt_omega0).mpr (tt_mono (Nat.lt_succ_self m))) le_rfl
      change ω^tt (m+1)*ω^tt (m+2) = ω^tt (m+2)
      rw [← opow_add,this]
theorem towerT_len : ∀ m, (towerT m).length = m+3
  | 0 => rfl
  | m+1 => by rw [towerT,List.length_append,tow_rows,show stem.length = 3 from rfl]; omega
theorem towerT_rank : ∀ m, HasRankRaw (towerT m) (tt (m+1))
  | 0 => by rw [tt,tt,opow_zero]; exact stem_rank
  | m+1 => by
    have := (Compose.Tm.tow_block (g:=none) trivial m).rank
    rw [tv_none] at this; exact this
theorem towerT_pre : ∀ m, towerT m <+: towerT (m+1)
  | 0 => List.prefix_append _ _
  | _+1 => (List.prefix_append_right_inj _).mpr (List.prefix_append _ _)
theorem towerT_cone (i : ℕ) : ∀ m, Reaches (family epsStep i) (towerT m)
  | 0 => reach_pre (rootAt epsilon_jump i).1 (stem_in i) (by decide)
  | m+1 => by
    obtain ⟨ne,ve⟩ := eT_spec none m
    have l0 : val (eT none m) < ε₀ := by
      refine (right_le_opow _ one_lt_omega0).trans_lt ?_
      rw [ve,tv_none]; exact tt_lt _
    have nf : Nf (cons (eT none m) z) := nf_cons ne trivial (opow_pos _ omega0_pos)
    have vc : val (cons (eT none m) z) < powerLimit := low0 (by rw [val_cons,val,add_zero]; exact eps0_pow l0)
    have e : pTape (cons (eT none m) z) = tow none m := by
      rw [pTape_cons nf ne,sT_eq (g:=none) (n:=m) (s:=z) ne trivial ⟨le_rfl,eT_mono none (Nat.lt_succ_self m)⟩ (by simp [val])]
      change product (layer 1 (tow none m) []) [] = _
      simp [product,layer,relabel,liftAt]
    have := least_reached epsilon_jump i nf vc
    rwa [e] at this

/-- **Below ε₀ the tower of height `L-2` is the largest rank**, `L = m+3`. -/
theorem top_eps0 {M : CNam} (m : ℕ) (hM : M.ord = tt (m+1)) : TopRows ε₀ (m+3) M :=
  top_chain (A:=towerT) (a:=fun m => tt (m+1)) towerT_cone towerT_rank towerT_pre (fun _ _ h => tt_mono (Nat.succ_lt_succ h)) (fun _ => tt_lt _)
    (fun x hx => by
      have a := (hgt_le (nt x).2 (hgt (nt x).1)).mp le_rfl
      rw [nt_repr hx] at a; exact ⟨_,a⟩) hM (towerT_len m)

/-- The tapes of `ε_(ω^m)`. -/
def wPowN (m : ℕ) : NONote := ⟨.oadd (ONote.ofNat m) 1 0,by haveI := ONote.nf_ofNat m; exact ONote.NF.oadd_zero _ _⟩
theorem wPowN_repr (m : ℕ) : (wPowN m).repr = ω^(m:O) := by
  change (ONote.oadd (ONote.ofNat m) 1 0).repr = _
  simp [ONote.repr]
def epsW (m : ℕ) : Pat := stem ++ Product.sequence rootZero (Product.placed epsStep (finitePowerBlocks m) (slot rootZero)) 1
theorem bot_wPowN (m : ℕ) : stem ++ bot (some (wPowN m)) = epsW m := by
  have e : (natOf (ONote.ofNat m)).getD 0 = m := by cases m <;> rfl
  change stem ++ epsilonBody (epsDig (.oadd (ONote.ofNat m) 1 0)) = _
  rw [epsDig,e]; rfl
theorem wPowN_low (m : ℕ) : (wPowN m).repr < (ω:O)^(ω:O) := by
  rw [wPowN_repr]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 m)
theorem epsW_rank (m : ℕ) : HasRankRaw (epsW m) (ε_ (ω^(m:O))) := by
  rw [← bot_wPowN,← wPowN_repr]; exact (eps_base (wPowN_low m)).1.rank
theorem epsW_len (m : ℕ) : (epsW m).length = m+8 := by
  simp only [epsW,Product.sequence,Product.placed,relabel,List.length_append,List.length_map,finitePowerBlocks,RawTransientClosure.copies_len]
  have a : stem.length = 3 := rfl
  have b : rootZero.length = 3 := rfl
  have c : ∀ j, (epsStep j).length = 2 := fun _ => rfl
  have e : atomRows.length = 1 := rfl
  rw [a,b,c,e]; omega
theorem epsW_pre (m : ℕ) : epsW m <+: epsW (m+1) := by
  refine (List.prefix_append_right_inj _).mpr ((List.prefix_append_right_inj _).mpr ?_)
  simp only [RawTransientClosure.copies,List.nil_append]
  exact List.IsPrefix.map _ ((List.prefix_append_right_inj _).mpr (List.IsPrefix.map _ (copies_mono (Nat.le_succ m) _ _)))
theorem epsW_cone (i m : ℕ) : Reaches (family epsStep i) (epsW m) := by
  have l : val (ep (wPowN m) z) < powerLimit := by
    rw [val,val,add_zero]; exact base_step.normal.strictMono (wPowN_low m)
  have := least_reached epsilon_jump i (nf_atom (wPowN m)) l
  have e : pTape (ep (wPowN m) z) = bot (some (wPowN m)) := by
    change product (bot (some (wPowN m))) (pT 0 z) = _
    simp [pT,product,liftAt]
  rwa [e,bot_wPowN] at this

/-- **Below `ε_(ω^ω)` the largest rank is `ε_(ω^(L-8))`**, `L = m+8`. -/
theorem top_low {M : CNam} (m : ℕ) (hM : M.ord = ε_ (ω^(m:O))) : TopRows powerLimit (m+8) M :=
  top_chain (A:=epsW) (a:=fun m : ℕ => ε_ ((ω:O)^(m:O))) epsW_cone epsW_rank epsW_pre
    (fun _ _ h => base_step.normal.strictMono ((opow_lt_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast h)))
    (fun m => base_step.normal.strictMono ((opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 m)))
    (fun x hx => by
      obtain ⟨c,hc,xc⟩ := (base_step.normal.lt_iff_exists_lt (isSuccLimit_opow_left isSuccLimit_omega0 omega0_ne_zero)).mp hx
      obtain ⟨e,he,ce⟩ := ((isNormal_opow one_lt_omega0).lt_iff_exists_lt isSuccLimit_omega0).mp hc
      obtain ⟨n,rfl⟩ := lt_omega0.mp he
      exact ⟨n,xc.trans (base_step.normal.strictMono ce)⟩) hM (epsW_len m)

/-- **Without a bound on the rank**: the first `L` rows of a chain root have the largest rank. -/
theorem top_all {M : CNam} (hL : 2 ≤ L) (hi : L < (family epsStep i).length) (hM : HasRankRaw ((family epsStep i).take L) M.ord) : TopRows (PointerCover.Stack.height εF) L M := by
  have len : ((family epsStep i).take L).length = L := by rw [List.length_take]; omega
  refine ⟨⟨_,⟨i,reach_pre (rootAt epsilon_jump i).1 (List.take_prefix _ _) (by omega)⟩,hM,CNam.ord_lt _,len.le⟩,fun P x ⟨⟨j,w⟩,r,_,l⟩ => ?_⟩
  -- a root above both, and one more, so that its rank is larger
  have o : family epsStep i <+: family epsStep (max i j+1) := ordered (by omega)
  have hN := rootAt epsilon_jump (max i j+1)
  have wP := CNam.cone_up (by omega : j ≤ max i j+1) w
  obtain ⟨y,ly,ry⟩ := reach_rank (CNam.cone_up (by omega : j ≤ max i j) w) (rootAt epsilon_jump (max i j)).2
  obtain rfl := hasRankRaw_unique r ry
  exact prefix_max hN.1 (.refl _) hN.2 ((List.take_prefix _ _).trans o) hM wP r (ly.trans_lt (ceiling_strict epsilon_jump (Nat.lt_succ_self _))) (by omega)

/-! ## The longest runs -/

namespace CNam
variable {M u v : CNam}

theorem name_of (w : Reaches (family epsStep i) P) (r : HasRankRaw P x) : ∃ u : CNam, u.ord = x := ⟨ofTape P (.path w),ord_ofTape _ r⟩

/-- **Only rule 3 counts: the longest run is `H_M`**, for `k ≥ L-2`. -/
theorem longest_name (T : TopRows ρ L M) (hL : 2 ≤ L) (hk : L ≤ k+2) : longest 0 0 ρ L k = hardy M k := by
  obtain ⟨⟨A,hA⟩,H⟩ := T
  obtain ⟨⟨P,x,h,e⟩,up⟩ := longest_max (zero_le.trans_lt hA.2.2.1) hL 0 0 k
  refine le_antisymm ?_ (by have := up A _ hA; rwa [run_name hA.1 hA.2.1] at this)
  have l := H P x h
  obtain ⟨⟨i,w⟩,r,_,len⟩ := id h
  obtain ⟨u,rfl⟩ := name_of w r
  rw [e,run_name ⟨i,w⟩ r]
  exact hardy_down (down_rows w r (le_ord.mpr l) (len.trans hk))

/-- **The same for the fast-growing functions of the tapes**: `F_M` is the largest, and it is attained. -/
theorem longest_fast (T : TopRows ρ L M) (hk : L ≤ k+2) :
    (∀ P x (h : InRows ρ L P x), fastT ⟨P,x,h.2.1⟩ k ≤ fast M k) ∧ ∃ P, ∃ h : InRows ρ L P M.ord, fastT ⟨P,_,h.2.1⟩ k = fast M k := by
  obtain ⟨⟨A,hA⟩,H⟩ := T
  refine ⟨fun P x h => ?_,A,hA,fastT_name hA.1 hA.2.1 k⟩
  have l := H P x h
  obtain ⟨⟨i,w⟩,r,_,len⟩ := id h
  obtain ⟨u,rfl⟩ := name_of w r
  rw [fastT_name ⟨i,w⟩ r]
  exact fast_down (down_rows w r (le_ord.mpr l) (len.trans hk))

theorem down_odown (hu : u.ord ≤ ceilingAt (stage εF i)) (D : Down k u v) : ODown (coneSeq (family epsStep i)) k u.ord v.ord := by
  induction D with
  | refl => exact .refl
  | @tail b c D s ih =>
    refine ih.tail ?_
    obtain ⟨z,rfl⟩ := s
    cases q : b.kindC with
    | zero => exact absurd (zero_iff.mp q) z
    | succ => obtain ⟨w,rfl⟩ := succ_iff.mp q; rw [fs_succ]; exact .inl (by rw [ord_add,ord_one])
    | limit => exact .inr ⟨(b.kindC_spec _).mp q,(coneSeq_fs i ((le_ord.mp (Down.le D)).trans hu) q k).symm⟩

/-- The common upper bound. -/
theorem longest_hG (T : TopRows ρ L M) (hL : 2 ≤ L) (k : ℕ) : ∃ i, M.ord ≤ ceilingAt (stage εF i) ∧
    longest 1 1 ρ L k ≤ hG chainG (coneSeq (family epsStep i)) M.ord (chainS (max k L)) := by
  obtain ⟨⟨A,hA⟩,H⟩ := T
  obtain ⟨⟨P,x,h,e⟩,-⟩ := longest_max (zero_le.trans_lt hA.2.2.1) hL 1 1 k
  have l := H P x h
  obtain ⟨⟨i,w⟩,r,_,len⟩ := id h
  obtain ⟨u,rfl⟩ := name_of w r
  obtain ⟨m,wP,wA⟩ := cone_two ⟨i,w⟩ hA.1
  have c := chain_le wA hA.2.1
  obtain ⟨g,rR⟩ := rootAt epsilon_jump m
  have B := hG_both (g:=chainG) (cone_system g rR) chainG_mono chainG_ge (x:=M.ord) c
  have Bu := hG_both (g:=chainG) (cone_system g rR) chainG_mono chainG_ge (x:=u.ord) (l.trans c)
  refine ⟨m,c,?_⟩
  rw [e]
  refine (run_chain wP r k).trans ((Bu.1 (chainS_mono (max_le_max le_rfl len))).trans (B.2 _ _ (down_odown c (down_rows wP r (le_ord.mpr l) ?_))))
  have : L ≤ max k L := le_max_right _ _
  unfold chainS; nlinarith

/-- **Every step counts**: between `H_M` and `F_M`, for all `k`. -/
theorem longest_all (T : TopRows ρ L M) (hL : 2 ≤ L) (inf : ω ≤ M.ord) (k : ℕ) :
    hardy M k ≤ longest 1 1 ρ L k ∧ longest 1 1 ρ L k + 4 ≤ fast M (chainS (max k L)+4) := by
  constructor
  · obtain ⟨⟨A,hA⟩,H⟩ := T
    refine le_trans ?_ ((longest_max (zero_le.trans_lt hA.2.2.1) hL 1 1 k).2 A _ hA)
    rw [run_full]; exact steps_name hA.1 hA.2.1 k
  · obtain ⟨i,c,h⟩ := longest_hG T hL k
    obtain ⟨g,rR⟩ := rootAt epsilon_jump i
    have := hG_fO (g:=chainG) (cone_system g rR) (c:=4) le_rfl (chainG_le _) (x:=M.ord) (by rw [three_add inf]; exact c) (chainS (max k L))
    rw [three_add inf] at this
    rw [fast_fO i c]
    exact (Nat.add_le_add_right h 4).trans this

/-- **Below ε₀, `L = n+3` rows**: `F` at the tower of height `n = L-3` from below (all `n`, `k`), and from above for `n ≥ 2` at a changed argument. -/
theorem longest_tower {v : CNam} (n : ℕ) (hv : v.ord = tt n) (k : ℕ) :
    fast v k ≤ longest 1 1 ε₀ (n+3) k ∧ (2 ≤ n → 2^(longest 1 1 ε₀ (n+3) k + 4) ≤ fast v (2^(chainS (max k (n+3))+4))) := by
  obtain ⟨M,hM⟩ : ∃ M : CNam, M.ord = tt (n+1) := name_of (towerT_cone 0 n) (towerT_rank n)
  have T := top_eps0 n hM
  have hp : M.ord = ω^v.ord := by rw [hM,hv]; rfl
  have v0 : v.ord < ε₀ := hv ▸ tt_lt n
  constructor
  · obtain ⟨⟨A,hA⟩,H⟩ := T
    refine (fast_le_hardy0 v0 hp k).trans (le_trans ?_ ((longest_max (zero_le.trans_lt hA.2.2.1) (by omega) 1 1 k).2 A _ hA))
    rw [run_full]; exact steps_name hA.1 hA.2.1 k
  · intro two
    obtain ⟨i,c,h⟩ := longest_hG T (by omega) k
    rw [hG_T0 (hM ▸ tt_lt _) c,hp] at h
    have inf : ω ≤ v.ord := by
      rw [hv]; refine le_trans (le_of_eq ?_) (tt_mono.monotone two); simp [tt]
    have d := power_bound v0 (chainS (max k (n+3)))
    rw [three_add inf] at d
    rw [fast_T0 v0]
    exact (up4_mono h).trans d

/-- **Below `ε_(ω^ω)`, `L = m+8` rows**, `M = ε_(ω^m)`: `H_M k` exactly (rule 3 counts, `k ≥ L-2`), and between `H_M k` and `F_M (S+4)` when every step counts. -/
theorem longest_low (m : ℕ) (hM : M.ord = ε_ (ω^(m:O))) (k : ℕ) :
    (m+6 ≤ k → longest 0 0 powerLimit (m+8) k = hardy M k) ∧
    hardy M k ≤ longest 1 1 powerLimit (m+8) k ∧ longest 1 1 powerLimit (m+8) k + 4 ≤ fast M (chainS (max k (m+8))+4) :=
  ⟨fun hk => longest_name (top_low m hM) (by omega) (by omega),longest_all (top_low m hM) (by omega) (by rw [hM]; exact (omega0_lt_epsilon _).le) k⟩

/-- The first values below ε₀ when rule 3 counts: `k+1` for 3 rows, `k+2^(k+1)` for 4 rows. -/
theorem longest_small (k : ℕ) : (1 ≤ k → longest 0 0 ε₀ 3 k = k+1) ∧ (2 ≤ k → longest 0 0 ε₀ 4 k = k+2^(k+1)) := by
  constructor <;> intro hk
  · rw [longest_name (M:=1) (top_eps0 0 (by rw [ord_one]; simp [tt])) (by omega) (by omega),hardy_one]
  · rw [longest_name (M:=(1:CNam).mulW) (top_eps0 1 (by rw [ord_mulW,ord_one]; simp [tt])) (by omega) (by omega),hardy_omega]
end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.top_all
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.longest_name
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.longest_tower
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.longest_low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.longest_small
