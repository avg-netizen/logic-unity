import LogicUnity.CrossRepo.RoadCrossRootOpsLate

/-!
# CROSS-ROOT: the calls of the literal blocks below ε₀

The library writes for every term `t` a literal block of rank `ω^t` in the chain cones (`pTape`). **`pTape_does`**: for `t < ε₀` its calls have the ranks `ω^(S0 t n)` if `t` is a limit; if `t = c+1` its last row points at the stem over a block of rank `ω^c`. **`CNam.fs_pow_lim`**: hence `(ω^x)[n] = ω^(S0 x n)` for the sequences of the names, `x < ε₀` a limit.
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
open Tm
variable {a b c d e s x y : O} {i j k m n : ℕ} {t r : Tm}

theorem low0 (h : x < ε₀) : x < powerLimit := h.trans_le (base_step.normal.strictMono.monotone zero_le)

theorem val_eT (m : ℕ) : val (eT none m) = tt m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [eT_next,← (eT_spec none m).2,ih,tt]
    exact Ordinal.add_of_omega0_opow_le (lt_pow0 (tt_lt m)) le_rfl
theorem tv_tt (m : ℕ) : tv none m = ω^tt m := by rw [← (eT_spec none m).2,val_eT]
theorem tow_blk (m : ℕ) : Block (tow none m) (ω^((ω:O)^tt m)) := by rw [← tv_tt]; exact Tm.tow_block (g:=none) trivial m

/-- The function of a power layer over a tower. -/
theorem layer_law (m : ℕ) (x : O) : (ω^((ω:O)^tt m))^((ω:O)^x) = ω^(ω^(tt m+x)) := by rw [← opow_mul,← opow_add]

theorem atom_first : FirstRow atomRows 0 := by
  refine ⟨[],?_,by rw [opow_zero]; exact unit⟩
  exact .refl _

theorem S0_one (n : ℕ) : S0 (ω^(1:O)) n = ((2^(n+1) : ℕ) : O) := by
  have := S0_succ (epsilon_pos 0) n
  rwa [zero_add,opow_zero,one_mul] at this

/-- **The calls of the towers.** -/
theorem tow_calls : ∀ m, LaterRow (tow none (m+1)) (S0 (ω^tt (m+1)))
  | 0 => by
    have := atom_first.power (x:=1) (by simpa [tt] using tow_blk 0) (tow_blk 0) (tow_pos none 0)
    refine LaterRow.before (ready_step (tow_blk 0) (tow_pos none 0)) ?_
    have e : S0 (ω^tt (0+1)) = fun n => 1*ω^(0:O)*((2^(n+1) : ℕ) : O) := by
      funext n; rw [show tt (0+1) = 1 by simp [tt],S0_one]; simp
    rw [e]; exact this
  | m+1 => by
    have u := tow_blk (m+1)
    refine LaterRow.before (ready_step u (tow_pos none (m+1))) ?_
    refine (tow_calls m).layer u u (law_pow u (tow_pos none (m+1))) fun n => ?_
    have l : IsSuccLimit (tt (m+2)) := tt_succ (by omega)
    have w := tower_law (m+1) (s:=ω^tt (m+1)) l le_rfl n
    have e : tt (m+1)+ω^tt (m+1) = tt (m+2) := Ordinal.add_of_omega0_opow_le (lt_pow0 (tt_lt (m+1))) le_rfl
    rw [e] at w
    show _ = ω^S0 (ω^tt (m+2)) n
    rw [layer_law,S0_pow (tt_lt _) l,w]

/-- What the block of a term does: the predecessor of the exponent, or the shifted sequence. -/
def Does (V : Pat) (x : O) : Prop := (∀ c, x = c+1 → FirstRow V c) ∧ (IsSuccLimit x → LaterRow V (S0 x))

theorem sT_does {e : Tm} (h : Nf e) (l : val e < ε₀) (ih : ∀ {t : Tm}, sz t ≤ sz e → Nf t → val t < ε₀ → t ≠ z → Does (pTape t) (val t)) :
    Does (sT e) (ω^val e) := by
  have tp : top e = none := (top_spec h).unique (h:=none) l
  have w := loc_find h
  rw [tp] at w
  set m := findN none e (sz e) 0 with hm
  obtain ⟨nk,vk⟩ := sub_spec h (eT_spec none m).1 w.1
  have es : sT e = layer 1 (tow none m) (pTape (sub e (eT none m))) := sT_eq h nk w vk.symm
  have szk := sub_sz e (eT none m)
  set k := sub e (eT none m) with hk
  rw [val_eT] at vk
  have up : val k < ω^tt m := by
    have := w.2
    rw [eT_next,tv_tt,val_eT,← vk] at this
    exact lt_of_add_lt_add_left this
  by_cases kz : k = z
  · rw [kz] at es vk
    rw [show pTape z = [] from rfl,layer_nil] at es
    rw [es,← vk]
    simp only [val,add_zero]
    rcases m with _|m
    · refine ⟨fun c e => ?_,fun q => ?_⟩
      · have : c = 0 := one_inj (by rw [← e]; simp [tt])
        subst this; exact atom_first
      · exact absurd rfl (lim_exp q)
    · refine ⟨fun c e => ?_,fun _ => tow_calls m⟩
      exact absurd ⟨c,e⟩ (lim_nsucc (tt_succ (by omega) : IsSuccLimit (tt (m+2))))
  have lk : val k < ε₀ := (vk ▸ le_add_self).trans_lt l
  have dk := ih szk nk lk kz
  have k0 : val k ≠ 0 := fun q => kz (val_eq_zero q)
  have bk := pTape_block nk (low0 lk)
  have e0 : val e ≠ 0 := by rw [← vk]; intro q; exact k0 (by simpa using (add_eq_zero_iff_of_nonneg zero_le zero_le |>.mp q).2)
  have ls : IsSuccLimit (ω^val e) := isSuccLimit_opow_left isSuccLimit_omega0 e0
  refine ⟨fun c q => absurd ⟨c,q⟩ (lim_nsucc ls),fun _ => ?_⟩
  rw [es]
  have pos := tow_pos none m
  rcases ord_kinds (val k) with q|⟨c,q⟩|q
  · exact absurd q k0
  · have := (dk.1 c q).power (tow_blk m) bk pos
    have ee : S0 (ω^val e) = fun n => ω^tt m*ω^c*((2^(n+1) : ℕ) : O) := by
      funext n
      rw [← vk,q,← add_assoc,S0_succ,opow_add]
      refine lt_of_lt_of_le ?_ (vk.le.trans l.le)
      rw [q,← add_assoc]; exact lt_add_one _
    rw [ee]; exact this
  · refine (dk.2 q).layer (tow_blk m) bk (law_pow (tow_blk m) pos) fun n => ?_
    have le : IsSuccLimit (val e) := by rw [← vk]; exact Ordinal.isSuccLimit_add _ q
    rw [layer_law,S0_pow l le,← vk,tower_law m q up.le]

theorem product_empty (U : Pat) : product U [] = U := by simp [product,liftAt]

/-- **The calls of the literal block of every term below ε₀.** -/
theorem pTape_does : ∀ k {t : Tm}, sz t ≤ k → Nf t → val t < ε₀ → t ≠ z → Does (pTape t) (val t) := by
  intro k
  induction k with
  | zero => intro t s _ _ nz; cases t <;> simp [sz] at s nz
  | succ k ih =>
    intro t s h l nz
    rcases t with _|⟨e,r⟩|⟨f,r⟩
    · exact absurd rfl nz
    · simp only [sz] at s
      have q : cons e r = pw e r := (nf_split h rfl).1.symm
      have v : val (pw e r) = ω^val e+val r := rfl
      rw [v] at l ⊢
      have le : val e < ε₀ := eps0_of_pow (le_self_add.trans_lt l)
      have lr : val r < ε₀ := le_add_self.trans_lt l
      have de := sT_does h.1 le fun {t} a => ih (t:=t) (by omega)
      have pt : pTape (pw e r) = product (sT e) (pTape r) := by rw [← q]; exact pTape_cons (q ▸ h) h.1
      rw [pt]
      by_cases rz : r = z
      · subst rz
        rw [show pTape z = [] from rfl,product_empty]
        simpa only [val,add_zero] using de
      have dr := ih (by omega) h.2.1 lr rz
      have br := pTape_block h.2.1 (low0 lr)
      have bs : Block (sT e) (ω^((ω:O)^val e)) := by
        have w := loc_find h.1
        obtain ⟨n₀,v₀⟩ := sub_spec h.1 (eT_spec _ _).1 w.1
        exact sT_block h.1 (low0 le) (pTape_block n₀ (low0 ((v₀ ▸ le_add_self).trans_lt le)))
      have r0 : val r ≠ 0 := fun q => rz (val_eq_zero q)
      refine ⟨fun c q => ?_,fun q => ?_⟩
      · rcases ord_kinds (val r) with w|⟨d,w⟩|w
        · exact absurd w r0
        · rw [w,← add_assoc] at q
          rw [← one_inj q]; exact (dr.1 d w).product bs br
        · exact absurd ⟨c,q⟩ (lim_nsucc (Ordinal.isSuccLimit_add _ w))
      · have w := lim_tail q r0
        have e : S0 (ω^val e+val r) = fun n => ω^val e + S0 (val r) n := funext fun n => S0_add l h.2.2.1 w n
        rw [e]; exact (dr.2 w).product bs br
    · have : ε₀ ≤ val (ep f r) := (base_step.normal.strictMono.monotone (zero_le (a:=f.repr))).trans le_self_add
      exact absurd l (not_lt.mpr this)

theorem place_reach {t : Tm} (h : Nf t) (l : val t < ε₀) : Reaches (family epsStep 0) (stem++pTape t) := by
  have a : Reaches (family epsStep 0) (stem++factorRows) :=
    reach_pre (rootAt epsilon_jump 0).1 ⟨largeRows (lifted epsStep 0) (slot factorRows),by rw [List.append_assoc]; rfl⟩ (by decide)
  exact a.trans ((pTape_place h (low0 l)).forget.reaches factor_block)

namespace CNam
variable {u v w p : CNam}

/-- **The sequence at `ω^x`, `x` a limit below ε₀.** -/
theorem fs_pow_lim (h : x < ε₀) (l : IsSuccLimit x) (e : u.ord = ω^x) (n : ℕ) : (fs u n).ord = ω^S0 x n := by
  obtain ⟨t,ht,rfl⟩ := term_exists (low0 h)
  have t0 : t ≠ z := by rintro rfl; exact lim_ne l rfl
  obtain ⟨D,p,m,lo,fit,calls⟩ := (pTape_does _ le_rfl ht h t0).2 l
  obtain ⟨X,eX,bX⟩ := calls n
  have bV := pTape_block ht (low0 h)
  have bN := m.block bV
  have c := (node_tags (pivot:=0) (U:=[]) (D:=D) (p:=p) (i:=(stem++D).length+1) (by omega) (by simp)).1
  have r := fs_any (u:=u) (n:=n) ⟨0,(place_reach ht h).trans m.reaches⟩ c (by rw [e]; exact bN.rank) (by simp only [rawStep,c]; exact eX)
  exact hasRankRaw_unique r bX.rank
end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.fs_pow_lim
