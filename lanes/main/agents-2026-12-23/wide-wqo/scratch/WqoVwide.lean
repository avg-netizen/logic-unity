import LogicUnity.CrossRepo.RoadCrossRootWqoVpts
import LogicUnity.CrossRepo.RoadCrossRootWqoVanti
import LogicUnity.CrossRepo.RoadCrossRootWqoXcls

/-!
# CROSS-ROOT: a structural well-quasi-order on `OrdW`

* `covW P Q p q`: the embedding `Tm.le` of the terms of the ranks. **`covW_rank`**, `covW_refl`, `covW_trans`, **`covW_wqo`**, `covW_ranks`, `covW_equiv`: as for `covP`.
* `emb_back`: `Te.emb` with the letters compared by `At.le` is contained in it. `back_emb`: below terms without epsilon numbers both are the same.
* `anti_tapesW`, `two_leastW`, `three_leastW`: the antichains of `WqoVanti` are also the least ones here.
* What is false for the parameters of a point. `coef_free`, `pos_free`, `num_free`: no parameter may be left out of the comparison, whatever the others are.
  `swap_false`: position and coefficient may not be exchanged. `kind_false`: a point is not below the epsilon number of the same number, and the seed not below every epsilon number.
  `stage_missing`: a comparison that is true and that `At.le` does not see.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
namespace Wide
variable {P Q R P' Q' : Pat} {s t : Te NA} {x y z : O} {u : Tm} {i j k : ℕ}

/-! ## The covering -/

def covW (P Q : Pat) (p : OrdW P) (q : OrdW Q) : Bool := Tm.le (back (termW P p)) (back (termW Q q))

theorem termW_eq (p : OrdW P) (n : Nw t) (r : HasRankRaw P (vw t)) : termW P p = t :=
  Te.val_inj (termW_spec p).nf n (hasRankRaw_unique (termW_spec p).rank r)
theorem termW_same (p : OrdW P) (q : OrdW Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q x) : termW P p = termW Q q := by
  refine termW_eq p (termW_spec q).nf ?_
  rw [← hasRankRaw_unique hy (termW_spec q).rank]; exact hx

/-- **Monotone for the ranks.** -/
theorem covW_rank {p : OrdW P} {q : OrdW Q} (h : covW P Q p q = true) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) : x ≤ y := by
  obtain ⟨_,b⟩ := back_spec (termW_spec p).nf
  obtain ⟨c,d⟩ := back_spec (termW_spec q).nf
  rw [hasRankRaw_unique hx (termW_spec p).rank,hasRankRaw_unique hy (termW_spec q).rank,← b,← d]
  exact Tm.le_val _ c h
theorem covW_refl (p : OrdW P) : covW P P p p = true := Tm.le_refl _
theorem covW_trans {p : OrdW P} {q : OrdW Q} {r : OrdW R} (h : covW P Q p q = true) (k : covW Q R q r = true) : covW P R p r = true := Tm.le_trans _ h k
/-- **A well-quasi-order on the class.** -/
theorem covW_wqo (f : ℕ → Pat) (h : ∀ n, OrdW (f n)) : ∃ i j, i < j ∧ covW (f i) (f j) (h i) (h j) = true := Tm.le_wqo fun n => back (termW (f n) (h n))
theorem covW_ranks (p : OrdW P) (p' : OrdW P') (q : OrdW Q) (q' : OrdW Q') (a : HasRankRaw P x) (a' : HasRankRaw P' x) (b : HasRankRaw Q y) (b' : HasRankRaw Q' y) :
    covW P Q p q = covW P' Q' p' q' := by rw [covW,covW,termW_same p p' a a',termW_same q q' b b']
theorem covW_equiv (p : OrdW P) (q : OrdW Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) : (covW P Q p q = true ∧ covW Q P q p = true) ↔ x = y := by
  refine ⟨fun h => le_antisymm (covW_rank h.1 hx hy) (covW_rank h.2 hy hx),?_⟩
  rintro rfl
  rw [covW,covW,termW_same p q hx hy]
  exact ⟨Tm.le_refl _,Tm.le_refl _⟩

/-! ## Against `Te.emb` -/

def naLe (a b : NA) : Bool := At.le a.1 b.1
theorem back_app : ∀ s t : Te NA, back (Te.app s t) = (back s).app (back t)
  | .z, _ => rfl
  | .pw e s, t => congrArg (Tm.pw (back e)) (back_app s t)
  | .ep a s, t => congrArg (Tm.at a.1) (back_app s t)
theorem emb_back : ∀ (t : Te NA) {s : Te NA}, Te.emb naLe s t = true → Tm.le (back s) (back t) = true
  | .z, s, h => by obtain rfl := Te.emb_z.mp h; exact le_z.mpr rfl
  | .pw e t, s, h => by
    rcases Te.emb_pw.mp h with ⟨a,b,rfl,h1,h2⟩|⟨e',t',rfl,h1,h2⟩
    · exact le_pw.mpr (.inl ⟨back a,back b,(back_app a b).symm,emb_back e h1,emb_back t h2⟩)
    · exact le_pw.mpr (.inr ⟨back e',back t',rfl,emb_back e h1,emb_back t h2⟩)
  | .ep f t, s, h => by
    rcases Te.emb_ep.mp h with h|⟨g,t',rfl,h1,h2⟩
    · exact le_at.mpr ⟨.z,back s,rfl,z_has _,emb_back t h⟩
    · exact le_at.mpr ⟨.at g.1 .z,back t',rfl,h1,emb_back t h2⟩
/-- No epsilon numbers. -/
def Bare : Te NA → Prop
  | .z => True
  | .pw e t => Bare e ∧ Bare t
  | .ep _ _ => False
theorem back_emb : ∀ (t : Te NA) {u : Tm}, Bare t → Tm.le u (back t) = true → ∃ s, back s = u ∧ Te.emb naLe s t = true
  | .z, u, _, h => ⟨.z,(le_z.mp h).symm,Te.emb_z.mpr rfl⟩
  | .pw e t, u, b, h => by
    rcases le_pw.mp h with ⟨x,y,rfl,h1,h2⟩|⟨e',t',rfl,h1,h2⟩
    · obtain ⟨a,rfl,k1⟩ := back_emb e b.1 h1
      obtain ⟨c,rfl,k2⟩ := back_emb t b.2 h2
      exact ⟨Te.app a c,back_app a c,Te.emb_pw.mpr (.inl ⟨a,c,rfl,k1,k2⟩)⟩
    · obtain ⟨a,rfl,k1⟩ := back_emb e b.1 h1
      obtain ⟨c,rfl,k2⟩ := back_emb t b.2 h2
      exact ⟨.pw a c,rfl,Te.emb_pw.mpr (.inr ⟨a,c,rfl,k1,k2⟩)⟩
  | .ep _ _, _, b, _ => b.elim
theorem back_inj : ∀ {s t : Te NA}, back s = back t → s = t
  | .z, .z, _ => rfl
  | .z, .pw _ _, h => by cases h
  | .z, .ep _ _, h => by cases h
  | .pw _ _, .z, h => by cases h
  | .pw _ _, .ep _ _, h => by cases h
  | .ep _ _, .z, h => by cases h
  | .ep _ _, .pw _ _, h => by cases h
  | .pw _ _, .pw _ _, h => by
    obtain ⟨a,b⟩ := Tm.pw.inj h
    rw [back_inj a,back_inj b]
  | .ep _ _, .ep _ _, h => by
    obtain ⟨a,b⟩ := Tm.at.inj h
    rw [Subtype.ext a,back_inj b]
theorem bare_le (b : Bare t) : Tm.le (back s) (back t) = true ↔ Te.emb naLe s t = true := by
  refine ⟨fun h => ?_,emb_back t⟩
  obtain ⟨s',e,h⟩ := back_emb t b h
  rwa [← back_inj e]

/-! ## Antichains -/

theorem mx_bare : ∀ a b : ℕ, Bare (Te.mx a b)
  | 0, 0 => trivial
  | 0, b+1 => ⟨trivial,mx_bare 0 b⟩
  | a+1, b => ⟨⟨trivial,trivial⟩,mx_bare a b⟩
theorem mx_termW (a b : ℕ) (p : OrdW (tapeZ (Te.mx a b))) : termW _ p = Te.mx a b :=
  termW_eq p (Te.mx_nf a b) (by rw [vw,Te.mx_val]; exact mx_rank a b)
theorem mx_inW (a b : ℕ) : OrdW (tapeZ (Te.mx a b)) := ordP_ordW (mx_in a b)

theorem anti_tapesW (h : i < j) (l : j ≤ k) : covW _ _ (mx_inW i (2*k-2*i)) (mx_inW j (2*k-2*j)) = false ∧
    covW _ _ (mx_inW j (2*k-2*j)) (mx_inW i (2*k-2*i)) = false := by
  obtain ⟨_,a,b⟩ := Te.mx_anti (r:=naLe) (κ:=NA.pos) h l
  rw [covW,covW,mx_termW,mx_termW]
  exact ⟨Bool.eq_false_iff.mpr fun h => a ((bare_le (mx_bare _ _)).mp h),Bool.eq_false_iff.mpr fun h => b ((bare_le (mx_bare _ _)).mp h)⟩

theorem small_covW {p : OrdW P} {q : OrdW Q} {a m n : ℕ} (h : termW P p = Te.mx a m) (h' : termW Q q = Te.mx a n) : covW P Q p q = true ∨ covW Q P q p = true := by
  rw [covW,covW,h,h']
  rcases le_total m n with l|l
  · exact .inl (emb_back _ (Te.mx_up l))
  · exact .inr (emb_back _ (Te.mx_up l))
theorem small_termW (p : OrdW P) (hx : HasRankRaw P x) (l : x < ω*2) : ∃ a b : ℕ, a ≤ 1 ∧ termW P p = Te.mx a b ∧ x = ω*a+b := by
  have s := termW_spec p
  obtain rfl := hasRankRaw_unique hx s.rank
  obtain ⟨a,b,h,e⟩ := Te.below_two s.nf l
  exact ⟨a,b,h,e,by rw [e]; exact Te.mx_val a b⟩
theorem two_leastW (p : OrdW P) (q : OrdW Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) (h : ¬ covW P Q p q = true) (k : ¬ covW Q P q p = true) : ω ≤ max x y := by
  by_contra l
  obtain ⟨lx,ly⟩ := max_lt_iff.mp (not_le.mp l)
  have big : (ω:O) < ω*2 := by rw [Te.om_two]; exact lt_add_of_pos_right _ omega0_pos
  have key : ∀ {P : Pat} {x : O} (p : OrdW P), HasRankRaw P x → x < ω → ∃ b, termW P p = Te.mx 0 b := by
    intro P x p r l
    obtain ⟨a,b,_,e,v⟩ := small_termW p r (l.trans big)
    rcases Nat.eq_zero_or_pos a with rfl|a0
    · exact ⟨b,e⟩
    · exact absurd l (not_lt.mpr (by
        rw [v]; exact (Ordinal.le_mul_left _ (by exact_mod_cast a0)).trans le_self_add))
  obtain ⟨m,e⟩ := key p hx lx
  obtain ⟨n,e'⟩ := key q hy ly
  exact (small_covW e e').elim h k
theorem three_leastW (p : OrdW P) (q : OrdW Q) (r : OrdW R) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) (hz : HasRankRaw R z)
    (h1 : ¬ covW P Q p q = true) (h2 : ¬ covW Q P q p = true) (h3 : ¬ covW P R p r = true) (h4 : ¬ covW R P r p = true)
    (h5 : ¬ covW Q R q r = true) (h6 : ¬ covW R Q r q = true) : ω*2 ≤ max x (max y z) := by
  by_contra l
  obtain ⟨lx,l⟩ := max_lt_iff.mp (not_le.mp l)
  obtain ⟨ly,lz⟩ := max_lt_iff.mp l
  obtain ⟨a,m,ha,e,_⟩ := small_termW p hx lx
  obtain ⟨b,n,hb,e',_⟩ := small_termW q hy ly
  obtain ⟨c,o,hc,e'',_⟩ := small_termW r hz lz
  have : a = b ∨ a = c ∨ b = c := by omega
  rcases this with rfl|rfl|rfl
  · exact (small_covW e e').elim h1 h2
  · exact (small_covW e e'').elim h3 h4
  · exact (small_covW e' e'').elim h5 h6

/-! ## Parameters of a point: what is false -/

def oneA : Tm := .pw .z .z
theorem oneA_val : oneA.val = 1 := by rw [oneA,Tm.val,Tm.val,opow_zero,add_zero]
theorem oneA_nf : oneA.Nf := ⟨nz_z,nz_z,by rw [vz]; exact opow_pos _ omega0_pos,by rw [vz,opow_zero]; exact one_ne_zero⟩
theorem sd_core : coreBound ≤ At.sd.val := by rw [At.val]
/-- The first later point of a step. -/
def ptA (i : ℕ) (p q : At) : At := .mv i p q oneA
theorem ptA_nf {p q : At} (hp : p.Nf) (hq : q.Nf) (l : coreBound ≤ p.val) (m : coreBound ≤ q.val) : (ptA i p q).Nf :=
  (mkM_spec (i:=i) ⟨hp,hq,l,m⟩ oneA_nf (by rw [oneA_val]; exact zero_lt_one)).1
theorem core_ptA (i : ℕ) (p q : At) (l : coreBound ≤ p.val) : coreBound ≤ (ptA i p q).val := l.trans (At.mv_gt i p q oneA).le

/-- **The coefficient counts**: over every normal point `b` from the seed on there is a point with the least stage, position and number 1 and a larger value. -/
theorem coef_free (b : At) (h : b.Nf) (l : coreBound ≤ b.val) : (ptA 0 .sd b).Nf ∧ b.val < (ptA 0 .sd b).val := by
  have n : (ptA 0 .sd b).Nf := ptA_nf sd_nf h sd_core l
  exact ⟨n,by rw [ptA,At.val]; exact n.2.2.2.2.1⟩
/-- **The position counts.** -/
theorem pos_free (b : At) (h : b.Nf) (l : coreBound ≤ b.val) : (ptA 0 b .sd).Nf ∧ b.val < (ptA 0 b .sd).val := ⟨ptA_nf h sd_nf l sd_core,At.mv_gt 0 b .sd oneA⟩
/-- **The number counts.** -/
theorem num_free (b : At) (h : b.Nf) : ∃ a : At, a.Nf ∧ b.val < a.val ∧ a.val = (At.mv 0 .sd .sd (.at b oneA)).val := by
  have j := support epsilon_jump 0
  have nc : (Tm.at b oneA).Nf := ⟨h,oneA_nf,by rw [oneA_val]; exact one_lt_opow.mpr ⟨one_lt_omega0,by rw [← Order.succ_eq_add_one]; exact Order.succ_ne_bot _⟩⟩
  have pc : 0 < (Tm.at b oneA).val := by rw [Tm.val]; exact b.val_pos.trans_le le_self_add
  obtain ⟨n,v⟩ := mkM_spec (i:=0) (p:=.sd) (q:=.sd) ⟨sd_nf,sd_nf,sd_core,sd_core⟩ nc pc
  refine ⟨_,n,?_,by rw [v]; simp only [At.val]⟩
  rw [v]
  refine lt_of_lt_of_le ?_ (section_normal j.normal j.eps _ _).strictMono.le_apply
  rw [Tm.val,oneA_val]; exact lt_add_one _

def exA : At := ptA 0 .sd .sd
theorem exA_nf : exA.Nf := ptA_nf sd_nf sd_nf sd_core sd_core
theorem exA_core : coreBound ≤ exA.val := core_ptA 0 .sd .sd sd_core
/-- **Position and coefficient may not be exchanged**: `S_0(a,C,1)` is larger than `S_0(C,a,1)`, for `a = S_0(C,C,1)`. -/
theorem swap_false : (ptA 0 .sd exA).val < (ptA 0 exA .sd).val :=
  (cmpA_lt (ptA_nf sd_nf exA_nf sd_core exA_core) (ptA_nf exA_nf sd_nf exA_core sd_core)).mp (by decide +kernel)
/-- **The kinds count**: `ε_1` is below the point with number 1, and `ε_0` below the seed. -/
theorem kind_false : (At.ix oneA).val < exA.val ∧ (At.ix .z).val < At.sd.val := by
  have a : (At.ix oneA).Nf := ⟨oneA_nf,by rw [oneA_val]; exact (one_lt_omega0.trans (omega0_lt_epsilon _)).ne'⟩
  exact ⟨(cmpA_lt a exA_nf).mp (by decide +kernel),(cmpA_lt ix0_nf sd_nf).mp (by decide +kernel)⟩
/-- **True, and not seen**: `S_0(a,C,1) < S_1(C,C,1)`, although the position is larger; also with the words of `At.le`. -/
theorem stage_missing : (ptA 0 exA .sd).val < (ptA 1 .sd .sd).val ∧ At.le (ptA 0 exA .sd) (ptA 1 .sd .sd) = false :=
  ⟨(cmpA_lt (ptA_nf exA_nf sd_nf exA_core sd_core) (ptA_nf sd_nf sd_nf sd_core sd_core)).mp (by decide +kernel),by decide +kernel⟩
end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.covW_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.covW_trans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.covW_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.covW_ranks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.covW_equiv
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.bare_le
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.anti_tapesW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.two_leastW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.three_leastW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.coef_free
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.pos_free
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.num_free
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.swap_false
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.kind_false
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.stage_missing
