import LogicUnity.CrossRepo.RoadCrossRootWqoVpre

/-!
# CROSS-ROOT: tapes that do not embed although their ranks are ordered

`mx a b` is the term of `ω·a+b`. `len`: the number of parts of the sum.

* `len_emb`: if all exponents of `t` are 0 or 1, then a term that embeds in `t` has at most as many parts.
* **`mx_anti`**: the `k+1` terms `ω·i+(2k-2i)`, `i ≤ k`, form an antichain. For `k = 1`: `2, ω`. For `k = 2`: `4, ω+2, ω·2`.
* **`two_least`**, **`three_least`**: among two incomparable tapes of `OrdP` one has a rank `≥ ω`; among three pairwise incomparable ones, one has a rank `≥ ω·2`.
  `anti_tapes`: the terms above as tapes of `OrdP`, for the covering `covP`.
* `prefix_not_cov`: a prefix need not embed: 2 and `2+ω = ω`.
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
namespace Te
variable {ι : Type} {r : ι → ι → Bool} {s t e : Te ι} {a b m n k i j : ℕ}

/-- `b`, and `ω·a+b`. -/
def nu : ℕ → Te ι
  | 0 => .z
  | b+1 => .pw .z (nu b)
def mx : ℕ → ℕ → Te ι
  | 0, b => nu b
  | a+1, b => .pw (.pw .z .z) (mx a b)
theorem mx_one (b : ℕ) : (mx 0 (b+1) : Te ι) = .pw .z (mx 0 b) := rfl
def len : Te ι → ℕ
  | .z => 0
  | .pw _ t => len t+1
  | .ep _ t => len t+1
/-- All exponents are 0 or 1. -/
def Flat : Te ι → Prop
  | .z => True
  | .pw e t => (e = .z ∨ e = .pw .z .z) ∧ Flat t
  | .ep _ _ => False

theorem len_app : ∀ s t : Te ι, len (app s t) = len s+len t
  | .z, t => by simp [app,len]
  | .pw e s, t => by rw [app,len,len,len_app s t]; omega
  | .ep f s, t => by rw [app,len,len,len_app s t]; omega
theorem len_zero (h : len s = 0) : s = .z := by cases s <;> simp_all [len]

theorem len_one (h : emb r s (.pw .z .z) = true) : len s ≤ 1 := by
  rcases emb_pw.mp h with ⟨a,b,rfl,h1,h2⟩|⟨e',t',rfl,h1,h2⟩
  · obtain rfl := emb_z.mp h1; obtain rfl := emb_z.mp h2; simp [app,len]
  · obtain rfl := emb_z.mp h2; simp [len]

/-- **Parts are not gained** below terms with exponents 0 and 1. -/
theorem len_emb : ∀ (t : Te ι) {s : Te ι}, Flat t → emb r s t = true → len s ≤ len t
  | .z, s, _, h => by obtain rfl := emb_z.mp h; exact le_rfl
  | .pw e t, s, f, h => by
    rcases emb_pw.mp h with ⟨a,b,rfl,h1,h2⟩|⟨e',t',rfl,h1,h2⟩
    · have k := len_emb t f.2 h2
      rw [len_app,len]
      rcases f.1 with rfl|rfl
      · obtain rfl := emb_z.mp h1; rw [len]; omega
      · have := len_one h1; omega
    · have k := len_emb t f.2 h2
      rw [len,len]; omega
  | .ep _ _, _, f, _ => f.elim

theorem mx_flat : ∀ a b : ℕ, Flat (mx a b : Te ι)
  | 0, 0 => trivial
  | 0, b+1 => ⟨.inl rfl,mx_flat 0 b⟩
  | a+1, b => ⟨.inr rfl,mx_flat a b⟩
theorem mx_len : ∀ a b : ℕ, len (mx a b : Te ι) = a+b
  | 0, 0 => rfl
  | 0, b+1 => by rw [mx_one,len,mx_len 0 b]; omega
  | a+1, b => by rw [mx,len,mx_len a b]; omega
theorem mx_all {K : ι → Prop} : ∀ a b : ℕ, All K (mx a b : Te ι)
  | 0, 0 => trivial
  | 0, b+1 => ⟨trivial,mx_all 0 b⟩
  | a+1, b => ⟨⟨trivial,trivial⟩,mx_all a b⟩

theorem mx_up : ∀ {a m n : ℕ}, m ≤ n → emb r (mx a m) (mx a n) = true
  | 0, 0, n, _ => z_emb _
  | 0, m+1, 0, h => by omega
  | 0, m+1, n+1, h => emb_pw.mpr (.inr ⟨_,_,rfl,emb_z.mpr rfl,mx_up (a:=0) (Nat.le_of_succ_le_succ h)⟩)
  | a+1, m, n, h => emb_pw.mpr (.inr ⟨_,_,rfl,emb_pw.mpr (.inr ⟨_,_,rfl,emb_z.mpr rfl,emb_z.mpr rfl⟩),mx_up h⟩)

theorem om_two : (ω:O)*2 = ω+ω := by rw [← one_add_one_eq_two,mul_add,mul_one]
section
variable [LinearOrder ι] {κ : ι → O}
omit [LinearOrder ι] in
theorem one_val : Compose.Te.val κ (.pw .z .z) = 1 := by rw [Compose.Te.val,Compose.Te.val,opow_zero,add_zero]
omit [LinearOrder ι] in
theorem mx_val : ∀ a b : ℕ, Compose.Te.val κ (mx a b) = ω*a+b
  | 0, 0 => by change (0:O) = _; simp
  | 0, b+1 => by
    rw [mx_one,Compose.Te.val,mx_val 0 b,Compose.Te.val,opow_zero,Nat.cast_zero,mul_zero,zero_add,zero_add,add_comm b 1,Nat.cast_add,Nat.cast_one]
  | a+1, b => by
    rw [mx,Compose.Te.val,mx_val a b,one_val,opow_one,← add_assoc,add_comm a 1,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
theorem mx_small (a b : ℕ) : (ω:O)*a+b < ω^(2:O) := by
  have l : (ω:O)*a+b < ω*(a+1 : ℕ) := by rw [Nat.cast_succ,mul_add_one]; exact (add_lt_add_iff_left _).mpr (natCast_lt_omega0 b)
  refine l.trans ?_
  rw [show (2:O) = 1+1 by norm_num,opow_add,opow_one]
  exact mul_lt_mul_of_pos_left (natCast_lt_omega0 _) omega0_pos
theorem mx_nf : ∀ a b : ℕ, Compose.Te.Nf κ (mx a b)
  | 0, 0 => trivial
  | 0, b+1 => by
    refine ⟨trivial,mx_nf 0 b,?_,?_⟩
    · change Compose.Te.val κ (mx 0 b) < _
      rw [mx_val,Compose.Te.val,zero_add,opow_one,Nat.cast_zero,mul_zero,zero_add]; exact natCast_lt_omega0 b
    · rw [Compose.Te.val,opow_zero]; exact one_ne_zero
  | a+1, b => by
    refine ⟨mx_nf 0 1,mx_nf a b,?_,?_⟩
    · rw [one_val,mx_val,one_add_one_eq_two]; exact mx_small a b
    · rw [one_val,opow_one]; exact one_lt_omega0.ne'

theorem mx_lt (h : i < j) : (ω:O)*i+m < ω*j+n := by
  have l : (ω:O)*i+m < ω*(i+1 : ℕ) := by rw [Nat.cast_succ,mul_add_one]; exact (add_lt_add_iff_left _).mpr (natCast_lt_omega0 m)
  exact (l.trans_le (mul_le_mul_right (by exact_mod_cast h) _)).trans_le le_self_add

/-- **An antichain with `k+1` terms**, the ranks increasing. -/
theorem mx_anti (h : i < j) (l : j ≤ k) : Compose.Te.val κ (mx i (2*k-2*i)) < Compose.Te.val κ (mx j (2*k-2*j)) ∧
    ¬ emb r (mx i (2*k-2*i)) (mx j (2*k-2*j)) = true ∧ ¬ emb r (mx j (2*k-2*j)) (mx i (2*k-2*i)) = true := by
  have v : Compose.Te.val κ (mx i (2*k-2*i)) < Compose.Te.val κ (mx j (2*k-2*j)) := by rw [mx_val,mx_val]; exact mx_lt h
  refine ⟨v,fun e => ?_,fun e => ?_⟩
  · have := len_emb _ (mx_flat _ _) e
    rw [mx_len,mx_len] at this; omega
  · have := len_emb (r:=r) _ (mx_flat _ _) e
    rw [mx_len,mx_len] at this
    have key : ∀ (t : Te ι) {s : Te ι}, Flat t → emb r s t = true → Flat s → Compose.Te.val κ s ≤ Compose.Te.val κ t := by
      have cut : ∀ {a b : Te ι}, Flat (app a b) → Flat a ∧ Flat b := by
        intro a
        induction a with
        | z => exact fun h => ⟨trivial,h⟩
        | pw e t _ ih => exact fun h => ⟨⟨h.1,(ih h.2).1⟩,(ih h.2).2⟩
        | ep f t ih => exact fun h => h.elim
      intro t
      induction t with
      | z => intro s _ h _; obtain rfl := emb_z.mp h; exact le_rfl
      | pw e t _ ih =>
        intro s f h g
        rcases emb_pw.mp h with ⟨a,b,rfl,h1,h2⟩|⟨e',t',rfl,h1,h2⟩
        · obtain ⟨ga,gb⟩ := cut g
          rw [val_app,Compose.Te.val]
          refine add_le_add ?_ (ih f.2 h2 gb)
          rcases f.1 with rfl|rfl
          · obtain rfl := emb_z.mp h1; rw [Compose.Te.val]; exact zero_le
          · rw [one_val,opow_one]
            have q := len_one h1
            cases a with
            | z => rw [Compose.Te.val]; exact zero_le
            | pw e a =>
              rw [len] at q
              obtain rfl := len_zero (s:=a) (by omega)
              rw [Compose.Te.val,Compose.Te.val,add_zero]
              rcases ga.1 with rfl|rfl
              · rw [Compose.Te.val,opow_zero]; exact one_lt_omega0.le
              · rw [one_val,opow_one]
            | ep f a => exact ga.elim
        · rw [Compose.Te.val,Compose.Te.val]
          refine add_le_add (opow_le_opow_right omega0_pos ?_) (ih f.2 h2 g.2)
          rcases f.1 with rfl|rfl
          · obtain rfl := emb_z.mp h1; exact le_rfl
          · rcases g.1 with rfl|rfl
            · rw [Compose.Te.val]; exact zero_le
            · exact le_rfl
      | ep f t _ => intro s f; exact f.elim
    exact absurd (key _ (mx_flat _ _) e (mx_flat _ _)) (not_le.mpr v)

/-- Normal terms of value below `ω·2`. -/
theorem below_two {t : Te ι} [Fact (StrictMono κ)] (n : Compose.Te.Nf κ t) (l : Compose.Te.val κ t < ω*2) : ∃ a b : ℕ, a ≤ 1 ∧ t = mx a b := by
  obtain ⟨b,h⟩ | ⟨b,h⟩ : (∃ b : ℕ, Compose.Te.val κ t = b) ∨ ∃ b : ℕ, Compose.Te.val κ t = ω+b := by
    rcases lt_or_ge (Compose.Te.val κ t) ω with h|h
    · exact .inl (lt_omega0.mp h)
    · obtain ⟨c,h⟩ := exists_add_of_le h
      rw [h,om_two] at l
      obtain ⟨b,rfl⟩ := lt_omega0.mp ((add_lt_add_iff_left _).mp l)
      exact .inr ⟨b,h⟩
  · exact ⟨0,b,by omega,Compose.Te.val_inj n (mx_nf 0 b) (by rw [mx_val,h]; simp)⟩
  · exact ⟨1,b,le_rfl,Compose.Te.val_inj n (mx_nf 1 b) (by rw [mx_val,h]; simp)⟩
end
end Te

/-! ## Tapes -/
variable {P Q R : Pat} {x y z : O} {k i j : ℕ}

theorem mx_term (a b : ℕ) (p : OrdP (tapeZ (Te.mx a b))) : termP _ p = Te.mx a b := termP_eq p (Te.mx_nf a b) (tapeZ_rank _).2
theorem mx_in (a b : ℕ) : OrdP (tapeZ (Te.mx a b)) := tapeZ_inP (allAtt_iff.mpr (Te.mx_all a b))
theorem mx_rank (a b : ℕ) : HasRankRaw (tapeZ (Te.mx a b)) (ω*a+b) := by
  have := (tapeZ_rank (Te.mx a b)).2
  rwa [vl,Te.mx_val] at this

/-- **`k+1` tapes of rank below `ω^2`, of which none covers another.** -/
theorem anti_tapes (h : i < j) (l : j ≤ k) : covP _ _ (mx_in i (2*k-2*i)) (mx_in j (2*k-2*j)) = false ∧
    covP _ _ (mx_in j (2*k-2*j)) (mx_in i (2*k-2*i)) = false := by
  obtain ⟨_,a,b⟩ := Te.mx_anti (r:=ixLe) (κ:=Ix.pos) h l
  rw [covP,covP,mx_term,mx_term]
  exact ⟨Bool.eq_false_iff.mpr a,Bool.eq_false_iff.mpr b⟩

theorem small_cov {p : OrdP P} {q : OrdP Q} {a m n : ℕ} (h : termP P p = Te.mx a m) (h' : termP Q q = Te.mx a n) : covP P Q p q = true ∨ covP Q P q p = true := by
  rw [covP,covP,h,h']
  rcases le_total m n with l|l
  · exact .inl (Te.mx_up l)
  · exact .inr (Te.mx_up l)
theorem small_term (p : OrdP P) (hx : HasRankRaw P x) (l : x < ω*2) : ∃ a b : ℕ, a ≤ 1 ∧ termP P p = Te.mx a b ∧ x = ω*a+b := by
  have s := termP_spec p
  obtain rfl := hasRankRaw_unique hx s.rank
  obtain ⟨a,b,h,e⟩ := Te.below_two s.nf l
  exact ⟨a,b,h,e,by rw [e]; exact Te.mx_val a b⟩

/-- **Two incomparable tapes**: one of them has a rank `≥ ω`. The example `2, ω` attains it. -/
theorem two_least (p : OrdP P) (q : OrdP Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) (h : ¬ covP P Q p q = true) (k : ¬ covP Q P q p = true) : ω ≤ max x y := by
  by_contra l
  obtain ⟨lx,ly⟩ := max_lt_iff.mp (not_le.mp l)
  have big : (ω:O) < ω*2 := by rw [Te.om_two]; exact lt_add_of_pos_right _ omega0_pos
  have key : ∀ {P : Pat} {x : O} (p : OrdP P), HasRankRaw P x → x < ω → ∃ b, termP P p = Te.mx 0 b := by
    intro P x p r l
    obtain ⟨a,b,_,e,v⟩ := small_term p r (l.trans big)
    rcases Nat.eq_zero_or_pos a with rfl|a0
    · exact ⟨b,e⟩
    · exact absurd l (not_lt.mpr (by
        rw [v]; exact (Ordinal.le_mul_left _ (by exact_mod_cast a0)).trans le_self_add))
  obtain ⟨m,e⟩ := key p hx lx
  obtain ⟨n,e'⟩ := key q hy ly
  exact (small_cov e e').elim h k

/-- **Three pairwise incomparable tapes**: one of them has a rank `≥ ω·2`. The example `4, ω+2, ω·2` attains it. -/
theorem three_least (p : OrdP P) (q : OrdP Q) (r : OrdP R) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) (hz : HasRankRaw R z)
    (h1 : ¬ covP P Q p q = true) (h2 : ¬ covP Q P q p = true) (h3 : ¬ covP P R p r = true) (h4 : ¬ covP R P r p = true)
    (h5 : ¬ covP Q R q r = true) (h6 : ¬ covP R Q r q = true) : ω*2 ≤ max x (max y z) := by
  by_contra l
  obtain ⟨lx,l⟩ := max_lt_iff.mp (not_le.mp l)
  obtain ⟨ly,lz⟩ := max_lt_iff.mp l
  obtain ⟨a,m,ha,e,_⟩ := small_term p hx lx
  obtain ⟨b,n,hb,e',_⟩ := small_term q hy ly
  obtain ⟨c,o,hc,e'',_⟩ := small_term r hz lz
  have : a = b ∨ a = c ∨ b = c := by omega
  rcases this with rfl|rfl|rfl
  · exact (small_cov e e').elim h1 h2
  · exact (small_cov e e'').elim h3 h4
  · exact (small_cov e' e'').elim h5 h6

/-- **A prefix that is not covered**: a tape of rank 2 and a longer tape of rank ω that begins with it. -/
theorem prefix_not_cov : ∃ P Q, ∃ (p : OrdP P) (q : OrdP Q), P <+: Q ∧ HasRankRaw P 2 ∧ HasRankRaw Q ω ∧ covP P Q p q = false := by
  have r := mx_rank 0 2
  have r' := mx_rank 1 0
  simp only [Nat.cast_zero,mul_zero,zero_add,Nat.cast_ofNat] at r
  simp only [Nat.cast_one,mul_one,Nat.cast_zero,add_zero] at r'
  obtain ⟨Q,q,rq,h⟩ := over_prefix (Te.mx_nf 0 2) (allAtt_iff.mpr (Te.mx_all 0 2)) (Te.mx_nf 1 0) (allAtt_iff.mpr (Te.mx_all 1 0))
    (by rw [vl,vl,Te.mx_val,Te.mx_val]; exact (Te.mx_lt (by omega)).le)
  have e : vl (Te.mx 1 0) = ω := by rw [vl,Te.mx_val]; simp
  rw [e] at rq
  refine ⟨_,Q,mx_in 0 2,q,h,r,rq,?_⟩
  rw [covP_ranks (mx_in 0 2) (mx_in 0 2) q (mx_in 1 0) r r rq r']
  exact (anti_tapes (k:=1) (i:=0) (j:=1) (by omega) (by omega)).1
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Te.len_emb
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Te.mx_anti
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.anti_tapes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.two_least
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.three_least
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.prefix_not_cov
