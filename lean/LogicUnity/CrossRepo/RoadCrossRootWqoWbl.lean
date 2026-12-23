import LogicUnity.CrossRepo.RoadCrossRootWqoWsy
/-!
# CROSS-ROOT: trees with blocks as letters, the ranks

* **`Bl.reads`**: a block with an exponent `e` is a block of rank `ω^e`.
* `Ww.spec`: every word is a pass with the computed amount, over every base from `a` on.
* `Ww.moves`: every word acts, and goes above its parts and letters in one pass.
* **`row_eps`**: the exponent of a row is an epsilon number, so its rank is that number.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix lt_by_head)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
namespace Wide
variable {x y s r z m ρ β : O} {i j n : ℕ} {U V X : Pat} {G H : O → O} {L M S : ℕ → Pat} {f g : O → O}
variable {a p q w : At} {c d e : Tm} {k k' : SK}

/-! ## Small terms -/

theorem one_spec : oneT.Nf ∧ oneT.val = 1 :=
  ⟨⟨nz_z,nz_z,by rw [vz]; exact opow_pos _ omega0_pos,by rw [vz,opow_zero]; exact one_ne_zero⟩,by rw [oneT,Tm.val,vz,opow_zero,add_zero]⟩
theorem om_spec : omT.Nf ∧ omT.val = ω := by
  obtain ⟨u,v⟩ := pow_spec one_spec.1
  exact ⟨u,by rw [omT,v,one_spec.2,opow_one]⟩
theorem tow_spec : towT.Nf ∧ towT.val = (ω:O)^(ω:O) := by
  obtain ⟨u,v⟩ := pow_spec om_spec.1
  exact ⟨u,by rw [towT,v,om_spec.2]⟩
theorem natT_spec (n : ℕ) : (natT n).Nf ∧ (natT n).val = n := by
  obtain ⟨u,v⟩ := rp_spec nz_z nz_z n
  exact ⟨u,by rw [natT,v,vz,opow_zero,one_mul,add_zero]⟩
theorem rpT_spec (v : ℕ) : ∀ n, (rpT v n).Nf ∧ (rpT v n).val = (rpN n v).repr
  | 0 => by
    obtain ⟨a,b⟩ := natT_spec (v+1)
    obtain ⟨u,w⟩ := pow_spec a
    exact ⟨u,by rw [rpT,w,b,rpN_repr]; rfl⟩
  | n+1 => by
    obtain ⟨a,b⟩ := rpT_spec v n
    obtain ⟨u,w⟩ := pow_spec a
    refine ⟨u,?_⟩
    rw [rpT,w,b,rpN_repr,rpN_repr,← twr_pow]; rfl

theorem atm_some {t : Option Tm} (h : atm t = some a) : t = some (.at a .z) := by
  unfold atm at h
  split at h
  · rw [Option.some.inj h]
  · cases h
theorem atL_some {t : Option Tm} (h : atL t = some a) : t = some (.at a .z) ∧ large (.at a .z) = true := by
  obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next l => obtain rfl := Option.some.inj h; exact ⟨atm_some hb,l⟩
  · cases h
theorem nzT_some {t : Option Tm} (h : nzT t = some c) : t = some c ∧ 0 < c.val := by
  obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  next ne => obtain rfl := Option.some.inj h; exact ⟨hb,Tm.pos_of ne⟩
theorem letB_some {t : Option Tm} (h : letB t = true) : ∃ e, t = some e ∧ e ≠ .z := by
  cases t with
  | none => cases h
  | some e => exact ⟨e,rfl,of_decide_eq_true (Bool.and_eq_true_iff.mp h).1⟩

/-! ## Steps that disappear -/

theorem und_spec (ka : KNf p q) (na : a.Nf) (nw : w.Nf) (h : und a p q w = true) (l : a.val < s)
    (mem : s ∈ Set.range (level p.val (stage εF i) q.val)) : w.val < s := by
  have jj := support epsilon_jump i
  rcases Bool.or_eq_true_iff.mp h with h|h
  · rw [bne_iff_ne,ne_eq,cmpA_gt nw na,not_lt] at h
    exact h.trans_lt l
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact ((cmpA_lt nw ka.pos).mp (eq_of_beq h)).trans_le (point_ge_pos jj.normal jj.eps q.val_pos mem)
  · exact ((cmpA_lt nw ka.coef).mp (eq_of_beq h)).trans_le (reach_coeff jj.normal jj.eps mem)

theorem undO_spec (ka : KNf p q) (na : a.Nf) (nc : c.Nf) (h : undO a p q (tp c) = true) (l : a.val < s)
    (mem : s ∈ Set.range (level p.val (stage εF i) q.val)) : c.val < s := by
  refine not_le.mp fun le => ?_
  obtain ⟨w,e,le⟩ := (tp_spec nc (mem_eps mem)).mp le
  rw [e] at h
  exact absurd (und_spec ka na (tp_nf nc e).1 h l mem) (not_lt.mpr le)

/-- What is proved of a word: its amount, its passage through windows, and its end. -/
structure WOK (G : O → O) (z : O) (S : ℕ → Pat) (c : Tm) (b : Bool) : Prop where
  nf : c.Nf
  pass : Pass G z S c.val
  exact : b = true → Exact G z S c.val

theorem absS_spec (ka : SNf k) (ka' : SNf k') (na : a.Nf) (jl : Jumps L (gf k)) (j' : Jumps M (gf k')) (az : a.val ≤ z)
    (ez : (ω:O)^z = z) (nc : c.Nf) (w : ∀ r, z ≤ r → (ω:O)^r = r → Pass (gf k') r S c.val)
    (x : ∀ r, z ≤ r → (ω:O)^r = r → Exact (gf k') r S c.val) (h : absS a k k' c = some d) {b : Bool} (hb : b = true → k' = k) :
    WOK (gf k) z S d b := by
  unfold absS at h
  split at h
  next e =>
    obtain rfl := Option.some.inj h
    subst e
    exact ⟨nc,w z le_rfl ez,fun _ => x z le_rfl ez⟩
  next ne =>
  split at h
  swap
  · cases h
  next lo =>
  obtain rfl := Option.some.inj h
  refine ⟨nz_z,?_,fun q => absurd (hb q).symm ne⟩
  rw [vz]
  cases k with
  | none => cases lo
  | some t =>
    obtain ⟨i,p,q⟩ := t
    cases k' with
    | none =>
      exact low_pass jl ez j' (fun x _ m => point_fix q.val_pos (one_lt_eps (mem_eps m)) m)
        (fun x l m => undO_spec ka na nc lo (az.trans_lt l) m) w
    | some t =>
      obtain ⟨j,p',q'⟩ := t
      obtain ⟨h1,lo⟩ := Bool.and_eq_true_iff.mp lo
      obtain ⟨lo,h4⟩ := Bool.and_eq_true_iff.mp lo
      obtain ⟨h2,h3⟩ := Bool.and_eq_true_iff.mp lo
      exact low_pass jl ez j' (fun x l m => lower_fixed epsilon_jump q.val_pos m ((klt_iff ka'.pos ka'.coef ka.pos ka.coef).mp h1)
          (und_spec ka na ka'.pos h2 (az.trans_lt l) m) (und_spec ka na ka'.coef h3 (az.trans_lt l) m))
        (fun x l m => undO_spec ka na nc h4 (az.trans_lt l) m) w

/-! ## The action -/

/-- What one pass from `r` reaches. -/
def Hs (e : Ww) (r ρ : O) : Prop := ρ ≤ r+1 ∨ ∃ X, Block X ρ ∧ (ω:O)^ρ = ρ ∧ e.has X = true

theorem hs_cat {u v : Ww} (h : Hs (.cat u v) r ρ) : Hs u r ρ ∨ Hs v r ρ := by
  rcases h with h|⟨X,b,e,h⟩
  · exact .inl (.inl h)
  · rcases Bool.or_eq_true_iff.mp h with h|h
    · exact .inl (.inr ⟨X,b,e,h⟩)
    · exact .inr (.inr ⟨X,b,e,h⟩)
theorem hs_cp {u : Ww} (h : Hs (.cp u) r ρ) : Hs u r ρ := h
theorem hs_mk {u : Ww} {p : List Dir} {v : ℕ} (h : Hs (.mk u p v) r ρ) : Hs u r ρ := h
theorem hs_ov {u : Ww} {Y : Bl} (h : Hs (.ov u Y) r ρ) : Hs u r ρ ∨ ∃ X, Block X ρ ∧ (ω:O)^ρ = ρ ∧ Y.has X = true := by
  rcases h with h|⟨X,b,e,h⟩
  · exact .inl (.inl h)
  · rcases Bool.or_eq_true_iff.mp h with h|h
    · exact .inl (.inr ⟨X,b,e,h⟩)
    · exact .inr ⟨X,b,e,h⟩

/-- A closing repeated `e` times goes above `e`. -/
theorem powF_index (m : Monotone f) (s : ∀ r, r < f r) : ∀ e r : O, e ≤ powF f e r := by
  intro e
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    intro r
    refine le_of_forall_lt fun i hi => ?_
    have l := fun r => (s r).le
    have st : ∀ r, r < powF f i r := fun r => (s r).trans_le ((powF_zero f r).symm.le.trans (powF_le m l zero_le r))
    refine lt_of_lt_of_le ?_ (powF_le_lim hi r)
    refine lt_of_lt_of_le ((ih i hi r).trans_lt (st _)) ?_
    exact Ordinal.le_iSup (fun n : ℕ => (powF f i)^[2^(n+1)] r) 0

theorem limF_far (m : Monotone f) (l : ∀ r, r ≤ f r) (r : O) : limF f (f r) ≤ limF f r := by
  refine Ordinal.iSup_le fun n => ?_
  refine le_trans ?_ (Ordinal.le_iSup (fun n : ℕ => f^[2^(n+1)] r) (n+1))
  rw [← Function.iterate_succ_apply]
  have p := pow_succ 2 (n+1)
  have p1 : 1 ≤ 2^(n+1) := Nat.one_le_two_pow
  exact monotone_nat_of_le_succ (f:=fun k => f^[k] r) (fun k => by rw [Function.iterate_succ_apply']; exact l _) (by omega)

/-- A closing repeated `e` times has the same value over every base up to a number below `e`. -/
theorem powF_far {e : O} (m : Monotone f) (s : ∀ r, r < f r) (h : r ≤ ρ) (h' : ρ < e) : powF f e ρ = powF f e r := by
  have l := fun r => (s r).le
  have ne : e ≠ 0 := fun q => by rw [q] at h'; exact absurd h' not_lt_zero
  refine le_antisymm ?_ ((powF_nice m l e).1 h)
  rw [powF_pos ne]
  refine ciSup_le' fun i => ?_
  set t := max i.1 ρ
  have ht : t < e := max_lt i.2 h'
  have n := powF_nice m l t
  refine le_trans ?_ (powF_le_lim ht r)
  refine le_trans (limF_le (powF_nice m l _).1 (fun x => powF_le (e:=t) m l (le_max_left _ _) x) ρ) ?_
  refine le_trans (limF_mono n.1 ?_) (limF_far n.1 n.2 r)
  exact (le_max_right _ _).trans (powF_index m s t r)

theorem Ww.mk_den {w : Ww} {p : List Dir} {v : ℕ} {m : ℕ × ℕ} (h : w.dS p = some m) (j : ℕ) :
    (Ww.mk w p v).den j = w.den j ++ rowsTo (w.mkpos p j) (j+(w.den j).length) (v+1) := by
  rw [Ww.den,if_pos (by rw [h]; rfl)]

theorem Ww.dS_dep : ∀ (e : Ww) (p : List Dir) {t : ℕ × ℕ} {m : ℕ}, e.dS p = some t →
    e.dep p true = some m → t = (m,0)
  | .cat a b, .l::p, t, m, h, h' => by
    rw [Ww.dS] at h; rw [Ww.dep] at h'; exact a.dS_dep p h h'
  | .cp a, .c::p, t, m, h, h' => by
    rw [Ww.dep] at h'
    obtain ⟨d,hd,e⟩ := Option.map_eq_some_iff.mp h'
    rw [if_pos rfl] at e
    subst e
    rw [Ww.dS,hd] at h
    exact (Option.some.inj h).symm
  | .mk _ _ _, _, _, _, _, h' => by simp [Ww.dep] at h'
  | .cat _ _, [], _, _, h, _ => by simp [Ww.dS] at h
  | .cat _ _, .r::_, _, _, h, _ => by simp [Ww.dS] at h
  | .cat _ _, .c::_, _, _, h, _ => by simp [Ww.dS] at h
  | .cat _ _, .s::_, _, _, h, _ => by simp [Ww.dS] at h
  | .cp _, [], _, _, h, _ => by simp [Ww.dS] at h
  | .cp _, .l::_, _, _, h, _ => by simp [Ww.dS] at h
  | .cp _, .r::_, _, _, h, _ => by simp [Ww.dS] at h
  | .cp _, .s::_, _, _, h, _ => by simp [Ww.dS] at h
  | .st _, _, _, _, h, _ => by simp [Ww.dS] at h
  | .ov _ _, _, _, _, h, _ => by simp [Ww.dS] at h

theorem Ww.dS_cap {a : Ww} {p : List Dir} {t : ℕ × ℕ} : (Ww.cp a).dS (.c::p) = some t ↔
    (a.dep p true = some t.1 ∧ t.2 = 0) ∨ a.dS p = some t := by
  rw [Ww.dS]
  cases h : a.dep p true with
  | none => simp
  | some m =>
    constructor
    · intro q; obtain rfl := Option.some.inj q; exact .inl ⟨rfl,rfl⟩
    · rintro (⟨q,z⟩|q)
      · obtain rfl := Option.some.inj q; rw [← z]
      · rw [a.dS_dep p q h]

theorem lvl_cap {a : Ww} {A : Mw} {Is : List Itm} {L : ℕ → Lvl} {b : ℕ → Pat} {d j s0 : ℕ}
    (q : a.den j = wr0 (some A) j ++ fr d L b (j+(wr0 (some A) j).length) ++
      itR Is j (j+(wr0 (some A) j).length+(fr d L b (j+(wr0 (some A) j).length)).length)) :
    (Ww.cp a).den j = wr0 none j ++ fr (d+1) (consL (A,Is ++ [none]) L) b (j+(wr0 none j).length) ++
      itR [] s0 (j+(wr0 none j).length+
        (fr (d+1) (consL (A,Is ++ [none]) L) b (j+(wr0 none j).length)).length) := by
  rw [Ww.den,capStep,q]
  simp only [wr0,fr,consL,itR_append,itR,List.length_append,List.append_assoc,Nat.add_assoc,List.append_nil,
    List.nil_append,List.length_nil,Nat.add_zero]

theorem Bl.has_self (A : Bl) (h : A.rows = X) : A.has X = true := by
  cases A <;> simp [Bl.has,h]

theorem block_exp {u v : O} (h : Block X ((ω:O)^u)) (k : Block X v) (e : (ω:O)^v = v) : v = u :=
  (isNormal_opow one_lt_omega0).strictMono.injective (by rw [e]; exact hasRankRaw_unique k.rank h.rank)
theorem ge_exp (u : O) : u ≤ (ω:O)^u := right_le_opow _ one_lt_omega0

/-- The rows of a block of rank above one. -/
theorem len_of (h : Block U x) (l : 1 < x) : 0 < U.length := by
  rcases Nat.eq_zero_or_pos U.length with e|p
  · obtain rfl := List.length_eq_zero_iff.mp e
    rw [hasRankRaw_unique h.rank unit.rank] at l
    exact absurd l (lt_irrefl _)
  · exact p

/-- The rank of a row, from its word. -/
theorem wide_row {S : ℕ → Pat} (jl : Jumps L (gf k)) (hk : SNf k) (na : a.Nf) (w : WOK (gf k) a.val S c true) (hU : Block U a.val)
    (h : finT k a c = some e) : e.Nf ∧ Block (U ++ S (slot U)) ((ω:O)^e.val) := by
  unfold finT at h
  split at h
  swap
  · cases h
  next om =>
  obtain rfl := Option.some.inj h
  have om : ω ≤ c.val := by
    rw [bne_iff_ne,ne_eq,cmpT_lt w.nf om_spec.1,om_spec.2,not_lt] at om
    exact om
  obtain ⟨u,v⟩ := outA_spec hk na w.nf om
  refine ⟨nf_atom u,?_⟩
  have b := w.exact rfl hU (len_of hU a.one_lt) (.start jl a.val_eps)
  rw [zero_add] at b
  have q : tailF (gf k) a.val c.val = gf k (offset (gf k) a.val + c.val) :=
    pre_absorb _ _ (Ordinal.one_add_of_omega0_le om)
  rw [vat,At.val_eps,v,← q]
  exact b

/-! ## Soundness -/

set_option maxHeartbeats 4000000 in
mutual
/-- **A block with an exponent `e` is a block of rank `ω^e`.** -/
theorem Bl.reads : ∀ (B : Bl) {e : Tm}, B.ex = some e → e.Nf ∧ Block B.rows ((ω:O)^e.val)
  | .leaf U, e, h => by
    rw [Bl.ex] at h
    obtain ⟨A,h',rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨u,v⟩ := expQ_reads h'
    obtain ⟨p,q⟩ := ofT_spec u
    exact ⟨p,by rw [Bl.rows,q]; exact v⟩
  | .mul A B, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨u,v⟩ := Bl.reads A ha
    obtain ⟨u',v'⟩ := Bl.reads B hb
    obtain ⟨p,q⟩ := add_spec u u'
    exact ⟨p,by rw [Bl.rows,q,opow_add]; exact v.mul v'⟩
  | .pow A B, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ha,pa⟩ := nzT_some ha
    obtain ⟨u,v⟩ := Bl.reads A ha
    obtain ⟨u',v'⟩ := Bl.reads B hb
    obtain ⟨p,q⟩ := mulPow_spec u u' pa
    refine ⟨p,?_⟩
    rw [Bl.rows,q,opow_mul]
    exact v.opow v' (len_of v (one_lt_opow.mpr ⟨one_lt_omega0,pa.ne'⟩))
  | .slf A, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ha,pa⟩ := nzT_some ha
    obtain ⟨u,v⟩ := Bl.reads A ha
    obtain ⟨p,q⟩ := mulPow_spec u u pa
    refine ⟨p,?_⟩
    rw [Bl.rows,q]
    exact powerBody_block (d:=true) v v (len_of v (one_lt_opow.mpr ⟨one_lt_omega0,pa.ne'⟩)) (fun _ => rfl)
  | .stub B, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨u,v⟩ := Bl.reads B (atm_some ha)
    rw [vat,At.val_eps] at v
    have na := u.1
    obtain ⟨t,t'⟩ := tow_spec
    have om : ω ≤ (ω:O)^(ω:O) := by
      conv_lhs => rw [← opow_one ω]
      exact opow_le_opow_right omega0_pos one_lt_omega0.le
    obtain ⟨p,q⟩ := outA_spec (k:=none) trivial na t (by rw [t']; exact om)
    refine ⟨nf_atom p,?_⟩
    obtain ⟨p',q'⟩ := idE_spec na
    have e0 : a.val = ε_ (idE a).val := by
      cases a with
      | sd => rw [show idE .sd = .at .sd .z from rfl,vat]; exact At.sd_fix.symm
      | ix c => exact At.ix_fix c
      | mv i p1 q1 c => rw [show idE (.mv i p1 q1 c) = .at (.mv i p1 q1 c) .z from rfl,vat]; exact (At.mv_fix i p1 q1 c).symm
    rw [vat,At.val_eps,q,Bl.rows]
    change Block _ (ε_ (offset εF a.val + _))
    rw [q',t',add_assoc,Ordinal.one_add_of_omega0_le om]
    exact inner_close (e0 ▸ v) (len_of v a.one_lt)
  | .row B w, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next t =>
    obtain ⟨wf,fi⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,v⟩ := Bl.reads B (atm_some ha)
    rw [vat,At.val_eps] at v
    obtain ⟨g,L,jl⟩ := Ww.jumps w hk
    have ww := Ww.spec w u.1 g jl le_rfl a.val_eps wf hc
    rw [fi] at ww
    rw [Bl.rows]
    exact wide_row jl g u.1 ww v h
  | .big B X w, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next t =>
    obtain ⟨t,le⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨t,hs⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨wf,fi⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,v⟩ := Bl.reads B (atm_some ha)
    obtain ⟨u',v'⟩ := Bl.reads X (atm_some hx)
    rw [vat,At.val_eps] at v v'
    rw [bne_iff_ne,ne_eq,cmpA_gt u.1 u'.1,not_lt] at le
    obtain ⟨g,L,jl⟩ := Ww.jumps w hk
    have ww := Ww.spec w u'.1 g jl le_rfl x.val_eps wf hc
    rw [fi] at ww
    obtain ⟨n,b⟩ := wide_row jl g u'.1 ww v' h
    obtain ⟨F,mF,cF⟩ := Ww.shuts w hs wf
    have b' := (mF.run v' (len_of v' x.one_lt) x.val_eps).1
    refine ⟨n,?_⟩
    rw [hasRankRaw_unique b.rank b'.rank,cF v' x.val_eps le,Bl.rows]
    exact (mF.run v (len_of v a.one_lt) a.val_eps).1
/-- An epsilon number that is the rank of a factor is at most the exponent. -/
theorem Bl.reach : ∀ (B : Bl) {e : Tm} {X : Pat} {ρ : O}, B.ex = some e → B.has X = true → Block X ρ → (ω:O)^ρ = ρ → ρ ≤ e.val
  | .mul A B, e, X, ρ, h, hs, hX, er => by
    rcases Bool.or_eq_true_iff.mp hs with hs|hs
    · obtain rfl := of_decide_eq_true hs
      exact (block_exp (Bl.reads _ h).2 hX er).le
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [(add_spec (Bl.reads A ha).1 (Bl.reads B hb).1).2]
    rcases Bool.or_eq_true_iff.mp hs with hs|hs
    · exact (Bl.reach A ha hs hX er).trans le_self_add
    · exact (Bl.reach B hb hs hX er).trans le_add_self
  | .pow A B, e, X, ρ, h, hs, hX, er => by
    rcases Bool.or_eq_true_iff.mp hs with hs|hs
    · obtain rfl := of_decide_eq_true hs
      exact (block_exp (Bl.reads _ h).2 hX er).le
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ha,pa⟩ := nzT_some ha
    rw [(mulPow_spec (Bl.reads A ha).1 (Bl.reads B hb).1 pa).2]
    rcases Bool.or_eq_true_iff.mp hs with hs|hs
    · exact (Bl.reach A ha hs hX er).trans (Ordinal.le_mul_left _ (opow_pos _ omega0_pos))
    · exact ((Bl.reach B hb hs hX er).trans (ge_exp _)).trans (Ordinal.le_mul_right _ pa)
  | .slf A, e, X, ρ, h, hs, hX, er => by
    rcases Bool.or_eq_true_iff.mp hs with hs|hs
    · obtain rfl := of_decide_eq_true hs
      exact (block_exp (Bl.reads _ h).2 hX er).le
    rw [Bl.ex] at h
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ha,pa⟩ := nzT_some ha
    rw [(mulPow_spec (Bl.reads A ha).1 (Bl.reads A ha).1 pa).2]
    exact (Bl.reach A ha hs hX er).trans (Ordinal.le_mul_left _ (opow_pos _ omega0_pos))
  | .leaf U, e, X, ρ, h, hs, hX, er => by
    obtain rfl := of_decide_eq_true hs
    exact (block_exp (Bl.reads _ h).2 hX er).le
  | .stub B, e, X, ρ, h, hs, hX, er => by
    obtain rfl := of_decide_eq_true hs
    exact (block_exp (Bl.reads _ h).2 hX er).le
  | .row B w, e, X, ρ, h, hs, hX, er => by
    obtain rfl := of_decide_eq_true hs
    exact (block_exp (Bl.reads _ h).2 hX er).le
  | .big B Y w, e, X, ρ, h, hs, hX, er => by
    obtain rfl := of_decide_eq_true hs
    exact (block_exp (Bl.reads _ h).2 hX er).le
theorem St.jumps : ∀ (s : St) {k : SK}, s.key = some k → SNf k ∧ Jumps s.step (gf k)
  | .eps, k, h => by
    rw [St.key] at h
    obtain rfl := Option.some.inj h
    rw [St.step]
    exact ⟨trivial,epsilon_jump⟩
  | .ins i p q, k, h => by
    rw [St.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hu,lu⟩ := atL_some hu
    obtain ⟨hv,lv⟩ := atL_some hv
    obtain ⟨nu,bu⟩ := Bl.reads p hu
    obtain ⟨nv,bv⟩ := Bl.reads q hv
    rw [large_iff nu,vat] at lu
    rw [large_iff nv,vat] at lv
    rw [vat,At.val_eps] at bu bv
    rw [St.step]
    exact ⟨⟨nu.1,nv.1,lu,lv⟩,linked_level bu bv (support epsilon_jump i)⟩
/-- The parts of a step are at most its points. -/
theorem St.reach : ∀ (s : St) {k : SK} {X : Pat} {ρ t : O}, s.key = some k → Block X ρ → s.has X = true →
    t ∈ Set.range (gf k) → ρ ≤ t
  | .eps, k, X, ρ, t, _, _, h, _ => by cases h
  | .ins i P Q, k, X, ρ, t, hk, hX, h, mem => by
    rw [St.key] at hk
    obtain ⟨u,hu,hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨_,bu⟩ := Bl.reads P (atL_some hu).1
    obtain ⟨_,bv⟩ := Bl.reads Q (atL_some hv).1
    rw [vat,At.val_eps] at bu bv
    have jj := support epsilon_jump i
    have mem : t ∈ Set.range (level u.val (stage εF i) v.val) := mem
    rcases Bool.or_eq_true_iff.mp h with h|h
    · obtain rfl := of_decide_eq_true h
      rw [hasRankRaw_unique hX.rank bu.rank]
      exact point_ge_pos jj.normal jj.eps v.val_pos mem
    · obtain rfl := of_decide_eq_true h
      rw [hasRankRaw_unique hX.rank bv.rank]
      exact reach_coeff jj.normal jj.eps mem
/-- The largest step of a word is a step. -/
theorem Ww.jumps : ∀ (w : Ww) {k : SK}, w.top = some k → SNf k ∧ ∃ L, Jumps L (gf k)
  | .st s, k, h => by
    rw [Ww.top] at h
    obtain ⟨a,b⟩ := St.jumps s h
    exact ⟨a,_,b⟩
  | .cat u v, k, h => by
    rw [Ww.top] at h
    obtain ⟨k1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k2,h2,rfl⟩ := Option.map_eq_some_iff.mp h
    have a := Ww.jumps u h1
    have b := Ww.jumps v h2
    unfold maxS
    split
    · exact b
    · exact a
    · split_ifs
      · exact b
      · exact a
  | .cp a, k, h => by rw [Ww.top] at h; exact Ww.jumps a h
  | .ov a _, k, h => by rw [Ww.top] at h; exact Ww.jumps a h
  | .mk a _ _, k, h => by rw [Ww.top] at h; exact Ww.jumps a h
/-- **Every word is a pass** with the computed amount, over every epsilon base from `a` on. -/
theorem Ww.spec : ∀ (w : Ww) {a : At} {k : SK} {L : ℕ → Pat} {c : Tm} {z : O}, a.Nf → SNf k → Jumps L (gf k) →
    a.val ≤ z → (ω:O)^z = z → w.wf = true → w.inc a k = some c → WOK (gf k) z w.den c (w.fin k)
  | .st s, a, k, L, c, z, na, hk, jl, az, ez, wf, h => by
    rw [Ww.inc] at h
    obtain ⟨k',h',h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g',j'⟩ := St.jumps s h'
    obtain ⟨_,pc,sp⟩ := Wrd.spec .one (by rw [Wrd.inc])
    have v : cnfVal εF [(none,(0:NONote))] = oneT.val := by rw [one_val,zero_repr,opow_zero,one_spec.2]
    have t := ok_letter (z:=z) j' pc sp
    rw [Wrd.den,v] at t
    rw [Ww.den,Ww.fin]
    exact absS_spec hk g' na jl j' az ez one_spec.1 t.1 t.2 h fun q => by
      have q := of_decide_eq_true q; rw [h'] at q; exact Option.some.inj q
  | .cat u v, a, k, L, c, z, na, hk, jl, az, ez, wf, h => by
    rw [Ww.inc] at h
    rw [Ww.wf] at wf
    obtain ⟨wu,wv⟩ := Bool.and_eq_true_iff.mp wf
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    have A := Ww.spec u na hk jl az ez wu hx
    have B := Ww.spec v na hk jl az ez wv hy
    obtain ⟨n,e⟩ := add_spec A.nf B.nf
    rw [Ww.den,Ww.fin]
    refine ⟨n,by rw [e]; exact A.pass.two B.pass,fun f => ?_⟩
    intro V α r hV l m
    obtain ⟨r1,b1,m1,_⟩ := A.pass.move hV l m
    rw [two_at,e,← add_assoc]
    exact B.exact f b1 (by rw [List.length_append]; omega) m1
  | .cp u, a, k, L, c, z, na, hk, jl, az, ez, wf, h => by
    rw [Ww.inc] at h
    rw [Ww.wf] at wf
    obtain ⟨k',h',h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc,pc⟩ := nzT_some hc
    obtain ⟨g',L',j'⟩ := Ww.jumps u h'
    have ps := fun r (zr : z ≤ r) er => (Ww.spec u (z:=r) na g' j' (az.trans zr) er wf hc).pass
    obtain ⟨n,e⟩ := mulPow_spec (Ww.spec u na g' j' az ez wf hc).nf one_spec.1 pc
    rw [one_spec.2,opow_one] at e
    rw [Ww.den,Ww.fin]
    refine absS_spec hk g' na jl j' az ez n (fun r zr er => ?_) (fun r zr er => ?_) h fun q => by
      have q := of_decide_eq_true q; rw [h'] at q; exact Option.some.inj q
    · rw [e]; exact (ps r zr er).cap j' er pc
    · rw [e]
      intro V α r1 hV l m
      rw [cap_eq]
      exact (ps r zr er).close j' er pc hV l m
  | .ov u X, a, k, L, c, z, na, hk, jl, az, ez, wf, h => by
    rw [Ww.inc] at h
    rw [Ww.wf] at wf
    obtain ⟨wu,wl⟩ := Bool.and_eq_true_iff.mp wf
    obtain ⟨k',h',h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e,he,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e',he',ne⟩ := letB_some wl
    obtain rfl := Option.some.inj (he.symm.trans he')
    obtain ⟨hc,pc⟩ := nzT_some hc
    obtain ⟨g',L',j'⟩ := Ww.jumps u h'
    obtain ⟨nX,bX⟩ := Bl.reads X he
    have ps := fun r (zr : z ≤ r) er => (Ww.spec u (z:=r) na g' j' (az.trans zr) er wu hc).pass
    obtain ⟨n,v⟩ := mulPow_spec (Ww.spec u na g' j' az ez wu hc).nf nX pc
    have pe := Tm.pos_of ne
    rw [Ww.den,Ww.fin]
    have x : ∀ r, z ≤ r → (ω:O)^r = r → Exact (gf k') r (Product.placed u.den X.rows) (mulPow c' e).val := fun r zr er => by
      rw [v]
      exact (ps r zr er).over j' er pc bX (one_lt_opow.mpr ⟨one_lt_omega0,pe.ne'⟩).ne'
    exact absS_spec hk g' na jl j' az ez n (fun r zr er => (x r zr er).pass j' er ((ps r zr er).seg.placed _)
      (by rw [v]; exact mul_pos pc (opow_pos _ omega0_pos))) x h fun q => by
        have q := of_decide_eq_true q; rw [h'] at q; exact Option.some.inj q
  | .mk u p v, a, k, L, c, z, na, hk, jl, az, ez, wf, h => by
    rw [Ww.inc] at h
    rw [Ww.wf] at wf
    obtain ⟨wu,_⟩ := Bool.and_eq_true_iff.mp wf
    obtain ⟨n,hn,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',h',h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc,pc⟩ := nzT_some hc
    obtain ⟨g',L',j'⟩ := Ww.jumps u h'
    obtain ⟨L1,b,l,de,pe,cl,lt,zl,rg⟩ := Ww.markS u p hn wu
    obtain ⟨f,mS,mV,le⟩ := Moves.same n.1 L1 b cl l lt v de
    have mV := Eq.mp (congrArg (fun f => Moves f _) (funext fun j => by
      rw [Ww.mk_den hn,pe] : _ = (Ww.mk u p v).den)) mV
    rw [zl] at mV
    have ps := fun r (zr : z ≤ r) er => (Ww.spec u (z:=r) na g' j' (az.trans zr) er wu hc).pass
    obtain ⟨nr,er'⟩ := rpT_spec (n.2+v) n.1
    obtain ⟨nn,vv⟩ := mulPow_spec (Ww.spec u na g' j' az ez wu hc).nf nr pc
    rw [er'] at vv
    rw [Ww.fin]
    have x : ∀ r, z ≤ r → (ω:O)^r = r → Exact (gf k') r (Ww.mk u p v).den (mulPow c' (rpT (n.2+v) n.1)).val := fun r zr er => by
      rw [vv]
      refine pow_exact j' er mV mS (ps r zr er) pc (small_ne_zero (rpN_ne n.1 (n.2+v))) (cutOf_spec (rpN n.1 (n.2+v))).1
    exact absS_spec hk g' na jl j' az ez nn (fun r zr er => (x r zr er).pass j' er
      mV.seg (by rw [vv]; exact mul_pos pc (opow_pos _ omega0_pos))) x h fun q => by
        have q := of_decide_eq_true q; rw [h'] at q; exact Option.some.inj q
/-- **Every word acts monotonically, strictly, and goes above its parts and letters in one pass**, whatever their size. -/
theorem Ww.moves : ∀ (w : Ww), w.wf = true → ∃ f, Moves w.den f ∧ ∀ ρ r, Hs w r ρ → ρ ≤ f r
  | .st s, h => by
    rw [Ww.wf] at h
    obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨g,j'⟩ := St.jumps s hk
    obtain ⟨_,pc,sp⟩ := Wrd.spec .one (by rw [Wrd.inc])
    have t := moves_atom j' pc sp
    rw [Wrd.den] at t
    refine ⟨_,by rw [Ww.den]; exact t,fun ρ r hs => ?_⟩
    rcases hs with hs|⟨X,hX,_,hs⟩
    · refine hs.trans (Order.add_one_le_iff.mpr ?_)
      obtain ⟨ξ,e⟩ := one_add_form pc.ne'
      rw [e,tail_add]
      exact (offset_spec j'.normal r).1.trans_le (j'.normal.strictMono.monotone le_self_add)
    · exact St.reach s hk hX hs (tail_range pc)
  | .cat u v, h => by
    rw [Ww.wf] at h
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨f,mf,rf⟩ := Ww.moves u hu
    obtain ⟨g,mg,rg⟩ := Ww.moves v hv
    refine ⟨g ∘ f,by rw [Ww.den]; exact mf.two mg,fun ρ r hs => ?_⟩
    rcases hs_cat hs with hs|hs
    · exact (rf ρ r hs).trans (mg.le _)
    · exact (rg ρ r hs).trans (mg.mono (mf.le r))
  | .cp u, h => by
    rw [Ww.wf] at h
    obtain ⟨f,mf,rf⟩ := Ww.moves u h
    exact ⟨_,by rw [Ww.den]; exact mf.cap,fun ρ r hs => (rf ρ r (hs_cp hs)).trans (mf.lim_ge r 1)⟩
  | .ov u X, h => by
    rw [Ww.wf] at h
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨f,mf,rf⟩ := Ww.moves u hu
    obtain ⟨e,he,ne⟩ := letB_some hv
    have mv := mf.over (Bl.reads X he).2
    rw [log_pow] at mv
    refine ⟨_,by rw [Ww.den]; exact mv,fun ρ r hs => ?_⟩
    rcases hs_ov hs with hs|⟨Y,b,er,hs⟩
    · exact (rf ρ r hs).trans ((powF_zero f r).symm.le.trans (powF_le mf.mono mf.le zero_le r))
    · exact (Bl.reach X he hs b er).trans (powF_index mf.mono (fun r => Order.add_one_le_iff.mp (rf _ r (.inl le_rfl))) _ r)
  | .mk w p v, h => by
    rw [Ww.wf] at h
    obtain ⟨hc,hn⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp hn
    obtain ⟨L',b,l,de,pe,cl,lt,zl,rg⟩ := Ww.markS w p hn hc
    obtain ⟨f,mS,mV,le⟩ := Moves.same n.1 L' b cl l lt v de
    have mV := Eq.mp (congrArg (fun f => Moves f _) (funext fun j => by
      rw [Ww.mk_den hn,pe] : _ = (Ww.mk w p v).den)) mV
    rw [zl] at mV
    exact ⟨_,mV,fun ρ r hs => by
      obtain ⟨c,m,l⟩ := rg ρ r (hs_mk hs)
      exact (l.trans (le c m r)).trans ((powF_zero _ r).symm.le.trans (powF_le mS.mono mS.le zero_le r))⟩
/-- A word with a cut inside, as levels; `W` is the word before the first new level. -/
theorem Ww.mark : ∀ (e : Ww) (p : List Dir) (o : Bool) {d : ℕ},
    e.dep p o = some d → e.wf = true → ∃ (W : Option Mw) (L : ℕ → Lvl) (b : Mw) (Is : List Itm),
      (o = true → W ≠ none) ∧ (∀ s j, (o = true → s = j) → e.den j = wr0 W j ++
        fr d L b.1.1 (j+(wr0 W j).length) ++ itR Is s (j+(wr0 W j).length+
          (fr d L b.1.1 (j+(wr0 W j).length)).length)) ∧
      (∀ j, e.mkpos p j = ct d L (j+(wr0 W j).length)) ∧ (∀ i, i < d → none ∈ (L i).2) ∧
      ∀ ρ r, Hs e r ρ →
        ∃ c : Mw, (W = some c ∨ InL d L b c ∨ some c ∈ Is) ∧ ρ ≤ c.1.2 r
  | .cat x y, [], o, d, hd, h => by
    rw [Ww.wf] at h
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨f,mf,rf⟩ := Ww.moves x hu
    obtain ⟨g,mg,rg⟩ := Ww.moves y hv
    rw [Ww.dep] at hd
    obtain rfl := Option.some.inj hd
    refine ⟨some ⟨(x.den,f),mf⟩,fun _ => (⟨(x.den,f),mf⟩,[]),⟨(y.den,g),mg⟩,[],fun _ q => (by cases q),
      fun s j _ => ?_,fun j => ?_,fun i l => absurd l (Nat.not_lt_zero _),fun ρ r hs => ?_⟩
    · rw [Ww.den,itR,List.append_nil]; rfl
    · rw [Ww.mkpos]; rfl
    · rcases hs_cat hs with hs|hs
      · exact ⟨_,.inl rfl,rf ρ r hs⟩
      · exact ⟨_,.inr (.inl (.inl rfl)),rg ρ r hs⟩
  | .cat x y, .l::p, o, d, hd, h => by
    rw [Ww.wf] at h
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp h
    rw [Ww.dep] at hd
    obtain ⟨W,L,b,Is,wo,de,pe,cl,rg⟩ := Ww.mark x p o hd hu
    obtain ⟨g,mg,rg'⟩ := Ww.moves y hv
    refine ⟨W,L,b,Is ++ [some ⟨(y.den,g),mg⟩],wo,fun s j q => ?_,fun j => by rw [Ww.mkpos,pe],cl,
      fun ρ r hs => ?_⟩
    · have q := de s j q
      rw [Ww.den,two,q,itR_append,itR,itR]
      simp only [List.length_append,List.append_assoc,Nat.add_assoc,List.append_nil]
    · rcases hs_cat hs with hs|hs
      · obtain ⟨c,m,l⟩ := rg ρ r hs
        exact ⟨c,m.imp id fun m => m.imp id fun m => List.mem_append_left _ m,l⟩
      · exact ⟨_,.inr (.inr (List.mem_append_right _ (List.mem_singleton_self _))),rg' ρ r hs⟩
  | .cat x y, .r::p, o, d, hd, h => by
    rw [Ww.wf] at h
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp h
    rw [Ww.dep] at hd
    obtain ⟨f,mf,rf⟩ := Ww.moves x hu
    obtain ⟨W,L,b,Is,wo,de,pe,cl,rg⟩ := Ww.mark y p false hd hv
    refine ⟨some (consW ⟨(x.den,f),mf⟩ W),L,b,Is,fun _ q => (by cases q),fun s j _ => ?_,fun j => ?_,cl,
      fun ρ r hs => ?_⟩
    · have q := de s (j+(x.den j).length) (fun q => by cases q)
      rw [Ww.den,two,q,wr0_cons]
      simp only [List.length_append,List.append_assoc,Nat.add_assoc]
    · rw [Ww.mkpos,pe,wr0_cons]
      simp only [List.length_append,Nat.add_assoc]
    · rcases hs_cat hs with hs|hs
      · exact ⟨_,.inl rfl,(rf ρ r hs).trans (consW_ge _ W r).1⟩
      · obtain ⟨c,m,l⟩ := rg ρ r hs
        rcases m with m|m
        · exact ⟨_,.inl rfl,l.trans ((consW_ge ⟨(x.den,f),mf⟩ W r).2 c m)⟩
        · exact ⟨c,.inr m,l⟩
  | .cp a, .c::p, o, d, hd, h => by
    rw [Ww.wf] at h
    have hc := h
    rw [Ww.dep] at hd
    obtain ⟨d',hd',rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨W,L,b,Is,wo,de,pe,cl,rg⟩ := Ww.mark a p true hd' hc
    cases o with
    | true =>
      refine ⟨W,L,b,Is ++ [none],wo,fun s j q => ?_,fun j => by rw [Ww.mkpos,pe]; rfl,cl,
        fun ρ r hs => ?_⟩
      · obtain rfl := q rfl
        have q := de s s (fun _ => rfl)
        rw [Ww.den,capStep,if_pos rfl,q,itR_append,itR,itR]
        simp only [List.length_append,List.append_assoc,Nat.add_assoc]
      · obtain ⟨c,m,l⟩ := rg ρ r (hs_cp hs)
        exact ⟨c,m.imp id fun m => m.imp id fun m => List.mem_append_left _ m,l⟩
    | false =>
      cases W with
      | none => exact absurd rfl (wo rfl)
      | some A =>
      rw [if_neg Bool.false_ne_true]
      refine ⟨none,consL (A,Is ++ [none]) L,b,[],fun q => (by cases q),fun s j _ => ?_,fun j => ?_,
        fun i l => ?_,fun ρ r hs => ?_⟩
      · have q := de j j (fun _ => rfl)
        exact lvl_cap q
      · rw [Ww.mkpos,pe]; rfl
      · cases i with
        | zero => exact List.mem_append_right _ (List.mem_singleton_self _)
        | succ i => exact cl i (Nat.lt_of_succ_lt_succ l)
      · obtain ⟨c,m,l⟩ := rg ρ r (hs_cp hs)
        exact ⟨c,.inr (.inl (inL_cons m)),l⟩
  | .st _, _, _, _, hd, _ => by simp [Ww.dep] at hd
  | .ov _ _, _, _, _, hd, _ => by simp [Ww.dep] at hd
  | .mk _ _ _, _, _, _, hd, _ => by simp [Ww.dep] at hd
  | .cat _ _, .c::_, _, _, hd, _ => by simp [Ww.dep] at hd
  | .cat _ _, .s::_, _, _, hd, _ => by simp [Ww.dep] at hd
  | .cp _, [], _, _, hd, _ => by simp [Ww.dep] at hd
  | .cp _, .l::_, _, _, hd, _ => by simp [Ww.dep] at hd
  | .cp _, .r::_, _, _, hd, _ => by simp [Ww.dep] at hd
  | .cp _, .s::_, _, _, hd, _ => by simp [Ww.dep] at hd
/-- A word with a cut inside a closed word and earlier rows to it, as levels and posts. -/
theorem Ww.markS : ∀ (e : Ww) (p : List Dir) {n : ℕ × ℕ},
    e.dS p = some n → e.wf = true → ∃ (L : ℕ → Lvl) (b : Mw) (l : List Post),
      (∀ j, e.den j = fr (n.1+1) L b.1.1 j ++ poR (opens n.1 L j) l (j+(fr (n.1+1) L b.1.1 j).length)) ∧
      (∀ j, e.mkpos p j = ct (n.1+1) L j) ∧ (∀ i, i < n.1+1 → none ∈ (L i).2) ∧
      (∀ t, .inl t ∈ l → t ≤ n.1+1) ∧ zp l = n.2 ∧
      ∀ ρ r, Hs e r ρ →
        ∃ c : Mw, (InL (n.1+1) L b c ∨ .inr c ∈ l) ∧ ρ ≤ c.1.2 r
  | .cat x y, .l::p, n, hd, h => by
    rw [Ww.wf] at h
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp h
    rw [Ww.dS] at hd
    obtain ⟨L,b,l,de,pe,cl,lt,z,rg⟩ := Ww.markS x p hd hu
    obtain ⟨g,mg,rg'⟩ := Ww.moves y hv
    refine ⟨L,b,l ++ [.inr ⟨(y.den,g),mg⟩],fun j => ?_,fun j => by rw [Ww.mkpos,pe],cl,fun t m => ?_,by
      rw [zp_append,z]; rfl,fun ρ r hs => ?_⟩
    · rw [Ww.den,two,de,poR_append,poR,poR]
      simp only [List.length_append,List.append_assoc,Nat.add_assoc,List.append_nil]
    · rcases List.mem_append.mp m with m|m
      · exact lt t m
      · cases List.mem_singleton.mp m
    · rcases hs_cat hs with hs|hs
      · obtain ⟨c,m,q⟩ := rg ρ r hs
        exact ⟨c,m.imp id fun m => List.mem_append_left _ m,q⟩
      · exact ⟨_,.inr (List.mem_append_right _ (List.mem_singleton_self _)),rg' ρ r hs⟩
  | .cp a, .c::p, n, hd, h => by
    rw [Ww.wf] at h
    have hc := h
    rcases Ww.dS_cap.mp hd with ⟨hd,z⟩|hd
    · obtain ⟨W,L,b,Is,wo,de,pe,cl,rg⟩ := Ww.mark a p true hd hc
      cases W with
      | none => exact absurd rfl (wo rfl)
      | some A =>
      refine ⟨consL (A,Is ++ [none]) L,b,[],fun j => ?_,fun j => by rw [Ww.mkpos,pe]; rfl,fun i l => ?_,
        fun _ m => absurd m List.not_mem_nil,z.symm,fun ρ r hs => ?_⟩
      · have q := de j j (fun _ => rfl)
        have t := lvl_cap (s0:=j) q
        rw [poR,List.append_nil]
        simpa only [wr0,List.nil_append,itR,List.append_nil,List.length_nil,Nat.add_zero] using t
      · cases i with
        | zero => exact List.mem_append_right _ (List.mem_singleton_self _)
        | succ i => exact cl i (Nat.lt_of_succ_lt_succ l)
      · obtain ⟨c,m,l⟩ := rg ρ r (hs_cp hs)
        exact ⟨c,.inl (inL_cons m),l⟩
    · obtain ⟨L,b,l,de,pe,cl,lt,z,rg⟩ := Ww.markS a p hd hc
      refine ⟨L,b,l ++ [.inl (n.1+1)],fun j => ?_,fun j => by rw [Ww.mkpos,pe],cl,fun t m => ?_,by
        rw [zp_append,z]; rfl,fun ρ r hs => ?_⟩
      · rw [Ww.den,capStep,de,poR_append,poR,poR,opens_last]
        simp only [List.length_append,List.append_assoc,Nat.add_assoc]
      · rcases List.mem_append.mp m with m|m
        · exact lt t m
        · exact (Sum.inl.inj (List.mem_singleton.mp m)).le
      · obtain ⟨c,m,q⟩ := rg ρ r (hs_cp hs)
        exact ⟨c,m.imp id fun m => List.mem_append_left _ m,q⟩
  | .mk w p v, [.s], n, hd, h => by
    rw [Ww.wf] at h
    obtain ⟨hc,hn⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨n',hn⟩ := Option.isSome_iff_exists.mp hn
    rw [Ww.dS,hn] at hd
    obtain rfl := Option.some.inj hd
    obtain ⟨L,b,l,de,pe,cl,lt,z,rg⟩ := Ww.markS w p hn hc
    refine ⟨L,b,l ++ List.replicate (v+1) (.inl 0),fun j => ?_,fun j => by rw [Ww.mkpos,pe],cl,
      fun t m => ?_,by rw [zp_append,z,zp_rows]; rfl,fun ρ r hs => ?_⟩
    · rw [Ww.mk_den hn,pe,de,poR_append]
      conv_rhs => rw [opens,poR_rows]
      simp only [opens,List.length_append,List.append_assoc,Nat.add_assoc]
    · rcases List.mem_append.mp m with m|m
      · exact lt t m
      · obtain rfl := Sum.inl.inj (List.eq_of_mem_replicate m); exact Nat.zero_le _
    · obtain ⟨c,m,q⟩ := rg ρ r (hs_mk hs)
      exact ⟨c,m.imp id fun m => List.mem_append_left _ m,q⟩
  | .st _, _, _, hd, _ => by simp [Ww.dS] at hd
  | .ov _ _, _, _, hd, _ => by simp [Ww.dS] at hd
  | .cat _ _, [], _, hd, _ => by simp [Ww.dS] at hd
  | .cat _ _, .r::_, _, hd, _ => by simp [Ww.dS] at hd
  | .cat _ _, .c::_, _, hd, _ => by simp [Ww.dS] at hd
  | .cat _ _, .s::_, _, hd, _ => by simp [Ww.dS] at hd
  | .cp _, [], _, hd, _ => by simp [Ww.dS] at hd
  | .cp _, .l::_, _, hd, _ => by simp [Ww.dS] at hd
  | .cp _, .r::_, _, hd, _ => by simp [Ww.dS] at hd
  | .cp _, .s::_, _, hd, _ => by simp [Ww.dS] at hd
  | .mk _ _ _, [], _, hd, _ => by simp [Ww.dS] at hd
  | .mk _ _ _, .l::_, _, hd, _ => by simp [Ww.dS] at hd
  | .mk _ _ _, .r::_, _, hd, _ => by simp [Ww.dS] at hd
  | .mk _ _ _, .c::_, _, hd, _ => by simp [Ww.dS] at hd
  | .mk _ _ _, .s::_::_, _, hd, _ => by simp [Ww.dS] at hd
/-- **A closed row acts the same over every base up to a part or letter `X`.** -/
theorem Ww.shuts : ∀ (w : Ww) {X : Pat}, w.hit X = true → w.wf = true → ∃ F, Moves w.den F ∧
    ∀ {ρ r : O}, Block X ρ → (ω:O)^ρ = ρ → r ≤ ρ → F ρ = F r
  | .st _, X, s, _ => by simp [Ww.hit] at s
  | .cat _ _, X, s, _ => by simp [Ww.hit] at s
  | .cp u, X, s, h => by
    rw [Ww.hit] at s
    rw [Ww.wf] at h
    obtain ⟨f,mf,rf⟩ := Ww.moves u h
    exact ⟨_,by rw [Ww.den]; exact mf.cap,fun {ρ r} b er l => mf.lim_const l (rf _ _ (.inr ⟨X,b,er,s⟩))⟩
  | .ov u Y, X, s, h => by
    rw [Ww.hit] at s
    rw [Ww.wf] at h
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨f,mf,rf⟩ := Ww.moves u hu
    obtain ⟨e,he,ne⟩ := letB_some hv
    have re := Bl.reads Y he
    have mv := mf.over re.2
    rw [log_pow] at mv
    refine ⟨_,by rw [Ww.den]; exact mv,fun {ρ r} b er l => ?_⟩
    rcases Bool.or_eq_true_iff.mp s with s|s
    · exact mf.pow_const (Tm.pos_of ne).ne' l (rf _ _ (.inr ⟨X,b,er,s⟩))
    · obtain ⟨na,s⟩ := Bool.and_eq_true_iff.mp s
      refine powF_far mf.mono (fun r => Order.add_one_le_iff.mp (rf _ r (.inl le_rfl))) l (lt_of_le_of_ne (Bl.reach Y he s b er) fun q => ?_)
      rw [q] at er
      obtain ⟨t,rfl⟩ := Tm.eps_form re.1 er
      rw [he] at na
      cases na
  | .mk w p v, X, s, h => by
    rw [Ww.hit] at s
    rw [Ww.wf] at h
    obtain ⟨hc,hn⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp hn
    obtain ⟨L',b,l,de,pe,cl,lt,zl,rg⟩ := Ww.markS w p hn hc
    obtain ⟨f,mS,mV,le⟩ := Moves.same n.1 L' b cl l lt v de
    have mV := Eq.mp (congrArg (fun f => Moves f _) (funext fun j => by
      rw [Ww.mk_den hn,pe] : _ = (Ww.mk w p v).den)) mV
    rw [zl] at mV
    exact ⟨_,mV,fun {ρ r} b er l => by
      obtain ⟨c,m,l'⟩ := rg _ _ (.inr ⟨X,b,er,s⟩)
      exact mS.pow_const (small_ne_zero (rpN_ne n.1 (n.2+v))) l (l'.trans (le c m r))⟩
end

/-! ## The rank of a row is an epsilon number -/

theorem finT_atom {c : Tm} (h : finT k a c = some e) : ∃ b, e = .at b .z := by
  unfold finT at h
  split at h
  · exact ⟨_,(Option.some.inj h).symm⟩
  · cases h

/-- **The exponent of a row over a word with letters of any rank is an epsilon number**, and so is its rank. -/
theorem row_eps {B : Bl} {w : Ww} (h : (Bl.row B w).ex = some e) : ∃ b : At, e = .at b .z ∧ b.Nf ∧ Block (Bl.row B w).rows b.val := by
  have r := Bl.reads _ h
  rw [Bl.ex] at h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  swap
  · cases h
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,rfl⟩ := finT_atom h
  exact ⟨b,rfl,r.1.1,by have q := r.2; rwa [vat,At.val_eps] at q⟩
theorem big_eps {B X : Bl} {w : Ww} (h : (Bl.big B X w).ex = some e) : ∃ b : At, e = .at b .z ∧ b.Nf ∧ Block (Bl.big B X w).rows b.val := by
  have r := Bl.reads _ h
  rw [Bl.ex] at h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  swap
  · cases h
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,rfl⟩ := finT_atom h
  exact ⟨b,rfl,r.1.1,by have q := r.2; rwa [vat,At.val_eps] at q⟩

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
