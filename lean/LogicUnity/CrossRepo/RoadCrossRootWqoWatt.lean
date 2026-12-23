import LogicUnity.CrossRepo.RoadCrossRootWqoWnew
/-!
# CROSS-ROOT: the exponents of the blocks of the wider class

`attT t` is a test on terms. `digT c` (for sums that serve as an index): the exponent of every power is attained, and below `ε₀` or from the seed on. An atom `ix c` is attained if
`digT c`; `mv i p q c` if its parts are attained, `digT c`, and `c` is infinite, or `c = 0` and `p`, `q` are printable at stage `i` (`prA`).
* **`Bl.att`**: the exponent of every block passes the test.
* The converse is in `WqoWwri`.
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
variable {x y s r z : O} {i j n : ℕ} {U V X P : Pat} {a b p q : At} {c d e t r' : Tm} {k k' : SK} {A B : Bl}

mutual
/-- Printable at stage `i`: stages do not decrease inwards, and every digit has an epsilon number. -/
def prA (i : ℕ) : At → Bool
  | .sd => true
  | .ix _ => false
  | .mv j p q c => decide (i ≤ j) && ((prA j p && prA j q) && prT j c)
def prT (i : ℕ) : Tm → Bool
  | .z => true
  | .at a r => prA i a && prT i r
  | .pw (.at w f) r => (prA i w && small f) && prT i r
  | .pw _ _ => false
end

mutual
/-- **The attained epsilon numbers.** -/
def attA : At → Bool
  | .sd => true
  | .ix c => digT c
  | .mv i p q c => ((attA p && attA q) && large (.at q .z)) && (digT c && if c = .z then prA i p && prA i q else cmpT c omT != .lt)
/-- **The attained exponents of blocks.** -/
def attT : Tm → Bool
  | .z => true
  | .pw e r => attT e && attT r
  | .at a r => attA a && attT r
/-- The sums that serve as an index. -/
def digT : Tm → Bool
  | .z => true
  | .pw e r => (attT e && (small e || large e)) && digT r
  | .at a r => (attA a && large (.at a .z)) && digT r
end

/-- The exponent of a letter. -/
def dgE (e : Tm) : Bool := attT e && (small e || large e)

theorem e0_core : (ε₀:O) ≤ coreBound := by
  rw [← core_fixed]; exact epsilon_jump.normal.strictMono.monotone zero_le

theorem At.ge_e0 : ∀ a : At, (ε₀:O) ≤ a.val
  | .sd => by rw [At.val]; exact e0_core
  | .ix c => by rw [At.ix_fix]; exact epsilon_jump.normal.strictMono.monotone zero_le
  | .mv i p q c => by rw [← At.mv_fix]; exact epsilon_jump.normal.strictMono.monotone zero_le

theorem at_not_small (h : a.Nf) : small (.at a .z) = false := by
  rw [Bool.eq_false_iff,ne_eq,small_iff (nf_atom h),vat,not_lt]; exact a.ge_e0

theorem dig_cons (h : e.Nf) : digT (cons e r') = true ↔ dgE e = true ∧ digT r' = true := by
  unfold cons
  split
  next a => rw [digT,dgE,attT,attT,at_not_small h.1,Bool.false_or,Bool.and_true,Bool.and_eq_true]
  next ne =>
    cases e with
    | z => rw [digT,dgE,Bool.and_eq_true]
    | pw _ _ => rw [digT,dgE,Bool.and_eq_true]
    | «at» _ _ => rw [digT,dgE,Bool.and_eq_true]

theorem dig_split (h : t.Nf) (k : digT t = true) (s : split t = some (e,d)) : dgE e = true ∧ digT d = true := by
  obtain ⟨eq,ne,_,_⟩ := nf_split h s
  rw [eq] at k
  exact (dig_cons ne).mp k

theorem dig_place (h : e.Nf) (k : dgE e = true) (g : digT d = true) : digT (place e d) = true := by
  unfold place
  split
  · exact (dig_cons h).mpr ⟨k,rfl⟩
  · split_ifs
    · exact g
    · exact (dig_cons h).mpr ⟨k,g⟩

theorem dig_add : ∀ {c d : Tm}, c.Nf → digT c = true → digT d = true → digT (add c d) = true
  | .z,_,_,_,k => k
  | .pw e r,d,n,h,k => by
    rw [digT,Bool.and_eq_true] at h
    exact dig_place n.1 h.1 (dig_add n.2.1 h.2 k)
  | .at a r,d,n,h,k => by
    rw [digT,Bool.and_eq_true] at h
    refine dig_place (nf_atom n.1) ?_ (dig_add n.2.1 h.2 k)
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h.1
    rw [dgE,attT,attT,u,v,Bool.or_true]; rfl

theorem att_cons : attT (cons e d) = true ↔ attT e = true ∧ attT d = true := by
  unfold cons
  split
  · rw [attT,attT,attT,Bool.and_true,Bool.and_eq_true]
  · rw [attT,Bool.and_eq_true]
theorem att_split (h : t.Nf) (k : attT t = true) (s : split t = some (e,d)) : attT e = true ∧ attT d = true := by
  rw [(nf_split h s).1] at k
  exact att_cons.mp k
theorem att_place (k : attT e = true) (g : attT d = true) : attT (place e d) = true := by
  unfold place
  split
  · exact att_cons.mpr ⟨k,rfl⟩
  · split_ifs
    · exact g
    · exact att_cons.mpr ⟨k,g⟩
theorem att_add : ∀ {c d : Tm}, attT c = true → attT d = true → attT (add c d) = true
  | .z,_,_,k => k
  | .pw e r,d,h,k => by
    rw [attT,Bool.and_eq_true] at h
    exact att_place h.1 (att_add h.2 k)
  | .at a r,d,h,k => by
    rw [attT,Bool.and_eq_true] at h
    exact att_place (by rw [attT,attT,h.1]; rfl) (att_add h.2 k)
theorem att_lead (h : t.Nf) (k : attT t = true) : attT (lead t) = true := by
  unfold lead
  cases q : split t with
  | none => rfl
  | some w => exact (att_split h k q).1
theorem att_pow (k : attT e = true) : attT (pow e) = true := att_cons.mpr ⟨k,rfl⟩
theorem att_mulPow (h : c.Nf) (k : attT c = true) (g : attT e = true) : attT (mulPow c e) = true := by
  unfold mulPow
  split_ifs
  · exact k
  · exact att_pow (att_add (att_lead h k) g)

/-- The exponents that letters may have are closed under sum. -/
theorem dgE_add (hc : c.Nf) (he : e.Nf) (h : dgE c = true) (k : dgE e = true) : dgE (add c e) = true := by
  obtain ⟨a1,b1⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a2,b2⟩ := Bool.and_eq_true_iff.mp k
  obtain ⟨n,v⟩ := add_spec hc he
  refine Bool.and_eq_true_iff.mpr ⟨att_add a1 a2,?_⟩
  rw [Bool.or_eq_true,small_iff,large_iff] at b1 b2 ⊢ <;> try assumption
  rw [v]
  rcases b1 with b1|b1
  · rcases b2 with b2|b2
    · have p := isPrincipal_add_omega0_opow (ε₀:O)
      rw [eps_fix] at p
      exact .inl (p b1 b2)
    · exact .inr (b2.trans le_add_self)
  · exact .inr (b1.trans le_self_add)

theorem dgE_lead (h : t.Nf) (k : digT t = true) : dgE (lead t) = true := by
  unfold lead
  cases q : split t with
  | none =>
    have : small .z = true := (small_iff nz_z).mpr (by rw [vz]; exact epsilon_pos _)
    rw [dgE,attT,this]; rfl
  | some w => exact (dig_split h k q).1

theorem dig_mulPow (h : c.Nf) (he : e.Nf) (p : 0 < c.val) (k : digT c = true) (g : dgE e = true) : digT (mulPow c e) = true := by
  unfold mulPow
  split_ifs
  · exact k
  · have l := (lead_spec h p).1
    exact (dig_cons (add_spec l he).1).mpr ⟨dgE_add l he (dgE_lead h k) g,rfl⟩

theorem dig_max (h : digT c = true) (k : digT d = true) : digT (tmax c d) = true := by unfold tmax; split_ifs <;> assumption

/-! ## Small terms -/

theorem att_small : ∀ {t : Tm}, t.Nf → t.val < ε₀ → attT t = true
  | .z,_,_ => by rw [attT]
  | .pw e r,h,l => by
    rw [Tm.val] at l
    rw [attT,att_small h.1 (((right_le_opow _ one_lt_omega0).trans le_self_add).trans_lt l),att_small h.2.1 (le_add_self.trans_lt l)]; rfl
  | .at a r,h,l => by
    rw [Tm.val] at l
    exact absurd (a.ge_e0.trans le_self_add) (not_le.mpr l)
theorem dgE_small (h : t.Nf) (l : t.val < ε₀) : dgE t = true := by rw [dgE,att_small h l,(small_iff h).mpr l]; rfl
theorem dig_small : ∀ {t : Tm}, t.Nf → t.val < ε₀ → digT t = true
  | .z,_,_ => by rw [digT]
  | .pw e r,h,l => by
    rw [Tm.val] at l
    rw [digT,Bool.and_eq_true]
    exact ⟨dgE_small h.1 (((right_le_opow _ one_lt_omega0).trans le_self_add).trans_lt l),dig_small h.2.1 (le_add_self.trans_lt l)⟩
  | .at a r,h,l => by
    rw [Tm.val] at l
    exact absurd (a.ge_e0.trans le_self_add) (not_le.mpr l)
theorem note_e0 (f : NONote) : f.repr < ε₀ := LogicUnity.CrossRepo.RnLowChains.note_repr_lt_epsilon f.1
theorem om_e0 : (ω:O) < ε₀ := omega0_lt_epsilon _
theorem small_om : omT.val < ε₀ := by rw [om_spec.2]; exact om_e0
theorem small_one : oneT.val < ε₀ := by rw [one_spec.2]; exact one_lt_omega0.trans om_e0
theorem small_tow : towT.val < ε₀ := by
  rw [tow_spec.2]
  have := (opow_lt_opow_iff_right one_lt_omega0).mpr om_e0
  rwa [eps_fix] at this

/-! ## The descriptions of the recursive class -/

/-- `w + f` in normal form. -/
theorem add_atom (hw : a.Nf) (lw : coreBound ≤ a.val) {f : Tm} (hf : f.Nf) (l : f.val < ε₀) : add (.at a .z) f = .at a f := by
  have n : (Tm.at a f).Nf := ⟨hw,hf,l.trans_le (e0_core.trans (lw.trans ((lt_add_one _).le.trans (right_le_opow _ one_lt_omega0))))⟩
  obtain ⟨u,v⟩ := add_spec (nf_atom hw) hf
  exact Tm.inj _ _ u n (by rw [v,vat,Tm.val])

theorem ofEx_ge {u : Expr} (h : Clean εF u) : coreBound ≤ (ofEx u).val := by
  rw [(ofEx_spec u h).2]; exact u.val_ge_coreBound epsilon_jump

theorem pr_place {f : Tm} (hw : a.Nf) (lw : coreBound ≤ a.val) (hf : f.Nf) (l : f.val < ε₀) (h : prA i a = true) (k : prT i d = true) :
    prT i (place (add (.at a .z) f) d) = true := by
  rw [add_atom hw lw hf l]
  have c1 : ∀ {d : Tm}, prT i d = true → prT i (cons (.at a f) d) = true := by
    intro d k
    unfold cons
    split
    next eq => injection eq with e1 e2; subst e1; rw [prT,h,k]; rfl
    · rw [prT,h,(small_iff hf).mpr l,k]; rfl
  unfold place
  split
  · exact c1 (by rw [prT])
  · split_ifs
    · exact k
    · exact c1 k

mutual
theorem pr_ofEx : ∀ (u : Expr) {i : ℕ}, Clean εF u → Printable i u → prA i (ofEx u) = true
  | .seed, _, _, _ => by rw [ofEx,prA]
  | .move j p q c, i, h, k => by
    obtain ⟨_,cp,cq,cs,_⟩ := h
    rw [ofEx,prA,decide_eq_true k.1,pr_ofEx p cp k.2.1,pr_ofEx q cq k.2.2.1,pr_ofCnf c cs k.2.2.2]; rfl
theorem pr_ofCnf : ∀ (c : Cnf) {i : ℕ}, CleanSum εF c → PrintableSum i c → prT i (ofCnf c) = true
  | [], _, _, _ => by rw [ofCnf,prT]
  | (none,_)::_, _, _, k => k.elim
  | (some w,f)::t, i, h, k => by
    obtain ⟨u,v⟩ := noteT_spec f
    rw [ofCnf]
    exact pr_place (ofEx_spec w h.1).1 (ofEx_ge h.1) u (by rw [v]; exact note_e0 f) (pr_ofEx w h.1 k.1) (pr_ofCnf t h.2 k.2)
end

theorem pos_fineSum : ∀ {c : Cnf} {i : ℕ}, FineSum i c → Pos c
  | [], _, _, e, m => absurd m List.not_mem_nil
  | (none,f)::t, _, h, e, m => by
    rcases List.mem_cons.mp m with m|m
    · obtain ⟨_,rfl⟩ := Prod.mk.inj m; exact h.1
    · exact pos_fineSum h.2 e m
  | (some w,f)::t, _, h, e, m => by
    rcases List.mem_cons.mp m with m|m
    · exact absurd (Prod.mk.inj m).1 (by simp)
    · exact pos_fineSum h.2 e m

mutual
theorem att_ofEx : ∀ (u : Expr) {i : ℕ}, Clean εF u → Held u → Fine i u → attA (ofEx u) = true
  | .seed, _, _, _, _ => by rw [ofEx,attA]
  | .move j p q c, i, h, k, g => by
    obtain ⟨_,cp,cq,cs,_⟩ := h
    obtain ⟨⟨hp,hq,hc⟩,pr⟩ := k
    obtain ⟨_,fp,fq,fc⟩ := g
    obtain ⟨u,v⟩ := ofCnf_spec c cs
    rw [ofEx,attA,att_ofEx p cp hp fp,att_ofEx q cq hq fq,(large_iff (nf_atom (ofEx_spec q cq).1)).mpr (by rw [vat]; exact ofEx_ge cq),
      dig_ofCnf c cs hc fc]
    simp only [Bool.true_and]
    split_ifs with e
    · have c0 : c = [] := by
        rcases c with _|⟨w,t⟩
        · rfl
        · rw [e,vz] at v
          exact absurd v (cnfVal_pos_cons εF w.1 w.2 t).ne
      have pr := pr c0
      rw [pr_ofEx p cp pr.2.1,pr_ofEx q cq pr.2.2.1]; rfl
    · rw [bne_iff_ne,ne_eq,cmpT_lt u om_spec.1,om_spec.2,not_lt,v]
      exact omega_le_sum (pos_fineSum fc) fun c0 => e (by rw [c0,ofCnf])
theorem dig_ofCnf : ∀ (c : Cnf) {i : ℕ}, CleanSum εF c → HeldS c → FineSum i c → digT (ofCnf c) = true
  | [], _, _, _, _ => by rw [ofCnf,digT]
  | (none,f)::t, _, h, k, g => by
    obtain ⟨u,v⟩ := noteT_spec f
    rw [ofCnf]
    exact dig_place u (dgE_small u (by rw [v]; exact note_e0 f)) (dig_ofCnf t h k g.2)
  | (some w,f)::t, _, h, k, g => by
    obtain ⟨u,v⟩ := noteT_spec f
    obtain ⟨u',_⟩ := ofEx_spec w h.1
    obtain ⟨n,vv⟩ := add_spec (nf_atom u') u
    have l : (noteT f).val < ε₀ := by rw [v]; exact note_e0 f
    rw [ofCnf]
    refine dig_place n ?_ (dig_ofCnf t h.2 k.2 g.2)
    rw [dgE,att_add (by rw [attT,attT,att_ofEx w h.1 k.1 g.1]; rfl) (att_small u l),(large_iff n).mpr (by
      rw [vv,vat]; exact (ofEx_ge h.1).trans le_self_add),Bool.or_true]; rfl
end

theorem att_mkI (h : digT c = true) : attA (mkI c) = true := by
  unfold mkI
  split
  · rfl
  · rw [digT,Bool.and_eq_true,Bool.and_eq_true] at h; exact h.1.1
  · rw [attA]; exact h

/-- Attained descriptions are attained atoms. -/
theorem att_ofD {D : Desc} (ok : D.Ok) (h : Att D) : attA (ofD D) = true := by
  cases D with
  | low f =>
    obtain ⟨u,v⟩ := noteT_spec f
    exact att_mkI (dig_small u (by rw [v]; exact note_e0 f))
  | idx c => exact att_mkI (dig_ofCnf c ok.1.clean h (ok.1.fineSum ok.2.1))

theorem att_ofT : ∀ {t : Te Ix}, AllAtt t → attT (ofT t) = true
  | .z,_ => by rw [ofT,ofTe,attT]
  | .pw e r,h => by
    have a := att_ofT h.1
    have b := att_ofT h.2
    rw [ofT] at a b ⊢
    rw [ofTe,attT,a,b]; rfl
  | .ep D r,h => by
    have b := att_ofT h.2
    rw [ofT] at b ⊢
    rw [ofTe,attT,att_ofD D.ok h.1,b]; rfl

theorem expQ_all {A : Te Ix} (h : expQ U = some A) : AllAtt A := by
  obtain ⟨B,b,k⟩ := (expQ_iff.mp (by rw [h]; rfl)).all
  rw [(expQ_reads h).unique b]; exact k

/-! ## Rows -/

theorem dig_idE (h : attA a = true) (l : (∃ c, a = .ix c) ∨ large (.at a .z) = true) : digT (idE a) = true := by
  cases a with
  | ix c => rw [attA] at h; exact h
  | sd => rw [show idE .sd = .at .sd .z from rfl,digT,digT,h,l.resolve_left (by rintro ⟨_,e⟩; cases e)]; rfl
  | mv i p q c =>
    rw [show idE (.mv i p q c) = .at (.mv i p q c) .z from rfl,digT,digT,h,l.resolve_left (by rintro ⟨_,e⟩; cases e)]; rfl

theorem large_mv {c : Tm} (h : (At.mv i p q c).Nf) : large (.at (.mv i p q c) .z) = true := by
  rw [large_iff (nf_atom h),vat]; exact h.2.2.2.1.trans (At.mv_gt i p q c).le
theorem large_sd : large (.at .sd .z) = true := by rw [large_iff (nf_atom sd_nf),vat,At.val]

theorem dig_idE' (n : a.Nf) (h : attA a = true) : digT (idE a) = true := by
  refine dig_idE h ?_
  cases a with
  | ix c => exact .inl ⟨c,rfl⟩
  | sd => exact .inr large_sd
  | mv i p q c => exact .inr (large_mv n)

mutual
theorem dig_idA (i : ℕ) (p q : At) : ∀ a : At, a.Nf → attA a = true → digT (idA i p q a) = true
  | .sd, _, _ => by rw [idA,digT]
  | .ix c, n, h => by
    rw [attA] at h
    rw [idA]
    exact dig_idT i p q c n.1 (.inl h)
  | .mv j p' q' c, n, h => by
    have h0 := h
    rw [attA,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
    rw [idA]
    split_ifs
    · rw [digT]
    · exact h.2.1
    · rw [digT,digT,h0,large_mv n]; rfl
    · rw [digT]
    · exact dig_max (dig_max (dig_idA i p q p' n.1 h.1.1.1) (dig_idA i p q q' n.2.1 h.1.1.2)) (dig_idT i p q c n.2.2.1 (.inl h.2.1))
theorem dig_idT (i : ℕ) (p q : At) : ∀ c : Tm, c.Nf → digT c = true ∨ attT c = true → digT (idT i p q c) = true
  | .z, _, _ => by rw [idT,digT]
  | .pw e r, n, h => by
    rw [idT]
    refine dig_idT i p q e n.1 (.inr ?_)
    rw [digT,attT,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
    rcases h with h|h
    · exact h.1.1
    · exact h.1
  | .at a r, n, h => by
    rw [idT]
    refine dig_idA i p q a n.1 ?_
    rw [digT,attT,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
    rcases h with h|h
    · exact h.1.1
    · exact h.1
end

theorem dig_of_at {a : At} {r : Tm} (h : digT (.at a r) = true) : attA a = true := by
  rw [digT,Bool.and_eq_true,Bool.and_eq_true] at h; exact h.1.1

def SAtt : SK → Bool
  | none => true
  | some (_,p,q) => attA p && attA q

theorem att_outA (hk : SNf k) (sk : SAtt k = true) (na : a.Nf) (ha : attA a = true) (nc : c.Nf) (om : ω ≤ c.val) (hc : digT c = true) :
    attA (outA k a c) = true := by
  cases k with
  | none => exact att_mkI (dig_add (idE_spec na).1 (dig_idE' na ha) hc)
  | some t =>
    obtain ⟨i,p,q⟩ := t
    have N := idA_spec (i:=i) hk a na
    obtain ⟨u,v⟩ := add_spec N.nf nc
    have dd := dig_add N.nf (dig_idA i p q a na ha) hc
    have go : attA (.mv i p q (add (idA i p q a) c)) = true := by
      have ow : ω ≤ (add (idA i p q a) c).val := by rw [v]; exact om.trans le_add_self
      have ne : add (idA i p q a) c ≠ .z := fun e => by rw [e,vz] at ow; exact absurd ow (not_le.mpr omega0_pos)
      rw [attA,show (attA p && attA q) = true from sk,(large_iff (nf_atom hk.coef)).mpr (by rw [vat]; exact hk.lq),dd,if_neg ne]
      simp only [Bool.true_and]
      rw [bne_iff_ne,ne_eq,cmpT_lt u om_spec.1,om_spec.2,not_lt]
      exact ow
    rw [outA]
    unfold mkM
    split
    next j p' q' d e =>
      dsimp only
      split_ifs
      · rw [e] at dd; exact dig_of_at dd
      · exact go
    · exact go

theorem att_finT (hk : SNf k) (sk : SAtt k = true) (na : a.Nf) (ha : attA a = true) (nc : c.Nf) (hc : digT c = true) (h : finT k a c = some e) :
    attT e = true := by
  unfold finT at h
  split at h
  next om =>
    obtain rfl := Option.some.inj h
    rw [bne_iff_ne,ne_eq,cmpT_lt nc om_spec.1,om_spec.2,not_lt] at om
    rw [attT,att_outA hk sk na ha nc om hc,attT]; rfl
  next => cases h

theorem dig_absS (h : absS a k k' c = some d) (hc : digT c = true) : digT d = true := by
  unfold absS at h
  split_ifs at h
  · obtain rfl := Option.some.inj h; exact hc
  · obtain rfl := Option.some.inj h; rw [digT]
theorem nf_absS (h : absS a k k' c = some d) (hc : c.Nf) : d.Nf := by
  unfold absS at h
  split_ifs at h
  · obtain rfl := Option.some.inj h; exact hc
  · obtain rfl := Option.some.inj h; exact nz_z

/-- The amount is normal, also without a base. -/
theorem Ww.inc_nf : ∀ (w : Ww) {a : At} {k : SK} {c : Tm}, w.inc a k = some c → c.Nf
  | .st s, a, k, c, h => by
    rw [Ww.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    exact nf_absS h one_spec.1
  | .cat u v, a, k, c, h => by
    rw [Ww.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (add_spec (u.inc_nf hx) (v.inc_nf hy)).1
  | .cp u, a, k, c, h => by
    rw [Ww.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc,pc⟩ := nzT_some hc
    exact nf_absS h (mulPow_spec (u.inc_nf hc) one_spec.1 pc).1
  | .ov u X, a, k, c, h => by
    rw [Ww.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e,he,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc,pc⟩ := nzT_some hc
    exact nf_absS h (mulPow_spec (u.inc_nf hc) (Bl.reads X he).1 pc).1
  | .mk u p v, a, k, c, h => by
    rw [Ww.inc] at h
    obtain ⟨m,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc,pc⟩ := nzT_some hc
    exact nf_absS h (mulPow_spec (u.inc_nf hc) (rpT_spec _ _).1 pc).1

set_option maxHeartbeats 1600000 in
mutual
/-- **The exponent of every block is attained in the sense of `attT`.** -/
theorem Bl.att : ∀ (B : Bl) {e : Tm}, B.ex = some e → attT e = true
  | .leaf U, e, h => by
    rw [Bl.ex] at h
    obtain ⟨A,hA,rfl⟩ := Option.map_eq_some_iff.mp h
    exact att_ofT (expQ_all hA)
  | .mul A B, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    exact att_add (Bl.att A ha) (Bl.att B hb)
  | .pow A B, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ha,_⟩ := nzT_some ha
    exact att_mulPow (Bl.reads A ha).1 (Bl.att A ha) (Bl.att B hb)
  | .slf A, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ha,_⟩ := nzT_some ha
    exact att_mulPow (Bl.reads A ha).1 (Bl.att A ha) (Bl.att A ha)
  | .stub B, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    have ha := atm_some ha
    have q := Bl.att B ha
    rw [attT,Bool.and_eq_true] at q
    have om : ω ≤ towT.val := by
      rw [tow_spec.2]
      conv_lhs => rw [← opow_one ω]
      exact opow_le_opow_right omega0_pos one_lt_omega0.le
    rw [attT,att_outA (k:=none) trivial rfl (Bl.reads B ha).1.1 q.1 tow_spec.1 om (dig_small tow_spec.1 small_tow),attT]; rfl
  | .row B w, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next t =>
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    have ha := atm_some ha
    have q := Bl.att B ha
    rw [attT,Bool.and_eq_true] at q
    exact att_finT (Ww.jumps w hk).1 (Ww.att_top w hk) (Bl.reads B ha).1.1 q.1 (w.inc_nf hc) (Ww.att w (Bool.and_eq_true_iff.mp t).1 hc) h
  | .big B X w, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next t =>
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    have hx := atm_some hx
    have q := Bl.att X hx
    rw [attT,Bool.and_eq_true] at q
    exact att_finT (Ww.jumps w hk).1 (Ww.att_top w hk) (Bl.reads X hx).1.1 q.1 (w.inc_nf hc)
      (Ww.att w (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1).1).1 hc) h
theorem St.att : ∀ (s : St) {k : SK}, s.key = some k → SAtt k = true
  | .eps, k, h => by rw [St.key] at h; obtain rfl := Option.some.inj h; rfl
  | .ins i p q, k, h => by
    rw [St.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    have a := Bl.att p (atL_some hu).1
    have b := Bl.att q (atL_some hv).1
    rw [attT,Bool.and_eq_true] at a b
    rw [SAtt,a.1,b.1]; rfl
theorem Ww.att_top : ∀ (w : Ww) {k : SK}, w.top = some k → SAtt k = true
  | .st s, k, h => by rw [Ww.top] at h; exact St.att s h
  | .cat u v, k, h => by
    rw [Ww.top] at h
    obtain ⟨k1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k2,h2,rfl⟩ := Option.map_eq_some_iff.mp h
    have a := Ww.att_top u h1
    have b := Ww.att_top v h2
    unfold maxS
    split
    · exact b
    · exact a
    · split_ifs
      · exact b
      · exact a
  | .cp a, k, h => by rw [Ww.top] at h; exact Ww.att_top a h
  | .ov a _, k, h => by rw [Ww.top] at h; exact Ww.att_top a h
  | .mk a _ _, k, h => by rw [Ww.top] at h; exact Ww.att_top a h
/-- The amount of a word is a sum of attained digits. -/
theorem Ww.att : ∀ (w : Ww) {a : At} {k : SK} {c : Tm}, w.wf = true → w.inc a k = some c → digT c = true
  | .st s, a, k, c, _, h => by
    rw [Ww.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    exact dig_absS h (dig_small one_spec.1 small_one)
  | .cat u v, a, k, c, wf, h => by
    rw [Ww.inc] at h
    rw [Ww.wf] at wf
    obtain ⟨wu,wv⟩ := Bool.and_eq_true_iff.mp wf
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    exact dig_add (u.inc_nf hx) (Ww.att u wu hx) (Ww.att v wv hy)
  | .cp u, a, k, c, wf, h => by
    rw [Ww.inc] at h
    rw [Ww.wf] at wf
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc,pc⟩ := nzT_some hc
    exact dig_absS h (dig_mulPow (u.inc_nf hc) one_spec.1 pc (Ww.att u wf hc) (dgE_small one_spec.1 small_one))
  | .ov u X, a, k, c, wf, h => by
    rw [Ww.inc] at h
    rw [Ww.wf] at wf
    obtain ⟨wu,wl⟩ := Bool.and_eq_true_iff.mp wf
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e,he,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc,pc⟩ := nzT_some hc
    rw [he,letB,Bool.and_eq_true] at wl
    exact dig_absS h (dig_mulPow (u.inc_nf hc) (Bl.reads X he).1 pc (Ww.att u wu hc) (by rw [dgE,Bl.att X he,wl.2]; rfl))
  | .mk u p v, a, k, c, wf, h => by
    rw [Ww.inc] at h
    rw [Ww.wf] at wf
    obtain ⟨wu,_⟩ := Bool.and_eq_true_iff.mp wf
    obtain ⟨m,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc,pc⟩ := nzT_some hc
    obtain ⟨u',v'⟩ := rpT_spec (m.2+v) m.1
    exact dig_absS h (dig_mulPow (u.inc_nf hc) u' pc (Ww.att u wu hc) (dgE_small u' (by rw [v']; exact note_e0 _)))
end

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
