import LogicUnity.CrossRepo.RoadCrossRootUniqCost
/-!
# The lower bound

`Tr.Long t`: the literal leaves and the literal cuts of `t` are not shorter than the cost of what they
say. Then no word, step or tree has fewer rows than the cost of its description.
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
/-! ## Long leaves -/

mutual
/-- Every literal leaf has at least the cost of its description, every literal cut at least `nN`. -/
def Tr.Long : Tr → Prop
  | .leaf U n => ∀ D, leafG n U = some D → cD D ≤ U.length
  | .src p => p.lv4.isSome = true → cE (form p.term) ≤ (Src.im4 epsStep p).length
  | .stub U => U.Long
  | .row _ U s w => U.Long ∧ s.Long ∧ w.Long
  | .big _ U X s w => U.Long ∧ X.Long ∧ s.Long ∧ w.Long
def Sp.Long : Sp → Prop
  | .eps => True
  | .ins _ p q => p.Long ∧ q.Long
def Wd.Long : Wd → Prop
  | .one s => s.Long
  | .put s X => s.Long ∧ X.Long
  | .sm s X n => s.Long ∧ ∀ f, smallG n X = some f → nN f.1 ≤ X.length
  | .cat a b => a.Long ∧ b.Long
  | .cap s a => s.Long ∧ a.Long
  | .inn s a => s.Long ∧ a.Long
  | .ptr s a b => s.Long ∧ a.Long ∧ b.Long
  | .ovr s a X n => s.Long ∧ a.Long ∧ ∀ f, smallG n X = some f → nN f.1 ≤ X.length
  | .nst s a b c => s.Long ∧ a.Long ∧ b.Long ∧ c.Long
  | .hi s w _ => s.Long ∧ w.Long
  | .mk s w _ _ => s.Long ∧ w.Long
end

/-- The rows of a step. -/
def kC : SKey → ℕ
  | none => 2
  | some k => stL k.1 (cE k.2.1) (cE k.2.2)

/-! ## Closing exponents -/

theorem absorb_cases (g : KGoodS k) (g' : KGoodS k') {D : Desc} (h : absorbS D k k' c = some d) :
    d = [] ∨ (k' = k ∧ d = c) := by
  by_cases e : d.isEmpty = true
  · exact .inl (by simpa using e)
  · obtain rfl := absorbS_ne g g' h e
    rw [absorbS_same g] at h
    exact .inr ⟨rfl,(Option.some.inj h).symm⟩

theorem mul_add_cases (c d : Cnf) {f : NONote} (p : 0 < f) :
    cnfMulPow (cnfAdd c d) f = cnfMulPow c f ∨ cnfMulPow (cnfAdd c d) f = cnfMulPow d f := by
  rcases d with _|⟨⟨o,e⟩,t⟩
  · exact .inl rfl
  · change cnfMulPow (cnfAddOnto o e ((o,e)::t) c) f = _ ∨ cnfMulPow (cnfAddOnto o e ((o,e)::t) c) f = _
    rcases c with _|⟨⟨o1,e1⟩,s⟩
    · exact .inr rfl
    · rw [cnfAddOnto]
      split
      · exact .inr rfl
      · refine .inl ?_
        rw [cnfMulPow,cnfMulPow,if_pos p,if_pos p]

theorem mul_mul (c : Cnf) {f g : NONote} (p : 0 < g) (h : f+g = g) :
    cnfMulPow (cnfMulPow c f) g = cnfMulPow c g := by
  rcases c with _|⟨⟨o,e⟩,t⟩
  · rfl
  · rw [cnfMulPow]
    split
    · rw [cnfMulPow,cnfMulPow,if_pos p,if_pos p]
      have : e+f+g = e+g := note_inj (by
        rw [NONote.repr_add,NONote.repr_add,NONote.repr_add,add_assoc,← NONote.repr_add f g,h])
      rw [this]
    · rfl

theorem rp_pos (n v : ℕ) : 0 < rpN n v := by
  change (0:NONote).repr < (rpN n v).repr
  obtain ⟨g,m,r,h,_⟩ := rp_big v n
  rw [zero_repr]
  change 0 < (rpO v n).repr
  have nf := rpO_nf v n
  rw [h] at nf ⊢
  exact (opow_pos _ omega0_pos).trans_le (ONote.omega0_le_oadd _ _ _)

theorem pw_abs {x y : O} (h : x < y) : (ω:O)^x+(ω:O)^y = (ω:O)^y :=
  Ordinal.add_of_omega0_opow_le ((opow_lt_opow_iff_right one_lt_omega0).mpr h) le_rfl

theorem rp_exp (v : ℕ) : ∀ n, ∃ x : O, 0 < x ∧ (rpN n v).repr = (ω:O)^x ∧
    ∀ v', v < v' → ∃ y, x < y ∧ (rpN n v').repr = (ω:O)^y
  | 0 => by
    refine ⟨((v+1:ℕ):O),by exact_mod_cast Nat.succ_pos v,rpN_repr v 0,fun v' h =>
      ⟨((v'+1:ℕ):O),by exact_mod_cast Nat.succ_lt_succ h,rpN_repr v' 0⟩⟩
  | n+1 => by
    have e : ∀ v, (rpN (n+1) v).repr = (ω:O)^(rpN n v).repr := fun v => powN_repr (rpN n v)
    obtain ⟨x,_,hx,k⟩ := rp_exp v n
    refine ⟨_,by rw [hx]; exact opow_pos _ omega0_pos,e v,fun v' h => ⟨_,?_,e v'⟩⟩
    obtain ⟨y,l,hy⟩ := k v' h
    rw [hx,hy]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr l

theorem one_rp (n v : ℕ) : nOne+rpN n v = rpN n v := by
  obtain ⟨x,p,hx,_⟩ := rp_exp v n
  refine note_inj ?_
  have := pw_abs p
  rw [opow_zero] at this
  rw [NONote.repr_add,nOne_repr,hx,this]

theorem rp_rp (n : ℕ) {v v' : ℕ} (h : v < v') : rpN n v+rpN n v' = rpN n v' := by
  obtain ⟨x,_,hx,k⟩ := rp_exp v n
  obtain ⟨y,l,hy⟩ := k v' h
  refine note_inj ?_
  rw [NONote.repr_add,hx,hy,pw_abs l]

/-! ## What is proved of a word -/

/-- The bounds of a word with `l` rows and sum `c` in a step of `m` rows. `e` rows more are there unless
`A` holds. The other parts speak of the closings `mk`: `d` is the depth of a cut. -/
structure WB (A : Prop) (e : ℕ) (w : Wd) (m : ℕ) (c : Cnf) (l : ℕ) : Prop where
  pos : e+1 ≤ l
  dep0 : ∀ p o d, w.dep p o = some d → d+1+e ≤ l
  dS0 : ∀ p n r, w.dS p = some (n,r) → n+1+r+e ≤ l
  main : A ∨ (cS m c+e ≤ l ∧ (∀ p o d, w.dep p o = some d → lI m c+d+1+e ≤ l) ∧
    ∀ p n r, w.dS p = some (n,r) → ∀ v, cS m (cnfMulPow c (rpN n (r+v)))+e ≤ l+v+1)

theorem WB.absorb {A A' : Prop} {e : ℕ} {w : Wd} {l : ℕ} {D : Desc} (g : KGoodS k) (g' : KGoodS k')
    (h : absorbS D k k' c = some d) (b : WB A e w (kC k') c l) (t : k' = k → d = c → A → A') :
    WB A' e w (kC k) d l := by
  refine ⟨b.pos,b.dep0,b.dS0,?_⟩
  have p := b.pos
  rcases absorb_cases g g' h with rfl|⟨rfl,rfl⟩
  · refine .inr ⟨by rw [cS]; omega,fun p o d q => ?_,fun p n r q v => ?_⟩
    · have := b.dep0 p o d q
      rw [lI]; omega
    · rw [cnfMulPow,cS]; omega
  · exact b.main.imp (t rfl rfl) id

theorem WB.flat {A : Prop} {e : ℕ} {w : Wd} {m l : ℕ} (p : e+1 ≤ l) (h : A ∨ cS m c+e ≤ l)
    (a : ∀ p o, w.dep p o = none) (b : ∀ p, w.dS p = none) : WB A e w m c l :=
  ⟨p,fun p o d q => (by rw [a] at q; cases q),fun p n r q => (by rw [b] at q; cases q),
    h.imp id fun h => ⟨h,fun p o d q => (by rw [a] at q; cases q),fun p n r q => (by rw [b] at q; cases q)⟩⟩

theorem cat_dep {a b : Wd} {q : List Dir} {o : Bool} {d : ℕ} (h : (Wd.cat a b).dep q o = some d) :
    d = 0 ∨ (∃ q, a.dep q o = some d) ∨ ∃ q, b.dep q false = some d := by
  rcases q with _|⟨_|_|_|_,q⟩
  · rw [Wd.dep] at h; exact .inl (Option.some.inj h).symm
  · rw [Wd.dep] at h; exact .inr (.inl ⟨q,h⟩)
  · rw [Wd.dep] at h; exact .inr (.inr ⟨q,h⟩)
  · simp [Wd.dep] at h
  · simp [Wd.dep] at h

theorem cat_dS {a b : Wd} {q : List Dir} {t : ℕ × ℕ} (h : (Wd.cat a b).dS q = some t) :
    ∃ q, a.dS q = some t := by
  rcases q with _|⟨_|_|_|_,q⟩
  · simp [Wd.dS] at h
  · rw [Wd.dS] at h; exact ⟨q,h⟩
  · simp [Wd.dS] at h
  · simp [Wd.dS] at h
  · simp [Wd.dS] at h

theorem rp_cost (m : ℕ) (c : Cnf) (n v : ℕ) : cS m (cnfMulPow c (rpN n v)) ≤ lI m c+(n+v+2) := by
  have := cS_big m (c:=c) (rp_big v n) (rp_pos n v)
  have q : nN (rpN n v).1 = n+v+2 := nN_rp v n
  omega

theorem WB.cat {A B C : Prop} {e f : ℕ} {a b : Wd} {m l l' : ℕ} (ha : WB A e a m c l) (hb : WB B f b m d l')
    (hA : A → C) (hB : B → C):
    WB C (e+f) (.cat a b) m (cnfAdd c d) (l+l') := by
  have pa := ha.pos
  have pb := hb.pos
  refine ⟨by omega,fun q o g h => ?_,fun q n r h => ?_,?_⟩
  · rcases cat_dep h with rfl|⟨q,h⟩|⟨q,h⟩
    · omega
    · have := ha.dep0 q o g h; omega
    · have := hb.dep0 q _ g h; omega
  · obtain ⟨q,h⟩ := cat_dS h
    have := ha.dS0 q n r h; omega
  rcases ha.main with x|⟨sa,ta,ua⟩
  · exact .inl (hA x)
  rcases hb.main with x|⟨sb,tb,ub⟩
  · exact .inl (hB x)
  have s := cS_add m c d
  have la := lI_le m c
  have lb := lI_le m d
  refine .inr ⟨by omega,fun q o g h => ?_,fun q n r h v => ?_⟩
  · rcases cat_dep h with rfl|⟨q,h⟩|⟨q,h⟩
    · rcases lI_add m c d with e|e <;> rw [e] <;> omega
    · have := ta q o g h
      have := ha.dep0 q o g h
      rcases lI_add m c d with e|e <;> rw [e] <;> omega
    · have := tb q _ g h
      have := hb.dep0 q _ g h
      rcases lI_add m c d with e|e <;> rw [e] <;> omega
  · obtain ⟨q,h⟩ := cat_dS h
    have x := ha.dS0 q n r h
    rcases mul_add_cases c d (rp_pos n (r+v)) with e|e
    · rw [e]; have := ua q n r h v; omega
    · rw [e]
      have := rp_cost m d n (r+v)
      omega

theorem WB.cap {A B : Prop} {e : ℕ} {a : Wd} {s : Sp} {m l : ℕ} (ha : WB A e a m c l) (hA : A → B) :
    WB B e (.cap s a) m (cnfMulPow c nOne) (l+1) := by
  have pa := ha.pos
  have dp : ∀ q o d, (Wd.cap s a).dep q o = some d → ∃ q d', a.dep q true = some d' ∧ d ≤ d'+1 := by
    intro q o d h
    rcases q with _|⟨_|_|_|_,q⟩
    all_goals try (simp [Wd.dep] at h; done)
    rw [Wd.dep] at h
    obtain ⟨d',hd,h⟩ := Option.map_eq_some_iff.mp h
    exact ⟨q,d',hd,by split at h <;> omega⟩
  have ds : ∀ q n r, (Wd.cap s a).dS q = some (n,r) → ∃ q, (a.dep q true = some n ∧ r = 0) ∨ a.dS q = some (n,r) := by
    intro q n r h
    rcases q with _|⟨_|_|_|_,q⟩
    all_goals try (simp [Wd.dS] at h; done)
    exact ⟨q,Wd.dS_cap.mp h⟩
  refine ⟨by omega,fun q o d h => ?_,fun q n r h => ?_,ha.main.imp hA ?_⟩
  · obtain ⟨q,d',h,l⟩ := dp q o d h
    have := ha.dep0 q true d' h; omega
  · obtain ⟨q,⟨h',rfl⟩|h⟩ := ds q n r h
    · have := ha.dep0 q true n h'; omega
    · have := ha.dS0 q n r h; omega
  rintro ⟨sa,ta,ua⟩
  have o := lI_one m c
  refine ⟨?_,fun q o d h => ?_,fun q n r h v => ?_⟩
  · have := cS_mul m c nOne
    have z : nN nOne.1 = 1 := rfl
    omega
  · obtain ⟨q,d',h,l⟩ := dp q o d h
    have := ta q true d' h; omega
  · obtain ⟨q,⟨h',rfl⟩|h⟩ := ds q n r h
    · have := ta q true n h'
      have := rp_cost m (cnfMulPow c nOne) n (0+v)
      omega
    · rw [mul_mul c (rp_pos _ _) (one_rp _ _)]
      have := ua q n r h v
      omega

theorem WB.cut {A B : Prop} {e : ℕ} {w : Wd} {s : Sp} {p : List Dir} {t : ℕ × ℕ} {v m l : ℕ}
    (h : w.dS p = some t) (hw : WB A e w m c l) (hA : A → B) :
    WB B e (.mk s w p v) m (cnfMulPow c (rpN t.1 (t.2+v))) (l+(v+1)) := by
  obtain ⟨n,r⟩ := t
  have pa := hw.pos
  have x := hw.dS0 p n r h
  have ds : ∀ q n' r', (Wd.mk s w p v).dS q = some (n',r') → n' = n ∧ r' = r+v+1 := by
    intro q n' r' h'
    rcases q with _|⟨_|_|_|_,_|⟨q,qs⟩⟩
    all_goals try (simp [Wd.dS] at h'; done)
    rw [Wd.dS,h] at h'
    obtain ⟨a,b⟩ := Prod.mk.inj (Option.some.inj h')
    exact ⟨a.symm,b.symm⟩
  refine ⟨by omega,fun q o e h' => by simp [Wd.dep] at h',fun q n' r' h' => ?_,hw.main.imp hA ?_⟩
  · obtain ⟨rfl,rfl⟩ := ds q n' r' h'; omega
  rintro ⟨_,_,ua⟩
  refine ⟨ua p n r h v,fun q o e h' => by simp [Wd.dep] at h',fun q n' r' h' v' => ?_⟩
  obtain ⟨rfl,rfl⟩ := ds q n' r' h'
  dsimp only
  rw [mul_mul c (rp_pos _ _) (rp_rp _ (by omega))]
  have := ua p n' r h (v+1+v')
  rw [show r+v+1+v' = r+(v+1+v') by omega]
  omega

/-! ## Rows -/

/-- The rows a closing adds to its word. -/
def oC : Op → ℕ
  | .opn => 0
  | .cls => 1
  | .inn => 2

theorem op_len (o : Op) (U S : Pat) : (opRows o U S).length = U.length+S.length+oC o := by
  cases o <;> simp [opRows,closeAt,oC] <;> omega

theorem amt_cost {o : Op} (K : ℕ) (h : opAmt o c = some d) : cS K d ≤ cS K c+oC o := by
  cases o with
  | opn =>
    change (if _ then some c else none) = some d at h
    split at h
    · obtain rfl := Option.some.inj h; exact le_rfl
    · cases h
  | cls => obtain rfl := Option.some.inj h; exact cS_mul K c nOne
  | inn => obtain rfl := Option.some.inj h; exact cS_mul K c omegaNote

theorem finS_cost {o : Op} {D E : Desc} (h : finS o k D c = some E) (g : KGoodS k) (ok : D.Ok) (gc : Good c) :
    cD E ≤ cD D+cS (kC k) c+oC o := by
  unfold finS at h
  split at h
  · cases h
  next ne =>
  cases k with
  | none =>
    obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
    have a := amt_cost 2 hd
    have b := Desc_add_cost D ok (opAmt_spec hd gc (val_pos_ne ne)).1
    have e := cP_le d
    change _ ≤ _+cS 2 c+_
    omega
  | some k =>
    obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,nd,_⟩ := opAmt_spec hd gc (val_pos_ne ne)
    split at h
    swap
    · cases h
    obtain rfl := Option.some.inj h
    have a := amt_cost (kC (some k)) hd
    have b := fin_cost (i:=k.1) g.1 g.2 ok nd
    rw [cD_pure]
    change cS (stL k.1 (cE k.2.1) (cE k.2.2)) d ≤ _ at a
    omega

theorem expr_cost {D : Desc} (h : asExpr D = some w) : cE w = cD D := by
  obtain rfl := asExpr_some h
  exact (cD_pure w).symm

/-! ## A larger letter inside the word -/

/-- What is looked for in a word: nothing, or the rows of the expression `x`. -/
abbrev Md := Option (Pat × Expr)

def KIn (x : Expr) : SKey → Prop
  | none => False
  | some k => x = k.2.1 ∨ x = k.2.2

/-- The cost of `x` may be missing if `x` is counted by the sum, or is a part of the step. -/
def AL (m : Md) (k : SKey) (sh : Bool) (c : Cnf) : Prop := match m with
  | none => False
  | some (_,x) => (if sh = true then x.val εF*ω ≤ cnfVal εF c else x.val εF ≤ cnfVal εF c) ∨ KIn x k

def eM : Md → ℕ
  | none => 0
  | some (_,x) => cE x

def HM : Md → Wd → Prop
  | none, _ => True
  | some (X,_), w => w.has X = true

def OM : Md → Prop
  | none => True
  | some (X,x) => cE x ≤ X.length ∧ Reads X (pureD x)

theorem AL.weak {m : Md} {b : Bool} (h : AL m k b c) : AL m k false c := by
  rcases m with _|⟨X,x⟩
  · exact h
  · refine h.imp (fun h => ?_) id
    split at h
    · rw [if_neg Bool.false_ne_true]
      exact (le_mul_left _ omega0_pos).trans h
    · rw [if_neg Bool.false_ne_true]; exact h

theorem AL.mul {m : Md} {b b' : Bool} (h : AL m k b c) (g : Good c) {f : NONote} (p : 0 < f) :
    AL m k b' (cnfMulPow c f) := by
  have h := h.weak
  rcases m with _|⟨X,x⟩
  · exact h
  refine h.imp (fun h => ?_) id
  rw [if_neg Bool.false_ne_true] at h
  rw [(cnfMulPow_spec g.sorted f).2]
  have p : 0 < f.repr := by
    have q : (0:NONote).repr < f.repr := p
    rwa [zero_repr] at q
  have w : (ω:O) ≤ (ω:O)^f.repr := left_le_opow _ p
  have a : x.val εF*ω ≤ cnfVal εF c*(ω:O)^f.repr := mul_le_mul' h w
  split
  · exact a
  · exact (le_mul_left _ omega0_pos).trans a

theorem AL.add {m : Md} {b b' : Bool} (gc : Good c) (gd : Good d) (h : AL m k b c ∨ AL m k b' d) :
    AL m k false (cnfAdd c d) := by
  rcases m with _|⟨X,x⟩
  · exact h.elim id id
  rcases h with h|h
  · refine h.weak.imp (fun h => ?_) id
    rw [if_neg Bool.false_ne_true] at h ⊢
    rw [gc.val_add gd]; exact h.trans le_self_add
  · refine h.weak.imp (fun h => ?_) id
    rw [if_neg Bool.false_ne_true] at h ⊢
    rw [gc.val_add gd]; exact h.trans le_add_self

theorem pure_inj {w x : Expr} (h : pureD w = pureD x) : w = x := by
  have := asExpr_pure w
  rw [h,asExpr_pure] at this
  exact (Option.some.inj this).symm

theorem Tr.same {t : Tr} {w x : Expr} (hw : t.desc.bind asExpr = some w) (r : Reads t.rows (pureD x)) : w = x := by
  obtain ⟨D,hD,hw⟩ := Option.bind_eq_some_iff.mp hw
  obtain rfl := asExpr_some hw
  exact pure_inj ((t.reads hD).unique r)

theorem Sp.kin {s : Sp} (hk : s.key = some k) (h : s.has X = true) {x : Expr} (r : Reads X (pureD x)) :
    KIn x k := by
  cases s with
  | eps => cases h
  | ins i p q =>
    rw [Sp.key] at hk
    obtain ⟨u,hu,hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hk
    rcases Bool.or_eq_true_iff.mp h with h|h
    · obtain rfl := of_decide_eq_true h; exact .inl (Tr.same hu r).symm
    · obtain rfl := of_decide_eq_true h; exact .inr (Tr.same hv r).symm

/-- The bounds of a word over all marks. -/
def WL (w : Wd) (k : SKey) (sh : Bool) (c : Cnf) (l : ℕ) : Prop :=
  ∀ m : Md, OM m → HM m w → WB (AL m k sh c) (eM m) w (kC k) c l

theorem WL.cat {a b : Wd} {l l' : ℕ} {sa sb : Bool} (gc : Good c) (gd : Good d) (ha : WL a k sa c l)
    (hb : WL b k sb d l') : WL (.cat a b) k false (cnfAdd c d) (l+l') := by
  intro m o h
  have A : AL m k sa c → AL m k false (cnfAdd c d) := fun h => AL.add (b':=false) gc gd (.inl h)
  have B : AL m k sb d → AL m k false (cnfAdd c d) := fun h => AL.add (b:=false) gc gd (.inr h)
  rcases m with _|⟨X,x⟩
  · exact (ha none trivial trivial).cat (hb none trivial trivial) A B
  · rcases Bool.or_eq_true_iff.mp h with h|h
    · exact (ha _ o h).cat (hb none trivial trivial) A False.elim
    · have := (ha none trivial trivial).cat (hb _ o h) False.elim B
      rwa [show eM none+eM (some (X,x)) = eM (some (X,x)) from Nat.zero_add _] at this

theorem WL.absorb {w : Wd} {l : ℕ} {sh : Bool} {D : Desc} (g : KGoodS k) (g' : KGoodS k')
    (h : absorbS D k k' c = some d) (b : WL w k' sh c l) : WL w k sh d l := fun m o q =>
  (b m o q).absorb g g' h fun e e' => by subst e e'; exact id

/-- A closed word: `r` rows more, and the exponent `f`. -/
theorem WL.close {a w : Wd} {l l' : ℕ} {sa : Bool} {f : NONote} (gc : Good c) (ha : WL a k sa c l) (p : 0 < f)
    (h : l+nN f.1 ≤ l') (x : ∀ m, HM m w → HM m a) (d0 : ∀ p o, w.dep p o = none) (s0 : ∀ p, w.dS p = none) :
    WL w k true (cnfMulPow c f) l' := by
  intro m o q
  have b := ha m o (x m q)
  have := b.pos
  refine .flat (by omega) (b.main.imp (fun h => h.mul gc p) fun h => ?_) d0 s0
  have := cS_mul (kC k) c f
  have := h.1
  omega

/-- A word of one letter. -/
theorem WL.atom {s : Sp} {w : Wd} {l r : ℕ} (hk : s.key = some k) (j : ℕ) (h : kC k ≤ (s.step j).length)
    (e : l = (s.step j).length+r) (hc : cS (kC k) c ≤ kC k+r) (d0 : ∀ p o, w.dep p o = none)
    (s0 : ∀ p, w.dS p = none)
    (x : ∀ X x, Reads X (pureD x) → w.has X = true → s.has X = true ∨ (X.length ≤ r ∧ x.val εF ≤ cnfVal εF c)) :
    WL w k false c l := by
  have ps := s.pos j
  rintro (_|⟨X,y⟩) o q
  · refine .flat ?_ (.inr ?_) d0 s0
    · change 0+1 ≤ l; omega
    · change _+0 ≤ l; omega
  · obtain ⟨o,rd⟩ := o
    rcases x X y rd q with h'|⟨h',v⟩
    · refine .flat ?_ (.inl (.inr (Sp.kin hk h' rd))) d0 s0
      have := Sp.has_len h' j
      change cE y+1 ≤ l; omega
    · refine .flat ?_ (.inl (.inl ?_)) d0 s0
      · change cE y+1 ≤ l; omega
      · rw [if_neg Bool.false_ne_true]; exact v

theorem note_pos {f : NONote} (h : f ≠ 0) : 0 < f := by
  change (0:NONote).repr < f.repr
  rw [zero_repr]
  exact pos_iff_ne_zero.mpr fun q => h (note_inj (q.trans zero_repr.symm))

theorem big_pos {f : NONote} (x : O) (h : f.repr = (ω:O)^x) : 0 < f := by
  change (0:NONote).repr < f.repr
  rw [zero_repr,h]
  exact opow_pos _ omega0_pos

theorem zrows_len : ∀ (l : List ℕ) (j : ℕ), (RoadCrossRoot.Calc.Gen.zr l j).length = l.length
  | [], _ => rfl
  | _::l, j => by rw [RoadCrossRoot.Calc.Gen.zr,List.length_cons,zrows_len l,List.length_cons]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
