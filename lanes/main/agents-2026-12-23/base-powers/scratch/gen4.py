s=open('ext.lean').read()
def r(a,b,n=1):
    global s
    assert a in s,a
    s=s.replace(a,b) if n==0 else s.replace(a,b,n)
r("(compN_ev g hs hr ok _ _)","(compN_ev g hs hr _ _)")
r("(c.done g hs hr ok)","(c.done g hs hr)")
r("obtain ⟨x,bl,_,_,d⟩ := blkP_sound g hs hr ok _ h'","obtain ⟨x,bl,_,d⟩ := blkP_sound g hs hr ok _ h'")
r("              obtain ⟨p,h',rfl⟩ := Option.map_eq_some_iff.mp h\n","")
r("blkP_sound g hs hr ok _ h'","blkP_sound g hs hr ok _ h")
r("(.cond (.map (blkP_ev g hs hr ok _ _) _))","(.cond (blkP_ev g hs hr ok _ _))")
r("(hr' : RulesOk T Rs') (ok : AtomsOk T A)","(hr' : RulesOk T Rs') (ok : AtomsOk T A)\n    {A' : ℕ → Pat} (ok' : AtomsOk T A')")
r("g hs hr' ok h'","g hs hr' ok' h'") if "g hs hr' ok h'" in s else None
r("nameP T Ss Rs' A f' Q","nameP T Ss Rs' A' f' Q")
i=s.index("  obtain ⟨N,h⟩ := p.hit"); j=s.index("theorem DoneP.sum")
s=s[:i]+'''  obtain ⟨N,h⟩ := p.hit g hs hr ok (stem++U).length (by rw [List.length_append]; omega)
  refine .alt (p.ok g hs).1.root.valid (K:=0) fun _ _ => ⟨N,fun f hf =>
    orElse_left (orElse_left (orElse_left (orElse_left ?_)))⟩
  unfold stepNameP
  rw [show (stem++U).drop 3 = U from rfl,if_pos rfl]; exact h f hf

'''+s[j:]
r("then `compB`","then `compN`")
r("  | block {b : Bool} {U : Pat}","  | block {U : Pat}")
s=s.replace("the tapes `stem ++ U` for blocks of `BlkP`,","the tapes `stem ++ U` for blocks of `BlkP`,")
hdr='''import BasesTable
/-!
# The translator with products and powers of any two named blocks

`BlkP` contains the blocks of `BlkN`, and is closed under all products and powers U·V and U^V of parts whose
ranks lie in the closure `Cl A` of a table of epsilon numbers. The names come from `opR`. `nameP` extends `nameN`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Tm OmegaLinedSeeds
variable {S T : ℕ → Pat} {F G : O → O} {Ss : List (ℕ → Pat)} {Rs Rs' : List Rule} {A : ℕ → Pat}
variable {U V D P Q : Pat} {x y : O} {i j : CutAddr} {n f f' k : ℕ} {b : Bool}

/-! ## The blocks -/

inductive BlkP (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (Rs : List Rule) (A : ℕ → Pat) : Pat → O → Prop
  | old {b : Bool} {U : Pat} {x : O} (p : BlkN T Ss Rs b U x) : BlkP T Ss Rs A U x
  | mul {U V : Pat} {x y : O} (p : BlkP T Ss Rs A U x) (q : BlkP T Ss Rs A V y) (hx : Cl A x) (hy : Cl A y) :
      BlkP T Ss Rs A (product U V) (x*y)
  | pow {U V : Pat} {x y : O} (p : BlkP T Ss Rs A U x) (q : BlkP T Ss Rs A V y) (hx : Cl A x) (hy : Cl A y) :
      BlkP T Ss Rs A (layer 1 U V) (x^y)

theorem BlkP.ok (g : Jumps T F) (hs : Supported Ss) (h : BlkP T Ss Rs A U x) : Block U x ∧ 0 < U.length := by
  induction h with
  | old p => exact ⟨(p.ok g hs).1,(p.ok g hs).2.1⟩
  | mul _ _ _ _ p q =>
    exact ⟨p.1.mul q.1,by rw [←layer_mul,Calc.layer_len]; omega⟩
  | pow _ _ _ _ p q => exact ⟨p.1.opow q.1 p.2,by rw [Calc.layer_len]; omega⟩

/-- The closure of a table contains products and powers. -/
theorem cl_op (ok : AtomsOk T A) (o : Op) (hx : Cl A x) (hy : Cl A y) : Cl A (o.ord x y) := by
  obtain ⟨S,p⟩ := cl_finite ok hx
  obtain ⟨S',q⟩ := cl_finite ok hy
  obtain ⟨L,r,s⟩ := list_exists ok (S++S')
  haveI : Fact (StrictMono (indAt ok L)) := ⟨indAt_mono ok r⟩
  obtain ⟨t,nt,vt⟩ := p L fun k m => s k (List.mem_append_left _ m)
  obtain ⟨u,nu,vu⟩ := q L fun k m => s k (List.mem_append_right _ m)
  have w := (o.on_spec nt nu).2
  rw [vt,vu] at w
  exact w ▸ val_cl ok L _

/-- The split of `U` at `c` into a product (`p = 0`) or a power (`p = 1`). -/
def opAt (T : ℕ → Pat) (A : ℕ → Pat) (rec : Pat → Option CutAddr) (f p : ℕ) (o : Op) (U : Pat) (c : ℕ) :
    Option CutAddr :=
  if (0 < c ∧ c < U.length) ∧ U = layer p (U.take c) (unlayer p c (U.drop c)) then
    (rec (U.take c)).bind fun i => (rec (unlayer p c (U.drop c))).bind fun j => opR T A o f i j
  else none

/-- **The name of a block of the class.** -/
def blkP (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (Rs : List Rule) (A : ℕ → Pat) (f : ℕ) : ℕ → Pat → Option CutAddr
  | 0,_ => none
  | k+1,U =>
    (((blkN T Ss Rs f (k+1) U).map (·.2)).orElse
      fun _ => firstSome (opAt T A (blkP T Ss Rs A f k) f 0 .mul U) U.length).orElse
      fun _ => firstSome (opAt T A (blkP T Ss Rs A f k) f 1 .pow U) U.length

theorem opAt_sound (g : Jumps T F) (ok : AtomsOk T A) {rec : Pat → Option CutAddr}
    (ih : ∀ {V i}, rec V = some i → ∃ x, Block V x ∧ 0 < V.length ∧ denotesE T i x) {p : ℕ} {o : Op}
    (hp : ∀ {V W : Pat} {x y : O}, Block V x → 0 < V.length → Block W y → Block (layer p V W) (o.ord x y))
    (h : opAt T A rec f p o U n = some i) : ∃ x, Block U x ∧ 0 < U.length ∧ denotesE T i x := by
  unfold opAt at h
  split at h
  swap; · cases h
  next c =>
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,bu,lu,d⟩ := ih ha
  obtain ⟨y,bv,_,e⟩ := ih hb
  exact ⟨_,by rw [c.2]; exact hp bu lu bv,by omega,opR_sound ok g d e h⟩

theorem mul_rule {V W : Pat} {x y : O} (p : Block V x) (_ : 0 < V.length) (q : Block W y) :
    Block (layer 0 V W) (Op.mul.ord x y) := by rw [layer_mul]; exact p.mul q

theorem pow_rule {V W : Pat} {x y : O} (p : Block V x) (l : 0 < V.length) (q : Block W y) :
    Block (layer 1 V W) (Op.pow.ord x y) := p.opow q l

theorem blkP_sound (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A) :
    ∀ k {U i}, blkP T Ss Rs A f k U = some i → ∃ x, Block U x ∧ 0 < U.length ∧ denotesE T i x
  | 0,_,_,h => by cases h
  | k+1,U,i,h => by
    have ih := @blkP_sound g hs hr ok k
    unfold blkP at h
    rcases orElse_cases h with h|h
    · rcases orElse_cases h with h|h
      · obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨x,a,b,_,d⟩ := blkN_sound g hs hr _ h
        exact ⟨x,a,b,d⟩
      · obtain ⟨n,h⟩ := firstSome_some h
        exact opAt_sound g ok ih mul_rule h
    · obtain ⟨n,h⟩ := firstSome_some h
      exact opAt_sound g ok ih pow_rule h

theorem opR_ev (g : Jumps T F) (ok : AtomsOk T A) (o : Op) {i j : CutAddr} (d : denotesE T i x)
    (e : denotesE T j y) : Ev fun f => opR T A o f i j := by
  by_cases h : ∃ f k, opR T A o f i j = some k
  · obtain ⟨f,k,h⟩ := h
    obtain ⟨a,b⟩ := opR_only ok g d e h
    exact .of (opR_settles ok g o d e a b).choose_spec.1
  · refine ⟨0,none,fun f _ => ?_⟩
    exact Option.eq_none_iff_forall_ne_some.mpr fun k q => h ⟨f,k,q⟩

theorem blkP_ev (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A) :
    ∀ k U, Ev fun f => blkP T Ss Rs A f k U
  | 0,_ => .const none
  | k+1,U => by
    have ih := blkP_ev g hs hr ok k
    have ab (p : ℕ) (o : Op) (c : ℕ) : Ev fun f => opAt T A (blkP T Ss Rs A f k) f p o U c := by
      refine .cond (.bind (ih _) fun f i a => .bind (ih _) fun f' j b => ?_)
      obtain ⟨_,_,_,d⟩ := blkP_sound g hs hr ok k a
      obtain ⟨_,_,_,e⟩ := blkP_sound g hs hr ok k b
      exact opR_ev g ok o d e
    unfold blkP
    exact .or (.or (.map (blkN_ev g hs hr _ _) _) (.first (ab 0 _) _)) (.first (ab 1 _) _)

theorem some_settle (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A)
    (bl : Block U x) (h : Some' fun f => blkP T Ss Rs A f k U) :
    ∃ i, Settles (fun f => blkP T Ss Rs A f k U) i ∧ denotesE T i x := by
  obtain ⟨i,s⟩ := (blkP_ev g hs hr ok k U).settle h
  obtain ⟨_,b,_,d⟩ := blkP_sound g hs hr ok k (s.choose_spec _ le_rfl)
  exact ⟨i,s,hasRankRaw_unique b.rank bl.rank ▸ d⟩

theorem opAt_hit (g : Jumps T F) (ok : AtomsOk T A) (o : Op) {p : ℕ} {rec : ℕ → Pat → Option CutAddr}
    (lu : 0 < U.length) (lv : 0 < V.length)
    (a : ∃ i, Settles (fun f => rec f U) i ∧ denotesE T i x) (b : ∃ i, Settles (fun f => rec f V) i ∧ denotesE T i y)
    (hx : Cl A x) (hy : Cl A y) :
    Some' fun f => firstSome (opAt T A (rec f) f p o (layer p U V)) (layer p U V).length := by
  obtain ⟨i,⟨N,a⟩,d⟩ := a
  obtain ⟨j,⟨M,b⟩,e⟩ := b
  obtain ⟨k,⟨K,c⟩,_⟩ := opR_settles ok g o d e hx hy
  have len := Tm.lay_len p U V
  obtain ⟨tk,dr⟩ := lay_parts p U V
  refine ⟨max N (max M K),fun f hf => firstSome_hits (c:=U.length) ?_ (by omega)⟩
  have a := a f (by omega)
  have b := b f (by omega)
  have c := c f (by omega)
  dsimp only at a b c
  unfold opAt
  rw [tk,dr,if_pos ⟨⟨lu,by omega⟩,rfl⟩,a,Option.bind_some,b,Option.bind_some,c]; rfl

theorem BlkP.hit (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A)
    (h : BlkP T Ss Rs A U x) : ∀ k, U.length ≤ k → Some' fun f => blkP T Ss Rs A f k U := by
  induction h with
  | @old b U x p =>
    have l := (p.ok g hs).2.1
    rintro (_|k) hk
    · omega
    obtain ⟨N,h⟩ := p.hit g hs hr (k+1) hk
    refine ⟨N,fun f hf => orElse_left (orElse_left ?_)⟩
    obtain ⟨q,e,_⟩ := h f hf
    dsimp only at e
    rw [e]; rfl
  | @mul U V x y p q hx hy ih jh =>
    obtain ⟨bu,lu⟩ := p.ok g hs
    obtain ⟨bv,lv⟩ := q.ok g hs
    rw [←layer_mul]
    have len := Tm.lay_len 0 U V
    rintro (_|k) hk
    · omega
    obtain ⟨N,h⟩ := opAt_hit g ok .mul (p:=0) lu lv (some_settle g hs hr ok bu (ih k (by omega)))
      (some_settle g hs hr ok bv (jh k (by omega))) hx hy
    exact ⟨N,fun f hf => orElse_left (orElse_right (h f hf))⟩
  | @pow U V x y p q hx hy ih jh =>
    obtain ⟨bu,lu⟩ := p.ok g hs
    obtain ⟨bv,lv⟩ := q.ok g hs
    have len := Tm.lay_len 1 U V
    rintro (_|k) hk
    · omega
    obtain ⟨N,h⟩ := opAt_hit g ok .pow (p:=1) lu lv (some_settle g hs hr ok bu (ih k (by omega)))
      (some_settle g hs hr ok bv (jh k (by omega))) hx hy
    exact ⟨N,fun f hf => orElse_right (h f hf)⟩

/-! ## The translator -/

'''
ftr='''
/-- **Products and powers of any two blocks of the class** with ranks in the closure: settled names of x·y and
x^y, computed from the tapes. -/
theorem products_settle (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A)
    (p : BlkP T Ss Rs A U x) (q : BlkP T Ss Rs A V y) (hx : Cl A x) (hy : Cl A y) :
    (∃ i, Settles (fun f => nameP T Ss Rs A f (stem++product U V)) i ∧
      HasRankRaw (stem++product U V) (x*y) ∧ denotesE T i (x*y)) ∧
    ∃ i, Settles (fun f => nameP T Ss Rs A f (stem++layer 1 U V)) i ∧
      HasRankRaw (stem++layer 1 U V) (x^y) ∧ denotesE T i (x^y) := by
  have go : ∀ {W : Pat} {z : O}, BlkP T Ss Rs A W z → ∃ i, Settles (fun f => nameP T Ss Rs A f (stem++W)) i ∧
      HasRankRaw (stem++W) z ∧ denotesE T i z := fun {W z} r => by
    obtain ⟨i,w,s,h,d⟩ := nameP_settles g hs hr ok (.block r)
    have e := hasRankRaw_unique h (r.ok g hs).1.rank
    exact ⟨i,s,e ▸ h,e ▸ d⟩
  exact ⟨go (.mul p q hx hy),go (.pow p q hx hy)⟩

/-! ## Which ranks of `BlkN` lie in the closure -/

/-- If the values of the rules do, at the covered points, all ranks of the class do. -/
theorem BlkN.cl (g : Jumps T F) (hs : Supported Ss) {L : List Pat} (ok : AtomsOk T (atomTab L S T))
    (st : ∀ {r G x}, r ∈ Rs → Jumps r.1 G → TableOk T G r.2 → Covers T G r.2 x →
      Cl (atomTab L S T) (nextOf G x)) (h : BlkN T Ss Rs b U x) : Cl (atomTab L S T) x := by
  have low : ∀ {U x}, Blk Ss U x → Cl (atomTab L S T) x := fun p =>
    cl_low L ((p.ok hs).2.trans (base_step.normal.strictMono (by
      exact ((isNormal_opow one_lt_omega0).strictMono (omega0_lt_epsilon 0)).trans_eq (eps_fix 0))))
  induction h with
  | low p _ => exact low p
  | eps p _ _ => exact low p
  | @pos n x h => exact hasRankRaw_unique (posBase_block g n).rank h.rank ▸ cl_pos g L n
  | step m s t _ c _ => exact st m s t c
  | mul _ _ _ _ q => exact q
  | pow _ _ _ _ q => exact q
  | omega _ p =>
    have w : Cl (atomTab L S T) ω := by
      have := Cl.exp (A:=atomTab L S T) (.exp .zero)
      rwa [opow_zero,opow_one] at this
    exact cl_op ok .mul p w

/-- The next value in a band is in the closure. -/
theorem cl_next (g : Jumps T F) (k : Jumps S G) (fs : Feeds S T) (L : List Pat) (h : Band F G x) :
    Cl (atomTab L S T) (nextOf G x) := by
  have c := (h.next g k.normal).covers g k fs
  obtain ⟨a,e⟩ := (next_spec k.normal x).1.2
  rw [←e] at c ⊢
  exact cl_run g k L c

end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.cl_op
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.blkP_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameP_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameP_cmp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameP_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.products_settle
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.BlkN.cl
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.cl_next
'''
open('BasesTimes.lean','w').write(hdr+s+ftr)
