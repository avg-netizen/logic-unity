import LogicUnity.CrossRepo.RoadCrossRootInc

/-!
# CROSS-ROOT: the index-step clause with membership

The same program shape as `exprG` for the limit lane's `index_close`: the closing row over an
index step by a source image `X` has the rank of the index step with the letter
`X ++ [nodeRow 3 _]` over a chain reading base of the same class.

* `class_key`: the class of a base, stated once for the inscribed step of two sources.
* `indexG`, `index_same`, `indexG_law`: the program and its law on `IndexG`.
* `indexG_led`: explicit membership (position-led sources, a letter of level at most that of
  the position, any tested composite base between the position and a finite point).
* `allCode7`, `all_law7`, `limitLaw_of_rest7`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {U : Pat}

/-- **The class of a base, for the inscribed step of two sources.** If the rank `z` of a base
lies below a finite sequence over the reading base `gBase p m k` and above that reading base
(or, position-led, above the position), then for every infinite increment the index from `z`
and the index from the reading base agree. -/
theorem class_key {p q : Src} {m k t : ℕ} {z y δ : O} (lp : p.lv4.isSome = true)
    (lq : q.lv4.isSome = true) (ry : HasRankRaw (gSeq p q m k t) y) (hy : z < y)
    (lo : rB (fun a => ε_ a) (p.term.rank (fun a => ε_ a)) m k ≤ z ∨
      (lvOK p q m k = true ∧ p.term.rank (fun a => ε_ a) ≤ z)) (hδ : ω ≤ δ) :
    offset (level (p.term.rank (fun a => ε_ a)) (fun a => ε_ a)
        (q.term.rank (fun a => ε_ a))) z + δ =
      offset (level (p.term.rank (fun a => ε_ a)) (fun a => ε_ a)
        (q.term.rank (fun a => ε_ a)))
        (rB (fun a => ε_ a) (p.term.rank (fun a => ε_ a)) m k) + δ := by
  have g := epsilon_jump
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨hW,_⟩ := src_base lq
  have j := linked_level hV hW g
  have hB : Block (gBase p m k) _ := seqB_block g hV m k
  have eB := rB_eps g (p.term.rank (fun a => ε_ a)) m k
  have lB := seqB_len epsStep (Src.im4 epsStep p) m k
  obtain rfl := hasRankRaw_unique ry (jump_seq j hB eB lB t).rank
  rcases lo with lo|⟨ok,lo⟩
  · exact offset_shift j.normal t lo hy hδ
  · obtain ⟨rfl,hp,k',hq,km⟩ := lvOK_spec ok
    obtain ⟨_,_,_,_,ha,hi⟩ := led_data hp hq km
    have ow := offset_window j.normal (ha.le.trans (rB_ge g _ m 0)) hi
    rw [ow] at hy ⊢
    exact offset_shift j.normal t lo hy hδ

theorem src_pos {r : Src} (lr : r.lv4.isSome = true) :
    (0:O) < r.term.rank (fun a => ε_ a) := by
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp lr
  exact (zero_lt_one.trans strong).trans_le
    ((zr_mono epsilon_jump (Nat.zero_le m)).trans (Src.spec4 epsilon_jump _ m hm).2.1)

section program

/-- The twin: the index step with the letter `im4 r ++ [nodeRow 3 _]` over a reading base. -/
def iTwin (p q r : Src) (m k : ℕ) : Pat :=
  stem ++ (gBase p m k ++ Product.placed (gStep p q)
    (Src.im4 epsStep r ++ [nodeRow 3 (slot (Src.im4 epsStep r))]) (slot (gBase p m k)))

def tryI (P : Pat) (n : ℕ) (p q r : Src) (m k t : ℕ) : Option Address :=
  if p.lv4.isSome = true ∧ q.lv4.isSome = true ∧ r.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (Product.placed (gStep p q) (Src.im4 epsStep r)
        (slot (baseOf P))) ∧ goodBase (baseOf P) n = true then
    (transFirst n (stem ++ baseOf P)).bind fun iz =>
    (transFirst n (stem ++ Src.im4 epsStep p)).bind fun ia =>
    (transFirst n (stem ++ gBase p m k)).bind fun ib =>
    (transFirst n (gSeq p q m k t)).bind fun it =>
      if (ltName epsStep iz ib = false ∨ (lvOK p q m k = true ∧ ltName epsStep iz ia = false)) ∧
          ltName epsStep iz it = true then
        transFirst n (iTwin p q r m k)
      else none
  else none

def bodyI (P : Pat) (n c : ℕ) : Option Address :=
  tryI P n (Src.ofNat c.unpair.1 c.unpair.1)
    (Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1)
    (Src.ofNat c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1)
    c.unpair.2.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
    c.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2

/-- **The program for closing rows over an index step by a source image.** -/
def indexG : LimitCode := fun P n _ => firstSome (bodyI P n) n

end program

/-- **Equal ranks.** -/
theorem index_same {p q r : Src} {m k t : ℕ} {z y w : O}
    (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true) (lr : r.lv4.isSome = true)
    (hU : Block U z) (eU : (ω:O)^z = z) (lU : 0 < U.length)
    (ry : HasRankRaw (gSeq p q m k t) y) (hy : z < y)
    (lo : rB (fun a => ε_ a) (p.term.rank (fun a => ε_ a)) m k ≤ z ∨
      (lvOK p q m k = true ∧ p.term.rank (fun a => ε_ a) ≤ z))
    (rw' : HasRankRaw (iTwin p q r m k) w) :
    HasRankRaw (stem ++ closeAt U (Product.placed (gStep p q) (Src.im4 epsStep r) (slot U)))
      w := by
  have g := epsilon_jump
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨hW,_⟩ := src_base lq
  obtain ⟨hX,_⟩ := src_base lr
  have j := linked_level hV hW g
  have hB : Block (gBase p m k) _ := seqB_block g hV m k
  have eB := rB_eps g (p.term.rank (fun a => ε_ a)) m k
  have lB := seqB_len epsStep (Src.im4 epsStep p) m k
  have pos := src_pos lr
  have key := class_key (δ:=r.term.rank (fun a => ε_ a) * ω) lp lq ry hy lo
    (Ordinal.le_mul_right _ pos)
  obtain ⟨c1,_⟩ := index_any j hU eU lU hX pos
  obtain ⟨_,c2⟩ := index_any j hB eB lB hX pos
  obtain rfl := hasRankRaw_unique rw' c2.rank
  rw [← key]
  exact c1.rank

theorem tryI_sound {p q r : Src} {m k t n : ℕ} {P : Pat} {i : Address} {x : O}
    (tg : Target P x) (h : tryI P n p q r m k t = some i) : denotes epsStep i x := by
  have g := epsilon_jump
  unfold tryI at h
  by_cases c : p.lv4.isSome = true ∧ q.lv4.isSome = true ∧ r.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (Product.placed (gStep p q) (Src.im4 epsStep r)
        (slot (baseOf P))) ∧ goodBase (baseOf P) n = true
  swap
  · rw [if_neg c] at h
    cases h
  rw [if_pos c] at h
  obtain ⟨lp,lq,lr,eP,gb⟩ := c
  obtain ⟨iz,hz,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ia,hia,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ib,hib,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨it,hit,h⟩ := Option.bind_eq_some_iff.mp h
  by_cases d : (ltName epsStep iz ib = false ∨
      (lvOK p q m k = true ∧ ltName epsStep iz ia = false)) ∧ ltName epsStep iz it = true
  swap
  · rw [if_neg d] at h
    cases h
  rw [if_pos d] at h
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨z,hU,eU,lU⟩ := goodBase_sound gb
  obtain ⟨_,_,z',rz,fz,_⟩ := transFirst_sound hz
  obtain ⟨_,_,a',ra,fa,_⟩ := transFirst_sound hia
  obtain ⟨_,_,zB,rb,fb,_⟩ := transFirst_sound hib
  obtain ⟨_,_,y,ry,fy,_⟩ := transFirst_sound hit
  obtain ⟨_,_,w,rw',fw,_⟩ := transFirst_sound h
  obtain rfl := hasRankRaw_unique hU.rank rz
  obtain rfl := hasRankRaw_unique hV.rank ra
  have hB : Block (gBase p m k) _ := seqB_block g hV m k
  obtain rfl := hasRankRaw_unique hB.rank rb
  have hy := (comparison g fz.1 fy.1).mp d.2
  have no : ∀ {j : Address} {u : O}, denotes epsStep j u → ltName epsStep iz j = false → u ≤ z := by
    intro j u dj f
    exact le_of_not_gt fun lt => by
      have x := (comparison g fz.1 dj).mpr lt
      rw [f] at x
      cases x
  have lo : rB (fun a => ε_ a) (p.term.rank (fun a => ε_ a)) m k ≤ z ∨
      (lvOK p q m k = true ∧ p.term.rank (fun a => ε_ a) ≤ z) := by
    rcases d.1 with d1|⟨ok,d1⟩
    · exact .inl (no fb.1 d1)
    · exact .inr ⟨ok,no fa.1 d1⟩
  have rP := index_same lp lq lr hU eU lU ry hy lo rw'
  rw [← eP] at rP
  rw [hasRankRaw_unique tg.2.1 rP]
  exact fw.1

theorem indexG_safe {P : Pat} {x : O} (tg : Target P x) {n : ℕ} {s : Answers}
    {i : Address} (h : indexG P n s = some i) : denotes epsStep i x := by
  obtain ⟨c,hc⟩ := firstSome_some h
  exact tryI_sound tg hc

/-- **The class.** -/
def IndexG (P : Pat) : Prop :=
  ∃ (U : Pat) (p q r : Src) (m k t n₀ : ℕ) (z zB y : O),
    p.lv4.isSome = true ∧ q.lv4.isSome = true ∧ r.lv4.isSome = true ∧
    P = stem ++ closeAt U (Product.placed (gStep p q) (Src.im4 epsStep r) (slot U)) ∧
    goodBase U n₀ = true ∧
    CompositeInput (stem ++ U) ∧ CompositeInput (stem ++ gBase p m k) ∧
    CompositeInput (gSeq p q m k t) ∧ CompositeInput (iTwin p q r m k) ∧
    HasRankRaw (stem ++ U) z ∧ HasRankRaw (stem ++ gBase p m k) zB ∧
    HasRankRaw (gSeq p q m k t) y ∧ z < y ∧
    (zB ≤ z ∨ (lvOK p q m k = true ∧ p.term.rank (fun a => ε_ a) ≤ z))

theorem indexG_solves {P : Pat} (K : IndexG P) :
    ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, (indexG P n s).isSome = true := by
  obtain ⟨U,p,q,r,m,k,t,n₀,z,zB,y,lp,lq,lr,eP,gb,cU,cB,cS,cT,rz,rb,ry,hi,lo⟩ := K
  have g := epsilon_jump
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨n1,iz,h1⟩ := transFirst_domain.mpr cU
  obtain ⟨n2,ia,h2⟩ := transFirst_domain.mpr (goodBase_src lp).2
  obtain ⟨n3,ib,h3⟩ := transFirst_domain.mpr cB
  obtain ⟨n4,it,h4⟩ := transFirst_domain.mpr cS
  obtain ⟨n5,iw,h5⟩ := transFirst_domain.mpr cT
  obtain ⟨_,_,z',rz',fz,_⟩ := transFirst_sound h1
  obtain ⟨_,_,a',ra,fa,_⟩ := transFirst_sound h2
  obtain ⟨_,_,zB',rb',fb,_⟩ := transFirst_sound h3
  obtain ⟨_,_,y',ry',fy,_⟩ := transFirst_sound h4
  obtain rfl := hasRankRaw_unique rz rz'
  obtain rfl := hasRankRaw_unique hV.rank ra
  obtain rfl := hasRankRaw_unique rb rb'
  obtain rfl := hasRankRaw_unique ry ry'
  have no : ∀ {j : Address} {u : O}, denotes epsStep j u → u ≤ z → ltName epsStep iz j = false := by
    intro j u dj le
    cases e : ltName epsStep iz j with
    | false => rfl
    | true => exact absurd ((comparison g fz.1 dj).mp e) (not_lt.mpr le)
  have cmp1 : ltName epsStep iz ib = false ∨
      (lvOK p q m k = true ∧ ltName epsStep iz ia = false) := by
    rcases lo with lo|⟨ok,lo⟩
    · exact .inl (no fb.1 lo)
    · exact .inr ⟨ok,no fa.1 lo⟩
  have cmp2 : ltName epsStep iz it = true := (comparison g fz.1 fy.1).mpr hi
  have bU : baseOf P = U := by rw [eP,baseOf_close]
  let c := Nat.pair p.code (Nat.pair q.code (Nat.pair r.code (Nat.pair m (Nat.pair k t))))
  refine ⟨max (max (max n1 n2) (max n3 n4)) (max (max n5 n₀) (c+1)),fun n hn s => ?_⟩
  have l1 : n1 ≤ n := by omega
  have l2 : n2 ≤ n := by omega
  have l3 : n3 ≤ n := by omega
  have l4 : n4 ≤ n := by omega
  have l5 : n5 ≤ n := by omega
  have l0 : n₀ ≤ n := by omega
  refine firstSome_hits (c:=c) ?_ (by omega)
  unfold bodyI
  simp only [c,Nat.unpair_pair]
  rw [Src.ofNat_code p _ le_rfl,Src.ofNat_code q _ le_rfl,Src.ofNat_code r _ le_rfl]
  unfold tryI
  rw [bU,if_pos ⟨lp,lq,lr,eP,goodBase_mono l0 gb⟩,transFirst_mono l1 h1,transFirst_mono l2 h2,
    transFirst_mono l3 h3,transFirst_mono l4 h4]
  change (if (ltName epsStep iz ib = false ∨
      (lvOK p q m k = true ∧ ltName epsStep iz ia = false)) ∧ ltName epsStep iz it = true then
    transFirst n (iTwin p q r m k) else none).isSome = true
  rw [if_pos ⟨cmp1,cmp2⟩,transFirst_mono l5 h5]
  rfl

/-- **The program is a limit law on its class.** -/
theorem indexG_law : LimitLawOn IndexG indexG :=
  ⟨fun _ _ tg _ _ _ _ _ h => indexG_safe tg h,
    fun _ _ _ _ K => by
      obtain ⟨k,h⟩ := indexG_solves K
      exact ⟨k,fun n hn s _ _ => h n hn s⟩⟩

/-- **Membership, explicit.** Position-led sources `p`, `q`, an index letter that is the image
of a source of level at most that of `p`, and any tested composite base with rank between
the position and a finite point. -/
theorem indexG_led {p q r : Src} {m k' mr t n₀ : ℕ} {z : O} (hp : p.lv4 = some m)
    (hq : q.lv4 = some k') (km : k' ≤ m) (hr : r.lv4 = some mr) (rm : mr ≤ m)
    (gb : goodBase U n₀ = true) (cU : CompositeInput (stem ++ U))
    (rz : HasRankRaw (stem ++ U) z) (lo : p.term.rank (fun a => ε_ a) ≤ z)
    (hi : z < sectionAfter (fun a => ε_ a) (p.term.rank (fun a => ε_ a))
      (q.term.rank (fun a => ε_ a)) t) :
    IndexG (stem ++ closeAt U (Product.placed (gStep p q) (Src.im4 epsStep r) (slot U))) := by
  have g := epsilon_jump
  obtain ⟨hV,dV,hW,dW,ha,hw⟩ := led_data hp hq km
  obtain ⟨sI,sB⟩ := twinSeq g hV dV hW dW ha hw t
  have ok : lvOK p q m 0 = true := by
    unfold lvOK
    rw [hp,hq]
    simp [km]
  exact ⟨U,p,q,r,m,0,t,n₀,z,_,_,by rw [hp]; rfl,by rw [hq]; rfl,by rw [hr]; rfl,rfl,gb,cU,
    (goodBase_seq hp m 0 le_rfl).2,.old (Covered.path (reached_of_inplace g (m+1) sI)),
    index_twin_composite hp le_rfl (by rw [hq]; rfl) dW ha hw hr rm,rz,
    (seqB_block g hV m 0).rank,sB.rank,hi,.inr ⟨ok,lo⟩⟩

/-! ## The combined program -/

def allCode7 : LimitCode := orCode allCode6 indexG

def Covered7 (P : Pat) : Prop := Covered6 P ∨ IndexG P

theorem all_law7 : LimitLawOn Covered7 allCode7 := all_law6.or indexG_law

theorem limitLaw_of_rest7 {f : LimitCode}
    (h : LimitLawOn (fun P => ¬ CompositeInput P ∧ ¬ Covered7 P) f) :
    LimitLaw (orCode allCode7 f) := by
  refine limitLaw_iff.mpr ((all_law7.or h).mono fun P n => ?_)
  by_cases c : Covered7 P
  · exact .inl c
  · exact .inr ⟨n,c⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.class_key
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.index_same
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.indexG_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.indexG_led
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.all_law7
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limitLaw_of_rest7
