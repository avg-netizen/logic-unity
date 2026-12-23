import LogicUnity.CrossRepo.RoadCrossRootBasesShift
import LogicUnity.CrossRepo.RoadCrossRootIncStep
/-!
# The next value of an enumeration, as an operation on names

A block `U` of rank `x` with `ω^x = x`, followed by `S (slot U)`, has rank `nextOf G x` for a supported
base `S` with enumeration `G`. Here is the operation on names that gives this rank.

* `nextOf_window`: `nextOf G` is constant from `e` up to `nextOf G e`. So one pair of names, for `e` and
  `nextOf G e`, answers for every `x` in that interval, whether or not `e` is a value of `G`.
* `nextR`: search through a table of such pairs. It is sound for every table, and it settles exactly
  on the names that the table covers.
* `next_exists`: below the height a name of `nextOf F x` always exists.
* `stdTab`: a table for every base. It covers `[z, F (offset F z + z))` for the rank `z` of every
  self-position base, `C` included.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Tm
variable {S T : ℕ → Pat} {F G : O → O} {U V D X P Q : Pat} {x y e : O} {i j : CutAddr} {n f f' : ℕ}

/-! ## The function -/

/-- **`nextOf G` is constant on `[e, nextOf G e)`.** -/
theorem nextOf_window (v : IsNormal G) (l : e ≤ x) (h : x < nextOf G e) : nextOf G x = nextOf G e := by
  have p := next_spec v x
  have q := next_spec v e
  exact le_antisymm (p.2 ⟨h,q.1.2⟩) (q.2 ⟨l.trans_lt p.1.1,p.1.2⟩)

theorem nextOf_height (g : Jumps T F) (l : x < height F) : nextOf F x < height F := by
  have h := height_fixes g 0
  change F (height F) = height F at h
  have e : (ω:O)^(height F) = height F := by have := g.eps (height F); rwa [h] at this
  have p := isPrincipal_add_omega0_opow (height F)
  rw [e] at p
  have big : ω ≤ height F := epsilon_ge e
  have s : x+1 < height F := p l (one_lt_omega0.trans_le big)
  refine ((next_spec g.normal x).2 ⟨?_,x+1,rfl⟩).trans_lt (g.normal.strictMono s |>.trans_eq h)
  exact (lt_add_one x).trans_le g.normal.strictMono.le_apply

/-- **A name of the next value always exists**, at every supported base and for every named `x`. -/
theorem next_exists (g : Jumps T F) (d : denotesE T i x) : ∃ k, denotesE T k (nextOf F x) :=
  (named_iff g).mpr (nextOf_height g ((named_iff g).mp ⟨i,d⟩))

/-! ## The operation on names from a table -/

/-- Pairs of names, by index and budget. -/
abbrev Table := ℕ → ℕ → Option (CutAddr × CutAddr)

/-- Every pair names some `e` and `nextOf G e`, and answers stay when the budget grows. -/
structure TableOk (T : ℕ → Pat) (G : O → O) (w : Table) : Prop where
  sound : ∀ {n f p}, w n f = some p → ∃ e, denotesE T p.1 e ∧ denotesE T p.2 (nextOf G e)
  mono : ∀ {n f f' p}, f ≤ f' → w n f = some p → w n f' = some p

/-- Some pair of the table is a window around `x`. -/

def Covers (T : ℕ → Pat) (G : O → O) (w : Table) (x : O) : Prop :=
  ∃ n f p e, w n f = some p ∧ denotesE T p.1 e ∧ e ≤ x ∧ x < nextOf G e

def windowHit (T : ℕ → Pat) (w : Table) (i : CutAddr) (f n : ℕ) : Option CutAddr :=
  (w n f).bind fun p => if ltE T i p.1 = false ∧ ltE T i p.2 = true then some p.2 else none

/-- **The next value on names.** -/
def nextR (T : ℕ → Pat) (w : Table) (f : ℕ) (i : CutAddr) : Option CutAddr :=
  firstSome (windowHit T w i f) f

theorem windowHit_mono (h : TableOk T G w) (l : f ≤ f') (e : windowHit T w i f n = some j) :
    windowHit T w i f' n = some j := by
  obtain ⟨p,a,b⟩ := Option.bind_eq_some_iff.mp e
  unfold windowHit
  rw [h.mono l a]; exact b

theorem windowHit_sound (g : Jumps T F) (k : IsNormal G) (h : TableOk T G w) (d : denotesE T i x)
    (e : windowHit T w i f n = some j) : denotesE T j (nextOf G x) := by
  obtain ⟨p,a,b⟩ := Option.bind_eq_some_iff.mp e
  split at b
  next c =>
    obtain rfl := Option.some.inj b
    obtain ⟨e,p1,p2⟩ := h.sound a
    have lo : e ≤ x := not_lt.mp fun l => by
      have := (comparisonE g d p1).mpr l
      rw [c.1] at this; cases this
    rw [nextOf_window k lo ((comparisonE g d p2).mp c.2)]
    exact p2
  next => cases b

/-- **Soundness, for every table.** -/
theorem nextR_sound (g : Jumps T F) (k : IsNormal G) (h : TableOk T G w) (d : denotesE T i x)
    (e : nextR T w f i = some j) : denotesE T j (nextOf G x) := by
  obtain ⟨n,e⟩ := firstSome_some e
  exact windowHit_sound g k h d e

/-- From some budget on the answer is constant (a name, or none). -/
theorem nextR_ev (h : TableOk T G w) (i : CutAddr) : Ev fun f => nextR T w f i := by
  by_cases c : ∃ n f j, windowHit T w i f n = some j
  · obtain ⟨n,f,j,c⟩ := c
    have s : Some' fun f => firstSome (windowHit T w i f) (n+1) := ⟨f,fun f' l =>
      firstSome_hits (c:=n) (by rw [windowHit_mono h l c]; rfl) (Nat.lt_succ_self n)⟩
    obtain ⟨r,N,s⟩ := (Ev.first (p:=fun f c => windowHit T w i f c)
      (fun c => .mono fun l e => windowHit_mono h l e) (n+1)).settle s
    exact ⟨max N (n+1),some r,fun f' l => firstSome_stable (by omega) (s f' (by omega))⟩
  · refine ⟨0,none,fun f _ => ?_⟩
    show nextR T w f i = none
    cases q : nextR T w f i with
    | none => rfl
    | some j => obtain ⟨n,e⟩ := firstSome_some q; exact (c ⟨n,f,j,e⟩).elim

/-- **It settles on every covered name.** -/
theorem nextR_settles (g : Jumps T F) (k : IsNormal G) (h : TableOk T G w) (d : denotesE T i x)
    (c : Covers T G w x) : ∃ j, Settles (fun f => nextR T w f i) j ∧ denotesE T j (nextOf G x) := by
  obtain ⟨n,f,p,e,a,p1,lo,hi⟩ := c
  have hit : windowHit T w i f n = some p.2 := by
    obtain ⟨e',q1,q2⟩ := h.sound a
    obtain rfl := denotesE_unique p1 q1
    have no : ltE T i p.1 = false :=
      Bool.eq_false_iff.mpr fun l => ((comparisonE g d p1).mp l).not_ge lo
    rw [windowHit,a,Option.bind_some,if_pos ⟨no,(comparisonE g d q2).mpr hi⟩]
  obtain ⟨j,s⟩ := (nextR_ev h i).settle ⟨max f (n+1),fun f' l => firstSome_hits (c:=n)
    (by rw [windowHit_mono h (by omega) hit]; rfl) (by omega)⟩
  exact ⟨j,s,nextR_sound g k h d (s.choose_spec _ le_rfl)⟩

/-- Conversely it answers only on covered names. -/
theorem nextR_covers (g : Jumps T F) (h : TableOk T G w) (d : denotesE T i x)
    (e : nextR T w f i = some j) : Covers T G w x := by
  obtain ⟨n,e⟩ := firstSome_some e
  obtain ⟨p,a,b⟩ := Option.bind_eq_some_iff.mp e
  split at b
  next c =>
    obtain ⟨e,p1,p2⟩ := h.sound a
    exact ⟨n,f,p,e,a,p1,not_lt.mp fun l => (by
      have := (comparisonE g d p1).mpr l
      rw [c.1] at this; cases this),(comparisonE g d p2).mp c.2⟩
  next => cases b

/-! ## Tables -/

theorem zero_low : val z < powerLimit := epsilon_pos _


/-- One table after another. -/
def bothTab (w w' : Table) : Table := fun n f => if n % 2 = 0 then w (n/2) f else w' (n/2) f

theorem bothTab_ok {w' : Table} (h : TableOk T G w) (h' : TableOk T G w') :
    TableOk T G (bothTab w w') := by
  constructor
  · intro n f p e
    unfold bothTab at e
    split at e; exacts [h.sound e,h'.sound e]
  · intro n f f' p l e
    unfold bothTab at e ⊢
    split at e
    next c => rw [if_pos c]; exact h.mono l e
    next c => rw [if_neg c]; exact h'.mono l e

theorem Covers.left (w' : Table) (c : Covers T G w x) : Covers T G (bothTab w w') x := by
  obtain ⟨n,f,p,e,a,r⟩ := c
  refine ⟨2*n,f,p,e,?_,r⟩
  rw [bothTab,if_pos (by omega),show 2*n/2 = n by omega]; exact a

theorem Covers.right {w' : Table} (w : Table) (c : Covers T G w' x) : Covers T G (bothTab w w') x := by
  obtain ⟨n,f,p,e,a,r⟩ := c
  refine ⟨2*n+1,f,p,e,?_,r⟩
  rw [bothTab,if_neg (by omega),show (2*n+1)/2 = n by omega]; exact a

/-- The table of one pair, for the interval below the first value: names of 0 and of `G 0`. -/
def firstTab (T : ℕ → Pat) (a : ℕ → Option CutAddr) : Table := fun _ f =>
  (termName T f z).bind fun i => (a f).map fun j => (i,j)

theorem termName_mono {t : Tm} (l : f ≤ f') (h : termName T f t = some i) : termName T f' t = some i := by
  unfold termName at h ⊢
  obtain ⟨ms,m,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [endpointE,navT_mono l m]; rfl

theorem firstTab_ok (g : Jumps T F) (k : Jumps S G) {a : ℕ → Option CutAddr}
    (s : ∀ {f j}, a f = some j → denotesE T j (G 0))
    (m : ∀ {f f' j}, f ≤ f' → a f = some j → a f' = some j) : TableOk T G (firstTab T a) := by
  constructor
  · intro n f p e
    obtain ⟨i,h,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨j,h',rfl⟩ := Option.map_eq_some_iff.mp e
    refine ⟨0,termName_sound g (t:=z) trivial zero_low h,?_⟩
    rw [next_first k.normal (k.eps.pos 0)]
    exact s h'
  · intro n f f' p l e
    obtain ⟨i,h,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨j,h',rfl⟩ := Option.map_eq_some_iff.mp e
    unfold firstTab
    rw [termName_mono l h,m l h']; rfl

/-- **Below the first value one fixed name answers.** -/
theorem firstTab_covers (g : Jumps T F) (k : Jumps S G) {a : ℕ → Option CutAddr}
    (s : ∃ f j, a f = some j) (m : ∀ {f f' j}, f ≤ f' → a f = some j → a f' = some j)
    (l : x < G 0) : Covers T G (firstTab T a) x := by
  obtain ⟨f,j,s⟩ := s
  obtain ⟨N,h⟩ := termName_halts g (t:=z) trivial zero_low
  obtain ⟨i,h⟩ := Option.isSome_iff_exists.mp (h _ (le_max_left N f))
  refine ⟨0,max N f,(i,j),0,?_,termName_sound g (t:=z) trivial zero_low h,zero_le,?_⟩
  · unfold firstTab; rw [h,m (le_max_right N f) s]; rfl
  · rwa [next_first k.normal (k.eps.pos 0)]

/-- Two tapes with their endpoint names. -/
def tapePair (T : ℕ → Pat) (f : ℕ) (A B : Pat) : Option (CutAddr × CutAddr) :=
  (endpointE T f (stem++A)).bind fun i => (endpointE T f (stem++B)).map fun j => (i,j)

theorem endpointE_mono (l : f ≤ f') (h : endpointE T f P = some i) : endpointE T f' P = some i := by
  obtain ⟨ms,m,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [endpointE,navT_mono l m]; rfl

theorem tapePair_mono {A B : Pat} {p} (l : f ≤ f') (h : tapePair T f A B = some p) :
    tapePair T f' A B = some p := by
  obtain ⟨i,a,e⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j,b,rfl⟩ := Option.map_eq_some_iff.mp e
  unfold tapePair
  rw [endpointE_mono l a,endpointE_mono l b]; rfl

/-- The step of `S` over a block with an epsilon rank gives a sound pair. -/
theorem tapePair_sound (g : Jumps T F) (k : Jumps S G) {A : Pat} {p} (h : Block A e)
    (ep : (ω:O)^e = e) (l : 0 < A.length) (q : tapePair T f A (A++S (slot A)) = some p) :
    denotesE T p.1 e ∧ denotesE T p.2 (nextOf G e) := by
  obtain ⟨i,a,r⟩ := Option.bind_eq_some_iff.mp q
  obtain ⟨j,b,rfl⟩ := Option.map_eq_some_iff.mp r
  exact ⟨endpointE_rank g a h.rank,endpointE_rank g b (k.step h ep l).rank⟩

/-- Each digit block is linked and lies in the cone, so it has a rank. -/
def digitsOk (T : ℕ → Pat) (f : ℕ) (ds : Digits) : Bool :=
  ds.all fun d => d.1.all formOK && (endpointE T f (stem++d.1)).isSome

/-- The self-position bases of the cone: `factorRows`, then `pb T 0`, `pb T 1`, ... -/
def posBase (T : ℕ → Pat) (n : ℕ) : Pat :=
  Product.sequence factorRows (movePosition T (slot factorRows)) n

theorem posBase_block (g : Jumps T F) (n : ℕ) : Block (posBase T n) (zr F n) :=
  g.axis_copies factor_block core_power (by decide) n

theorem posBase_len (T : ℕ → Pat) (n : ℕ) : 0 < (posBase T n).length := by
  unfold posBase Product.sequence
  rw [List.length_append]
  exact Nat.add_pos_left (by decide) _

theorem posBase_succ (g : Jumps T F) (n : ℕ) :
    pb T n = posBase T n ++ movePosition T (slot (posBase T n)) :=
  g.toSegment.movePosition.repeat_step (by decide) n

/-- **The standard table**, for a base `S` and names over `T`: the steps of `S` over all index runs of `S`
from the self-position bases of the cone of `T`. -/
def stdTab (S T : ℕ → Pat) : Table := fun n f =>
  (Encodable.decode (α:=Digits) n.unpair.2).bind fun ds =>
    if digitsOk T f ds = true then
      tapePair T f (emitDigits S (posBase T n.unpair.1) ds) (emitDigits S (posBase T n.unpair.1) ds ++
        S (slot (emitDigits S (posBase T n.unpair.1) ds)))
    else none

theorem digitsOk_blocks (g : Jumps T F) {ds : Digits} (h : digitsOk T f ds = true) :
    ∀ d ∈ ds, ∃ a, Block d.1 a := by
  intro d m
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h d m)
  obtain ⟨i,b⟩ := Option.isSome_iff_exists.mp b
  obtain ⟨_,r,y,s,_⟩ := endpointE_sound g b
  exact ⟨y,links_iff.mp a,r,s⟩

/-- The enumeration of `S` counted from an epsilon base `z`: first `z`, then the values above `z`. -/
noncomputable def fromBase (G : O → O) (z : O) : O → O := pre z fun ξ => G (offset G z + ξ)

theorem fromBase_adv (k : Jumps S G) {z : O} (e : (ω:O)^z = z) : Advances S (fromBase G z) :=
  tail_advances k e (offset_next k.normal z).symm

/-- An index run over a value of an enumeration has a value of the enumeration as rank. -/
theorem emit_value {H : O → O} (k : Advances S H) : ∀ (ds : Digits) {U : Pat} {a : O},
    Block U (H a) → 0 < U.length → (∀ d ∈ ds, ∃ b, Block d.1 b) →
    ∃ b, Block (emitDigits S U ds) (H b) ∧ 0 < (emitDigits S U ds).length
  | [],U,a,h,l,_ => ⟨a,h,l⟩
  | (X,m)::ds,U,a,h,l,o => by
    obtain ⟨b,v⟩ := o _ List.mem_cons_self
    have seg := k.toSegment.placed X
    rw [emitDigits]
    exact emit_value k ds (seg.repeat_rank (k.index v) h l m)
      (by simp only [Product.sequence,List.length_append]; omega)
      fun d q => o d (List.mem_cons_of_mem _ q)

theorem stdTab_ok (g : Jumps T F) (k : Jumps S G) : TableOk T G (stdTab S T) := by
  constructor
  · intro n f p q
    obtain ⟨ds,_,q⟩ := Option.bind_eq_some_iff.mp q
    split at q
    next o =>
      have ez := zr_eps g n.unpair.1
      obtain ⟨b,h,l⟩ := emit_value (fromBase_adv k ez) ds (U:=posBase T n.unpair.1) (a:=0)
        (by rw [fromBase,pre_zero]; exact posBase_block g _) (posBase_len T _) (digitsOk_blocks g o)
      exact ⟨_,tapePair_sound g k h (pre_eps ez (fun _ => k.eps _) b) l q⟩
    next => cases q
  · intro n f f' p l q
    obtain ⟨ds,a,q⟩ := Option.bind_eq_some_iff.mp q
    split at q
    next o =>
      have o' : digitsOk T f' ds = true := by
        refine List.all_eq_true.mpr fun d m => ?_
        obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp o d m)
        obtain ⟨i,v⟩ := Option.isSome_iff_exists.mp v
        exact Bool.and_eq_true_iff.mpr ⟨u,by rw [endpointE_mono l v]; rfl⟩
      unfold stdTab
      rw [a,Option.bind_some,if_pos o']
      exact tapePair_mono l q
    next => cases q

theorem tapePair_some (g : Jumps T F) {A B : Pat} {n m : ℕ} (a : Reaches (family T n) (stem++A))
    (b : Reaches (family T m) (stem++B)) : ∃ N, ∀ f, N ≤ f → ∃ p, tapePair T f A B = some p := by
  obtain ⟨N,a⟩ := endpointE_halts g a
  obtain ⟨M,b⟩ := endpointE_halts g b
  refine ⟨max N M,fun f l => ?_⟩
  obtain ⟨i,a⟩ := Option.isSome_iff_exists.mp (a f (by omega))
  obtain ⟨j,b⟩ := Option.isSome_iff_exists.mp (b f (by omega))
  exact ⟨(i,j),by unfold tapePair; rw [a,b]; rfl⟩

theorem fits_digits (g : Jumps T F) {B : Pat} {ds : Digits} (h : Fits B ds x)
    (d : InPlace (pb T n) B) : ∃ N, ∀ f, N ≤ f → digitsOk T f ds = true := by
  induction h with
  | nil => exact ⟨0,fun _ _ => rfl⟩
  | @cons B X a y m ds v c _ ih =>
    have p : InPlace (pb T n) X := (d.trans c).trans (.pre (List.prefix_append ..) (.refl _))
    obtain ⟨N,h⟩ := ih p
    obtain ⟨M,k⟩ := endpointE_halts g (reached_of_inplace g n p)
    refine ⟨max N M,fun f l => ?_⟩
    unfold digitsOk
    rw [List.all_cons,Bool.and_eq_true_iff]
    exact ⟨Bool.and_eq_true_iff.mpr ⟨links_iff.mpr v.linked,k f (by omega)⟩,h f (by omega)⟩

/-- A step `S` whose feedback step is a prefix of the self-position step of `T`. -/
def Feeds (S T : ℕ → Pat) : Prop := ∀ j, feed S j <+: movePosition T j

theorem feeds_self (T : ℕ → Pat) : Feeds T T := fun j => (feed_upgrade T j).trans (upgrade_move T j)

theorem feeds_upgrade (T : ℕ → Pat) : Feeds T (upgrade T) := fun j =>
  (feed_upgrade T j).trans ((upgrade_prefix (upgrade T) j).trans (upgrade_move (upgrade T) j))

/-- The floor of a point in a normal enumeration. -/
theorem floor_exists {H : O → O} (v : IsNormal H) (lo : H 0 ≤ x) : ∃ β, H β ≤ x ∧ x < H (β+1) := by
  have h := offset_spec v x
  rcases Ordinal.zero_or_succ_or_isSuccLimit (offset H x) with c|⟨β,c⟩|c
  · have := h.1; rw [c] at this
    exact absurd lo (not_le.mpr this)
  · refine ⟨β,not_lt.mp fun l => ?_,by have := h.1; rw [←c] at this; exact this⟩
    exact ((h.2 l).trans_lt (Order.lt_succ β)).ne c.symm
  · obtain ⟨b,l,q⟩ := (v.lt_iff_exists_lt c).mp h.1
    exact absurd (h.2 q) (not_le.mpr l)

/-- **From each self-position base `z = zr F n` up to `G (offset G z + z)`** the standard table covers every
point. `zr F 0 = C`. -/
theorem stdTab_band (g : Jumps T F) (k : Jumps S G) (fs : Feeds S T) (n : ℕ) (lo : zr F n ≤ x)
    (hi : x < G (offset G (zr F n) + zr F n)) : Covers T G (stdTab S T) x := by
  set z := zr F n with ez
  have ee : (ω:O)^z = z := zr_eps g n
  have big : ω ≤ z := epsilon_ge ee
  have adv := fromBase_adv k ee
  have hb := posBase_block g n
  have lb := posBase_len T n
  have h0 : fromBase G z 0 = z := pre_zero _ _
  have top : fromBase G z z = G (offset G z + z) := pre_absorb _ _ (one_add_of_omega0_le big)
  obtain ⟨β,b1,b2⟩ := floor_exists adv.normal (h0.trans_le lo)
  have bz : β < z := adv.normal.strictMono.lt_iff_lt.mp (b1.trans_lt (hi.trans_eq top.symm))
  obtain ⟨ds,t⟩ := digits_exist hb bz
  have start : Block (posBase T n) (fromBase G z 0) := h0.symm ▸ hb
  obtain ⟨hA,d⟩ := t.spare adv start lb hb
  rw [zero_add] at hA
  have base0 : InPlace (pb T n) (posBase T n) := by
    rw [posBase_succ g]; exact .pre (List.prefix_append ..) (.refl _)
  have d' : InPlace (pb T n) (emitDigits S (posBase T n) ds ++ S (slot (emitDigits S (posBase T n) ds))) := by
    rw [posBase_succ g]
    exact .pre ((List.prefix_append_right_inj _).mpr (fs _)) ((fed_inplace k hb ee lb (.refl _)).trans d)
  have r1 := reached_of_inplace g n d'
  have r0 := reached_of_inplace g n (d'.trans (.pre (List.prefix_append ..) (.refl _)))
  obtain ⟨N,h⟩ := tapePair_some g r0 r1
  obtain ⟨M,o⟩ := fits_digits g t base0
  obtain ⟨p,h⟩ := h (max N M) (by omega)
  have len : 0 < (emitDigits S (posBase T n) ds).length :=
    lb.trans_le (digit_prefix S _ ds).length_le
  have eA : (ω:O)^(fromBase G z β) = fromBase G z β := pre_eps ee (fun _ => k.eps _) β
  refine ⟨Nat.pair n (Encodable.encode ds),max N M,p,_,?_,(tapePair_sound g k hA eA len h).1,b1,?_⟩
  · unfold stdTab
    simp only [Nat.unpair_pair]
    rw [Encodable.encodek,Option.bind_some,if_pos (o _ (by omega))]
    exact h
  · rw [hasRankRaw_unique (k.step hA eA len).rank (adv.step hA len).rank]; exact b2

/-- The points answered by the standard table. -/
def Band (F G : O → O) (x : O) : Prop :=
  ∃ n, zr F n ≤ x ∧ x < G (offset G (zr F n) + zr F n)

theorem Band.covers (g : Jumps T F) (k : Jumps S G) (fs : Feeds S T) (h : Band F G x) :
    Covers T G (stdTab S T) x := h.elim fun n h => stdTab_band g k fs n h.1 h.2

/-- **A band is closed under the next value**, so steps can be repeated. -/
theorem Band.next (g : Jumps T F) (v : IsNormal G) (h : Band F G x) : Band F G (nextOf G x) := by
  obtain ⟨n,lo,hi⟩ := h
  refine ⟨n,lo.trans (next_spec v x).1.1.le,?_⟩
  have ee := zr_eps g n
  have big : ω ≤ zr F n := epsilon_ge ee
  have pr := isPrincipal_add_omega0_opow (zr F n)
  rw [ee] at pr
  set o := offset G (zr F n)
  have lim : Order.IsSuccLimit (o + zr F n) := by
    have := (isSuccLimit_opow_left isSuccLimit_omega0 (zero_lt_one.trans_le
      (one_lt_omega0.le.trans big)).ne')
    rw [ee] at this
    exact isSuccLimit_add _ this
  obtain ⟨b,l,q⟩ := (v.lt_iff_exists_lt lim).mp hi
  refine lt_of_le_of_lt ((next_spec v x).2 ⟨q,b,rfl⟩) (v.strictMono l)

/-- The part directly above `C`. -/
theorem stdTab_core (g : Jumps T F) (k : Jumps S G) (fs : Feeds S T) (lo : coreBound ≤ x)
    (hi : x < nextOf G coreBound) : Covers T G (stdTab S T) x := by
  refine stdTab_band g k fs 0 lo (hi.trans_le ?_)
  rw [←offset_next k.normal]
  exact k.normal.monotone le_self_add

/-- For the base itself and `n ≥ 1` the band is `[z, F (z+z))`. -/
theorem stdTab_double (g : Jumps T F) (n : ℕ) (lo : zr F (n+1) ≤ x)
    (hi : x < F (zr F (n+1) + zr F (n+1))) : Covers T F (stdTab T T) x := by
  refine stdTab_band g g (feeds_self T) (n+1) lo (hi.trans_le (g.normal.monotone ?_))
  refine add_le_add_left ?_ _
  rw [offset_fixed g.normal (zr_fixed g n)]
  exact le_self_add

/-! ## Where the tables answer nothing -/

theorem zr_core (g : Jumps T F) : ∀ n, coreBound ≤ zr F n
  | 0 => le_rfl
  | n+1 => by
    rw [zr_succ]
    exact (zr_core g n).trans (next_spec (level_normal g.normal g.eps (zr F n) 1) (zr F n)).1.1.le

/-- **The standard table answers only from `C` on.** -/
theorem stdTab_low (g : Jumps T F) (k : Jumps S G) (c : Covers T G (stdTab S T) x) : coreBound ≤ x := by
  obtain ⟨n,f,p,e,q,d,lo,_⟩ := c
  refine le_trans ?_ lo
  obtain ⟨ds,_,q⟩ := Option.bind_eq_some_iff.mp q
  split at q
  next o =>
    have ez := zr_eps g n.unpair.1
    have adv := fromBase_adv k ez
    obtain ⟨b,h,l⟩ := emit_value adv ds (U:=posBase T n.unpair.1) (a:=0)
      (by rw [fromBase,pre_zero]; exact posBase_block g _) (posBase_len T _) (digitsOk_blocks g o)
    rw [denotesE_unique d (tapePair_sound g k h (pre_eps ez (fun _ => k.eps _) b) l q).1]
    have h0 : fromBase G (zr F n.unpair.1) 0 = zr F n.unpair.1 := pre_zero _ _
    exact (zr_core g n.unpair.1).trans (h0.symm.trans_le (adv.normal.monotone zero_le))
  next => cases q

/-- The table of one pair answers only below the first value. -/
theorem first_only (g : Jumps T F) (k : Jumps S G) {a : ℕ → Option CutAddr}
    (c : Covers T G (firstTab T a) x) : x < G 0 := by
  obtain ⟨n,f,p,e,q,d,_,hi⟩ := c
  obtain ⟨i,h,q⟩ := Option.bind_eq_some_iff.mp q
  obtain ⟨j,_,rfl⟩ := Option.map_eq_some_iff.mp q
  rw [denotesE_unique d (termName_sound g (t:=z) trivial zero_low h)] at hi
  exact hi.trans_eq (next_first k.normal (k.eps.pos 0))

theorem Covers.cases {w w' : Table} (c : Covers T G (bothTab w w') x) :
    Covers T G w x ∨ Covers T G w' x := by
  obtain ⟨n,f,p,e,q,r⟩ := c
  unfold bothTab at q
  split at q
  exacts [.inl ⟨_,f,p,e,q,r⟩,.inr ⟨_,f,p,e,q,r⟩]

/-- **The gap of the two tables together is exactly `[G 0, C)` below `C`.** -/
theorem pair_gap (g : Jumps T F) (k : Jumps S G) {a : ℕ → Option CutAddr}
    (lo : G 0 ≤ x) (hi : x < coreBound) : ¬ Covers T G (bothTab (firstTab T a) (stdTab S T)) x := fun c =>
  c.cases.elim (fun c => (first_only g k c).not_ge lo) fun c => (stdTab_low g k c).not_gt hi

deriving instance Countable for Step

/-- **Below the height a table covering everything exists** (by choice, so this one is not a program). -/
theorem fullTab_exists (g : Jumps T F) : ∃ w, TableOk T F w ∧ ∀ x < height F, Covers T F w x := by
  classical
  letI : Encodable (CutAddr × CutAddr) := Encodable.ofCountable _
  let nm (n : ℕ) : Option (CutAddr × CutAddr) := (Encodable.decode (α:=CutAddr × CutAddr) n).bind fun p =>
    if ∃ e, denotesE T p.1 e ∧ denotesE T p.2 (nextOf F e) then some p else none
  refine ⟨fun n _ => nm n,⟨?_,fun _ h => h⟩,fun x l => ?_⟩
  · intro n f p h
    obtain ⟨q,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next c => obtain rfl := Option.some.inj h; exact c
    next => cases h
  · obtain ⟨i,d⟩ := (named_iff g).mpr l
    obtain ⟨k,t⟩ := next_exists g d
    refine ⟨Encodable.encode (i,k),0,(i,k),x,?_,d,le_rfl,(next_spec g.normal x).1.1⟩
    show nm _ = _
    simp only [nm,Encodable.encodek,Option.bind_some]
    exact if_pos ⟨x,d,t⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nextOf_window
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.next_exists
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nextR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nextR_ev
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nextR_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nextR_covers
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.firstTab_covers
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.stdTab_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.stdTab_core
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.stdTab_band
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Band.next
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.stdTab_double
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.pair_gap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.fullTab_exists
