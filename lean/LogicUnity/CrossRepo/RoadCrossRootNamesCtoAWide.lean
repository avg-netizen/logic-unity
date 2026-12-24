import LogicUnity.CrossRepo.RoadCrossRootNamesCtoA
import LogicUnity.CrossRepo.RoadCrossRootMainCompWide

/-!
# CROSS-ROOT: names for `OrdC` give names for `OrdA`

* **`namesA_iff_namesC`**: `NamesA` ↔ `NamesC`. The direction from left to right was known (`namesA_namesC`); `namesA_of_namesC` is new.
* **`namesWide_of_pow`**: if names of ω^x are computable from names of x, then some program names the ranks of the tapes over a wide block. Nothing else of `NamesC` is used here. `term_program`: the same for the values of the normal terms of the wide class (`GdT`, true for the terms of wide blocks by `gd_attT`).
* **`namesWide_of_namesC`**: `NamesC` gives this power on names (`mul_pow_of_namesC`). With `namesA_iff` this is the theorem.

The program (`nA` for epsilon numbers, `nT` for sums) follows the term. For an epsilon number from C on it writes a tape below a fixed root `ceilingRows epsStep n` and reads its name there; for ε_c with c < ε₀ it takes the known name (`nameC`). The step for a new epsilon number is `recordR` of `RoadCrossRootWalkCompile`, the program of the lane for described numbers. Two things are different here.
* The digits ω^e of an index can be any powers, not only those of descriptions. `fnd` searches for the tape of ω^e below the root by its name; the tape exists by `carries`.
* The log of earlier tapes is good for all stages at once (`Hs`), so a part of lower stage may stand in a step of higher stage. The older statement `record_hitsR` has the condition `Printable` for this.

`NamesC` and `NamesA` are both open; here it is only proved that they are one question. The file rests on `RoadCrossRootNamesCtoA`, and through it on `GeminiCrossRootNamesBridge` (Gemini, provisional: used is `namesA_of_mul_pow_and_wideT`) and on `block_in_cone_of_mul_omega_closed` (Gemini, checked).
-/
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
noncomputable section
namespace LogicUnity.CrossRepo.RoadCrossRoot.CtoA
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
open scoped Ordinal
open LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith (ord3 ord3_computable ord3_spec isN zero_name sum_program)
open Calc Calc.Trial Walk Calc.Gen Calc.Gen.Wide Open
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {n i j : ℕ} {x y z a b t : O} {U V W X Y : Pat} {L L1 L2 L3 : List Line} {xs : List Pat}

/-! ## Histories for all stages -/

theorem eb (n : ℕ) : Block (ceilingRows epsStep n) (ceilingAt (stage εF n)) := ceiling_block (support epsilon_jump n)

/-- A history for every stage. -/
def Hs (n : ℕ) (L : List Line) (y : O) : Prop := ∀ i, History (ceilingRows epsStep n) epsStep εF i L y

theorem lev00 {T : ℕ → Pat} {F : O → O} (_ : Jumps T F) : level 0 F 0 = F := sec_zero_coef 0 F

theorem sec00 (t : O) : sectionAfter εF 0 0 t = ε_ t := by
  have s := epsilon_jump
  have e : offset εF 0 = 0 := nonpos_iff_eq_zero.mp ((offset_spec s.normal 0).2 (show (0:O) < ε_ 0 from epsilon_pos _))
  rw [sectionAfter,lev00 s,e,zero_add]

theorem sec00' (j : ℕ) (t : O) : sectionAfter (stage εF j) 0 0 t ∈ Set.range (stage εF j) := by
  have s := support epsilon_jump j
  have e : level 0 (stage εF j) 0 = stage εF j := lev00 s
  obtain ⟨c,hc⟩ := ((section_tail s.normal s.eps 0 0 _).mp ⟨t,rfl⟩).2
  exact ⟨c,by rw [← hc,e]⟩

/-- A barrier of a stage is a barrier of every lower stage, at every position and coefficient. -/
theorem bar_down : ∀ {j : ℕ} {a b : O}, Barrier (stage εF j) a b t → 0 < t → i < j → ∀ a' b', Barrier (stage εF i) a' b' t
  | 0,_,_,_,_,h => absurd h (Nat.not_lt_zero _)
  | j+1,a,b,h,t0,l => fun a' b' => by
    have e := h.fixed 0 0 t0 t0 zero_le (fun _ => zero_le)
    have m := sec00' (j+1) t
    rw [e,stage_succ] at m
    have q := fun a b => Barrier.large (support epsilon_jump j) m a b
    rcases (Nat.lt_succ_iff.mp l).eq_or_lt with rfl|l
    · exact q a' b'
    · exact bar_down (q 0 0) t0 l a' b'

theorem bar_fix (h : Barrier (stage εF j) a b t) (t0 : 0 < t) : ε_ t = t := by
  have q : ∃ a b, Barrier (stage εF 0) a b t := by
    rcases Nat.eq_zero_or_pos j with rfl|l
    · exact ⟨a,b,h⟩
    · exact ⟨0,0,bar_down h t0 l 0 0⟩
  obtain ⟨a,b,q⟩ := q
  exact (sec00 t).symm.trans (q.fixed 0 0 t0 t0 zero_le fun _ => zero_le)

theorem bar_of_fix (h : ε_ t = t) : Barrier (stage εF 0) 0 0 t := by
  refine ⟨by conv_lhs => rw [← h]
             rw [omega0_opow_epsilon,h],fun x y _ _ p q => ?_⟩
  obtain rfl := nonpos_iff_eq_zero.mp p
  obtain rfl := nonpos_iff_eq_zero.mp (q rfl)
  exact (sec00 t).trans h

theorem Hs.move (p : Hs n L1 a) (q : Hs n L2 b) (r : Hs n L3 x)
    (l : Logged (ceilingRows epsStep n) epsStep εF ⟨i,V,W,U⟩ a b (sectionAfter (stage εF i) a b x))
    (k : x < sectionAfter (stage εF i) a b x) :
    Hs n (⟨i,V,W,U⟩::(L1++L2++L3)) (sectionAfter (stage εF i) a b x) := by
  intro m
  have g := epsilon_jump
  refine ⟨(History.move g (p i) (q i) (r i) l k).bounded,?_⟩
  intro j a' b' z t u v w f s
  rcases le_or_gt j i with h|h
  · exact (History.move g (p i) (q i) (r i) l k).closed h v w f s
  have t0 : 0 < t := zero_le.trans_lt w
  have ha : a < t := (p m).closed u v w f (s.take (by intro e h; simp [h]))
  have hb : b < t := (q m).closed u v w f (s.take (by intro e h; simp [h]))
  have hx : x < t := (r m).closed u v w f (s.take (by intro e h; simp [h]))
  have f' := bar_down f t0 h a b
  exact ((section_normal (support g i).normal (support g i).eps a b).strictMono hx).trans_eq (f'.fixed a b ha hb le_rfl fun _ => le_rfl)

theorem Hs.eps (p : Hs n L x) (l : x ≤ ε_ x) : Hs n L (ε_ x) := fun m =>
  ⟨fun r h => by obtain ⟨u,v,z,d,e⟩ := (p m).bounded r h; exact ⟨u,v,z,d,e.trans l⟩,fun u v w f s =>
    (epsilon_jump.normal.strictMono ((p m).closed u v w f s)).trans_eq (bar_fix f (zero_le.trans_lt w))⟩

theorem Hs.nil (h : x ≤ coreBound) : Hs n [] x := fun _ => .empty h

theorem Hs.digit (p : Hs n L1 x) (q : Hs n L2 y) : Hs n (L1++L2) (ω^x+y) := fun m => by
  refine ⟨fun r h => ?_,fun {j a b z t} u v w f s => ?_⟩
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨a,b,z,d,e⟩ := (p m).bounded r h
      exact ⟨a,b,z,d,(e.trans (right_le_opow _ one_lt_omega0)).trans le_self_add⟩
    · obtain ⟨a,b,z,d,e⟩ := (q m).bounded r h
      exact ⟨a,b,z,d,e.trans le_add_self⟩
  · have h1 := (p m).closed u v w f (s.take (by intro e h; simp [h]))
    have h2 := (q m).closed u v w f (s.take (by intro e h; simp [h]))
    have pr := isPrincipal_add_omega0_opow t
    have h3 : (ω:O)^x < ω^t := (opow_lt_opow_iff_right one_lt_omega0).mpr h1
    rw [f.eps] at pr h3
    exact pr h3 h2

/-! ## One step -/

/-- A tape for an epsilon number from C on. -/
structure Rc (n : ℕ) (U : Pat) (x : O) : Prop extends Calc.Base U x where
  rdy : InPlace (ceilingRows epsStep n) (ready U)

theorem Rc.here (p : Rc n U x) : Here (ceilingRows epsStep n) U x := ⟨p.block,p.rdy.trans (ready_initial p.block p.front)⟩

theorem rc_seed : Rc n factorRows coreBound :=
  ⟨(recorded_seed epsilon_jump 0 n).toBase,(recorded_seed epsilon_jump 0 n).readyAt⟩

theorem step_mv (hi : i ≤ n) {r1 r2 : Result} {r3 : Letters} (u : Rc n r1.1 a) (v : Rc n r2.1 b) (hu : Hs n r1.2 a) (hv : Hs n r2.2 b)
    (d : Amount (ceilingRows epsStep n) r3.1 x) (hx : Hs n r3.2 x) (sz : x = 0 ∨ ω ≤ x) (ca : coreBound ≤ a) (cb : coreBound ≤ b)
    (lb : b < sectionAfter (stage εF i) a b x) (lx : x < sectionAfter (stage εF i) a b x) :
    ∃ out, Hits (recordR epsStep i r1 r2 r3) out ∧ Rc n out.1 (sectionAfter (stage εF i) a b x) ∧ Hs n out.2 (sectionAfter (stage εF i) a b x) := by
  have g := epsilon_jump
  have q := support g i
  have h := eb n
  have t := (section_tail q.normal q.eps a b _).mp ⟨x,rfl⟩
  have b0 : 0 < b := gain_pos.trans_le cb
  have m := (((hu i).earlier t.1).merge ((hv i).earlier lb)).merge ((hx i).earlier lx)
  obtain ⟨U,z,k,o,c,e,s⟩ := choose_specR h g u.here v.here (root_spare g hi) ca t.1 m
  have bd := (hu i).bounds g (hv i) (hx i) c s b0
  obtain ⟨Y,r,y⟩ := run_moveR h q u.here v.here o d bd sz (strong.trans_le cb) lb e
  have f : Logged (ceilingRows epsStep n) epsStep εF ⟨i,r1.1,r2.1,Y⟩ a b (sectionAfter (stage εF i) a b x) :=
    ⟨u.here,v.here,y,t.2,b0,t.1,lb⟩
  exact ⟨(Y,_),k.next (r.next (ret_hits _)),⟨y.toBase,y.free.trans (.pre
    (ready_prefix (linked_level u.block v.block q).toSegment y.len) (.refl _))⟩,hu.move hv hx f lx⟩

/-- The largest tape of a log. -/
def topB : List Line → Trial Pat
  | [] => ret factorRows
  | r::rs => (topB rs).thenDo fun X => (lessC X r.body).thenDo fun e => ret (if e then r.body else X)

theorem topB_spec : ∀ {L : List Line}, (∀ r ∈ L, ∃ u v z, Logged (ceilingRows epsStep n) epsStep εF r u v z ∧ z ≤ y) →
    ∃ U z, Hits (topB L) U ∧ Spare (ceilingRows epsStep n) (upgrade epsStep) U z ∧ coreBound ≤ z ∧ ε_ z = z ∧ (z = coreBound ∨ z ≤ y) ∧
      ∀ r ∈ L, ∀ u v w, Logged (ceilingRows epsStep n) epsStep εF r u v w → w ≤ z
  | [],_ => ⟨_,_,ret_hits _,(root_spare epsilon_jump (Nat.zero_le n)).shorten (by
      rw [← lifted_succ]; exact upgrade_large epsStep _),le_rfl,core_fixed,.inl rfl,fun _ h => by cases h⟩
  | r::rs,h => by
    obtain ⟨U,z,k,p,c,f,l,m⟩ := topB_spec (L:=rs) fun e t => h e (List.mem_cons_of_mem _ t)
    obtain ⟨a,b,w,d,e⟩ := h r List.mem_cons_self
    have hU := p.here epsilon_jump.derivative.toSegment
    rcases lt_or_ge z w with q|q
    · refine ⟨r.body,w,k.next ((lessC_yes (eb n) hU (d.here epsilon_jump) q).next (ret_hits _)),d.spare.shorten (upgrade_stage _ _ _ _ _),c.trans q.le,?_,.inr e,?_⟩
      · have s := support epsilon_jump r.idx
        exact point_fix d.pos (strong.trans_le (c.trans q.le)) d.range
      · intro r' t u v w' g
        rcases List.mem_cons.mp t with rfl|t
        · exact (g.unique d).2.2.le
        · exact (m r' t u v w' g).trans q.le
    · refine ⟨U,z,k.next ((lessC_no (eb n) hU (d.here epsilon_jump) q).next (ret_hits _)),p,c,f,l,?_⟩
      intro r' t u v w' g
      rcases List.mem_cons.mp t with rfl|t
      · exact (g.unique d).2.2.le.trans q
      · exact m r' t u v w' g

/-- The tape for ε_x, from the digits of x and a log. -/
def idxR (r : Letters) : Trial Pat := (topB r.2).thenDo fun U => (debitR U r.1).thenDo fun c => spendR epsStep U (c.getD [])

theorem step_ix {r : Letters} (d : Amount (ceilingRows epsStep n) r.1 x) (hx : Hs n r.2 x) (cx : coreBound ≤ x) :
    ∃ Y, Hits (idxR r) Y ∧ Rc n Y (ε_ x) ∧ Hs n r.2 (ε_ x) := by
  obtain ⟨U,z,k,p,c,f,l,m⟩ := topB_spec (hx 0).bounded
  have zx : z ≤ x := l.elim (fun e => e ▸ cx) id
  obtain ⟨Y,w,q⟩ := spend_fixedR (eb n) epsilon_jump.advances epsilon_jump.eps p d f zx fun t lt e =>
    (hx 0).closed le_rfl c lt (bar_of_fix e) fun r' h u v w g _ => m r' h u v w g
  exact ⟨Y,k.next w,⟨q.toBase,q.free.trans (.pre (ready_prefix epsilon_jump.toSegment q.len) (.refl _))⟩,
    hx.eps epsilon_jump.normal.strictMono.le_apply⟩

/-! ## Searches -/

/-- The first answer of `q` at the arguments below the budget. -/
def srch {α : Type} (q : ℕ → Option α) : Trial α := ⟨fun f => (List.range f).findSome? q,fun {n m a} l h => by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [List.range_add,List.findSome?_append,h]; rfl⟩

theorem srch_snd {α : Type} {q : ℕ → Option α} {f : ℕ} {r : α} (h : (srch q).run f = some r) : ∃ m, q m = some r := by
  obtain ⟨m,_,e⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨m,e⟩
theorem srch_hits {α : Type} {q : ℕ → Option α} (h : ∃ m r, q m = some r) : ∃ r, Hits (srch q) r := by
  obtain ⟨m,r,e⟩ := h
  have s : ((List.range (m+1)).findSome? q).isSome = true := List.findSome?_isSome_iff.mpr ⟨m,List.mem_range.mpr (Nat.lt_succ_self m),by rw [e]; rfl⟩
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp s
  exact ⟨v,m+1,hv⟩

abbrev FndW := Pat × List Step × List Step
def fndOk (n : ℕ) (j : CutAddr) (w : FndW) : Bool :=
  w.1.all formOK && (decide (cwalk (family epsStep n) w.2.1 = some (stem ++ initial w.1)) &&
    (decide (nameCut epsStep (n,w.2.2) = some (stem ++ w.1)) && (ord3 (toE (n,w.2.2),j) == 1)))
def decW : ℕ → Option FndW := Encodable.decode
/-- The tape below the root n with a given name. -/
def fnd (n : ℕ) (j : CutAddr) : Trial Pat := srch fun m => (decW m).bind fun w => if fndOk n j w = true then some w.1 else none

theorem fnd_snd {f : ℕ} {j : CutAddr} (d : Nm j x) (h : (fnd n j).run f = some U) : Here (ceilingRows epsStep n) U x := by
  have g := epsilon_jump
  obtain ⟨m,e⟩ := srch_snd h
  obtain ⟨w,_,e⟩ := Option.bind_eq_some_iff.mp e
  split_ifs at e with c
  obtain rfl := Option.some.inj e
  simp only [fndOk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at c
  obtain ⟨c1,c2,c3,c4⟩ := c
  obtain ⟨_,rt,a,ra,da,_⟩ := nameCut_sound g c3
  obtain rfl := eq_of c4 (denotesE_of da) d
  have b : Block w.1 a := ⟨links_iff.mp c1,rt,ra⟩
  exact ⟨b,inplace_complete _ (raw_calls_accessible (eb n).rank) (eb n) (.refl _) b.first.linked (cwalk_reach (rootAt g n).1 c2)⟩

theorem fnd_hits {j : CutAddr} (d : Nm j (ω^x)) (l : (ω:O)^x < ceilingAt (stage εF n)) : ∃ U, Hits (fnd n j) U := by
  have g := epsilon_jump
  obtain ⟨U,b,p⟩ := carries (eb n) l
  obtain ⟨ys,hy⟩ := reach_walk (p.reaches (eb n))
  obtain ⟨ms,_,hm⟩ := atRootR_hits g (T:=epsStep) (n:=n) (X:=U) ⟨b,p⟩
  obtain ⟨_,_,a,ra,da,_⟩ := nameCut_sound g hm
  obtain rfl := hasRankRaw_unique b.rank ra
  refine srch_hits ⟨Encodable.encode ((U,ys.map .call,ms) : FndW),U,?_⟩
  have c : fndOk n j (U,ys.map .call,ms) = true := by
    simp only [fndOk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    exact ⟨links_iff.mpr b.linked,(cwalk_plain _ _).trans hy,hm,eq_self (denotesE_of da) d⟩
  simp only [decW,Encodable.encodek,Option.bind_some,c,if_true]

def decN : ℕ → Option (NONote × ℕ) := Encodable.decode
/-- A name of ε_c for c below ε₀. -/
def lowN (c : Tm) : Trial CutAddr := srch fun m => (decN m).bind fun w => if noteT w.1 = c then nameC w.2 (.low w.1) else none

theorem lowN_snd {c : Tm} {f : ℕ} {j : CutAddr} (h : (lowN c).run f = some j) : Nm j (ε_ c.val) := by
  obtain ⟨m,e⟩ := srch_snd h
  obtain ⟨w,_,e⟩ := Option.bind_eq_some_iff.mp e
  split_ifs at e with q
  have := nameC_sound (D:=.low w.1) trivial e
  rw [← q,(noteT_spec w.1).2]; exact this

theorem lowN_hits {c : Tm} (nf : c.Nf) (l : c.val < ε₀) : ∃ j, Hits (lowN c) j := by
  obtain ⟨N,hN⟩ := nameC_total (D:=.low (toN c)) trivial
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp (hN N le_rfl)
  refine srch_hits ⟨Encodable.encode (toN c,N),j,?_⟩
  have q : noteT (toN c) = c := Tm.inj _ _ (noteT_spec _).1 nf ((noteT_spec _).2.trans (toN_spec nf l))
  simp only [decN,Encodable.encodek,Option.bind_some,q,if_true]
  exact hj

/-- The name of a tape at the root n. -/
def nmT (n : ℕ) (Y : Pat) : Trial CutAddr := (atRootR epsStep n Y).thenDo fun ms => ret (toE (n,ms))
theorem nmT_hits (h : Here (ceilingRows epsStep n) Y x) : ∃ j, Hits (nmT n Y) j ∧ Nm j x := by
  obtain ⟨ms,k,hm⟩ := atRootR_hits epsilon_jump h
  obtain ⟨_,_,a,ra,da,_⟩ := nameCut_sound epsilon_jump hm
  obtain rfl := hasRankRaw_unique h.block.rank ra
  exact ⟨_,k.next (ret_hits _),denotesE_of da⟩

/-! ## The writer for terms -/

abbrev Ra := Result × CutAddr
abbrev Rt := Letters × CutAddr

def mvR (n i : ℕ) (u v : Ra) (r : Rt) : Trial Ra :=
  if i ≤ n then (recordR epsStep i u.1 v.1 r.1).thenDo fun out => (nmT n out.1).thenDo fun j => ret (out,j) else fail _
def ixR (n : ℕ) (c : Tm) (r : Rt) : Trial Ra :=
  if small c = true then (lowN c).thenDo fun j => ret (([],[]),j)
  else (idxR r.1).thenDo fun Y => (nmT n Y).thenDo fun j => ret ((Y,r.1.2),j)
def adD (s : CutAddr × CutAddr → CutAddr) (n : ℕ) (L : List Line) (j : CutAddr) (y : Rt) : Trial Rt :=
  (fnd n j).thenDo fun X => ret ((X::y.1.1,L++y.1.2),s (j,y.2))

section
variable (P : CutAddr → CutAddr) (s : CutAddr × CutAddr → CutAddr) (o c0 : CutAddr)
mutual
/-- A tape, a log and a name for an epsilon number. -/
def nA (n : ℕ) : At → Trial Ra
  | .sd => ret ((factorRows,[]),c0)
  | .ix c => (nT n c).thenDo fun r => ixR n c r
  | .mv i p q c => (nA n p).thenDo fun u => (nA n q).thenDo fun v => (nT n c).thenDo fun r => mvR n i u v r
/-- The digits, a log and a name for the value of a term. -/
def nT (n : ℕ) : Tm → Trial Rt
  | .z => ret (([],[]),o)
  | .pw e r => (nT n e).thenDo fun x => (nT n r).thenDo fun y => adD s n x.1.2 (P x.2) y
  | .at a r => (nA n a).thenDo fun u => (nT n r).thenDo fun y => adD s n u.1.2 u.2 y
end
end

/-- What the writer returns for an epsilon number … -/
structure GA (n : ℕ) (r : Ra) (x : O) : Prop where
  nm : Nm r.2 x
  tp : coreBound ≤ x → Rc n r.1.1 x
  hs : Hs n r.1.2 x
/-- … and for a sum. -/
structure GT (n : ℕ) (r : Rt) (x : O) : Prop where
  nm : Nm r.2 x
  dg : Amount (ceilingRows epsStep n) r.1.1 x
  hs : Hs n r.1.2 x

/-- Every answer is good. -/
def Snd {α : Type} (p : Trial α) (G : α → Prop) : Prop := ∀ f r, p.run f = some r → G r
theorem Snd.bind {α β : Type} {p : Trial α} {q : α → Trial β} {G : α → Prop} {K : β → Prop} (h : Snd p G) (k : ∀ a, G a → Snd (q a) K) : Snd (p.thenDo q) K := by
  intro f r e
  obtain ⟨a,e1,e2⟩ := Option.bind_eq_some_iff.mp e
  exact k a (h f a e1) f r e2
theorem Snd.of_hits {α : Type} {p : Trial α} {G : α → Prop} (h : ∃ a, Hits p a ∧ G a) : Snd p G := fun f r e => by
  obtain ⟨a,b,c⟩ := h
  exact trial_value b e ▸ c
theorem snd_ret {α : Type} {a : α} {G : α → Prop} (h : G a) : Snd (ret a) G := .of_hits ⟨a,ret_hits a,h⟩
/-- There is an answer, and every answer is good. -/
theorem hits_bind {α β : Type} {p : Trial α} {q : α → Trial β} {G : α → Prop} (h : ∃ a, Hits p a) (s : Snd p G) (k : ∀ a, G a → ∃ b, Hits (q a) b) :
    ∃ b, Hits (p.thenDo q) b := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨f,e⟩ := id ha
  obtain ⟨b,hb⟩ := k a (s f a e)
  exact ⟨b,ha.next hb⟩

theorem mvR_good {u v : Ra} {r : Rt} (hu : GA n u a) (hv : GA n v b) (hr : GT n r x) (sz : x = 0 ∨ ω ≤ x) (ca : coreBound ≤ a) (cb : coreBound ≤ b)
    (lb : b < sectionAfter (stage εF i) a b x) (lx : x < sectionAfter (stage εF i) a b x) (hi : i ≤ n) :
    ∃ w, Hits (mvR n i u v r) w ∧ GA n w (sectionAfter (stage εF i) a b x) := by
  obtain ⟨out,h1,h2,h3⟩ := step_mv hi (hu.tp ca) (hv.tp cb) hu.hs hv.hs hr.dg hr.hs sz ca cb lb lx
  obtain ⟨j,h4,h5⟩ := nmT_hits h2.here
  have k : Hits (mvR n i u v r) (out,j) := by
    rw [mvR,if_pos hi]
    exact h1.next (h4.next (ret_hits _))
  exact ⟨(out,j),k,⟨h5,fun _ => h2,h3⟩⟩

theorem ixR_good {c : Tm} {r : Rt} (nf : c.Nf) (hr : GT n r c.val) (l : c.val < ε₀ ∨ coreBound ≤ c.val) :
    ∃ w, Hits (ixR n c r) w ∧ GA n w (ε_ c.val) := by
  by_cases k : small c = true
  · obtain ⟨j,hj⟩ := lowN_hits nf ((small_iff nf).mp k)
    obtain ⟨f,e⟩ := id hj
    have lt : ε_ c.val < coreBound := by
      rw [← core_fixed]; exact epsilon_jump.normal.strictMono (((small_iff nf).mp k).trans_le e0_core)
    have q : Hits (ixR n c r) (([],[]),j) := by
      rw [ixR,if_pos k]
      exact hj.next (ret_hits _)
    exact ⟨_,q,⟨lowN_snd e,fun h => absurd lt h.not_gt,.nil lt.le⟩⟩
  · have cc := l.resolve_left fun h => k ((small_iff nf).mpr h)
    obtain ⟨Y,h1,h2,h3⟩ := step_ix hr.dg hr.hs cc
    obtain ⟨j,h4,h5⟩ := nmT_hits h2.here
    have q : Hits (ixR n c r) ((Y,r.1.2),j) := by
      rw [ixR,if_neg k]
      exact h1.next (h4.next (ret_hits _))
    exact ⟨_,q,⟨h5,fun _ => h2,h3⟩⟩

section
variable {P : CutAddr → CutAddr} {s : CutAddr × CutAddr → CutAddr} {o c0 : CutAddr}

theorem adD_snd (hs : ∀ i j x y, Nm i x → Nm j y → Nm (s (i,j)) (x+y)) {j : CutAddr} {r : Rt} (d : Nm j (ω^x)) (hL : Hs n L x) (hr : GT n r y) (l : y < (ω:O)^(x+1)) :
    Snd (adD s n L j r) fun w => GT n w (ω^x+y) := by
  refine Snd.bind (G:=fun U => Here (ceilingRows epsStep n) U (ω^x)) (fun f U e => fnd_snd d e) fun U hU => snd_ret ⟨hs _ _ _ _ d hr.nm,.cons hU hr.dg ?_,hL.digit hr.hs⟩
  rw [← opow_add_one]
  exact isPrincipal_add_omega0_opow (x+1) ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one x)) l

theorem adD_hits {j : CutAddr} {r : Rt} (d : Nm j (ω^x)) (l : (ω:O)^x < ceilingAt (stage εF n)) : ∃ w, Hits (adD s n L j r) w := by
  obtain ⟨U,h⟩ := fnd_hits d l
  exact ⟨_,h.next (ret_hits _)⟩

mutual
/-- The terms that the writer can follow. -/
def Gd : At → Prop
  | .sd => True
  | .ix c => GdT c ∧ (c.val < ε₀ ∨ coreBound ≤ c.val)
  | .mv _ p q c => Gd p ∧ Gd q ∧ GdT c ∧ coreBound ≤ q.val ∧ (c.val = 0 ∨ ω ≤ c.val)
def GdT : Tm → Prop
  | .z => True
  | .pw e r => GdT e ∧ GdT r
  | .at a r => Gd a ∧ GdT r
end

theorem ceil_low (l : x < ceilingAt (stage εF n)) : x < height εF := l.trans_le (Ordinal.le_iSup (fun n => ceilingAt (stage εF n)) n)

mutual
theorem nA_spec (hP : ∀ i x, Nm i x → ω^x < height εF → Nm (P i) (ω^x)) (hs : ∀ i j x y, Nm i x → Nm j y → Nm (s (i,j)) (x+y)) (ho : Nm o 0) (hc : Nm c0 coreBound) :
    ∀ a : At, a.Nf → Gd a → (∀ n, a.val < height εF → Snd (nA P s o c0 n a) fun r => GA n r a.val) ∧
      ∃ N, ∀ n, N ≤ n → a.val < ceilingAt (stage εF n) → ∃ r, Hits (nA P s o c0 n a) r
  | .sd,_,_ => ⟨fun n _ => by rw [nA,At.val]; exact snd_ret ⟨hc,fun _ => rc_seed,.nil le_rfl⟩,0,fun n _ _ => by rw [nA]; exact ⟨_,ret_hits _⟩⟩
  | .ix c,nf,gd => by
    obtain ⟨h1,N,h2⟩ := nT_spec hP hs ho hc c nf.1 gd.1
    have le : c.val ≤ ε_ c.val := epsilon_jump.normal.strictMono.le_apply
    rw [At.ix_fix]
    refine ⟨fun n l => ?_,N,fun n hn l => ?_⟩
    · rw [nA]; exact (h1 n (le.trans_lt l)).bind fun r hr => .of_hits (ixR_good nf.1 hr gd.2)
    · rw [nA]; exact hits_bind (h2 n hn (le.trans_lt l)) (h1 n (le.trans_lt (ceil_low l))) fun r hr => (ixR_good nf.1 hr gd.2).imp fun _ h => h.1
  | .mv i p q c,nf,gd => by
    obtain ⟨n1,n2,n3,cp,l1,l2⟩ := nf
    obtain ⟨g1,g2,g3,cq,sz⟩ := gd
    obtain ⟨p1,Np,p2⟩ := nA_spec hP hs ho hc p n1 g1
    obtain ⟨q1,Nq,q2⟩ := nA_spec hP hs ho hc q n2 g2
    obtain ⟨c1,Nc,c2⟩ := nT_spec hP hs ho hc c n3 g3
    have lp := At.mv_gt i p q c
    rw [At.val] at lp ⊢
    refine ⟨fun n l => ?_,max i (max Np (max Nq Nc)),fun n hn l => ?_⟩
    · rw [nA]
      refine (p1 n (lp.trans l)).bind fun u hu => (q1 n (l1.trans l)).bind fun v hv => (c1 n (l2.trans l)).bind fun r hr => ?_
      by_cases hi : i ≤ n
      · exact .of_hits (mvR_good hu hv hr sz cp cq l1 l2 hi)
      · intro f r e; rw [mvR,if_neg hi] at e; cases e
    · rw [nA]
      simp only [max_le_iff] at hn
      exact hits_bind (p2 n hn.2.1 (lp.trans l)) (p1 n (lp.trans (ceil_low l))) fun u hu => hits_bind (q2 n hn.2.2.1 (l1.trans l)) (q1 n (l1.trans (ceil_low l))) fun v hv =>
        hits_bind (c2 n hn.2.2.2 (l2.trans l)) (c1 n (l2.trans (ceil_low l))) fun r hr => (mvR_good hu hv hr sz cp cq l1 l2 hn.1).imp fun _ h => h.1
theorem nT_spec (hP : ∀ i x, Nm i x → ω^x < height εF → Nm (P i) (ω^x)) (hs : ∀ i j x y, Nm i x → Nm j y → Nm (s (i,j)) (x+y)) (ho : Nm o 0) (hc : Nm c0 coreBound) :
    ∀ t : Tm, t.Nf → GdT t → (∀ n, t.val < height εF → Snd (nT P s o c0 n t) fun r => GT n r t.val) ∧
      ∃ N, ∀ n, N ≤ n → t.val < ceilingAt (stage εF n) → ∃ r, Hits (nT P s o c0 n t) r
  | .z,_,_ => ⟨fun n _ => by rw [nT,Tm.val]; exact snd_ret ⟨ho,.nil,.nil zero_le⟩,0,fun n _ _ => by rw [nT]; exact ⟨_,ret_hits _⟩⟩
  | .pw e r,nf,gd => by
    obtain ⟨n1,n2,l1,_⟩ := nf
    obtain ⟨p1,Np,p2⟩ := nT_spec hP hs ho hc e n1 gd.1
    obtain ⟨q1,Nq,q2⟩ := nT_spec hP hs ho hc r n2 gd.2
    have k1 : (ω:O)^e.val ≤ (Tm.pw e r).val := by rw [Tm.val]; exact le_self_add
    have k2 : e.val ≤ (Tm.pw e r).val := (right_le_opow _ one_lt_omega0).trans k1
    have k3 : r.val ≤ (Tm.pw e r).val := by rw [Tm.val]; exact le_add_self
    refine ⟨fun n l => ?_,max Np Nq,fun n hn l => ?_⟩
    · rw [nT]
      refine (p1 n (k2.trans_lt l)).bind fun u hu => (q1 n (k3.trans_lt l)).bind fun v hv => ?_
      rw [Tm.val]
      exact adD_snd hs (hP _ _ hu.nm (k1.trans_lt l)) hu.hs hv l1
    · rw [nT]
      simp only [max_le_iff] at hn
      exact hits_bind (p2 n hn.1 (k2.trans_lt l)) (p1 n (k2.trans_lt (ceil_low l))) fun u hu => hits_bind (q2 n hn.2 (k3.trans_lt l)) (q1 n (k3.trans_lt (ceil_low l))) fun v hv =>
        adD_hits (hP _ _ hu.nm (k1.trans_lt (ceil_low l))) (k1.trans_lt l)
  | .at a r,nf,gd => by
    obtain ⟨n1,n2,l1⟩ := nf
    obtain ⟨p1,Np,p2⟩ := nA_spec hP hs ho hc a n1 gd.1
    obtain ⟨q1,Nq,q2⟩ := nT_spec hP hs ho hc r n2 gd.2
    have k2 : a.val ≤ (Tm.at a r).val := by rw [Tm.val]; exact le_self_add
    have k3 : r.val ≤ (Tm.at a r).val := by rw [Tm.val]; exact le_add_self
    refine ⟨fun n l => ?_,max Np Nq,fun n hn l => ?_⟩
    · rw [nT]
      refine (p1 n (k2.trans_lt l)).bind fun u hu => (q1 n (k3.trans_lt l)).bind fun v hv => ?_
      rw [Tm.val]
      have := adD_snd (x:=a.val) (j:=u.2) (L:=u.1.2) hs (by rw [a.val_eps]; exact hu.nm) hu.hs hv l1
      rwa [a.val_eps] at this
    · rw [nT]
      simp only [max_le_iff] at hn
      exact hits_bind (p2 n hn.1 (k2.trans_lt l)) (p1 n (k2.trans_lt (ceil_low l))) fun u hu => hits_bind (q2 n hn.2 (k3.trans_lt l)) (q1 n (k3.trans_lt (ceil_low l))) fun v hv =>
        adD_hits (x:=a.val) (by rw [a.val_eps]; exact hu.nm) (by rw [a.val_eps]; exact k2.trans_lt l)
end
end

/-! ## Every term of a wide block is one that the writer can follow -/

mutual
theorem gd_att : ∀ {a : At}, a.Nf → attA a = true → Gd a
  | .sd,_,_ => by rw [Gd]; trivial
  | .ix c,nf,h => by
    rw [attA] at h
    rw [Gd]; exact gd_dig nf.1 h
  | .mv i p q c,nf,h => by
    obtain ⟨n1,n2,n3,_,_,_⟩ := nf
    simp only [attA,Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4,h5⟩ := h
    rw [Gd]
    refine ⟨gd_att n1 h1,gd_att n2 h2,(gd_dig n3 h4).1,by simpa only [vat] using (large_iff (nf_atom n2)).mp h3,?_⟩
    split_ifs at h5 with e
    · exact .inl (by rw [e,vz])
    · rw [bne_iff_ne,ne_eq,cmpT_lt n3 om_spec.1,om_spec.2,not_lt] at h5; exact .inr h5
theorem gd_attT : ∀ {t : Tm}, t.Nf → attT t = true → GdT t
  | .z,_,_ => by rw [GdT]; trivial
  | .pw e r,nf,h => by
    simp only [attT,Bool.and_eq_true] at h
    rw [GdT]; exact ⟨gd_attT nf.1 h.1,gd_attT nf.2.1 h.2⟩
  | .at a r,nf,h => by
    simp only [attT,Bool.and_eq_true] at h
    rw [GdT]; exact ⟨gd_att nf.1 h.1,gd_attT nf.2.1 h.2⟩
theorem gd_dig : ∀ {t : Tm}, t.Nf → digT t = true → GdT t ∧ (t.val < ε₀ ∨ coreBound ≤ t.val)
  | .z,_,_ => by rw [GdT,vz]; exact ⟨trivial,.inl (epsilon_pos _)⟩
  | .pw e r,nf,h => by
    simp only [digT,Bool.and_eq_true,Bool.or_eq_true] at h
    obtain ⟨⟨h1,h2⟩,h3⟩ := h
    rw [GdT,Tm.val]
    refine ⟨⟨gd_attT nf.1 h1,(gd_dig nf.2.1 h3).1⟩,h2.imp (fun k => ?_) fun k => ((large_iff nf.1).mp k).trans ((right_le_opow _ one_lt_omega0).trans le_self_add)⟩
    have k := (small_iff nf.1).mp k
    have p : ∀ {x : O}, x < ε₀ → (ω:O)^x < ε₀ := fun {x} l => by
      conv_rhs => rw [← omega0_opow_epsilon 0]
      exact (opow_lt_opow_iff_right one_lt_omega0).mpr l
    have pr := isPrincipal_add_omega0_opow (ε₀:O)
    rw [omega0_opow_epsilon] at pr
    refine pr (p k) (nf.2.2.1.trans ?_)
    rw [opow_add_one]
    have := isPrincipal_mul_omega0_opow_opow (ε₀:O)
    rw [omega0_opow_epsilon,omega0_opow_epsilon] at this
    exact this (p k) (omega0_lt_epsilon _)
  | .at a r,nf,h => by
    simp only [digT,Bool.and_eq_true] at h
    obtain ⟨⟨h1,h2⟩,h3⟩ := h
    rw [GdT,Tm.val]
    exact ⟨⟨gd_att nf.1 h1,(gd_dig nf.2.1 h3).1⟩,.inr ((show coreBound ≤ a.val by simpa only [vat] using (large_iff (nf_atom nf.1)).mp h2).trans le_self_add)⟩
end

/-! ## The programs are computable -/

section
variable {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}
open Comp
@[rcomp] theorem c_ord3 : Computable fun p : CutAddr × CutAddr => @ord3 p := ord3_computable
@[rcomp] theorem c_decW : Computable fun p : ℕ => @decW p := Computable.decode
@[rcomp] theorem c_decN : Computable fun p : ℕ => @decN p := Computable.decode
@[rcomp] theorem c_fndOk : Computable fun p : ℕ × CutAddr × FndW => @fndOk p.1 p.2.1 p.2.2 := by comp
@[rcomb] theorem r_fnd {a0 : γ → ℕ} {a1 : γ → CutAddr} {n : γ → ℕ} (h0 : RC F I R a0) (h1 : RC F I R a1) (hn : RC F I R n) : RC F I R fun c => (@fnd (a0 c) (a1 c)).run (n c) := by rel
@[rcomb] theorem r_lowN {a0 : γ → Tm} {n : γ → ℕ} (h0 : RC F I R a0) (hn : RC F I R n) : RC F I R fun c => (@lowN (a0 c)).run (n c) := by rel
@[rcomb] theorem r_topB {a0 : γ → List Line} {n : γ → ℕ} (h0 : RC F I R a0) (hn : RC F I R n) : RC F I R fun c => (@topB (a0 c)).run (n c) := by
  have k : RC F (fun p : γ × (List Line × ℕ) => I p.1) (fun p => R p.1) fun p => (@topB p.2.1).run p.2.2 := by rel_rec fun p => p.2.1.length
  exact k.sub (RC.id.pair (h0.pair hn)) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_idxR {a0 : γ → Letters} {n : γ → ℕ} (h0 : RC F I R a0) (hn : RC F I R n) : RC F I R fun c => (@idxR (a0 c)).run (n c) := by rel
@[rcomb] theorem r_nmT {a0 : γ → ℕ} {a1 : γ → Pat} {n : γ → ℕ} (h0 : RC F I R a0) (h1 : RC F I R a1) (hn : RC F I R n) : RC F I R fun c => (@nmT (a0 c) (a1 c)).run (n c) := by rel
@[rcomb] theorem r_mvR {a0 : γ → ℕ} {a1 : γ → ℕ} {a2 : γ → Ra} {a3 : γ → Ra} {a4 : γ → Rt} {n : γ → ℕ} (h0 : RC F I R a0) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (hn : RC F I R n) :
    RC F I R fun c => (@mvR (a0 c) (a1 c) (a2 c) (a3 c) (a4 c)).run (n c) := by rel
@[rcomb] theorem r_ixR {a0 : γ → ℕ} {a1 : γ → Tm} {a2 : γ → Rt} {n : γ → ℕ} (h0 : RC F I R a0) (h1 : RC F I R a1) (h2 : RC F I R a2) (hn : RC F I R n) : RC F I R fun c => (@ixR (a0 c) (a1 c) (a2 c)).run (n c) := by rel
@[rcomb] theorem r_adD {f0 : γ → CutAddr × CutAddr → CutAddr} {a1 : γ → ℕ} {a2 : γ → List Line} {a3 : γ → CutAddr} {a4 : γ → Rt} {n : γ → ℕ}
    (h0 : RC F (fun p : γ × (CutAddr × CutAddr) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (hn : RC F I R n) :
    RC F I R fun c => (@adD (f0 c) (a1 c) (a2 c) (a3 c) (a4 c)).run (n c) := by rel
theorem m_nA {f0 : γ → CutAddr → CutAddr} {f1 : γ → CutAddr × CutAddr → CutAddr} {a2 a3 : γ → CutAddr} (h0 : RC F (fun p : γ × CutAddr => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2)
    (h1 : RC F (fun p : γ × (CutAddr × CutAddr) => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) :
    (RC F (fun p : γ × (ℕ × At × ℕ) => I p.1) (fun p => R p.1) fun p => (@nA (f0 p.1) (f1 p.1) (a2 p.1) (a3 p.1) p.2.1 p.2.2.1).run p.2.2.2) ∧
    (RC F (fun p : γ × (ℕ × Tm × ℕ) => I p.1) (fun p => R p.1) fun p => (@nT (f0 p.1) (f1 p.1) (a2 p.1) (a3 p.1) p.2.1 p.2.2.1).run p.2.2.2) :=
  fix_two (fun p => tsz p.2.2.1) (fun p => tsz p.2.2.1) (by rel_mut) (by rel_mut)
theorem c_nT {P : CutAddr → CutAddr} {s : CutAddr × CutAddr → CutAddr} (hP : Computable P) (hs : Computable s) (o c0 : CutAddr) :
    Computable fun p : ℕ × Tm × ℕ => (nT P s o c0 p.1 p.2.1).run p.2.2 :=
  RC.plain ((m_nA (γ:=Unit) (F:=fun _ : Unit => ()) (I:=fun _ => True) (R:=fun _ _ => True) (f0:=fun _ => P) (f1:=fun _ => s) (a2:=fun _ => o) (a3:=fun _ => c0)
    (.of_computable (hP.comp .snd)) (.of_computable (hs.comp .snd)) (.const o) (.const c0)).2.sub ((RC.const ()).pair RC.id) (fun _ _ => trivial) fun _ _ _ _ => trivial)
end

/-! ## Names for the wide blocks -/

theorem core_low : coreBound < height εF := by
  have h := (recorded_seed epsilon_jump 0 0 (T:=epsStep)).here
  obtain ⟨j,_,d⟩ := nmT_hits h
  exact low d

/-- Some program finds a name for the value of a term, if names of ω^x can be computed from names of x. -/
theorem term_program {P : CutAddr → CutAddr} (cP : Computable P) (hP : ∀ i x, Nm i x → ω^x < height εF → Nm (P i) (ω^x)) :
    ∃ G : ℕ × Tm → Option CutAddr, Computable G ∧ ∀ t : Tm, t.Nf → GdT t → t.val < height εF → (∀ k j, G (k,t) = some j → Nm j t.val) ∧ ∃ k, (G (k,t)).isSome = true := by
  obtain ⟨s,cs,hs⟩ := sum_program
  obtain ⟨o,ho⟩ := zero_name
  obtain ⟨c0,hc⟩ := ex_name core_low
  obtain ⟨G,cG,hG⟩ : ∃ G : ℕ × Tm × ℕ → Option Rt, Computable G ∧ ∀ n t f, G (n,t,f) = (nT P s o c0 n t).run f := ⟨_,c_nT cP cs o c0,fun _ _ _ => rfl⟩
  refine ⟨fun p => (G (p.1.unpair.1,p.2,p.1.unpair.2)).map Prod.snd,?_,fun t nf gd tl => ?_⟩
  · have u : Computable fun p : ℕ × Tm => p.1.unpair := Computable.unpair.comp .fst
    exact Computable.option_map (cG.comp ((Computable.fst.comp u).pair (Computable.snd.pair (Computable.snd.comp u)))) (Computable.snd.comp .snd)
  obtain ⟨h1,N,h2⟩ := nT_spec hP hs ho hc t nf gd
  obtain ⟨n0,hn0⟩ := Ordinal.lt_iSup_iff.mp tl
  constructor
  · intro k j e
    obtain ⟨r,e1,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [hG] at e1
    exact (h1 _ tl _ _ e1).nm
  · obtain ⟨v,f,hv⟩ := h2 (max N n0) (le_max_left _ _) (hn0.trans_le ((ceiling_strict epsilon_jump).monotone (le_max_right _ _)))
    refine ⟨Nat.pair (max N n0) f,?_⟩
    simp only [Nat.unpair_pair,hG,hv]; rfl

/-- **Names for the tapes over a wide block, from the power ω^x on names alone.** -/
theorem namesWide_of_pow {P : CutAddr → CutAddr} (cP : Computable P) (hP : ∀ i x, Nm i x → ω^x < height εF → Nm (P i) (ω^x)) : NamesWide := by
  obtain ⟨G,cG,hG⟩ := term_program cP hP
  have cR : Computable fun V : Pat => rdF (V.drop 3) := Comp.exponent_computable.comp (show Computable fun V : Pat => V.drop 3 by comp)
  have hR : ∀ U t, rdF U = some t → t.Nf ∧ GdT t ∧ Block U (ω^t.val) := fun U t e => by
    obtain ⟨B,rfl,hB⟩ := rdF_iff.mp e
    obtain ⟨nf,b⟩ := B.reads hB
    exact ⟨nf,gd_attT nf (B.att hB),b⟩
  have hW : ∀ U, WideT U → ∃ t, rdF U = some t := fun U u => Option.isSome_iff_exists.mp (wideT_rdF.mpr u)
  generalize rdF = rd at cR hR hW
  have cq : Computable₂ fun (k : ℕ) (V : Pat) => (rd (V.drop 3)).bind fun t => (G (k,t)).map fun j => P j :=
    Computable.option_bind (cR.comp .snd) (Computable.option_map (cG.comp ((Computable.fst.comp .fst).pair .snd)) (cP.comp .snd))
  refine names_iff.mpr ⟨_,cq,?_⟩
  rintro V x ⟨U,rfl,hU⟩ _ r l
  obtain ⟨t,ht⟩ := hW U hU
  obtain ⟨nf,gd,b⟩ := hR U t ht
  obtain rfl := hasRankRaw_unique b.rank r
  have dr : (stem ++ U).drop 3 = U := rfl
  obtain ⟨h1,k,h2⟩ := hG t nf gd ((right_le_opow _ one_lt_omega0).trans_lt l)
  obtain ⟨j,hj,k',e⟩ := run_spec (p:=fun (k : ℕ) (V : Pat) => (rd (V.drop 3)).bind fun t => (G (k,t)).map fun j => P j) (a:=stem ++ U)
    ⟨k,by rw [dr,ht,Option.bind_some,Option.isSome_map]; exact h2⟩
  refine ⟨j,hj,?_⟩
  rw [dr,ht,Option.bind_some] at e
  obtain ⟨j',e1,rfl⟩ := Option.map_eq_some_iff.mp e
  exact hP _ _ (h1 _ _ e1) l

/-- **`NamesC` gives names for the tapes over a wide block.** -/
theorem namesWide_of_namesC (h : NamesC) : NamesWide := by
  obtain ⟨_,pw,_,cpw,_,hpw⟩ := mul_pow_of_namesC h
  obtain ⟨w,hw⟩ := ex_name om_low
  exact namesWide_of_pow (P:=fun i => pw (w,i)) (cpw.comp ((Computable.const w).pair .id)) fun i x d _ => hpw w i ω x hw d

/-- **Names for `OrdC` give names for `OrdA`.** -/
theorem namesA_of_namesC (h : NamesC) : NamesA := namesA_iff.mpr ⟨h,namesWide_of_namesC h⟩
/-- **The questions for `OrdA` and `OrdC` are one question.** -/
theorem namesA_iff_namesC : NamesA ↔ NamesC := ⟨namesA_namesC,namesA_of_namesC⟩
/-- What would settle `NamesC` on the way with tables settles `NamesA` too: a computable table of allowed blocks for the epsilon numbers from ζ_ω on and below C. -/
theorem namesA_of_zetaOm_gap (h : ∃ B : ℕ → Pat, Computable B ∧ Compose.AtomsOk epsStep B ∧ ∀ a, deriv εF ω ≤ ε_ a → ε_ a < coreBound → ∃ k, Block (B k) (ε_ a)) : NamesA :=
  namesA_of_namesC (Compose.EpsZeta.namesC_of_zetaOm_gap h)

end LogicUnity.CrossRepo.RoadCrossRoot.CtoA
end

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.CtoA.namesA_iff_namesC
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.CtoA.term_program
