import LogicUnity.CrossRepo.RoadCrossRootDigitsHalt
import LogicUnity.CrossRepo.RoadCrossRootTimesOmega

/-!
# CROSS-ROOT: arithmetic on walk names from their digits, and names from decidable cuts

* `timesOmegaR`, `addR`, `backR`: right multiplication by omega, addition, and undoing one unary
  call. Each is sound for every fuel and settles on every name (`timesOmegaR_settles`,
  `addR_settles`, `backR_settles`). No scan over tape codes.
* `nameOfCut_settles`: every ordinal below the height whose cut in the names is decided gets a
  name, computed from the cut alone.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open RawFrozenSuffixCopy RawTransientClosure RawReplicaSweep
open LogicUnity.Lanes.AstraA6.BlockAmplification RawIsolatedProduct
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P Q U V W X D B : Pat} {a b c v x y : O}
variable {n : ℕ} {ss : List Step} {pre ds : Digits} {lt : List Step → Bool} {s t : DState}


variable {i j k : CutAddr} {fuel N m : ℕ} {ds₁ ds₂ : Digits}

/-- A budgeted program is *settled* at `r` if all large budgets give `r`. -/
def Settles {α : Type} (p : ℕ → Option α) (r : α) : Prop := ∃ N, ∀ f, N ≤ f → p f = some r

theorem Settles.bind {α β : Type} {p : ℕ → Option α} {q : ℕ → α → Option β} {r : α} {z : β}
    (h : Settles p r) (k : Settles (fun f => q f r) z) :
    Settles (fun f => (p f).bind (q f)) z := by
  obtain ⟨N,a⟩ := h
  obtain ⟨M,b⟩ := k
  exact ⟨max N M,fun f l => by
    show (p f).bind (q f) = _
    rw [a f (by omega)]; exact b f (by omega)⟩

theorem Settles.pure {α : Type} (r : α) : Settles (fun _ => some r) r := ⟨0,fun _ _ => rfl⟩

/-! ## Endpoint names -/

theorem endpointE_settles (g : Jumps T F) (r : Reaches (family T n) P) (h : HasRankRaw P x) :
    ∃ i, Settles (fun f => endpointE T f P) i ∧ denotesE T i x := by
  have R := (rootAt g (rootFor T P)).1
  obtain ⟨_,rx⟩ := R.ranked
  obtain ⟨f,ms,hm⟩ := navT_complete (raw_calls_accessible rx).transGen R
    (cone_any g r (rootFor_long g P))
  have e : ∀ f', f ≤ f' → endpointE T f' P = some (rootFor T P,ms) := fun f' l => by
    rw [endpointE,navT_mono l hm]; rfl
  refine ⟨_,⟨f,e⟩,P,?_,h⟩
  exact (endpointE_sound g (e f le_rfl)).1

theorem endpointE_rank (g : Jumps T F) (e : endpointE T fuel P = some i) (h : HasRankRaw P x) :
    denotesE T i x := by
  obtain ⟨_,_,y,r,d⟩ := endpointE_sound g e
  exact hasRankRaw_unique r h ▸ d

theorem stem_root (T : ℕ → Pat) (n : ℕ) : Reaches (family T n) (stem++ceilingRows T n) := by
  have : family T n = stem++ceilingRows T n := rfl
  rw [this]; exact .refl _

/-! ## Multiplication by omega on the right -/

def timesOmegaR (T : ℕ → Pat) (fuel : ℕ) (i : CutAddr) : Option CutAddr :=
  (digitsOf T (i.1+1) fuel i).bind fun r =>
    match r.1 with
    | [] => some i
    | (X,_)::_ => endpointE T fuel (stem++initial X)

theorem omega_value {X : Pat} {k : ℕ} (d : Fits B ((X,k)::ds) x) (p : 0 < k) :
    HasRankRaw (stem++initial X) (x*ω) := by
  cases d with
  | cons v t r => rw [piece_omega v r k p]; exact v.first.rank

/-- **Soundness.** -/
theorem timesOmegaR_sound (g : Jumps T F) (d : denotesE T i x)
    (h : timesOmegaR T fuel i = some j) : denotesE T j (x*ω) := by
  obtain ⟨⟨ds,w⟩,e,q⟩ := Option.bind_eq_some_iff.mp h
  have f := digitsOf_sound g d (below_root g d (Nat.lt_succ_self _)) e
  cases ds with
  | nil =>
    obtain rfl := Option.some.inj q
    have z : x = 0 := by have := f.fits; cases this; rfl
    subst z
    rwa [zero_mul]
  | cons p ds => exact endpointE_rank g q (omega_value f.fits (f.pos p List.mem_cons_self))

/-- **Halting on every name.** -/
theorem timesOmegaR_settles (g : Jumps T F) (d : denotesE T i x) :
    ∃ j, Settles (fun f => timesOmegaR T f i) j ∧ denotesE T j (x*ω) := by
  have l := below_root g d (Nat.lt_succ_self _)
  obtain ⟨N,⟨ds,w⟩,h⟩ := digitsOf_halts g d l
  have f := digitsOf_sound g d l (h N le_rfl)
  have S : Settles (fun f => digitsOf T (i.1+1) f i) (ds,w) := ⟨N,h⟩
  suffices ∃ j, Settles (fun f => timesOmegaR T f i) j by
    obtain ⟨j,M,e⟩ := this
    exact ⟨j,⟨M,e⟩,timesOmegaR_sound g d (e M le_rfl)⟩
  cases ds with
  | nil => exact ⟨i,S.bind (.pure i)⟩
  | cons p ds =>
    have v := omega_value f.fits (f.pos p List.mem_cons_self)
    have re : Reaches (family T (i.1+1)) (stem++initial p.1) := by
      have := f.fits
      cases this with
      | cons _ t _ => exact (stem_root T _).trans (t.reaches (ceiling_block (support g _)))
    obtain ⟨j,s,_⟩ := endpointE_settles g re v
    exact ⟨j,S.bind s⟩

/-! ## Addition -/

/-- Is the rank of the first block below that of the second. -/
def lessB (T : ℕ → Pat) (fuel : ℕ) (X Y : Pat) : Option Bool :=
  (endpointE T fuel (stem++X)).bind fun i =>
    (endpointE T fuel (stem++Y)).bind fun j => some (ltE T i j)

theorem lessB_sound (g : Jumps T F) (p : Block X a) (q : Block Y b) {o : Bool}
    (h : lessB T fuel X Y = some o) : o = true ↔ a < b := by
  obtain ⟨i,e,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j,e',h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  exact comparisonE g (endpointE_rank g e p.rank) (endpointE_rank g e' q.rank)

theorem lessB_settles (g : Jumps T F) (p : Block X a) (q : Block Y b)
    (r : Reaches (family T n) (stem++X)) (s : Reaches (family T n) (stem++Y)) :
    ∃ o, Settles (fun f => lessB T f X Y) o := by
  obtain ⟨i,si,_⟩ := endpointE_settles g r p.rank
  obtain ⟨j,sj,_⟩ := endpointE_settles g s q.rank
  exact ⟨_,si.bind (sj.bind (.pure (ltE T i j)))⟩

def joinR (T : ℕ → Pat) (fuel : ℕ) : Digits → Digits → Option Digits
  | [],t => some t
  | d::ds,[] => some (d::ds)
  | (X,k)::ds,(Y,j)::t =>
    if X=Y then some ((X,k+j)::t) else
      (lessB T fuel X Y).bind fun low =>
        if low then some ((Y,j)::t)
        else (joinR T fuel ds ((Y,j)::t)).bind fun v => some ((X,k)::v)

theorem pos_cons {k : ℕ} (p : 0 < k) (h : NonemptyDigits ds) : NonemptyDigits ((X,k)::ds) := by
  intro q m
  rcases List.mem_cons.mp m with rfl|m
  · exact p
  · exact h q m

theorem pos_tail {d : Pat × ℕ} (h : NonemptyDigits (d::ds)) : NonemptyDigits ds :=
  fun q m => h q (List.mem_cons_of_mem _ m)

theorem joinR_sound (g : Jumps T F) (h : Block B c) (r : Fits B ds₁ a) (s : Fits B ds₂ b)
    (p₁ : NonemptyDigits ds₁) (p₂ : NonemptyDigits ds₂) {o : Digits}
    (e : joinR T fuel ds₁ ds₂ = some o) : Fits B o (a+b) ∧ NonemptyDigits o := by
  induction r generalizing ds₂ b c o with
  | nil B =>
    rw [joinR] at e
    obtain rfl := Option.some.inj e
    rw [zero_add]; exact ⟨s,p₂⟩
  | @cons B X x a k ds p i r ih =>
    cases s with
    | nil =>
      rw [joinR] at e
      obtain rfl := Option.some.inj e
      rw [add_zero]; exact ⟨.cons p i r,p₁⟩
    | @cons _ Y y b j t q l s =>
      have n : 0<j := p₂ (Y,j) List.mem_cons_self
      have v : Here B X x := ⟨p,i⟩
      have w : Here B Y y := ⟨q,l⟩
      rw [joinR] at e
      by_cases eq : X = Y
      · subst eq
        obtain rfl := hasRankRaw_unique p.rank q.rank
        rw [if_pos rfl] at e
        obtain rfl := Option.some.inj e
        rw [add_assoc,cut_piece q (r.lt p) j n,←add_assoc,←mul_add,←Nat.cast_add]
        exact ⟨.cons q l s,pos_cons (by omega) (pos_tail p₂)⟩
      rw [if_neg eq] at e
      obtain ⟨low,lb,e⟩ := Option.bind_eq_some_iff.mp e
      have tst := lessB_sound g p q lb
      by_cases lw : low = true
      · rw [if_pos lw] at e
        obtain rfl := Option.some.inj e
        rw [cut_piece q ((fits_piece p r k).trans_le (block_omega p q (tst.mp lw))) j n]
        exact ⟨.cons q l s,p₂⟩
      · rw [if_neg lw] at e
        obtain ⟨u,eu,e⟩ := Option.bind_eq_some_iff.mp e
        obtain rfl := Option.some.inj e
        have ge : y ≤ x := not_lt.mp fun z => lw (tst.mpr z)
        have gt : y < x := lt_of_le_of_ne ge (by
          rintro rfl; exact eq (v.same h w))
        obtain ⟨f,z⟩ := ih p (.cons (k:=j) q (w.below h v gt) s) (pos_tail p₁) p₂ eu
        rw [add_assoc]
        exact ⟨.cons p i f,pos_cons (p₁ (X,k) List.mem_cons_self) z⟩

theorem joinR_settles (g : Jumps T F) (h : Block B c) (re : Reaches (family T n) (stem++B))
    (r : Fits B ds₁ a) (s : Fits B ds₂ b) : ∃ o, Settles (fun f => joinR T f ds₁ ds₂) o := by
  induction r generalizing ds₂ b c with
  | nil B => exact ⟨ds₂,0,fun f _ => by simp only [joinR]⟩
  | @cons B X x a k ds p i r ih =>
    cases s with
    | nil => exact ⟨(X,k)::ds,0,fun f _ => by simp only [joinR]⟩
    | @cons _ Y y b j t q l s =>
      have v : Here B X x := ⟨p,i⟩
      have w : Here B Y y := ⟨q,l⟩
      have rX := re.trans (i.forget.reaches h)
      have rY := re.trans (l.forget.reaches h)
      by_cases eq : X = Y
      · exact ⟨(X,k+j)::t,0,fun f _ => by simp only [joinR]; rw [if_pos eq]⟩
      obtain ⟨o,so⟩ := lessB_settles g p q rX rY
      obtain ⟨M,hM⟩ := so
      have tst := lessB_sound g p q (hM M le_rfl)
      by_cases lw : o = true
      · refine ⟨(Y,j)::t,M,fun f z => ?_⟩
        simp only [joinR]
        rw [if_neg eq]
        have := hM f z
        dsimp only at this
        rw [this,Option.bind_some,if_pos lw]
      · have ge : y ≤ x := not_lt.mp fun z => lw (tst.mpr z)
        have gt : y < x := lt_of_le_of_ne ge (by rintro rfl; exact eq (v.same h w))
        obtain ⟨u,K,hK⟩ := ih p rX (.cons (k:=j) q (w.below h v gt) s)
        refine ⟨(X,k)::u,max M K,fun f z => ?_⟩
        simp only [joinR]
        have e1 := hM f (by omega)
        have e2 := hK f (by omega)
        dsimp only at e1 e2
        rw [if_neg eq,e1,Option.bind_some,if_neg lw,e2]
        rfl

/-- The literal tape of a digit list is in the cone. -/
theorem Fits.tape_reach (g : Jumps T F) (d : Fits (ceilingRows T n) ds x) :
    Reaches (family T n) (base++sumRows ds) := by
  obtain ⟨V,t,p,_⟩ := d.room (ceiling_block (support g n))
  have t := (stem_root T n).trans t
  exact t.trans (reach_pre ((rootAt g n).1.reached t) ((List.prefix_append_right_inj base).mpr p)
    (by rw [List.length_append,show base.length=2 from rfl]; omega))

/-- **Addition on walk names.** -/
def addR (T : ℕ → Pat) (fuel : ℕ) (i j : CutAddr) : Option CutAddr :=
  (digitsOf T (max i.1 j.1+1) fuel i).bind fun r =>
    (digitsOf T (max i.1 j.1+1) fuel j).bind fun s =>
      (joinR T fuel r.1 s.1).bind fun ds => endpointE T fuel (base++sumRows ds)

theorem addR_sound (g : Jumps T F) (d : denotesE T i x) (e : denotesE T j y)
    (h : addR T fuel i j = some k) : denotesE T k (x+y) := by
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  have fr := digitsOf_sound g d (below_root g d (by omega)) hr
  have fs := digitsOf_sound g e (below_root g e (by omega)) hs
  have fu := joinR_sound g (ceiling_block (support g _)) fr.fits fs.fits fr.pos fs.pos hu
  exact endpointE_rank g h fu.1.body.rank

theorem addR_settles (g : Jumps T F) (d : denotesE T i x) (e : denotesE T j y) :
    ∃ k, Settles (fun f => addR T f i j) k ∧ denotesE T k (x+y) := by
  have ld := below_root g d (show i.1 < max i.1 j.1+1 by omega)
  have le := below_root g e (show j.1 < max i.1 j.1+1 by omega)
  obtain ⟨N,r,hr⟩ := digitsOf_halts g d ld
  obtain ⟨M,s,hs⟩ := digitsOf_halts g e le
  have fr := digitsOf_sound g d ld (hr N le_rfl)
  have fs := digitsOf_sound g e le (hs M le_rfl)
  have B := ceiling_block (support g (max i.1 j.1+1))
  obtain ⟨u,su⟩ := joinR_settles g B (stem_root T _) fr.fits fs.fits
  have fu : Fits (ceilingRows T (max i.1 j.1+1)) u (x+y) := by
    obtain ⟨K,hK⟩ := su
    exact (joinR_sound g B fr.fits fs.fits fr.pos fs.pos (hK K le_rfl)).1
  obtain ⟨k,sk,dk⟩ := endpointE_settles g (Fits.tape_reach g fu) fu.body.rank
  have Sr : Settles (fun f => digitsOf T (max i.1 j.1+1) f i) r := ⟨N,hr⟩
  have Ss : Settles (fun f => digitsOf T (max i.1 j.1+1) f j) s := ⟨M,hs⟩
  exact ⟨k,Sr.bind (q:=fun f r => (digitsOf T (max i.1 j.1+1) f j).bind fun s =>
      (joinR T f r.1 s.1).bind fun ds => endpointE T f (base++sumRows ds))
    (Ss.bind (q:=fun f s => (joinR T f r.1 s.1).bind fun ds => endpointE T f (base++sumRows ds))
      (su.bind sk)),dk⟩

/-! ## Undoing one unary call -/

/-- From a name for the child of a deletion, transient or successor call to a name for the
parent. -/
def backR (T : ℕ → Pat) (fuel : ℕ) (P : Pat) (i : CutAddr) : Option CutAddr :=
  if Raw.case P = .successor then (endpointE T fuel stem).bind fun j => addR T fuel i j
  else some i

theorem unary_rank (w : Unary P Q) (h : HasRankRaw Q x) :
    HasRankRaw P (if Raw.case P = .successor then x+1 else x) := by
  rcases w with ⟨c,rfl⟩|⟨c,e⟩|⟨c,rfl⟩
  · simpa [c] using HasRankRaw.del c h
  · simpa [c] using HasRankRaw.trans c e h
  · simpa [c] using HasRankRaw.succ c h

theorem stem_reach (g : Jumps T F) : Reaches (family T 0) stem :=
  reach_pre (rootAt g 0).1 (List.prefix_append ..) (by decide)

theorem stem_rank : HasRankRaw stem 1 := by simpa using Product.unit.rank

theorem backR_sound (g : Jumps T F) (w : Unary P Q) (h : HasRankRaw Q x) (d : denotesE T i x)
    (e : backR T fuel P i = some j) : ∃ y, HasRankRaw P y ∧ denotesE T j y := by
  refine ⟨_,unary_rank w h,?_⟩
  rw [backR] at e
  split_ifs at e ⊢ with c
  · obtain ⟨k,ek,e⟩ := Option.bind_eq_some_iff.mp e
    exact addR_sound g d (endpointE_rank g ek stem_rank) e
  · exact Option.some.inj e ▸ d

theorem backR_settles (g : Jumps T F) (P : Pat) (d : denotesE T i x) :
    ∃ j, Settles (fun f => backR T f P i) j := by
  by_cases c : Raw.case P = .successor
  · obtain ⟨k,sk,dk⟩ := endpointE_settles g (stem_reach g) stem_rank
    obtain ⟨j,sj,_⟩ := addR_settles g d dk
    refine ⟨j,?_⟩
    have := sk.bind (q:=fun f k => addR T f i k) sj
    simpa only [backR,if_pos c] using this
  · exact ⟨i,0,fun f _ => by simp only [backR,if_neg c]⟩

/-! ## A decidable cut is a name -/

/-- A test on all names: is `x` below the ordinal named. -/
def Cut (T : ℕ → Pat) (x : O) (lt : CutAddr → Bool) : Prop :=
  ∀ i c, denotesE T i c → (lt i = true ↔ x < c)

/-- The name of an ordinal from its cut: the least root above it, then its digits. -/
def nameOfCut (T : ℕ → Pat) (lt : CutAddr → Bool) (fuel : ℕ) : Option CutAddr :=
  (firstOk (fun n => lt (n,[])) fuel 0).bind fun n =>
    (digitsAt T n (fun ss => lt (n,ss)) fuel).bind fun r => some (n,r.2)

theorem root_name (g : Jumps T F) (n : ℕ) : denotesE T (n,[]) (ceilingAt (stage F n)) :=
  ⟨_,rfl,(rootAt g n).2⟩

theorem nameOfCut_sound (g : Jumps T F) {lt : CutAddr → Bool} (o : Cut T x lt)
    (h : nameOfCut T lt fuel = some i) : denotesE T i x := by
  obtain ⟨n,e,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r,e',h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  have l := (o _ _ (root_name g n)).mp (firstOk_some e).2.1
  exact (digitsAt_sound g (fun ss c d => o (n,ss) c d) l e').name

/-- **Every ordinal below the height whose cut in the names is decided gets a name**, and the
name is computed from the cut alone. -/
theorem nameOfCut_settles (g : Jumps T F) {lt : CutAddr → Bool} (o : Cut T x lt)
    (l : x < height F) : ∃ i, Settles (nameOfCut T lt) i ∧ denotesE T i x := by
  rw [PointerCover.Stack.height] at l
  obtain ⟨m,hm⟩ := Ordinal.lt_iSup_iff.mp l
  obtain ⟨n,hn⟩ := firstOk_total (p:=fun n => lt (n,[])) (k:=m) (m:=0)
    (by rw [Nat.zero_add]; exact (o _ _ (root_name g m)).mpr hm)
  have ln := (o _ _ (root_name g n)).mp (firstOk_some (hn _ (Nat.lt_succ_self m))).2.1
  obtain ⟨N,r,hr⟩ := digitsAt_halts g (lt:=fun ss => lt (n,ss)) (fun ss c d => o (n,ss) c d) ln
  have a : Settles (fun f => firstOk (fun n => lt (n,[])) f 0) n := ⟨m+1,fun f z => hn f z⟩
  have b : Settles (fun f => digitsAt T n (fun ss => lt (n,ss)) f) r := ⟨N,hr⟩
  have s : Settles (nameOfCut T lt) (n,r.2) :=
    a.bind (q:=fun f n => (digitsAt T n (fun ss => lt (n,ss)) f).bind fun r => some (n,r.2))
      (b.bind (.pure _))
  obtain ⟨K,hK⟩ := s
  exact ⟨_,⟨K,hK⟩,nameOfCut_sound g o (hK K le_rfl)⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.timesOmegaR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.timesOmegaR_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.addR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.addR_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.backR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.backR_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameOfCut_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameOfCut_settles
