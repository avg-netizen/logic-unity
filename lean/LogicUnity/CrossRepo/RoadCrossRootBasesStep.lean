import LogicUnity.CrossRepo.RoadCrossRootBasesNext
/-!
# Blocks `U ++ S (slot U)` over the assembled blocks

A rule is a supported base `S` together with a table of names over `T` for its next value. `BlkN` is the
class of blocks built from the assembled blocks (`Blk Ss`) by the steps of the rules. The Boolean says
that the rank is an epsilon number, which the step needs. Products and powers with an epsilon block on
the right and a smaller block on the left stay in the class; so do products with `ω` on the right.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Tm OmegaLinedSeeds
variable {S T : ℕ → Pat} {F G : O → O} {Ss : List (ℕ → Pat)} {U V W X P Q : Pat} {x y : O}
variable {i j : CutAddr} {n f k : ℕ} {b c : Bool}

/-! ## The class of blocks -/

/-- A base with a table for its next value. -/
abbrev Rule := (ℕ → Pat) × Table

/-- Every rule has a supported base and a sound table over `T`. -/
def RulesOk (T : ℕ → Pat) (Rs : List Rule) : Prop := ∀ r ∈ Rs, ∃ G, Jumps r.1 G ∧ TableOk T G r.2

inductive BlkN (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (Rs : List Rule) : Bool → Pat → O → Prop
  | low {U : Pat} {x : O} (p : Blk Ss U x) (l : 0 < U.length) : BlkN T Ss Rs false U x
  | eps {U : Pat} {x : O} (p : Blk Ss U x) (l : 0 < U.length) (e : (ω:O)^x = x) : BlkN T Ss Rs true U x
  | pos {n : ℕ} {x : O} (h : Block (posBase T n) x) : BlkN T Ss Rs true (posBase T n) x
  | step {r : Rule} {G : O → O} {U : Pat} {x : O} (m : r ∈ Rs) (s : Jumps r.1 G) (t : TableOk T G r.2)
      (p : BlkN T Ss Rs true U x) (c : Covers T G r.2 x) :
      BlkN T Ss Rs true (U++r.1 (slot U)) (nextOf G x)
  | mul {b : Bool} {U V : Pat} {x y : O} (p : BlkN T Ss Rs b U x) (q : BlkN T Ss Rs true V y)
      (l : x < y) : BlkN T Ss Rs true (product U V) y
  | pow {b : Bool} {U V : Pat} {x y : O} (p : BlkN T Ss Rs b U x) (q : BlkN T Ss Rs true V y)
      (l : x < y) : BlkN T Ss Rs true (layer 1 U V) y
  | omega {b : Bool} {U : Pat} {x : O} (p : BlkN T Ss Rs b U x) :
      BlkN T Ss Rs false (product U atomRows) (x*ω)

variable {Rs : List Rule}

/-- An epsilon number absorbs smaller factors on the left. -/
theorem mul_absorb (e : (ω:O)^y = y) (l : 0 < x) (g : x < y) : x*y = y := by
  have t := add_omega0_opow (g.trans_eq e.symm)
  rw [e] at t
  refine le_antisymm ?_ (Ordinal.le_mul_right _ l)
  calc
    x*y ≤ (ω:O)^x*ω^y := by rw [e]; exact mul_le_mul_left (right_le_opow _ one_lt_omega0) _
    _ = y := by rw [←opow_add,t,e]

/-- A power of a smaller block with an epsilon exponent. -/
theorem opow_absorb (h : Block U x) (l : 0 < U.length) (e : (ω:O)^y = y) (g : x < y) : x^y = y := by
  have big := omega_le h l
  obtain ⟨a,rfl⟩ := (RankLinked.ofBlock h).power
  have ap : 0 < a := pos_iff_ne_zero.mpr (by
    rintro rfl; rw [opow_zero] at big; exact one_lt_omega0.not_ge big)
  rw [←opow_mul,mul_absorb e ap ((right_le_opow a one_lt_omega0).trans_lt g),e]

theorem posBase_eps (g : Jumps T F) (h : Block (posBase T n) x) : (ω:O)^x = x := by
  rw [hasRankRaw_unique h.rank (posBase_block g n).rank]; exact zr_eps g n

/-- **Every block of the class is a block of its rank**, and of an epsilon rank when it is marked. -/
theorem BlkN.ok (g : Jumps T F) (hs : Supported Ss) (h : BlkN T Ss Rs b U x) :
    Block U x ∧ 0 < U.length ∧ (b = true → (ω:O)^x = x) := by
  induction h with
  | low p l => exact ⟨(p.ok hs).1,l,fun h => by cases h⟩
  | eps p l e => exact ⟨(p.ok hs).1,l,fun _ => e⟩
  | pos h => exact ⟨h,posBase_len T _,fun _ => posBase_eps g h⟩
  | step m s t p c ih =>
    obtain ⟨h,l,e⟩ := ih
    refine ⟨s.step h (e rfl) l,by rw [List.length_append]; omega,fun _ => ?_⟩
    obtain ⟨a,w⟩ := (next_spec s.normal _).1.2
    rw [←w]; exact s.eps a
  | mul p q l ih jh =>
    obtain ⟨h,lu,_⟩ := ih
    obtain ⟨k,lv,e⟩ := jh
    refine ⟨?_,by rw [←layer_mul,Calc.layer_len]; omega,e⟩
    have := h.mul k
    rwa [mul_absorb (e rfl) h.positive l] at this
  | pow p q l ih jh =>
    obtain ⟨h,lu,_⟩ := ih
    obtain ⟨k,lv,e⟩ := jh
    refine ⟨?_,by rw [Calc.layer_len]; omega,e⟩
    have := h.opow k lu
    rwa [opow_absorb h lu (e rfl) l] at this
  | omega p ih =>
    obtain ⟨h,l,_⟩ := ih
    exact ⟨h.mul atom_block,by rw [←layer_mul,Calc.layer_len]; omega,fun h => by cases h⟩

/-! ## The program -/

def isEps : Tm → Bool
  | ep _ z => true
  | _ => false

theorem isEps_val : ∀ {A : Tm}, isEps A = true → (ω:O)^val A = val A
  | ep f z,_ => by simp only [val,add_zero]; exact eps_fix _

/-- The name of an assembled block with epsilon rank. -/
def epsLeaf (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (f : ℕ) (U : Pat) : Option (Bool × CutAddr) :=
  if 0 < U.length then
    (expo (leafB Ss f) (U.length+1) U).bind fun A =>
      if (isEps A && lowT A) = true then (termName T f (Tm.pow A)).map (true,·) else none
  else none

def lowLeaf (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (f : ℕ) (U : Pat) : Option (Bool × CutAddr) :=
  if 0 < U.length then
    (expo (leafB Ss f) (U.length+1) U).bind fun A =>
      if lowT A = true then (termName T f (Tm.pow A)).map (false,·) else none
  else none

def posLeaf (T : ℕ → Pat) (f : ℕ) (U : Pat) : Option (Bool × CutAddr) :=
  firstSome (fun n => if U = posBase T n then (endpointE T f (stem++U)).map (true,·) else none)
    (U.length+1)

abbrev Rec := Pat → Option (Bool × CutAddr)

/-- The last step of a rule, cut at position `c`. -/
def stepAt (T : ℕ → Pat) (rec : Rec) (f : ℕ) (U : Pat) (c : ℕ) : List Rule → Option (Bool × CutAddr)
  | [] => none
  | r::Rs =>
    (if c < U.length ∧ U = U.take c++r.1 (slot (U.take c)) then
      (rec (U.take c)).bind fun p =>
        if p.1 = true then (nextR T r.2 f p.2).map (true,·) else none
    else none).orElse fun _ => stepAt T rec f U c Rs

/-- A product (`p = 0`) or power (`p = 1`) absorbed by its right part. -/
def absorbAt (T : ℕ → Pat) (rec : Rec) (p : ℕ) (U : Pat) (c : ℕ) : Option (Bool × CutAddr) :=
  if (0 < c ∧ c < U.length) ∧ U = layer p (U.take c) (unlayer p c (U.drop c)) then
    (rec (U.take c)).bind fun q => (rec (unlayer p c (U.drop c))).bind fun r =>
      if r.1 = true ∧ ltE T q.2 r.2 = true then some r else none
  else none

def omegaAt (T : ℕ → Pat) (rec : Rec) (f : ℕ) (U : Pat) (c : ℕ) : Option (Bool × CutAddr) :=
  if c < U.length ∧ U = product (U.take c) atomRows then
    (rec (U.take c)).bind fun q => (timesOmegaR T f q.2).map (false,·)
  else none

/-- **The name of a block of the class**, with the mark for epsilon ranks. -/
def blkN (T : ℕ → Pat) (Ss : List (ℕ → Pat)) (Rs : List Rule) (f : ℕ) : ℕ → Rec
  | 0,_ => none
  | k+1,U =>
    let rec' := blkN T Ss Rs f k
    (((((epsLeaf T Ss f U).orElse fun _ => posLeaf T f U).orElse
      fun _ => firstSome (fun c => stepAt T rec' f U c Rs) U.length).orElse
      fun _ => firstSome (absorbAt T rec' 0 U) U.length).orElse
      fun _ => firstSome (absorbAt T rec' 1 U) U.length).orElse
      fun _ => (lowLeaf T Ss f U).orElse fun _ => firstSome (omegaAt T rec' f U) U.length

/-! ## Soundness -/

/-- What an answer says. -/
def Says (T : ℕ → Pat) (U : Pat) (p : Bool × CutAddr) : Prop :=
  ∃ x, Block U x ∧ 0 < U.length ∧ (p.1 = true → (ω:O)^x = x) ∧ denotesE T p.2 x

variable {p q : Bool × CutAddr}

theorem leaf_says (g : Jumps T F) (hs : Supported Ss) {A : Tm} (l : 0 < U.length)
    (h : expo (leafB Ss f) (U.length+1) U = some A) (w : lowT A = true) {m : Bool}
    (e : m = true → isEps A = true) (t : (termName T f (Tm.pow A)).map (m,·) = some p) : Says T U p := by
  have r := expo_reads (fun h => leafB_sound hs f h) _ h
  obtain ⟨a,b⟩ := pow_spec r.1
  obtain ⟨i,t',rfl⟩ := Option.map_eq_some_iff.mp t
  refine ⟨_,r.2,l,fun m => by rw [isEps_val (e m),isEps_val (e m)],?_⟩
  rw [←b]
  exact termName_sound g a (b ▸ powerLimit_omega (lowT_iff.mp w)) t'

theorem stepAt_says (g : Jumps T F) {rec : Rec} (ih : ∀ {V q}, rec V = some q → Says T V q) :
    ∀ {Rs : List Rule}, RulesOk T Rs → stepAt T rec f U n Rs = some p → Says T U p
  | [],_,h => by cases h
  | r::Rs,hr,h => by
    rcases orElse_cases h with h|h
    · split at h
      next c =>
        obtain ⟨q,a,h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        next m =>
          obtain ⟨j,h',rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨x,bl,l,e,d⟩ := ih a
          obtain ⟨G,s,t⟩ := hr r List.mem_cons_self
          have st := s.step bl (e m) l
          rw [←c.2] at st
          refine ⟨_,st,by omega,fun _ => ?_,nextR_sound g s.normal t d h'⟩
          obtain ⟨a,w⟩ := (next_spec s.normal x).1.2
          rw [←w]; exact s.eps a
        next => cases h
      next => cases h
    · exact stepAt_says g ih (fun r m => hr r (List.mem_cons_of_mem _ m)) h

theorem absorbAt_says (g : Jumps T F) {rec : Rec} (ih : ∀ {V q}, rec V = some q → Says T V q)
    {t : ℕ} (ht : t = 0 ∨ t = 1) (h : absorbAt T rec t U n = some p) : Says T U p := by
  unfold absorbAt at h
  split at h
  next c =>
    obtain ⟨q,a,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,a',h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next m =>
      obtain rfl := Option.some.inj h
      obtain ⟨x,bu,lu,_,d⟩ := ih a
      obtain ⟨y,bv,lv,e,d'⟩ := ih a'
      have l := (comparisonE g d d').mp m.2
      refine ⟨y,?_,by omega,e,d'⟩
      rw [c.2]
      rcases ht with rfl|rfl
      · have := bu.mul bv
        rwa [mul_absorb (e m.1) bu.positive l,←layer_mul] at this
      · have := bu.opow bv lu
        rwa [opow_absorb bu lu (e m.1) l] at this
    next => cases h
  next => cases h

/-- **Soundness, for every block, budget and depth.** -/
theorem blkN_sound (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) :
    ∀ k {U p}, blkN T Ss Rs f k U = some p → Says T U p
  | 0,_,_,h => by cases h
  | k+1,U,p,h => by
    have ih := @blkN_sound g hs hr k
    unfold blkN at h
    dsimp only at h
    rcases orElse_cases h with h|h
    · rcases orElse_cases h with h|h
      · rcases orElse_cases h with h|h
        · rcases orElse_cases h with h|h
          · rcases orElse_cases h with h|h
            · unfold epsLeaf at h
              split at h
              next l =>
                obtain ⟨A,a,h⟩ := Option.bind_eq_some_iff.mp h
                split at h
                next w =>
                  obtain ⟨e,w⟩ := Bool.and_eq_true_iff.mp w
                  exact leaf_says g hs l a w (fun _ => e) h
                next => cases h
              next => cases h
            · obtain ⟨n,h⟩ := firstSome_some h
              split at h
              next e =>
                obtain ⟨i,h',rfl⟩ := Option.map_eq_some_iff.mp h
                subst e
                exact ⟨_,posBase_block g n,posBase_len T n,fun _ => zr_eps g n,
                  endpointE_rank g h' (posBase_block g n).rank⟩
              next => cases h
          · obtain ⟨n,h⟩ := firstSome_some h
            exact stepAt_says g ih hr h
        · obtain ⟨n,h⟩ := firstSome_some h
          exact absorbAt_says g ih (.inl rfl) h
      · obtain ⟨n,h⟩ := firstSome_some h
        exact absorbAt_says g ih (.inr rfl) h
    · rcases orElse_cases h with h|h
      · unfold lowLeaf at h
        split at h
        next l =>
          obtain ⟨A,a,h⟩ := Option.bind_eq_some_iff.mp h
          split at h
          next w => exact leaf_says g hs l a w (fun m => by cases m) h
          next => cases h
        next => cases h
      · obtain ⟨n,h⟩ := firstSome_some h
        unfold omegaAt at h
        split at h
        next c =>
          obtain ⟨q,a,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨j,h',rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨x,bl,l,_,d⟩ := ih a
          exact ⟨x*ω,by rw [c.2]; exact bl.mul atom_block,by omega,nofun,timesOmegaR_sound g d h'⟩
        next => cases h

/-! ## Settling -/

theorem stepAt_ev (g : Jumps T F) {rec : ℕ → Rec} (hr : ∀ V, Ev fun f => rec f V) (U : Pat) (n : ℕ) :
    ∀ {Rs : List Rule}, RulesOk T Rs → Ev fun f => stepAt T (rec f) f U n Rs
  | [],_ => .const none
  | r::Rs,h => by
    obtain ⟨G,_,t⟩ := h r List.mem_cons_self
    exact .or (.cond (.bind (hr _) fun _ q _ => .cond (.map (nextR_ev t q.2) _)))
      (stepAt_ev g hr U n fun r m => h r (List.mem_cons_of_mem _ m))

/-- At a fixed depth the answer is constant from some budget on, for every block. -/
theorem blkN_ev (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) :
    ∀ k U, Ev fun f => blkN T Ss Rs f k U
  | 0,_ => .const none
  | k+1,U => by
    have ih := blkN_ev g hs hr k
    have ab (t c : ℕ) : Ev fun f => absorbAt T (blkN T Ss Rs f k) t U c :=
      .cond (.bind (ih _) fun _ _ _ => .bind (ih _) fun _ _ _ => .const _)
    unfold blkN
    refine .or (.or (.or (.or (.or ?_ ?_) ?_) (.first (ab 0) _)) (.first (ab 1) _)) (.or ?_ ?_)
    · exact .cond (.bind (expo_evB (leafB_ev hs) _ _) fun _ _ _ => .cond (.map (termName_evB _) _))
    · exact .first (fun n => .cond (.map (endpoint_evB _) _)) _
    · exact .first (fun n => stepAt_ev g ih U n hr) _
    · exact .cond (.bind (expo_evB (leafB_ev hs) _ _) fun _ _ _ => .cond (.map (termName_evB _) _))
    · refine .first (fun n => .cond (.bind (ih _) fun f q e => .map ?_ _)) _
      obtain ⟨x,_,_,_,d⟩ := blkN_sound g hs hr k e
      exact .of (timesOmegaR_settles g d).choose_spec.1

/-- The answer that a block of the class needs: a name, with the mark if the block is marked. -/
def Hit (b : Bool) (p : ℕ → Option (Bool × CutAddr)) : Prop :=
  ∃ N, ∀ f, N ≤ f → ∃ q, p f = some q ∧ (b = true → q.1 = true)

theorem Hit.first {b : Bool} {p : ℕ → ℕ → Option (Bool × CutAddr)} {n m : ℕ}
    (h : Hit true fun f => p f n) (all : ∀ f c q, p f c = some q → q.1 = true) (l : n < m) :
    Hit b fun f => firstSome (p f) m := by
  obtain ⟨N,h⟩ := h
  refine ⟨N,fun f hf => ?_⟩
  obtain ⟨q,e,_⟩ := h f hf
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp (firstSome_hits (f:=p f) (c:=n) (by dsimp only at e; rw [e]; rfl) l)
  obtain ⟨c,s⟩ := firstSome_some e
  exact ⟨r,e,fun _ => all f c r s⟩

theorem Hit.left {p r : ℕ → Option (Bool × CutAddr)} (h : Hit b p) :
    Hit b fun f => (p f).orElse fun _ => r f := by
  obtain ⟨N,h⟩ := h
  exact ⟨N,fun f hf => by obtain ⟨q,e,m⟩ := h f hf; exact ⟨q,by dsimp only; rw [e]; rfl,m⟩⟩

theorem Hit.right {p r : ℕ → Option (Bool × CutAddr)} (h : Hit b r)
    (all : b = true → ∀ f q, p f = some q → q.1 = true) : Hit b fun f => (p f).orElse fun _ => r f := by
  obtain ⟨N,h⟩ := h
  refine ⟨N,fun f hf => ?_⟩
  obtain ⟨q,e,m⟩ := h f hf
  cases s : p f with
  | none => exact ⟨q,by dsimp only; rw [s,←e]; rfl,m⟩
  | some q' => exact ⟨q',by dsimp only; rw [s]; rfl,fun t => all t f q' s⟩

theorem epsLeaf_mark {q} (h : epsLeaf T Ss f U = some q) : q.1 = true := by
  unfold epsLeaf at h
  split at h
  · obtain ⟨A,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · cases h
  · cases h

theorem posAt_mark {q} (h : (if U = posBase T n then (endpointE T f (stem++U)).map (true,·) else none) =
    some q) : q.1 = true := by
  split at h
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  · cases h

theorem stepAt_mark {rec : Rec} : ∀ {Rs : List Rule} {q}, stepAt T rec f U n Rs = some q → q.1 = true
  | [],_,h => by cases h
  | r::Rs,q,h => by
    rcases orElse_cases h with h|h
    · split at h
      · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h; rfl
        · cases h
      · cases h
    · exact stepAt_mark h

theorem absorbAt_mark {rec : Rec} {t : ℕ} {q} (h : absorbAt T rec t U n = some q) : q.1 = true := by
  unfold absorbAt at h
  split at h
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next c => obtain rfl := Option.some.inj h; exact c.1
    · cases h
  · cases h

/-- A block that is hit settles on an answer that is right for its rank. -/
theorem Hit.settle (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (bl : Block U x)
    (h : Hit b fun f => blkN T Ss Rs f k U) :
    ∃ q, Settles (fun f => blkN T Ss Rs f k U) q ∧ (b = true → q.1 = true) ∧ denotesE T q.2 x := by
  obtain ⟨M,h⟩ := h
  obtain ⟨q,N,s⟩ := (blkN_ev g hs hr k U).settle ⟨M,fun f hf => by
    obtain ⟨q,e,_⟩ := h f hf; dsimp only at e ⊢; rw [e]; rfl⟩
  obtain ⟨q',e,m⟩ := h (max N M) (by omega)
  dsimp only at e
  have s' := s (max N M) (by omega)
  dsimp only at s'
  obtain rfl := Option.some.inj (e.symm.trans s')
  obtain ⟨y,bl',_,_,d⟩ := blkN_sound g hs hr k e
  exact ⟨q',⟨N,s⟩,m,hasRankRaw_unique bl'.rank bl.rank ▸ d⟩

theorem stepAt_hit {rec : ℕ → Rec} {r : Rule} (m : r ∈ Rs)
    (h : Hit true fun f => if n < U.length ∧ U = U.take n++r.1 (slot (U.take n)) then
      (rec f (U.take n)).bind fun p => if p.1 = true then (nextR T r.2 f p.2).map (true,·) else none
      else none) : Hit true fun f => stepAt T (rec f) f U n Rs := by
  induction Rs with
  | nil => cases m
  | cons a Rs ih =>
    unfold stepAt
    rcases List.mem_cons.mp m with rfl|m
    · exact h.left
    · refine (ih m).right fun _ f q e => ?_
      exact stepAt_mark (T:=T) (rec:=rec f) (Rs:=[a]) (f:=f) (U:=U) (n:=n) (by
        unfold stepAt; rw [e]; rfl)

/-- **On the class the program returns a name for all large budgets**, with depth the length of the block. -/
theorem BlkN.hit (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (h : BlkN T Ss Rs b U x) :
    ∀ k, U.length ≤ k → Hit b fun f => blkN T Ss Rs f k U := by
  -- the answer at an assembled block
  have leaf {U : Pat} {x : O} (p : Blk Ss U x) (l : 0 < U.length) : ∃ N, ∀ f, N ≤ f → ∃ A i,
      expo (leafB Ss f) (U.length+1) U = some A ∧ lowT A = true ∧ termName T f (Tm.pow A) = some i ∧
        ((ω:O)^x = x → isEps A = true) := by
    obtain ⟨bl,lt⟩ := p.ok hs
    obtain ⟨N,ex⟩ := p.ex hs
    obtain ⟨A,M,s⟩ := (expo_evB (leafB_ev hs) (U.length+1) U).settle
      ⟨N,fun f hf => ex f hf _ (Nat.lt_succ_self _)⟩
    have r := expo_reads (fun h => leafB_sound hs _ h) _ (s _ le_rfl)
    have e := hasRankRaw_unique r.2.rank bl.rank
    obtain ⟨a,c⟩ := pow_spec r.1
    have low : val A < powerLimit := (right_le_opow _ one_lt_omega0).trans_lt (e ▸ lt)
    obtain ⟨K,t⟩ := termName_halts g a (c ▸ e ▸ lt)
    refine ⟨max M K,fun f hf => ?_⟩
    obtain ⟨i,t⟩ := Option.isSome_iff_exists.mp (t f (by omega))
    refine ⟨A,i,s f (by omega),lowT_iff.mpr low,t,fun ep => ?_⟩
    have fx : (ω:O)^val A = val A := by
      have : (ω:O)^((ω:O)^val A) = ω^val A := by rw [e]; exact ep
      exact (isNormal_opow one_lt_omega0).strictMono.injective this
    obtain ⟨u,rfl⟩ := eps_form r.1 fx
    rfl
  induction h with
  | @low U x p l =>
    rintro (_|k) hk
    · omega
    obtain ⟨N,h⟩ := leaf p l
    unfold blkN
    refine .right (.left ⟨N,fun f hf => ?_⟩) fun h => by cases h
    obtain ⟨A,i,a,w,t,_⟩ := h f hf
    refine ⟨(false,i),?_,fun h => by cases h⟩
    dsimp only; unfold lowLeaf
    rw [if_pos l,a,Option.bind_some,if_pos w,t]; rfl
  | @eps U x p l e =>
    rintro (_|k) hk
    · omega
    obtain ⟨N,h⟩ := leaf p l
    unfold blkN
    refine .left (.left (.left (.left (.left ⟨N,fun f hf => ?_⟩))))
    obtain ⟨A,i,a,w,t,ep⟩ := h f hf
    refine ⟨(true,i),?_,fun _ => rfl⟩
    dsimp only; unfold epsLeaf
    rw [if_pos l,a,Option.bind_some,if_pos (Bool.and_eq_true_iff.mpr ⟨ep e,w⟩),t]; rfl
  | @pos n x h =>
    rintro (_|k) hk
    · have := posBase_len T n; omega
    unfold blkN
    refine .left (.left (.left (.left (.right ?_ fun _ f q => epsLeaf_mark))))
    have len : n < (posBase T n).length+1 := by
      have s := g.toSegment.movePosition.pos (slot_gt (U:=factorRows) (by decide))
      have : (posBase T n).length =
          factorRows.length + n*(movePosition T (slot factorRows)).length := by
        unfold posBase Product.sequence
        rw [List.length_append,RawTransientClosure.copies_len]; ring
      have := Nat.le_mul_of_pos_right n s
      omega
    refine Hit.first (n:=n) ?_ (fun f c q => posAt_mark) len
    have r : Reaches (family T 0) (stem++posBase T n) := reached_of_inplace g n (by
      rw [posBase_succ g]; exact .pre (List.prefix_append ..) (.refl _))
    obtain ⟨N,e⟩ := endpointE_halts g r
    refine ⟨N,fun f hf => ?_⟩
    obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (e f hf)
    exact ⟨(true,i),by dsimp only; rw [if_pos rfl,e]; rfl,fun _ => rfl⟩
  | @step r G U x m s t p c ih =>
    obtain ⟨bl,l,e⟩ := p.ok g hs
    have len : (U++r.1 (slot U)).length = U.length+(r.1 (slot U)).length := List.length_append
    have rp := s.pos (slot_gt l)
    rintro (_|k) hk
    · omega
    obtain ⟨q,⟨N,a⟩,mk,d⟩ := (ih k (by omega)).settle g hs hr bl
    obtain ⟨j,⟨M,n⟩,_⟩ := nextR_settles g s.normal t d c
    unfold blkN
    refine .left (.left (.left (.right ?_ fun _ f q h => ?_)))
    · refine Hit.first (n:=U.length) ?_ (fun f c q => stepAt_mark) (by omega)
      refine stepAt_hit m ⟨max N M,fun f hf => ⟨(true,j),?_,fun _ => rfl⟩⟩
      have a := a f (by omega)
      have n := n f (by omega)
      dsimp only at a n ⊢
      rw [List.take_left,if_pos ⟨by omega,rfl⟩,a,Option.bind_some,if_pos (mk rfl),n]; rfl
    · rcases orElse_cases h with h|h
      · exact epsLeaf_mark h
      · obtain ⟨n,h⟩ := firstSome_some h
        exact posAt_mark h
  | @mul b U V x y p q l ih jh =>
    obtain ⟨bu,lu,_⟩ := p.ok g hs
    obtain ⟨bv,lv,_⟩ := q.ok g hs
    rw [←layer_mul]
    have len := Tm.lay_len 0 U V
    obtain ⟨tk,dr⟩ := lay_parts 0 U V
    rintro (_|k) hk
    · omega
    obtain ⟨q,⟨N,a⟩,_,d⟩ := (ih k (by omega)).settle g hs hr bu
    obtain ⟨r,⟨M,a'⟩,mk,d'⟩ := (jh k (by omega)).settle g hs hr bv
    unfold blkN
    refine .left (.left (.right ?_ fun _ f q h => ?_))
    · refine Hit.first (n:=U.length) ⟨max N M,fun f hf => ⟨r,?_,fun _ => mk rfl⟩⟩
        (fun f c q => absorbAt_mark) (by omega)
      have a := a f (by omega)
      have a' := a' f (by omega)
      dsimp only at a a' ⊢
      unfold absorbAt
      rw [tk,dr,if_pos ⟨⟨lu,by omega⟩,rfl⟩,a,Option.bind_some,a',Option.bind_some,
        if_pos ⟨mk rfl,(comparisonE g d d').mpr l⟩]
    · rcases orElse_cases h with h|h
      · rcases orElse_cases h with h|h
        · exact epsLeaf_mark h
        · obtain ⟨n,h⟩ := firstSome_some h; exact posAt_mark h
      · obtain ⟨n,h⟩ := firstSome_some h; exact stepAt_mark h
  | @pow b U V x y p q l ih jh =>
    obtain ⟨bu,lu,_⟩ := p.ok g hs
    obtain ⟨bv,lv,_⟩ := q.ok g hs
    have len := Tm.lay_len 1 U V
    obtain ⟨tk,dr⟩ := lay_parts 1 U V
    rintro (_|k) hk
    · omega
    obtain ⟨q,⟨N,a⟩,_,d⟩ := (ih k (by omega)).settle g hs hr bu
    obtain ⟨r,⟨M,a'⟩,mk,d'⟩ := (jh k (by omega)).settle g hs hr bv
    unfold blkN
    refine .left (.right ?_ fun _ f q h => ?_)
    · refine Hit.first (n:=U.length) ⟨max N M,fun f hf => ⟨r,?_,fun _ => mk rfl⟩⟩
        (fun f c q => absorbAt_mark) (by omega)
      have a := a f (by omega)
      have a' := a' f (by omega)
      dsimp only at a a' ⊢
      unfold absorbAt
      rw [tk,dr,if_pos ⟨⟨lu,by omega⟩,rfl⟩,a,Option.bind_some,a',Option.bind_some,
        if_pos ⟨mk rfl,(comparisonE g d d').mpr l⟩]
    · rcases orElse_cases h with h|h
      · rcases orElse_cases h with h|h
        · rcases orElse_cases h with h|h
          · exact epsLeaf_mark h
          · obtain ⟨n,h⟩ := firstSome_some h; exact posAt_mark h
        · obtain ⟨n,h⟩ := firstSome_some h; exact stepAt_mark h
      · obtain ⟨n,h⟩ := firstSome_some h; exact absorbAt_mark h
  | @omega b U x p ih =>
    obtain ⟨bu,lu,_⟩ := p.ok g hs
    have len : (product U atomRows).length = U.length+1 := by
      rw [←layer_mul,Calc.layer_len]; rfl
    have tk : (product U atomRows).take U.length = U := by simp [product]
    rintro (_|k) hk
    · omega
    obtain ⟨q,⟨N,a⟩,_,d⟩ := (ih k (by omega)).settle g hs hr bu
    obtain ⟨j,⟨M,n⟩,_⟩ := timesOmegaR_settles g d
    unfold blkN
    refine .right (.right ?_ fun h => by cases h) fun h => by cases h
    refine ⟨max N M,fun f hf => ?_⟩
    have : (firstSome (omegaAt T (blkN T Ss Rs f k) f (product U atomRows))
        (product U atomRows).length).isSome = true := by
      refine firstSome_hits (c:=U.length) ?_ (by omega)
      have a := a f (by omega)
      have n := n f (by omega)
      dsimp only at a n
      unfold omegaAt
      rw [tk,if_pos ⟨by omega,rfl⟩,a,Option.bind_some,n]; rfl
    obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp this
    exact ⟨r,e,fun h => by cases h⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.BlkN.ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.blkN_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.blkN_ev
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.BlkN.hit
