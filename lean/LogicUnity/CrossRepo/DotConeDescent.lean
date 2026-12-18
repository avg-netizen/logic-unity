import LogicUnity.CrossRepo.NormalizedCoverings
import LogicUnity.CrossRepo.Gain2StrictPrefix
import LogicUnity.CrossRepo.RawRankCutCertificates
import LogicUnity.CrossRepo.RawPrefixRelativeRank
import LogicUnity.CrossRepo.DotConeForestClosure

namespace LogicUnity.CrossRepo.DotConeDescent
open Ordinal Order Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawMacroLeaves RawStableFrontier RawCallOrder RawLiteralReach
open RawPrefixRelativeRank RawRankCutCertificates Gain2StrictPrefix NormalizedCoverings

private abbrev O := Ordinal.{0}

def stopped (U p : Pat) (i : ℕ) : Option Pat :=
  if p=U then none else rawStep p i

/-- A finite transcript to a genuine paid successor before reaching F. -/
def Paid (U P : Pat) : Prop :=
  ∃ xs Q, walk (stopped U) P xs = some Q ∧ U≠Q ∧ Raw.case Q=.successor

theorem paid_cons {U P Q} {i : ℕ} (ne : U≠P) (e : rawStep P i=some Q)
    (H : Paid U Q) : Paid U P := by
  obtain ⟨xs,S,w,d,c⟩ := H
  exact ⟨i::xs,S,by simp [walk,stopped,Ne.symm ne,e,w],d,c⟩

theorem paid_of_positive {U P : Pat} {a : O} (H : Relative U P a) (p : 0<a) : Paid U P := by
  induction H with
  | cut => exact (lt_irrefl _ p).elim
  | del n c h ih => exact paid_cons n (show rawStep _ 0=some _ by simp [rawStep,c]) (ih p)
  | @succ P a n c h ih => exact ⟨[],P,rfl,n,c⟩
  | trans n c e h ih => exact paid_cons n (show rawStep _ 0=some _ by simp [rawStep,c,e]) (ih p)
  | lim f q n c e h ih =>
    obtain ⟨j,g⟩ := Ordinal.lt_iSup_iff.1 p
    exact paid_cons n (by simpa only [rawStep,c] using e j) (ih j g)

theorem relative_stopped {U P Q : Pat} {a : O} {i : ℕ} (H : Relative U P a)
    (w : stopped U P i=some Q) : ∃ b≤a, Relative U Q b := by
  cases H with
  | cut => simp [stopped] at w
  | del n c H =>
    by_cases z : i=0
    · have e := Option.some.inj (by simpa [stopped,Ne.symm n,rawStep,c,z] using w)
      exact ⟨_,le_rfl,e ▸ H⟩
    · simp [stopped,Ne.symm n,rawStep,c,z] at w
  | succ n c H =>
    by_cases z : i=0
    · have e := Option.some.inj (by simpa [stopped,Ne.symm n,rawStep,c,z] using w)
      exact ⟨_,(lt_add_one _).le,e ▸ H⟩
    · simp [stopped,Ne.symm n,rawStep,c,z] at w
  | trans n c e H =>
    by_cases z : i=0
    · have eq := Option.some.inj (by simpa [stopped,Ne.symm n,rawStep,c,e,z] using w)
      exact ⟨_,le_rfl,eq ▸ H⟩
    · simp [stopped,Ne.symm n,rawStep,c,z] at w
  | lim f q n c e H =>
    have eq : q i=Q := Option.some.inj ((e i).symm.trans
      (by simpa [stopped,Ne.symm n,rawStep,c] using w))
    exact ⟨f i,Ordinal.le_iSup _ _,eq ▸ H i⟩

theorem relative_stopped_walk {U P Q : Pat} {a : O} {xs : List ℕ} (H : Relative U P a)
    (w : walk (stopped U) P xs = some Q) : ∃ b≤a, Relative U Q b := by
  induction xs generalizing P a with
  | nil => exact ⟨_,le_rfl,(Option.some.inj w) ▸ H⟩
  | cons i xs ih =>
    rcases Option.bind_eq_some_iff.mp w with ⟨X,e,rest⟩
    obtain ⟨b,l,Z⟩ := relative_stopped H e
    obtain ⟨d,k,F⟩ := ih Z rest
    exact ⟨d,k.trans l,F⟩

theorem positive_of_paid {U P : Pat} {a : O} (H : Relative U P a) (W : Paid U P) :
    0<a := by
  obtain ⟨xs,S,w,n,k⟩ := W
  obtain ⟨b,l,F⟩ := relative_stopped_walk H w
  apply lt_of_lt_of_le _ l
  cases F with
  | cut => exact (n rfl).elim
  | succ _ _ _ => exact zero_le.trans_lt (lt_add_one _)
  | del _ c _ | trans _ c _ _ | lim _ _ _ c _ _ => rw [k] at c; cases c

/-- Exact finite-witness criterion between two stable ranked prefixes.
The stop really occurs at the smaller tape, not at rank zero. -/
theorem strict_prefix_iff_paid {U P : Pat} {a b : O}
    (v : Valid P) (s : Stable P) (u : HasRankRaw U a) (r : HasRankRaw P b)
    (pre : U<+:P) (len : 2≤U.length) : a<b ↔ Paid U P := by
  obtain ⟨g,H,e⟩ := (rank_iff_relative u v s pre len).1 r
  have f : a<b ↔ 0<g := by
    simpa only [←e,add_zero] using
      ((isNormal_add_right a).strictMono.lt_iff_lt (a:=0) (b:=g))
  exact f.trans ⟨paid_of_positive H,positive_of_paid H⟩

theorem Eiter_add (a m k : ℕ) (P : Pat) :
    Eiter a (m+k) P = (Eiter a m P).bind (Eiter a k) := by
  induction m generalizing P with
  | zero => simp [Eiter]
  | succ m ih =>
    rw [show m+1+k=m+k+1 by omega,Eiter,Eiter]
    cases e : Estep a P with
    | none => rfl
    | some R => exact ih R

theorem E_add (p : Pat) (m k : ℕ) :
    E p (m+k) = (E p m).bind (fun q=>Eiter (fromEnd (p.getLast?.getD ([],0)).1 3) k q) := by
  unfold E
  cases e : p.getLast? with
  | none => rfl
  | some x => exact Eiter_add _ m k _

theorem E_prefix_at {P U Q : Pat} {m n : ℕ} (le : m≤n)
    (h : E P m=some U) (k : E P n=some Q) : U<+:Q := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [E_add P m d,h,Option.bind_some] at k
  exact Eiter_prefix _ d U Q k

/-- A later fan member has a paid step before the current child cut.
Natural indices are zero-based here, i.e. the raw child is m+1. -/
def LaterPaid (P Q : Pat) (i : ℕ) : Prop :=
  ∃ j>i, ∃ R, E P (j+1)=some R ∧ Paid Q R

theorem strict_E_iff_later_paid {P Q : Pat} {a b : O} {i : ℕ}
    (V : Valid P) (S : Stable P) (tag : Raw.case P=.limit)
    (ep : E P (i+1)=some Q) (p : HasRankRaw P a) (q : HasRankRaw Q b) :
    b<a ↔ LaterPaid P Q i := by
  cases p with
  | zero z | del z _ | succ z _ | trans z _ _ => rw [tag] at z; cases z
  | lim f ts tg es rr =>
    have Qv : Valid Q := raw_call_valid V (i:=i) (by simpa [rawStep,tag] using ep)
    have Qs : Stable Q := raw_stable V S ⟨i,by simpa [rawStep,tag] using ep⟩
    have er : ts i=Q := Option.some.inj ((es i).symm.trans ep)
    have eb := hasRankRaw_unique q (er ▸ rr i)
    constructor
    · intro bA
      obtain ⟨j,h⟩ := Ordinal.lt_iSup_iff.1 bA
      have mv : rawStep P j=some (ts j) := by simpa [rawStep,tag] using es j
      have rv := raw_call_valid V mv
      have rs := raw_stable V S ⟨j,mv⟩
      have k : i<j := by
        by_contra l
        have pr := E_prefix_at (Nat.succ_le_succ (Nat.le_of_not_gt l)) (es j) ep
        exact h.not_ge (prefix_rank_mono Qv Qs pr rv.base_len q (rr j))
      have pr := E_prefix_at (Nat.succ_le_succ k.le) ep (es j)
      exact ⟨j,k,ts j,es j,(strict_prefix_iff_paid rv rs q (rr j) pr Qv.base_len).1 h⟩
    · rintro ⟨j,l,R,e,w⟩
      have eq : ts j=R := Option.some.inj ((es j).symm.trans e)
      have mv : rawStep P j=some R := by simpa [rawStep,tag] using e
      have rv := raw_call_valid V mv
      have rs := raw_stable V S ⟨j,mv⟩
      have pr := E_prefix_at (Nat.succ_le_succ l.le) ep e
      exact ((strict_prefix_iff_paid rv rs q (eq ▸ rr j) pr Qv.base_len).2 w).trans_le
        (Ordinal.le_iSup f j)

/-- Executable certificate verification: no ordinals, equivalence oracle
or noncomputable operations enter the test. -/
def paidCheck (U P : Pat) (xs : List ℕ) : Bool :=
  match walk (stopped U) P xs with
  | none => false
  | some Q => decide (U≠Q ∧ Raw.case Q=.successor)

theorem paid_iff_check {U P} : Paid U P ↔ ∃ xs, paidCheck U P xs=true := by
  constructor
  · rintro ⟨xs,Q,h,d,c⟩
    exact ⟨xs,by simp [paidCheck,h,d,c]⟩
  · rintro ⟨xs,H⟩
    cases e : walk (stopped U) P xs with
    | none => simp [paidCheck,e] at H
    | some Q =>
      have m : U≠Q ∧ Raw.case Q=.successor := by simpa [paidCheck,e] using H
      exact ⟨xs,Q,e,m.1,m.2⟩


def strictCheck (P Q : Pat) (i : ℕ) (code : ℕ) : Bool :=
  let (j,xs) := Denumerable.ofNat (ℕ × List ℕ) code
  if i<j then
    match E P (j+1) with
    | some R => paidCheck Q R xs
    | none => false
  else false

theorem later_paid_iff_check {P Q i} : LaterPaid P Q i ↔ ∃ n, strictCheck P Q i n=true := by
  constructor
  · rintro ⟨j,l,R,e,H⟩
    obtain ⟨xs,t⟩ := paid_iff_check.1 H
    exact ⟨Encodable.encode (j,xs),by simp [strictCheck,l,e,t]⟩
  · rintro ⟨n,h⟩
    unfold strictCheck at h
    generalize d : Denumerable.ofNat (ℕ × List ℕ) n = z at h
    obtain ⟨j,xs⟩ := z
    dsimp only at h
    by_cases l : i < j
    · rw [if_pos l] at h
      cases e : E P (j+1) with
      | none => simp [e] at h
      | some R => exact ⟨j,l,R,e,paid_iff_check.2 ⟨xs,by simpa only [e] using h⟩⟩
    · simp only [if_neg l,Bool.false_eq_true] at h

theorem strict_E_iff_certificate {P Q : Pat} {a b : O} {i : ℕ}
    (V : Valid P) (S : Stable P) (tag : Raw.case P=.limit)
    (ep : E P (i+1)=some Q) (p : HasRankRaw P a) (q : HasRankRaw Q b) :
    b<a ↔ ∃ n, strictCheck P Q i n=true :=
  (strict_E_iff_later_paid V S tag ep p q).trans later_paid_iff_check


def strictEdgeWithin (P Q : Pat) (i fuel : ℕ) : Bool :=
  match Raw.case P with
  | .successor => true
  | .limit => (List.range (fuel+1)).any (strictCheck P Q i)
  | _ => false

theorem edgeWithin_mono {P Q i m n} (h : m≤n)
    (w : strictEdgeWithin P Q i m=true) : strictEdgeWithin P Q i n=true := by
  cases c : Raw.case P <;> simp only [strictEdgeWithin,c] at w ⊢
  all_goals try exact w
  rw [List.any_eq_true] at w ⊢
  obtain ⟨j,b,c⟩ := w
  exact ⟨j,List.mem_range.2 ((List.mem_range.1 b).trans_le (Nat.succ_le_succ h)),c⟩

theorem strict_edge_iff_budget {P Q : Pat} {a b : O} {i : ℕ}
    (V : Valid P) (S : Stable P) (hp : HasRankRaw P a) (hq : HasRankRaw Q b)
    (e : rawStep P i=some Q) : b<a ↔ ∃ fuel, strictEdgeWithin P Q i fuel=true := by
  cases hp with
  | zero c => simp [rawStep,c] at e
  | del c r =>
    by_cases i0 : i=0
    · have eq : P.dropLast=Q := Option.some.inj (by simpa [rawStep,c,i0] using e)
      rw [hasRankRaw_unique hq (eq ▸ r)]
      simp [strictEdgeWithin,c]
    · simp [rawStep,c,i0] at e
  | succ c r =>
    by_cases i0 : i=0
    · have eq : P.dropLast=Q := Option.some.inj (by simpa [rawStep,c,i0] using e)
      rw [hasRankRaw_unique hq (eq ▸ r)]
      simp [strictEdgeWithin,c]
    · simp [rawStep,c,i0] at e
  | trans c e' r =>
    by_cases i0 : i=0
    · have eq := Option.some.inj (by simpa [rawStep,c,i0,e'] using e)
      rw [hasRankRaw_unique hq (eq ▸ r)]
      simp [strictEdgeWithin,c]
    · simp [rawStep,c,i0] at e
  | lim f qs c e' r =>
    have ee : E P (i+1)=some Q := by simpa only [rawStep,c] using e
    rw [strict_E_iff_certificate V S c ee (.lim f qs c e' r) hq]
    simp only [strictEdgeWithin,c,List.any_eq_true,List.mem_range]
    exact ⟨fun ⟨n,w⟩=>⟨n,n,by omega,w⟩, fun ⟨_,n,_,w⟩=>⟨n,w⟩⟩

def pathWithin (fuel : ℕ) : Pat → List ℕ → Bool
  | _, [] => false
  | p, i::xs =>
    match rawStep p i with
    | none => false
    | some q => strictEdgeWithin p q i fuel || pathWithin fuel q xs

theorem pathWithin_mono {m n} (h : m≤n) (P : Pat) (xs : List ℕ)
    (w : pathWithin m P xs=true) : pathWithin n P xs=true := by
  induction xs generalizing P with
  | nil => exact w
  | cons i xs ih =>
    cases e : rawStep P i with
    | none => simpa only [pathWithin,e] using w
    | some Q =>
      simp only [pathWithin,e,Bool.or_eq_true] at w ⊢
      exact w.elim (Or.inl ∘ edgeWithin_mono h) (fun t=>Or.inr (ih Q t))

theorem rank_below_walk {P Q : Pat} {a : O} {xs : List ℕ}
    (h : HasRankRaw P a) (e : walk rawStep P xs=some Q) : ∃ b≤a, HasRankRaw Q b := by
  induction xs generalizing P a with
  | nil => exact ⟨_,le_rfl,(Option.some.inj e) ▸ h⟩
  | cons i xs ih =>
    obtain ⟨T,e,w⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨b,l,r⟩ := rank_below_call h ⟨i,e⟩
    obtain ⟨d,k,s⟩ := ih r w
    exact ⟨d,k.trans l,s⟩

/-- Exact semi-decision for a complete finite literal path, allowing
neutral deletions and transients as well as arbitrary E and M calls. -/
theorem strict_walk_iff_budget {P Q : Pat} {a b : O} {xs : List ℕ}
    (V : Valid P) (S : Stable P) (hp : HasRankRaw P a) (hq : HasRankRaw Q b)
    (w : walk rawStep P xs=some Q) : b<a ↔ ∃ fuel, pathWithin fuel P xs=true := by
  induction xs generalizing P a with
  | nil =>
    have eq := Option.some.inj w
    subst Q
    rw [hasRankRaw_unique hq hp]
    simp [pathWithin]
  | cons i xs ih =>
    obtain ⟨T,e,rest⟩ := Option.bind_eq_some_iff.mp w
    obtain ⟨d,da,hd⟩ := rank_below_call hp ⟨i,e⟩
    obtain ⟨x,xd,hx⟩ := rank_below_walk hd rest
    have bd : b≤d := (hasRankRaw_unique hq hx).symm ▸ xd
    have edge := strict_edge_iff_budget V S hp hd e
    have tail := ih (raw_call_valid V e) (raw_stable V S ⟨i,e⟩) hd rest
    constructor
    · intro ba
      by_cases l : d<a
      · obtain ⟨n,w⟩ := edge.1 l
        exact ⟨n,by simp [pathWithin,e,w]⟩
      · have eq : d=a := da.antisymm (le_of_not_gt l)
        obtain ⟨n,w⟩ := tail.1 (eq.symm ▸ ba)
        exact ⟨n,by simp [pathWithin,e,w]⟩
    · rintro ⟨n,Z⟩
      simp only [pathWithin,e,Bool.or_eq_true] at Z
      exact Z.elim (fun w=>bd.trans_lt (edge.2 ⟨n,w⟩)) (fun w=>(tail.2 ⟨n,w⟩).trans_le da)

theorem path_budget_witness {P Q : Pat} {a b : O} {xs : List ℕ}
    (V : Valid P) (S : Stable P) (hp : HasRankRaw P a) (hq : HasRankRaw Q b)
    (w : walk rawStep P xs=some Q) (strict : b<a) :
    ∃ n, pathWithin n P xs=true ∧ ∀ m<n,pathWithin m P xs=false := by
  have e := (strict_walk_iff_budget V S hp hq w).1 strict
  refine ⟨Nat.find e,Nat.find_spec e,fun m l=>?_⟩
  cases h : pathWithin m P xs with
  | false => rfl
  | true => exact (Nat.find_min e l h).elim


/-- The certificate interface covers every literal path from an actual
positive compact floor, with the endpoint rank supplied by the
path rather than assumed as an extra unranked-state oracle. -/
theorem compact_path_interface (n : ℕ) {Q : Pat} {xs : List ℕ}
    (w : walk rawStep (BOGainLimit.compact (n+1)) xs = some Q) :
    ∃ a, HasRankRaw Q a ∧
      (a < BOCutSeries.gain (n+1) ↔
        ∃ fuel, pathWithin fuel (BOGainLimit.compact (n+1)) xs=true) := by
  obtain ⟨a,_,h⟩ := rank_below_walk (BOGainLimit.compact_rank n) w
  exact ⟨a,h,strict_walk_iff_budget (BOGainLimit.compact_valid (n+1))
    (BOGainLimit.compact_stable (n+1)) (BOGainLimit.compact_rank n) h w⟩


def cost (P : Pat) : ℕ := if Raw.case P=.successor then 1 else 0

/-- Count literal successor moves, stopping the run exactly at U. -/
def paidWalk (U : Pat) : Pat → List ℕ → Option (Pat × ℕ)
  | p, [] => some (p,0)
  | p, i::xs => (stopped U p i).bind fun q =>
    (paidWalk U q xs).map fun z => (z.1,z.2+cost p)

def AtLeast (U P : Pat) (n : ℕ) : Prop :=
  ∃ xs Q k, paidWalk U P xs=some (Q,k) ∧ n≤k

theorem atLeast_zero (U P : Pat) : AtLeast U P 0 := ⟨[],P,0,rfl,le_rfl⟩

theorem atLeast_cons {U P Q : Pat} {i n : ℕ} (ne : U≠P)
    (e : rawStep P i=some Q) (h : AtLeast U Q n) : AtLeast U P (n+cost P) := by
  obtain ⟨xs,R,k,H,l⟩ := h
  exact ⟨i::xs,R,k+cost P,by simp [paidWalk,stopped,Ne.symm ne,e,H],Nat.add_le_add_right l _⟩

theorem relative_fin_complete {U P : Pat} {a : O} (H : Relative U P a) :
    ∀ n : ℕ, (n:O)≤a → AtLeast U P n := by
  induction H with
  | cut =>
    intro n h
    have z : n=0 := by exact_mod_cast (show (n:O)=0 from le_antisymm h zero_le)
    subst n; exact atLeast_zero ..
  | del ne t _ ih =>
    intro n h
    simpa [cost,t] using atLeast_cons ne (show rawStep _ 0=some _ by simp [rawStep,t]) (ih n h)
  | @succ p a ne t H ih =>
    intro n h
    cases n with
    | zero => exact atLeast_zero ..
    | succ n =>
      have l : (n:O)≤a := by
        rw [Nat.cast_succ,←succ_eq_add_one,←succ_eq_add_one,Order.succ_le_succ_iff] at h
        exact h
      simpa [cost,t,Nat.succ_eq_add_one] using
        atLeast_cons ne (show rawStep p 0=some p.dropLast by simp [rawStep,t]) (ih n l)
  | trans ne t run _ ih =>
    intro n h
    simpa [cost,t] using atLeast_cons ne (show rawStep _ 0=some _ by simp [rawStep,t,run]) (ih n h)
  | lim f qs ne t e H ih =>
    intro n h
    cases n with
    | zero => exact atLeast_zero ..
    | succ n =>
      have l : (n:O) < ⨆ i, f i := (by simp : (n:O) < ((n+1:ℕ):O)).trans_le h
      obtain ⟨i,p⟩ := Ordinal.lt_iSup_iff.1 l
      have h' : ((n+1:ℕ):O) ≤ f i := by rw [Nat.cast_succ]; exact add_one_le_of_lt p
      simpa [cost,t] using
        atLeast_cons ne (by simpa only [rawStep,t] using e i) (ih i (n+1) h')

theorem relative_cost_step {U P Q : Pat} {a : O} {i : ℕ}
    (H : Relative U P a) (e : stopped U P i=some Q) :
    ∃ b, Relative U Q b ∧ b+(cost P:O) ≤ a := by
  by_cases t : Raw.case P=.successor
  · cases H with
    | cut => simp [stopped] at e
    | del _ c _ | trans _ c _ _ | lim _ _ _ c _ _ => rw [t] at c; cases c
    | @succ p a ne _ h =>
      by_cases i0 : i=0
      · have eq : P.dropLast=Q := Option.some.inj (by simpa [stopped,Ne.symm ne,rawStep,t,i0] using e)
        exact ⟨a,eq ▸ h,by simp [cost,t]⟩
      · simp [stopped,Ne.symm ne,rawStep,t,i0] at e
  · obtain ⟨b,l,r⟩ := relative_stopped H e
    exact ⟨b,r,by simpa [cost,t] using l⟩

theorem relative_fin_sound {U P Q : Pat} {a : O} {xs : List ℕ} {k : ℕ}
    (H : Relative U P a) (e : paidWalk U P xs=some (Q,k)) : (k:O)≤a := by
  induction xs generalizing P Q a k with
  | nil =>
    have eq : 0=k := congrArg Prod.snd (Option.some.inj e)
    rw [←eq,Nat.cast_zero]
    exact zero_le
  | cons i xs ih =>
    obtain ⟨T,w,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨⟨R,j⟩,r,f⟩ := Option.map_eq_some_iff.mp e
    have kj : j+cost P=k := congrArg Prod.snd f
    obtain ⟨b,B,l⟩ := relative_cost_step H w
    have m := ih B r
    rw [←kj,Nat.cast_add]
    exact (add_le_add m le_rfl).trans l

/-- Every finite paid-width lower bound on the absolute prefix gap is
witnessed by one finite literal stopped computation, and conversely. -/
theorem prefix_fin_gap {U P : Pat} {a b : O}
    (v : Valid P) (s : Stable P) (u : HasRankRaw U a) (r : HasRankRaw P b)
    (pre : U<+:P) (len : 2≤U.length) (n : ℕ) :
    a+(n:O) ≤ b ↔ AtLeast U P n := by
  obtain ⟨g,H,e⟩ := (rank_iff_relative u v s pre len).1 r
  rw [e,add_le_add_iff_left]
  constructor
  · exact relative_fin_complete H n
  · rintro ⟨xs,Q,k,w,l⟩
    exact (by exact_mod_cast l : (n:O)≤(k:O)).trans (relative_fin_sound H w)

theorem E_fin_gap {P Q : Pat} {a b : O} {i n : ℕ}
    (V : Valid P) (S : Stable P) (tag : Raw.case P=.limit)
    (ep : E P (i+1)=some Q) (p : HasRankRaw P a) (q : HasRankRaw Q b)
    (N : 0<n) : b+(n:O)≤a ↔ ∃ j>i, ∃ R, E P (j+1)=some R ∧ AtLeast Q R n := by
  cases p with
  | zero z | del z _ | succ z _ | trans z _ _ => rw [tag] at z; cases z
  | lim f ts tg es rr =>
    have Qv : Valid Q := raw_call_valid V (i:=i) (by simpa [rawStep,tag] using ep)
    have Qs : Stable Q := raw_stable V S ⟨i,by simpa [rawStep,tag] using ep⟩
    constructor
    · intro ba
      obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
      rw [Nat.cast_succ,←add_assoc,←succ_eq_add_one,Order.succ_le_iff] at ba
      obtain ⟨j,h⟩ := Ordinal.lt_iSup_iff.1 ba
      have mv : rawStep P j=some (ts j) := by simpa [rawStep,tag] using es j
      have rv := raw_call_valid V mv
      have rs := raw_stable V S ⟨j,mv⟩
      have l : b < f j := le_self_add.trans_lt h
      have k' : i<j := by
        by_contra z
        have pr := E_prefix_at (Nat.succ_le_succ (Nat.le_of_not_gt z)) (es j) ep
        exact l.not_ge (prefix_rank_mono Qv Qs pr rv.base_len q (rr j))
      have pr := E_prefix_at (Nat.succ_le_succ k'.le) ep (es j)
      refine ⟨j,k',ts j,es j,(prefix_fin_gap rv rs q (rr j) pr Qv.base_len _).1 ?_⟩
      rw [Nat.cast_succ,←add_assoc]
      exact add_one_le_of_lt h
    · rintro ⟨j,l,R,e,w⟩
      have eq : ts j=R := Option.some.inj ((es j).symm.trans e)
      have mv : rawStep P j=some R := by simpa [rawStep,tag] using e
      have rv := raw_call_valid V mv
      have rs := raw_stable V S ⟨j,mv⟩
      have pr := E_prefix_at (Nat.succ_le_succ l.le) ep e
      exact ((prefix_fin_gap rv rs q (eq ▸ rr j) pr Qv.base_len n).2 w).trans
        (Ordinal.le_iSup f j)

#print axioms strict_prefix_iff_paid
#print axioms strict_E_iff_later_paid
#print axioms strict_E_iff_certificate
#print axioms strict_walk_iff_budget
#print axioms path_budget_witness
#print axioms compact_path_interface
#print axioms prefix_fin_gap
#print axioms E_fin_gap
end LogicUnity.CrossRepo.DotConeDescent

