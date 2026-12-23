import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRead
import LogicUnity.CrossRepo.DotCrossRootJunkNamedClear
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawRankCutCertificates
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Joint RoadCrossRoot.Walk RoadCrossRoot.Compose
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open OmegaLinedSeeds Trial
open DotCrossRootCrossingOmega DotCrossRootJunkWord
open scoped Ordinal
private abbrev O := Ordinal.{0}

def noteNameR (f : ℕ) (n : NONote) : Option CutAddr :=
  Tm.termName epsStep f (Tm.ofNote n.val)

theorem noteNameR_sound {f : ℕ} {n : NONote} {i : CutAddr} (r : noteNameR f n=some i) :
    denotesE epsStep i n.repr := by
  obtain ⟨a,b⟩ := Tm.ofNote_spec n.property
  have l : (Tm.ofNote n.val).val<powerLimit := by rw [b];exact small_limit (LogicUnity.CrossRepo.RnLowChains.note_repr_lt_epsilon n.val)
  have d := Tm.termName_sound epsilon_jump a l r
  rwa [b] at d

theorem noteNameR_settles (n : NONote) :
    ∃ i,Settles (fun f=>noteNameR f n) i ∧ denotesE epsStep i n.repr := by
  obtain ⟨a,b⟩ := Tm.ofNote_spec n.property
  have l : (Tm.ofNote n.val).val<powerLimit := by rw [b];exact small_limit (LogicUnity.CrossRepo.RnLowChains.note_repr_lt_epsilon n.val)
  obtain ⟨i,s⟩ := (termName_ev (Tm.ofNote n.val)).settle (Tm.termName_halts epsilon_jump a l)
  obtain ⟨N,e⟩ := s
  exact ⟨i,⟨N,e⟩,noteNameR_sound (e N le_rfl)⟩

def omegaNote : NONote := pow (NONote.ofNat 1)
theorem nat_repr (n : ℕ) : (NONote.ofNat n).repr=(n:O) := by
  change (ONote.ofNat n).repr=(n:O)
  exact ONote.repr_ofNat n
theorem omega_repr : omegaNote.repr=(ω:O) := by
  rw [omegaNote,repr_pow,nat_repr,Nat.cast_one,opow_one]

def addNote (f : ℕ) (i : CutAddr) (n : NONote) : Option CutAddr :=
  (noteNameR f n).bind fun j=>addR epsStep f i j
theorem addNote_sound {f : ℕ} {i j : CutAddr} {x : O} {n : NONote}
    (di : denotesE epsStep i x) (r : addNote f i n=some j) : denotesE epsStep j (x+n.repr) := by
  obtain ⟨k,d,e⟩ := Option.bind_eq_some_iff.mp r
  exact addR_sound epsilon_jump di (noteNameR_sound d) e
theorem addNote_settles {i : CutAddr} {x : O} (di : denotesE epsStep i x) (n : NONote) :
    ∃ j,Settles (fun f=>addNote f i n) j ∧ denotesE epsStep j (x+n.repr) := by
  obtain ⟨k,s,d⟩ := noteNameR_settles n
  obtain ⟨j,t,e⟩ := addR_settles epsilon_jump di d
  exact ⟨j,s.bind (q:=fun f k=>addR epsStep f i k) t,e⟩

def closeName (rec : Pat→Option CutAddr) (f : ℕ) (P : Pat) : Option CutAddr :=
  let H := P.take (P.length-3)
  if P=close H then (readFast f H).bind fun k=>(rec H).bind fun i=>addNote f i (NONote.ofNat (k+3)) else none

def crossOmegaName (rec : Pat→Option CutAddr) (f : ℕ) (P : Pat) : Option CutAddr :=
  let H := P.take (P.length-4)
  if P=crossingOmega H then (readFast f H).bind fun _=>(rec H).bind fun i=>addNote f i omegaNote else none

theorem closeName_sound {rec : Pat→Option CutAddr}
    (rs : ∀ {P i},Low P→ rec P=some i→∃ x,HasRankRaw P x ∧ denotesE epsStep i x)
    {f : ℕ} {P : Pat} {i : CutAddr} (l : Low P) (e : closeName rec f P=some i) :
    ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  unfold closeName at e
  dsimp only at e
  split at e
  next eq =>
    obtain ⟨k,ek,r⟩ := Option.bind_eq_some_iff.mp e
    have fk := readFast_sound f ek
    obtain ⟨j,ej,r⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨x,hx,d⟩ := rs (reach_low (close_reaches fk) (eq ▸ l)) ej
    have di := addNote_sound d r
    rw [nat_repr] at di
    exact ⟨_,eq.symm ▸ close_rank fk hx,di⟩
  next => contradiction

theorem crossOmegaName_sound {rec : Pat→Option CutAddr}
    (rs : ∀ {P i},Low P→ rec P=some i→∃ x,HasRankRaw P x ∧ denotesE epsStep i x)
    {f : ℕ} {P : Pat} {i : CutAddr} (l : Low P) (e : crossOmegaName rec f P=some i) :
    ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  unfold crossOmegaName at e
  dsimp only at e
  split at e
  next eq =>
    obtain ⟨k,ek,r⟩ := Option.bind_eq_some_iff.mp e
    have fk := readFast_sound f ek
    obtain ⟨j,ej,r⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨x,hx,d⟩ := rs (reach_low (crossingOmega_reaches fk) (eq ▸ l)) ej
    have di := addNote_sound d r
    rw [omega_repr] at di
    exact ⟨_,eq.symm ▸ crossingOmega_rank fk hx,di⟩
  next => contradiction

theorem close_take (H : Pat) : (close H).take ((close H).length-3)=H := by
  rw [close_block]
  simp [block]
theorem crossOmega_take (H : Pat) : (crossingOmega H).take ((crossingOmega H).length-4)=H := by
  unfold crossingOmega
  rw [close_block]
  simp [block,List.append_assoc]

theorem closeName_settles {rec : ℕ→Pat→Option CutAddr} {H : Pat} {k : ℕ} (fl : Flat H k)
    {i : CutAddr} {x : O} (s : Settles (fun f=>rec f H) i) (d : denotesE epsStep i x) :
    ∃ j,Settles (fun f=>closeName (rec f) f (close H)) j ∧ denotesE epsStep j (x+((k+3:ℕ):O)) := by
  obtain ⟨A,ha⟩ := readFast_settles fl
  obtain ⟨j,t,e⟩ := addNote_settles d (NONote.ofNat (k+3))
  obtain ⟨B,sb⟩ := s.bind (q:=fun f i=>addNote f i (NONote.ofNat (k+3))) t
  refine ⟨j,⟨max A B,fun f hf=>?_⟩,?_⟩
  · unfold closeName
    dsimp only
    rw [close_take,if_pos rfl,ha f ((le_max_left ..).trans hf),Option.bind_some]
    exact sb f ((le_max_right ..).trans hf)
  · rwa [nat_repr] at e

theorem crossOmegaName_settles {rec : ℕ→Pat→Option CutAddr} {H : Pat} {k : ℕ} (fl : Flat H k)
    {i : CutAddr} {x : O} (s : Settles (fun f=>rec f H) i) (d : denotesE epsStep i x) :
    ∃ j,Settles (fun f=>crossOmegaName (rec f) f (crossingOmega H)) j ∧ denotesE epsStep j (x+ω) := by
  obtain ⟨A,ha⟩ := readFast_settles fl
  obtain ⟨j,t,e⟩ := addNote_settles d omegaNote
  obtain ⟨B,sb⟩ := s.bind (q:=fun f i=>addNote f i omegaNote) t
  refine ⟨j,⟨max A B,fun f hf=>?_⟩,?_⟩
  · unfold crossOmegaName
    dsimp only
    rw [crossOmega_take,if_pos rfl,ha f ((le_max_left ..).trans hf),Option.bind_some]
    exact sb f ((le_max_right ..).trans hf)
  · rwa [omega_repr] at e

/-- Add a genuinely crossing low-cut constructor as a recursive leaf
clause for the existing exact comparator; no enumeration of E children. -/
def CrossLevel (K : Pat→Prop) : ℕ→Pat→Prop
  | 0=>K
  | d+1=>fun P=>CrossLevel K d P ∨
    (∃ H k,P=close H ∧ Flat H k ∧ JointInput (CrossLevel K d) H) ∨
    (∃ H k,P=crossingOmega H ∧ Flat H k ∧ JointInput (CrossLevel K d) H)

def crossSupply (g : Clause) : ℕ→Clause
  | 0=>g
  | d+1=>fun f P=>(crossSupply g d f P).orElse fun _=>
    firstSome (fun k=>(closeName (compJ (crossSupply g d) f k) f P).orElse fun _=>
      crossOmegaName (compJ (crossSupply g d) f k) f P) (f+1)

theorem crossSupply_sound {g : Clause} (sd : SoundOn Low g) : ∀ d,SoundOn Low (crossSupply g d)
  | 0=>sd
  | d+1=>by
    intro l h
    rename_i P f i
    unfold crossSupply at h
    rcases Tm.orElse_cases h with h|h
    · exact crossSupply_sound sd d l h
    · obtain ⟨k,h⟩ := firstSome_some h
      have r : ∀ {P i},Low P→compJ (crossSupply g d) f k P=some i→∃ x,HasRankRaw P x ∧ denotesE epsStep i x :=
        fun lp ep=>(compJ_sound low_closed (crossSupply_sound sd d) f k lp ep).2
      rcases Tm.orElse_cases h with h|h
      · exact closeName_sound r l h
      · exact crossOmegaName_sound r l h

theorem crossSupply_settles {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) :
    ∀ d,SettlesOn (fun P=>Valid P ∧ Low P ∧ CrossLevel K d P) (crossSupply g d)
  | 0=>st
  | d+1=>by
    intro h
    rename_i P
    rcases h with ⟨v,l,h|h|h⟩
    · obtain ⟨N,a⟩ := crossSupply_settles sd st d ⟨v,l,h⟩
      exact ⟨N,fun f hf=>orElse_some' (a f hf)⟩
    · obtain ⟨H,n,rfl,fl,p⟩ := h
      have lp := reach_low (close_reaches fl) l
      have sd' : SoundOn Low (crossSupply g d) := crossSupply_sound sd d
      have st' : SettlesOn (fun P=>Valid P ∧ Low P ∧ CrossLevel K d P) (crossSupply g d) := crossSupply_settles sd st d
      have p' := (low_leaves p lp).done low_closed sd' st' lp
      obtain ⟨K,hK⟩ := p'.settle low_closed sd' lp
      obtain ⟨i,x,si,di⟩ := hK K le_rfl
      obtain ⟨j,⟨N,hN⟩,dj⟩ := closeName_settles fl si di
      refine ⟨max K N,fun f hf=>orElse_some (firstSome_hits (c:=K) (orElse_some' ?_) (by omega))⟩
      have eq := hN f ((le_max_right ..).trans hf)
      dsimp only at eq
      rw [eq];rfl
    · obtain ⟨H,n,rfl,fl,p⟩ := h
      have lp := reach_low (crossingOmega_reaches fl) l
      have sd' : SoundOn Low (crossSupply g d) := crossSupply_sound sd d
      have st' : SettlesOn (fun P=>Valid P ∧ Low P ∧ CrossLevel K d P) (crossSupply g d) := crossSupply_settles sd st d
      have p' := (low_leaves p lp).done low_closed sd' st' lp
      obtain ⟨K,hK⟩ := p'.settle low_closed sd' lp
      obtain ⟨i,x,si,di⟩ := hK K le_rfl
      obtain ⟨j,⟨N,hN⟩,dj⟩ := crossOmegaName_settles fl si di
      refine ⟨max K N,fun f hf=>orElse_some (firstSome_hits (c:=K) (orElse_some ?_) (by omega))⟩
      have eq := hN f ((le_max_right ..).trans hf)
      dsimp only at eq
      rw [eq];rfl

def nameCrossWith (g : Clause) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  firstSome (fun d=>nameJ (crossSupply g d) fuel P) (fuel+1)

theorem nameCrossWith_sound {g : Clause} (sd : SoundOn Low g) {fuel : ℕ} {P : Pat} {i : CutAddr}
    (l : Low P) (h : nameCrossWith g fuel P=some i) :
    Valid P ∧ ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  obtain ⟨d,h⟩ := firstSome_some h
  exact nameJ_sound low_closed (crossSupply_sound sd d) l h

theorem nameCrossWith_total {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) {d : ℕ} {P : Pat} {x : O}
    (h : JointInput (CrossLevel K d) P) (t : Target P x) :
    ∃ N,∀ f,N≤f→∃ i,nameCrossWith g f P=some i ∧ denotesE epsStep i x := by
  have l : Low P := ⟨x,t.2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed (crossSupply_sound sd d) (crossSupply_settles sd st d) (low_leaves h l) l
  refine ⟨max N d,fun f hf=>?_⟩
  have h : (nameCrossWith g f P).isSome=true :=
    firstSome_hits (c:=d) (a f ((le_max_left ..).trans hf)) (by omega)
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_,y,r,di⟩ := nameCrossWith_sound sd l e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ di⟩

#print axioms closeName_sound
#print axioms crossOmegaName_sound
#print axioms closeName_settles
#print axioms crossOmegaName_settles
#print axioms nameCrossWith_total
end LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler
