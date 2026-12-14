import LogicUnity.CrossRepo.RawAffineProjection
import LogicUnity.CrossRepo.RawFiniteReachMemo
import LogicUnity.CrossRepo.RawFixedShadowBarrier

/-! A conditional lift can choose a different literal pointer in each
row occurrence. Finite windows, not isolated per-edge lifts, are
the right compatibility tests for trying to rank a whole spine. -/
namespace LogicUnity.CrossRepo.RawAdaptiveShadow

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawMacroLeaves RawCallOrder RawLiteralReach
open LogicUnity.CrossRepo.RawPointerWords RawPointerAccessible RawNodeProjection
open LogicUnity.CrossRepo.RawAffineProjection RawFiniteReach RawInfiniteDichotomy
open LogicUnity.CrossRepo.RawMinimalBadSpine

private theorem finite_choose_forever {α : Type*} {S : Set α} (fin : S.Finite)
    {F : ℕ → α → Prop} (down : ∀ {x i j}, i≤j → F j x → F i x)
    (every : ∀ k,∃ x∈S,F k x) : ∃ x∈S,∀ k,F k x := by
  classical
  by_contra! no
  have witness (x : α) : ∃ k,x∈S → ¬F k x := by
    by_cases h : x∈S
    · obtain ⟨k,bad⟩ := no x h
      exact ⟨k,fun _=>bad⟩
    · exact ⟨0,fun mem=>(h mem).elim⟩
  choose k hk using witness
  let M := fin.toFinset.sup k
  obtain ⟨x,m,h⟩ := every M
  exact hk x m (down (Finset.le_sup (f:=k) ((fin.mem_toFinset).2 m)) h)

def Window {α : Type*} (layers : ℕ → Set α) (R : α → α → Prop) :
    ℕ → ℕ → α → Prop
  | n,0,x => x∈layers n
  | n,k+1,x => x∈layers n ∧ ∃ y,R y x ∧ Window layers R (n+1) k y

private theorem window_first {α : Type*} {layers : ℕ → Set α} {R : α → α → Prop}
    {n k : ℕ} {x : α} (a : Window layers R n k x) : x∈layers n := by
  cases k
  · exact a
  · exact a.1

private theorem window_shorter {α : Type*} {layers : ℕ → Set α} {R : α → α → Prop}
    {n k l : ℕ} {x : α} (le : k≤l) (long : Window layers R n l x) :
    Window layers R n k x := by
  induction k generalizing l n x with
  | zero => exact window_first long
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      obtain ⟨h,y,e,stay⟩ := long
      exact ⟨h,y,e,ih (by omega) stay⟩

/-- Finiteness is only required layer by layer; there need not be a
common finite alphabet of reps for the entire growing spine. -/
theorem infinite_lift_of_all_windows {α : Type*} {layers : ℕ → Set α} {R : α → α → Prop}
    (fin : ∀ n,(layers n).Finite) {N : ℕ}
    (every : ∀ k,∃ x,Window layers R N k x) :
    ∃ u : ℕ → α, (∀ n,u n∈layers (N+n)) ∧ ∀ n,R (u (n+1)) (u n) := by
  classical
  have start := finite_choose_forever (F:=fun k x => Window layers R N k x) (fin N) (fun le h=>window_shorter le h)
    (fun k=>let ⟨x,h⟩ := every k; ⟨x,window_first h,h⟩)
  obtain ⟨first,_,live⟩ := start
  let A := {p : ℕ × α // ∀ k,Window layers R p.1 k p.2}
  have next (s : A) :
      ∃ t : A,t.val.1=s.val.1+1 ∧ R t.val.2 s.val.2 := by
    let V : Set α := {x | x∈layers (s.val.1+1) ∧ R x s.val.2}
    have fV : V.Finite := (fin _).subset (fun _ h=>h.1)
    have long (k : ℕ) : ∃ x∈V,Window layers R (s.val.1+1) k x := by
      have h := s.prop (k+1)
      obtain ⟨_,y,e,go⟩ := h
      exact ⟨y,⟨window_first go,e⟩,go⟩
    obtain ⟨y,mem,go⟩ := finite_choose_forever (F:=fun k x => Window layers R (s.val.1+1) k x) fV (fun le h=>window_shorter le h) long
    exact ⟨⟨(s.val.1+1,y),go⟩,rfl,mem.2⟩
  choose step hstep using next
  let s : ℕ → A := Nat.rec ⟨(N,first),live⟩ (fun _ m => step m)
  have layer (n : ℕ) : (s n).val.1=N+n := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hstep (s n)).1.trans (congrArg (·+1) ih)
  exact ⟨fun n=>(s n).val.2,fun n=>layer n ▸ window_first ((s n).prop 0),
    fun n=>(hstep (s n)).2⟩

def LiteralPort (r : Row × ℕ) (p : ℕ) : Prop :=
  let n := fromEnd r.1 2
  let a := fromEnd r.1 3
  if 3≤a ∧ r=nodeRow a n then p=a
  else (p=0 ∧ ∃ x∈r.1,x<3) ∨ (3≤p ∧ p<n ∧ p∈r.1)

def WordLift (P : Pat) (w : Word) : Prop :=
  Allowed w ∧ List.Forall₂ LiteralPort (P.drop 2) w

def lifts (P : Pat) : Set Pat := {Q | ∃ w,WordLift P w ∧ Q=encode w}

theorem lifts_pure {P Q : Pat} (h : Q∈lifts P) : Valid Q ∧ Pure Q := by
  obtain ⟨w,ok,rfl⟩ := h
  exact ⟨encode_valid_iff.2 ok.1,encode_pure ok.1⟩

theorem lifts_ranked {P Q : Pat} (h : Q∈lifts P) : Ranked Q :=
  pure_ranked Q (lifts_pure h).1 (lifts_pure h).2

theorem lifts_finite (P : Pat) : (lifts P).Finite := by
  classical
  letI : Finite (Short (P.length+2)) := short_finite _
  let incl (Q : lifts P) : Short (P.length+2) := ⟨Q.val,(lifts_pure Q.prop).1,by
    obtain ⟨w,h,e⟩ := Q.prop
    rw [e,enc_len,←h.2.length_eq,List.length_drop]
    omega⟩
  letI : Finite ↑(lifts P) := Finite.of_injective incl (fun _ _ h=>Subtype.ext (congrArg (fun R : Short (P.length+2) => R.val) h))
  exact Set.toFinite _

/-- The failure on an entire window is mandatory. Successes on
separate isolated edges might use mutually incompatible lifts. -/
theorem finite_window_obstruction (w : ℕ → Pat) :
    ∀ N,∃ k,¬∃ Q,Window (fun n=>lifts (w n)) (TransGen (StepR rawStep)) N k Q := by
  intro N
  by_contra! h
  obtain ⟨u,fits,down⟩ := infinite_lift_of_all_windows (fun n=>lifts_finite (w n)) h
  have start := (ranked_iff_acc (lifts_pure (fits 0)).1).1 (lifts_ranked (fits 0))
  exact (not_acc_iff_exists_descending_chain.mpr ⟨u,rfl,down⟩) start.transGen

/-- On literal-port lifts, the bounded graph computes the real pure
transition, not just an implication about the relaxed graph. -/
theorem window_edge_query {P P' Q Q' : Pat} (h : Q∈lifts P) (g : Q'∈lifts P') :
    TransGen (StepR rawStep) Q' Q ↔ Q'≠Q ∧
      rankFreeReachQuery Q Q' (lifts_pure h).1
        (pure_stable (lifts_pure h).1 (lifts_pure h).2) (lifts_pure g).1.base_len = true := by
  have v := (lifts_pure h).1
  have st := pure_stable v (lifts_pure h).2
  have q2 := (lifts_pure g).1.base_len
  rw [rankedReachQuery_correct v st (lifts_ranked h) q2,Reaches,reflTransGen_iff_eq_or_transGen]
  constructor
  · intro edge
    refine ⟨fun eq=>?_ , .inr edge⟩
    subst Q'
    exact RawNoCycles.no_valid_cycle v edge
  · rintro ⟨ne,rfl|has⟩
    · exact (ne rfl).elim
    · exact has

/-- The finite literal choices, with validity separately checked by
the executable pure syntax checker. -/
def literalOptions (r : Row×ℕ) : List ℕ :=
  let n := fromEnd r.1 2
  let a := fromEnd r.1 3
  if 3≤a ∧ r=nodeRow a n then [a]
  else (if r.1.any (fun x=>decide (x<3)) then [0] else []) ++
    r.1.filter (fun p=>decide (3≤p ∧ p<n))

theorem mem_literalOptions {r : Row×ℕ} {p : ℕ} :
    p∈literalOptions r ↔ LiteralPort r p := by
  unfold literalOptions LiteralPort
  dsimp only
  split
  · exact List.mem_singleton
  · rw [List.mem_append,List.mem_filter,decide_eq_true_eq]
    have test : (r.1.any (fun x=>decide (x<3)))=true ↔ ∃ x∈r.1,x<3 := by
      simp [List.any_eq_true]
    constructor
    · rintro (root|ref)
      · split at root
        · exact .inl ⟨List.mem_singleton.mp root,test.1 ‹r.1.any _=true›⟩
        · contradiction
      · exact .inr ⟨ref.2.1,ref.2.2,ref.1⟩
    · rintro (⟨rfl,q⟩|⟨lo,hi,m⟩)
      · exact .inl (by simp [test.2 q])
      · exact .inr ⟨m,lo,hi⟩

def literalWords : Pat → List Word
  | [] => [[]]
  | r::P => (literalOptions r).flatMap fun p => (literalWords P).map (p :: ·)

theorem mem_literalWords {P : Pat} {w : Word} :
    w∈literalWords P ↔ List.Forall₂ LiteralPort P w := by
  induction P generalizing w with
  | nil => simp [literalWords,List.forall₂_nil_left_iff]
  | cons r P ih =>
    simp only [literalWords,List.mem_flatMap,List.mem_map,mem_literalOptions,ih,List.forall₂_cons_left_iff]
    constructor
    · rintro ⟨p,ok,z,yes,rfl⟩
      exact ⟨p,z,ok,yes,rfl⟩
    · rintro ⟨p,z,ok,yes,rfl⟩
      exact ⟨p,ok,z,yes,rfl⟩

def candidateTapes (P : Pat) : List Pat :=
  (literalWords (P.drop 2)).filterMap fun w =>
    if OmegaLinedSeeds.patternSyntax (encode w) then some (encode w) else none

theorem mem_candidateTapes {P Q : Pat} : Q∈candidateTapes P ↔ Q∈lifts P := by
  unfold candidateTapes
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨w,inW,eq⟩
    split at eq
    · rename_i valid
      exact ⟨w,⟨encode_valid_iff.1 (valid_iff_syntax.2 valid),mem_literalWords.1 inW⟩,
        (Option.some.inj eq).symm⟩
    · contradiction
  · rintro ⟨w,ok,rfl⟩
    have v := valid_iff_syntax.1 (encode_valid_iff.2 ok.1)
    exact ⟨w,mem_literalWords.2 ok.2,by simp [v]⟩

abbrev State (P : Pat) := {Q : Pat // Q∈lifts P}

def candidates (P : Pat) : List (State P) :=
  (candidateTapes P).attach.map fun q=>⟨q.val,mem_candidateTapes.1 q.prop⟩

theorem mem_candidates {P : Pat} (q : State P) : q∈candidates P := by
  apply List.mem_map.2
  exact ⟨⟨q.val,mem_candidateTapes.2 q.prop⟩,by simp,rfl⟩

def pureEdge {P P' : Pat} (Q : State P) (R : State P') : Bool :=
  decide (R.val≠Q.val) &&
  rankFreeReachQuery Q.val R.val (lifts_pure Q.prop).1
    (pure_stable (lifts_pure Q.prop).1 (lifts_pure Q.prop).2) (lifts_pure R.prop).1.base_len

theorem pureEdge_correct {P P' : Pat} (Q : State P) (R : State P') :
    pureEdge Q R=true ↔ TransGen (StepR rawStep) R.val Q.val := by
  unfold pureEdge
  rw [Bool.and_eq_true,decide_eq_true_eq]
  exact (window_edge_query Q.prop R.prop).symm

/-- Suffix-to-prefix provenance for the dynamic program. -/
def WindowTo {α : Type*} (layers : ℕ → Set α) (R : α → α → Prop) :
    ℕ → ℕ → α → α → Prop
  | n,0,x,y => x=y ∧ x∈layers n
  | n,k+1,x,y => x∈layers n ∧ ∃ z,R z x ∧ WindowTo layers R (n+1) k z y

private theorem window_to_exists {α : Type*} {layers : ℕ → Set α} {R : α → α → Prop}
    {n k : ℕ} {x : α} : Window layers R n k x ↔ ∃ y,WindowTo layers R n k x y := by
  induction k generalizing n x with
  | zero =>
    exact ⟨fun h=>⟨x,rfl,h⟩,fun ⟨_,_,h⟩=>h⟩
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨mem,z,step,endW⟩ := h
      obtain ⟨y,con⟩ := ih.1 endW
      exact ⟨y,mem,z,step,con⟩
    · rintro ⟨y,mem,z,step,con⟩
      exact ⟨mem,z,step,ih.2 ⟨y,con⟩⟩

private theorem window_to_last {α : Type*} {layers : ℕ → Set α} {R : α → α → Prop}
    {n k : ℕ} {x y : α} (path : WindowTo layers R n k x y) : y∈layers (n+k) := by
  induction k generalizing n x with
  | zero =>
    obtain ⟨rfl,mem⟩ := path
    exact mem
  | succ k ih =>
    obtain ⟨_,z,_,trail⟩ := path
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (n:=n+1) (x:=z) trail

private theorem window_to_snoc {α : Type*} {layers : ℕ → Set α} {R : α → α → Prop}
    {n k : ℕ} {x y : α} :
    WindowTo layers R n (k+1) x y ↔
      ∃ z,WindowTo layers R n k x z ∧ R y z ∧ y∈layers (n+k+1) := by
  induction k generalizing n x y with
  | zero =>
    constructor
    · rintro ⟨mem,z,step,eq,last⟩
      subst z
      exact ⟨x,⟨rfl,mem⟩,step,last⟩
    · rintro ⟨z,⟨eq,mem⟩,step,last⟩
      subst z
      exact ⟨mem,y,step,rfl,last⟩
  | succ k ih =>
    constructor
    · rintro ⟨mem,u,step,trail⟩
      obtain ⟨z,short,final,fit⟩ := ih.1 trail
      exact ⟨z,⟨mem,u,step,short⟩,final,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using fit⟩
    · rintro ⟨z,⟨mem,u,step,short⟩,final,fit⟩
      exact ⟨mem,u,step,ih.2 ⟨z,short,final,
        by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using fit⟩⟩

theorem lift_length {P Q : Pat} (h : Q∈lifts P) : Q.length=P.length-2+2 := by
  obtain ⟨w,ok,rfl⟩ := h
  rw [enc_len,←ok.2.length_eq,List.length_drop]

private def renderSource {P : Pat} (L : ℕ) (enough : 2≤L) (p : State P) : Pat×List Pat :=
  let I := lifts_pure p.prop
  (p.val,cappedClosure L I.1 (pure_stable I.1 I.2) enough)

/-- Share a single memoized cap closure across all candidate
targets in the same next layer. -/
def advanceLifts {P : Pat} (old : List (State P)) (P' : Pat) : List (State P') :=
  let cap := P'.length-2+2
  let table := old.map (renderSource cap (by omega))
  (candidates P').filter fun q => table.any fun report =>
    decide (q.val≠report.1 ∧ q.val∈report.2)

private theorem advanceLifts_correct {P P' : Pat} (old : List (State P)) (q : State P') :
    q∈advanceLifts old P' ↔ ∃ p∈old,TransGen (StepR rawStep) q.val p.val := by
  have len := lift_length q.prop
  unfold advanceLifts
  rw [List.mem_filter,List.any_eq_true]
  have edge (p : State P) :
      q.val≠(renderSource (P'.length-2+2) (by omega) p).1 ∧
        q.val∈(renderSource (P'.length-2+2) (by omega) p).2 ↔
          TransGen (StepR rawStep) q.val p.val := by
    unfold renderSource
    dsimp only
    rw [mem_cappedClosure,←len,←cap_reaches_exact (lifts_pure p.prop).1
      (pure_stable (lifts_pure p.prop).1 (lifts_pure p.prop).2) (lifts_ranked p.prop) (lifts_pure q.prop).1.base_len,
      Reaches,reflTransGen_iff_eq_or_transGen]
    constructor
    · rintro ⟨no,eq|r⟩
      · exact (no eq.symm).elim
      · exact r
    · intro h
      exact ⟨fun eq=>RawNoCycles.no_valid_cycle (lifts_pure p.prop).1 (eq ▸ h),.inr h⟩
  constructor
  · rintro ⟨_,row,rm,yes⟩
    obtain ⟨p,pm,rfl⟩ := List.mem_map.1 rm
    exact ⟨p,pm,(edge p).1 (of_decide_eq_true yes)⟩
  · rintro ⟨p,pm,go⟩
    exact ⟨mem_candidates q,_,List.mem_map.2 ⟨p,pm,rfl⟩,decide_eq_true ((edge p).2 go)⟩

/-- Finite layer-by-layer search, retaining every compatible final
lift instead of making independent greedy guesses. -/
def reachableLifts (P : ℕ → Pat) (N : ℕ) : (k : ℕ) → List (State (P (N+k)))
  | 0 => candidates (P (N+0))
  | k+1 => advanceLifts (reachableLifts P N k) (P (N+(k+1)))

theorem reachableLifts_correct (P : ℕ → Pat) (N k : ℕ) (q : State (P (N+k))) :
    q∈reachableLifts P N k ↔
      ∃ p,WindowTo (fun n=>lifts (P n)) (TransGen (StepR rawStep)) N k p q.val := by
  induction k with
  | zero =>
    refine ⟨fun _=>⟨q.val,rfl,q.prop⟩,fun _=>mem_candidates q⟩
  | succ k ih =>
    constructor
    · intro mem
      obtain ⟨p,pm,e⟩ := (advanceLifts_correct _ q).1 mem
      obtain ⟨x,chain⟩ := (ih p).1 pm
      exact ⟨x,window_to_snoc.2 ⟨p.val,chain,e,q.prop⟩⟩
    · rintro ⟨x,pre⟩
      obtain ⟨p,earlier,edge,fit⟩ := window_to_snoc.1 pre
      have prevOk : p∈lifts (P (N+k)) := window_to_last earlier
      let y : State (P (N+k)) := ⟨p,prevOk⟩
      exact (advanceLifts_correct _ q).2 ⟨y,(ih y).2 ⟨x,earlier⟩,edge⟩

def windowFeasible (P : ℕ → Pat) (N k : ℕ) : Bool :=
  decide (reachableLifts P N k ≠ [])

theorem windowFeasible_correct (P : ℕ → Pat) (N k : ℕ) :
    windowFeasible P N k=true ↔
      ∃ p,Window (fun n=>lifts (P n)) (TransGen (StepR rawStep)) N k p := by
  simp only [windowFeasible,decide_eq_true_eq]
  constructor
  · intro ne
    obtain ⟨q,h⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨p,go⟩ := (reachableLifts_correct P N k q).1 h
    exact ⟨p,window_to_exists.2 ⟨q.val,go⟩⟩
  · rintro ⟨p,go⟩
    obtain ⟨q,h⟩ := window_to_exists.1 go
    have member : q∈lifts (P (N+k)) := window_to_last h
    have mem := (reachableLifts_correct P N k ⟨q,member⟩).2 ⟨p,h⟩
    exact fun nil=>by rw [nil] at mem; contradiction

theorem eventually_infeasible_window (P : ℕ → Pat) (N : ℕ) :
    ∃ k,windowFeasible P N k=false := by
  obtain ⟨k,bad⟩ := finite_window_obstruction P N
  refine ⟨k,?_⟩
  cases w : windowFeasible P N k
  · rfl
  · exact (bad ((windowFeasible_correct P N k).1 w)).elim

section LiteralControls

/-- The same sort of moving cut as the fixed barrier, but with an
extra literal 0 to retain on the four-entry donor. -/
def adaptiveInput : Pat := encode [0,0] ++ [([0,3,5,6],1),([3,4,6,7],1)]
def adaptiveOutput : Pat := encode [0,0] ++ [([0,3,5,6],1),nodeRow 0 6,([0,4,7,8],1)]

private theorem allows_word_0033 : Allowed [0,0,0,3] :=
  encode_valid_iff.1 (valid_iff_syntax.2 (by decide))

private theorem allows_word_00000 : Allowed [0,0,0,0,0] :=
  encode_valid_iff.1 (valid_iff_syntax.2 (by decide))

/-- A truly moving M fails the fixed cutoff shadow but admits an
adaptive pure lift keeping the retained literal 0. -/
theorem adaptive_beats_fixed :
    Valid adaptiveInput ∧ case adaptiveInput=.M ∧ M adaptiveInput=some adaptiveOutput ∧
      shadowFits adaptiveInput adaptiveOutput=false ∧
      ∃ P∈lifts adaptiveInput,∃ Q∈lifts adaptiveOutput,TransGen (StepR rawStep) Q P := by
  refine ⟨valid_iff_syntax.2 (by decide),by decide,by decide,by decide,
    encode [0,0,0,3],?_ ,encode [0,0,0,0,0],?_ ,?_⟩
  · refine ⟨[0,0,0,3],⟨allows_word_0033,?_⟩,rfl⟩
    change List.Forall₂ LiteralPort
      [nodeRow 0 3,nodeRow 0 4,(([0,3,5,6] : Row),1),(([3,4,6,7] : Row),1)] [0,0,0,3]
    simp [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,LiteralPort,nodeRow,fromEnd]
  · refine ⟨[0,0,0,0,0],⟨allows_word_00000,?_⟩,rfl⟩
    change List.Forall₂ LiteralPort
      [nodeRow 0 3,nodeRow 0 4,(([0,3,5,6] : Row),1),nodeRow 0 6,(([0,4,7,8] : Row),1)] [0,0,0,0,0]
    simp [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,LiteralPort,nodeRow,fromEnd]
  · let P := encode [0,0,0,3]
    let Q := encode [0,0,0,0,0]
    have hV := encode_valid_iff.2 allows_word_0033
    have hS := pure_stable hV (encode_pure allows_word_0033)
    have hR := pure_ranked _ hV (encode_pure allows_word_0033)
    have full : rawStep P 0 = some (encode [0,0,0,0,0,0]) := by
      rw [word_move allows_word_0033 0]
      decide
    have cut : CutMove Q P := ⟨_,⟨0,full⟩,by decide,by decide⟩
    exact cut_refines_ranked hV hS hR cut

/-- The control without a literal 0 cannot lift even if the choices
are made after seeing the whole move and any finite pure run. -/
def forcedInput : Pat := encode [0,0] ++ [([3,5,6],1),([3,4,6,7],1)]
def forcedOutput : Pat := encode [0,0] ++ [([3,5,6],1),nodeRow 0 6,([4,7,8],1)]

theorem adaptive_also_has_barrier :
    Valid forcedInput ∧ case forcedInput=.M ∧ M forcedInput=some forcedOutput ∧
    ¬∃ P∈lifts forcedInput,∃ Q∈lifts forcedOutput,Reaches P Q := by
  refine ⟨valid_iff_syntax.2 (by decide),by decide,by decide,?_⟩
  rintro ⟨P,⟨w,⟨aw,f⟩,rfl⟩,Q,⟨z,⟨az,g⟩,rfl⟩,go⟩
  change List.Forall₂ LiteralPort
    [nodeRow 0 3,nodeRow 0 4,(([3,5,6] : Row),1),(([3,4,6,7] : Row),1)] w at f
  change List.Forall₂ LiteralPort
    [nodeRow 0 3,nodeRow 0 4,(([3,5,6] : Row),1),nodeRow 0 6,(([4,7,8] : Row),1)] z at g
  obtain ⟨a,_,h₁,t₁,rfl⟩ := List.forall₂_cons_left_iff.1 f
  obtain ⟨b,_,h₂,t₂,rfl⟩ := List.forall₂_cons_left_iff.1 t₁
  obtain ⟨c,_,h₃,t₃,rfl⟩ := List.forall₂_cons_left_iff.1 t₂
  obtain ⟨d,_,_,tail,rfl⟩ := List.forall₂_cons_left_iff.1 t₃
  obtain rfl := List.forall₂_nil_left_iff.1 tail
  obtain ⟨u,_,h₄,t₄,rfl⟩ := List.forall₂_cons_left_iff.1 g
  obtain ⟨v,_,h₅,t₅,rfl⟩ := List.forall₂_cons_left_iff.1 t₄
  obtain ⟨x,_,h₆,t₆,rfl⟩ := List.forall₂_cons_left_iff.1 t₅
  obtain ⟨y,_,h₇,t₇,rfl⟩ := List.forall₂_cons_left_iff.1 t₆
  obtain ⟨zz,_,h₈,last,rfl⟩ := List.forall₂_cons_left_iff.1 t₇
  obtain rfl := List.forall₂_nil_left_iff.1 last
  have root {a j : ℕ} (j3 : 3≤j) (hp : LiteralPort (nodeRow 0 j) a) : a=0 := by
    simp only [LiteralPort,nodeRow,if_true,fromEnd,List.length_cons,List.length_nil,
      Nat.reduceAdd,Nat.reduceSub,List.getD_cons_succ,List.getD_cons_zero,
      Nat.reduceLeDiff,false_and,ite_false,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with h|⟨lo,hi,m⟩
    · exact h.1
    · omega
  have h3 : c=3 := by
    simp [LiteralPort,nodeRow,fromEnd] at h₃
    rcases h₃ with ⟨_,q,inside,small⟩|yes <;> omega
  have h6 : x=3 := by
    simp [LiteralPort,nodeRow,fromEnd] at h₆
    rcases h₆ with ⟨_,q,inside,small⟩|yes <;> omega
  have h8 : zz=4 := by
    simp [LiteralPort,nodeRow,fromEnd] at h₈
    rcases h₈ with ⟨_,q,inside,small⟩|yes <;> omega
  rw [root (by decide) h₁,root (by decide) h₂,h3,root (by decide) h₄,
    root (by decide) h₅,h6,root (by decide) h₇,h8] at go
  have val := RawFixedShadowBarrier.pure_rebinding_probe (d:=3) (p:=d) (by simp)
  have pOK := aw 3 (by simp)
  simp only [List.getElem_cons_succ,List.getElem_cons_zero,Nat.reduceAdd] at pOK
  exact val pOK go

/-- A real two-materialization test whose two single-edge windows
are feasible, but not with the same middle lift. The first step
keeps the displayed prefix of a longer actual write. -/
def windowArchive : Pat := base ++
  [([0,2,3,4],1),([1,2,3,4,5],2),([0,4,5,6],1),([0,4,5,6,7],2)]
def twoWindowP : Pat := windowArchive ++ [([0,1,5,6,7,8],3)]
def twoWindowQ : Pat := windowArchive ++ [([6,7,8],1),([6,7,8,9],1)]
def twoWindowR : Pat := windowArchive ++ [([6,7,8],1),([7,8,9],1)]
def twoWindowWrite : Pat := twoWindowQ ++ [([6,8,9,10],1),([7,8,9,10,11],2)]
def twoWindowTape : ℕ → Pat
  | 0 => twoWindowP
  | 1 => twoWindowQ
  | _+2 => twoWindowR

private theorem stable_windowArchive : Stable windowArchive := by
  intro D r mem suit
  simp [windowArchive,base] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · contradiction
  · contradiction
  · contradiction
  · change ((chainXs (windowArchive++D) 2 3 3).drop 1).dropLast=[]
    have pred : fromEnd ((windowArchive++D).getD 2 ([],0)).1 3=2 := by rfl
    have stop : chainXs (windowArchive++D) 2 3 3 =
        3 :: chainXs (windowArchive++D) 2 2 2 := by
      rw [chainXs,if_pos (by decide : 2<3),pred]
    rw [stop,chainXs_stop _ (by decide : ¬ (2:ℕ)<2)]
    rfl
  · contradiction
  · exact triv_T (windowArchive++D) (by decide : 4<5) (by rfl)

private theorem stable_window_suffix {B : Pat} (even : B.all (fun r=> !(suitable r.1))=true) :
    Stable (windowArchive++B) := by
  intro D r mem suit
  rcases List.mem_append.mp mem with old|new
  · simpa only [List.append_assoc] using stable_windowArchive (B++D) r old suit
  · have no := (List.all_eq_true.mp even) r new
    simp [suit] at no

theorem twoWindow_actual :
    Valid twoWindowP ∧ Stable twoWindowP ∧ case twoWindowP=.M ∧
    M twoWindowP=some twoWindowWrite ∧ twoWindowQ <+: twoWindowWrite ∧
    Valid twoWindowQ ∧ Stable twoWindowQ ∧ case twoWindowQ=.M ∧
    M twoWindowQ=some twoWindowR ∧ Valid twoWindowR ∧ Stable twoWindowR := by
  exact ⟨valid_iff_syntax.2 (by decide),stable_window_suffix (by decide),by decide,by decide,
    List.prefix_append ..,valid_iff_syntax.2 (by decide),stable_window_suffix (by decide),
    by decide,by decide,valid_iff_syntax.2 (by decide),stable_window_suffix (by decide)⟩

private def cardinalFrame : Pat := base++[([0,3,4],1)]
def cardinalA : Pat := cardinalFrame++[([0,3,4,5],1)]
def cardinalB : Pat := cardinalFrame++[([3,4,5],1)]
def cardinalC : Pat := cardinalFrame++[([0,4,5],1)]

theorem cardinal_materializations :
    Valid cardinalA ∧ Stable cardinalA ∧ case cardinalA=.M ∧ M cardinalA=some cardinalB ∧
    Valid cardinalB ∧ Stable cardinalB ∧ case cardinalB=.M ∧ M cardinalB=some cardinalC ∧
    Valid cardinalC ∧ Stable cardinalC := by
  have st (P : Pat) (even : P.all (fun r=> !(suitable r.1))=true) : Stable P := by
    intro D r mem yes
    have no := List.all_eq_true.1 even r mem
    simp [yes] at no
  exact ⟨valid_iff_syntax.2 (by decide),st _ (by decide),by decide,by decide,
    valid_iff_syntax.2 (by decide),st _ (by decide),by decide,by decide,
    valid_iff_syntax.2 (by decide),st _ (by decide)⟩

theorem pure_four_classification {P : Pat} (v : Valid P) (pure : Pure P) (len : P.length=4) :
    P=encode [0,0] ∨ P=encode [0,3] := by
  have enc := encode_decode v pure
  have two : (decode P).length=2 := by
    have e := congrArg List.length enc
    rw [enc_len,len] at e
    omega
  have ok := encode_valid_iff.1 (enc.symm ▸ v)
  generalize e : decode P = w at enc two ok
  cases w with
  | nil => simp at two
  | cons a rest =>
    cases rest with
    | nil => simp at two
    | cons b tail =>
      have empty : tail=[] := by cases tail <;> simp_all
      subst tail
      have h0 := ok 0 (by simp)
      have h1 := ok 1 (by simp)
      have a0 : a=0 := by simp at h0; omega
      have b03 : b=0 ∨ b=3 := by
        simp only [List.getElem_cons_succ,List.getElem_cons_zero,Nat.reduceAdd] at h1
        omega
      subst a
      rcases b03 with rfl|rfl
      · exact .inl enc.symm
      · exact .inr enc.symm

/-- No length-preserving one-slot simulation can descend strictly at
every complete M, even if choices are completely context-dependent
and each simulated edge may use an arbitrary finite pure path.
This length-four obstruction does not forbid stuttering or padding. -/
theorem no_length_preserving_strict_two_M :
    ¬∃ A B C : Pat,
      (Valid A ∧ Pure A ∧ A.length=cardinalA.length) ∧
      (Valid B ∧ Pure B ∧ B.length=cardinalB.length) ∧
      (Valid C ∧ Pure C ∧ C.length=cardinalC.length) ∧
      TransGen (StepR rawStep) B A ∧ TransGen (StepR rawStep) C B := by
  rintro ⟨A,B,C,⟨a,ap,al⟩,⟨b,bp,bl⟩,⟨c,cp,cl⟩,g,h⟩
  have aa := pure_four_classification a ap (al.trans rfl)
  have bb := pure_four_classification b bp (bl.trans rfl)
  have cc := pure_four_classification c cp (cl.trans rfl)
  have ab : A≠B := fun eq => RawNoCycles.no_valid_cycle a (eq.symm ▸ g)
  have bc : B≠C := fun eq => RawNoCycles.no_valid_cycle b (eq.symm ▸ h)
  have ac : A≠C := by
    intro eq
    have loop := h.trans g
    rw [←eq] at loop
    exact RawNoCycles.no_valid_cycle a loop
  rcases aa with hA|hA <;> rcases bb with hB|hB <;> rcases cc with hC|hC <;>
    first
    | exact ab (hA.trans hB.symm)
    | exact bc (hB.trans hC.symm)
    | exact ac (hA.trans hC.symm)

def growthA : Pat := base++[([1,3,4],1),([1,2,4,5],1)]
def growthB : Pat := base++[([1,3,4],1),([0,2,4,5],1),([2,5,6],1)]
def growthC : Pat := base++[([1,3,4],1),([0,2,4,5],1),([0,1,5,6],1),([1,6,7],1),([0,5,7,8],1)]

theorem growth_materializations :
    Valid growthA ∧ Stable growthA ∧ case growthA=.M ∧ M growthA=some growthB ∧
    Valid growthB ∧ Stable growthB ∧ case growthB=.M ∧ M growthB=some growthC ∧
    Valid growthC ∧ Stable growthC := by
  have st (P : Pat) (even : P.all (fun r=> !(suitable r.1))=true) : Stable P := by
    intro D r mem yes
    have no := List.all_eq_true.1 even r mem
    simp [yes] at no
  exact ⟨valid_iff_syntax.2 (by decide),st _ (by decide),by decide,by decide,
    valid_iff_syntax.2 (by decide),st _ (by decide),by decide,by decide,
    valid_iff_syntax.2 (by decide),st _ (by decide)⟩

/-- Even allowing stutters and arbitrary contextual pointer
choices, length-preserving simulations cannot cover all complete M.
This genuine pair of materializations grows from length 4 to 5 to 7. -/
theorem no_length_preserving_weak_two_M :
    ¬∃ A B C : Pat,(Valid A ∧ Pure A ∧ A.length=growthA.length) ∧
      B.length=growthB.length ∧ C.length=growthC.length ∧ Reaches A B ∧ Reaches B C := by
  rintro ⟨A,B,C,⟨valid,pure,len⟩,b,c,h,g⟩
  have large : 4<B.length := by rw [b]; decide
  have again : B.length<C.length := by rw [b,c]; decide
  rcases pure_four_classification valid pure (len.trans rfl) with eq|eq
  · rw [eq] at h
    exact RawFixedShadowBarrier.four_words_no_two_growths (.inl rfl) large again h g
  · rw [eq] at h
    exact RawFixedShadowBarrier.four_words_no_two_growths (.inr rfl) large again h g

end LiteralControls

end LogicUnity.CrossRepo.RawAdaptiveShadow

#print axioms LogicUnity.CrossRepo.RawAdaptiveShadow.infinite_lift_of_all_windows
#print axioms LogicUnity.CrossRepo.RawAdaptiveShadow.lifts_finite
#print axioms LogicUnity.CrossRepo.RawAdaptiveShadow.finite_window_obstruction
#print axioms LogicUnity.CrossRepo.RawAdaptiveShadow.window_edge_query

#print axioms LogicUnity.CrossRepo.RawAdaptiveShadow.adaptive_beats_fixed
#print axioms LogicUnity.CrossRepo.RawAdaptiveShadow.adaptive_also_has_barrier

#print axioms LogicUnity.CrossRepo.RawAdaptiveShadow.windowFeasible_correct
#print axioms LogicUnity.CrossRepo.RawAdaptiveShadow.eventually_infeasible_window

#print axioms LogicUnity.CrossRepo.RawAdaptiveShadow.twoWindow_actual

#print axioms LogicUnity.CrossRepo.RawAdaptiveShadow.cardinal_materializations
#print axioms LogicUnity.CrossRepo.RawAdaptiveShadow.no_length_preserving_strict_two_M

#print axioms LogicUnity.CrossRepo.RawAdaptiveShadow.growth_materializations
#print axioms LogicUnity.CrossRepo.RawAdaptiveShadow.no_length_preserving_weak_two_M
