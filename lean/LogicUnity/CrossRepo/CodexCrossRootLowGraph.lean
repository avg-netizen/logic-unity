import LogicUnity.CrossRepo.CodexCrossRootIndex

/-!
# CROSS-ROOT. Enumerating the graph of the epsilon function below C

Two units at the tail of a paired tape determine which prefix to read
and whether to double the answer. This reads the starting index as a
chain name. An index run then gives names on both sides of ε.
-/
namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal
open LogicUnity.TrackA hiding S F K
open LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach
open RawRankCutCertificates RawAffineTransient RawTransientClosure
open BOPath BOPath.Above BOPath.Above.Words PointerCover.Stack BOPath.Above.Product
open RoadCrossRoot.Calc (reach_pre)
open RoadCrossRoot.Calc.Gen (pairK pairK_F pairK_K pair_core pairR pair_cover pairR_in pair_nest prefix_lt)
open RoadCrossRoot (family rootAt)
open RoadCrossRoot.Walk
open RoadCrossRoot.Calc.Gen.Shape RoadCrossRoot.Calc.Gen.Shape.Kd
open Alexander313.Carlson (coreBound)
open BOGainMultiplication (stub)
open DotCrossRootIterEpsLibrary (feed2)
open GeminiCrossRootFreeBaseVeblen (step_feed_rank)
open RoadCrossRoot.Jump (Start StartTab start_of_feed)
open RoadCrossRoot.Calc.Gen (pairK_good)
open scoped Ordinal

open RoadCrossRoot.Calc.Gen (isName isName_iff)
open RoadCrossRoot.Compose.EpsLow (core_height)
open RoadCrossRoot.Jump (run_program)
open RoadCrossRoot.Comp (goes)
open RoadCrossRoot.Plain.PlainArith (zero_name sum_program ord3 ord3_computable difference_program total_search)
open RoadCrossRoot.CtoA (ex_name low)
set_option synthInstance.maxSize 2000
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
local notation "Nm" => denotesE epsStep
local notation "εF" => (fun a : Ordinal.{0} => ε_ a)

private abbrev O := Ordinal.{0}
variable {g h : ℕ → Kd} {n m a b d i j W st en : ℕ} {x y z : O} {U P : Pat}

/-- The prefix immediately before a feedback pair. -/
def prior (P : Pat) : Pat := P.dropLast.dropLast

def finalPair (P : Pat) : Bool := isStub P (P.length-1)

def readIndex (S : CutAddr × CutAddr → CutAddr) (o : CutAddr) (t : ℕ) (P : Pat) :
    Option CutAddr :=
  if finalPair P = true then
    if P.length = 6 then some o
    else (endpointE epsStep t (prior P)).map fun i =>
      if finalPair (prior P) = true then i else S (i,i)
  else endpointE epsStep t P

@[rcomp] theorem c_prior : Computable prior := by unfold prior; comp
@[rcomp] theorem c_finalPair : Computable finalPair := by unfold finalPair; comp

theorem c_readIndex {S : CutAddr × CutAddr → CutAddr} (h : Computable S) (o : CutAddr) :
    Computable fun p : ℕ × Pat => readIndex S o p.1 p.2 := by
  have b : Computable fun p : ℕ × Pat => finalPair p.2 := c_finalPair.comp .snd
  have u : Computable fun p : ℕ × Pat => decide (p.2.length = 6) := by comp
  have t : Computable fun p : ℕ × Pat => endpointE epsStep p.1 (prior p.2) := by comp
  have z : Computable fun p : (ℕ × Pat) × CutAddr =>
      cond (finalPair (prior p.1.2)) p.2 (S (p.2,p.2)) :=
    Computable.cond (by comp) .snd (h.comp (Computable.snd.pair .snd))
  have a : Computable fun p : ℕ × Pat => endpointE epsStep p.1 p.2 := by comp
  exact (Computable.cond b (Computable.cond u (.const (some o)) (Computable.option_map t z.to₂)) a).of_eq
    fun p => by simp only [readIndex,Bool.cond_eq_ite,decide_eq_true_eq]

theorem final_iff (H : Paired g n) (G : Good g (n+1)) (l : 5 ≤ n) :
    finalPair (tape g n) = true ↔ g (n-1) = K 4 := by
  rw [finalPair,tape_length,stub_iff H.toTall G (by omega) (by omega)]

/-- Success of a budgeted name search is sound, and some budget works. -/
def Reports (p : ℕ → Option CutAddr) (x : O) : Prop :=
  (∀ t i, p t = some i → Nm i x) ∧ ∃ t i, p t = some i

theorem endpoint_reports (w : Reaches (family epsStep j) P) (r : HasRankRaw P x) :
    Reports (fun t => endpointE epsStep t P) x := by
  obtain ⟨t,h⟩ := endpointE_halts epsilon_jump w
  exact ⟨fun _ _ e => endpointE_rank epsilon_jump e r,t,Option.isSome_iff_exists.mp (h _ le_rfl)⟩

theorem Reports.map {p : ℕ → Option CutAddr} {f : CutAddr → CutAddr}
    (h : Reports p x) (u : ∀ i, Nm i x → Nm (f i) y) :
    Reports (fun t => (p t).map f) y := by
  obtain ⟨a,t,i,b⟩ := h
  exact ⟨fun t j e => by obtain ⟨v,g,rfl⟩ := Option.map_eq_some_iff.mp e; exact u _ (a _ _ g),
    t,f i,by simp [b]⟩

theorem index_reports {S : CutAddr × CutAddr → CutAddr} {o : CutAddr}
    (s : ∀ i j x y, Nm i x → Nm j y → Nm (S (i,j)) (x+y)) (z : Nm o 0)
    (h : Framed U) (b : Block U (ε_ x)) :
    Reports (fun t => readIndex S o t (stem++U)) x := by
  obtain ⟨k,g,n,w,e,H,l,T⟩ := h.full
  obtain ⟨j,u⟩ := pairR_in k
  have v := u.trans w
  have p := (rootAt epsilon_jump j).1.reached v
  have r : HasRankRaw (tape g n) (ε_ x) := e ▸ b.rank
  rw [e]
  by_cases a : finalPair (tape g n) = true
  · have K := (final_iff H T.good l).mp a
    obtain ⟨n,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    rw [show n+2-1=n+1 by omega] at K
    obtain ⟨l4,A,B,f⟩ := H.old T K
    simp only [readIndex,if_pos a,tape_length,prior,tape_dropLast]
    rcases l4.eq_or_lt with rfl|l4
    · rw [H.feed_eq H.base K f] at r
      obtain rfl := epsilon_jump.normal.strictMono.injective
        (hasRankRaw_unique r RoadCrossRoot.Calc.rootZero_block.rank)
      simp only [show 4+2=6 by decide,if_true]
      exact ⟨fun _ _ e => Option.some.inj e ▸ z,0,o,rfl⟩
    simp only [if_neg (by omega : n+2 ≠ 6)]
    obtain ⟨d,q,eq⟩ := H.pair_rank T p r K l4
    have xd : x = d+ε_ d := epsilon_jump.normal.strictMono.injective eq
    have vr := v.trans (reach_pre p (tape_pre (by omega : n ≤ n+2)) (by simp; omega))
    have pr := (rootAt epsilon_jump j).1.reached vr
    refine (endpoint_reports vr q).map ?_
    intro i m
    split_ifs with u
    · have t := A.strict B pr q l4 ((final_iff A B.good l4).mp u)
      have E := add_omega0_opow (show d < (ω:O)^(ε_ d) by rwa [omega0_opow_epsilon])
      rw [omega0_opow_epsilon] at E
      rwa [xd,E]
    · have t := A.index_eq B pr q l4 (mt (final_iff A B.good l4).mpr u)
      rw [xd,show d + ε_ d = ε_ d + ε_ d from congrArg (· + ε_ d) t]
      exact s _ _ _ _ m m
  · simp only [readIndex,if_neg a]
    have t := H.index_eq T p r l (mt (final_iff H T.good l).mpr a)
    exact t.symm ▸ endpoint_reports v r


/-- Sound enumeration of pairs of names (x,ε_x), covering K. -/
def GraphOn (K : O → Prop) : Prop :=
  ∃ G : ℕ → Option (CutAddr × CutAddr), Computable G ∧
    (∀ k i j, G k = some (i,j) → ∃ x, Nm i x ∧ Nm j (ε_ x)) ∧
    ∀ x, K x → ∃ k i j, G k = some (i,j) ∧ Nm i x ∧ Nm j (ε_ x)

theorem graph_from {K : O → Prop} {α : Type} [Primcodable α]
    (G : α → Option (CutAddr × CutAddr)) (cg : Computable G)
    (s : ∀ p i j, G p = some (i,j) → ∃ x, Nm i x ∧ Nm j (ε_ x))
    (a : ∀ x, K x → ∃ p i j, G p = some (i,j) ∧ Nm i x ∧ Nm j (ε_ x)) :
    GraphOn K := by
  refine ⟨fun k => (Encodable.decode k).bind G,
    Computable.option_bind Computable.decode (cg.comp .snd).to₂,?_,?_⟩
  · intro k i j e
    obtain ⟨p,_,u⟩ := Option.bind_eq_some_iff.mp e
    exact s _ _ _ u
  · intro x h
    obtain ⟨p,i,j,e,u,v⟩ := a _ h
    exact ⟨Encodable.encode p,i,j,by simp only [Encodable.encodek,Option.bind_some,e],u,v⟩

private abbrev InLow := Pat × List ℕ × ℕ × CutAddr × ℕ × ℕ
private def tested (p : InLow) : Bool :=
  pairedOK (stem++p.1) && goes (source p.2.2.1) p.2.1 (stem++p.1)

/-- The entire graph below C. The witness need not give any Veblen
term or supply an external bound on the depth of a tape. -/
theorem graph_low : GraphOn (fun x => x < coreBound) := by
  obtain ⟨R,cR,sR,tR⟩ := run_program namesC
  obtain ⟨S,cS,sS⟩ := sum_program
  obtain ⟨o,ho⟩ := zero_name
  let read : InLow → Option CutAddr := fun p => readIndex S o p.2.2.2.2.1 (stem++p.1)
  let emit : InLow → Option CutAddr := fun p => R (p.2.2.2.2.2,(true,p.1),p.2.2.2.1)
  let G : InLow → Option (CutAddr × CutAddr) := fun p =>
    cond (tested p) ((read p).bind fun i =>
      (emit p).map fun j => (S (i,p.2.2.2.1),j)) none
  have cg : Computable G := by
    have c : Computable tested := by unfold tested; comp
    have lowArgs : Computable fun p : InLow => (p.2.2.2.2.1,stem++p.1) := by comp
    have cr : Computable read := (c_readIndex cS o).comp lowArgs
    have highArgs : Computable fun p : InLow => (p.2.2.2.2.2,(true,p.1),p.2.2.2.1) := by comp
    have ce : Computable emit := cR.comp highArgs
    have sumArgs : Computable fun p : (InLow × CutAddr) × CutAddr => (p.1.2,p.1.1.2.2.2.1) := by comp
    have cz : Computable fun p : (InLow × CutAddr) × CutAddr => (S (p.1.2,p.1.1.2.2.2.1),p.2) :=
      (cS.comp sumArgs).pair .snd
    exact Computable.cond c (Computable.option_bind cr
      (Computable.option_map (ce.comp .fst) cz.to₂).to₂) (.const _)
  refine graph_from G cg ?_ ?_
  · intro p i j e
    dsimp only [G] at e
    cases h : tested p with
    | false => rw [h] at e; cases e
    | true =>
      obtain ⟨v,w⟩ := Bool.and_eq_true_iff.mp h
      have fr : Framed p.1 := (framed_iff _).mpr ⟨v,_,_,w⟩
      rw [h,cond_true] at e
      obtain ⟨u,r,e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨m,t,q⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨d,y,b,a,_,z⟩ := sR _ _ _ _ _ t
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
      exact ⟨_,sS _ _ _ _ ((index_reports sS ho fr b.1).1 _ _ r) a,z⟩
  · intro x l
    have hi := (epsilon_jump.normal.strictMono l).trans_eq core_epsilon
    obtain ⟨U,d,b,a,g,h⟩ := framed_below hi
    obtain ⟨y,rfl⟩ := exists_add_of_le a
    obtain ⟨i,di⟩ := ex_name (le_add_self.trans_lt (l.trans core_height))
    obtain ⟨N,t⟩ := tR _ _ _ _ _ b di ((add_lt_add_iff_left d).mp g)
    obtain ⟨j,m⟩ := t N le_rfl
    obtain ⟨d',y',b',a',_,z⟩ := sR _ _ _ _ _ m
    rw [epsilon_jump.normal.strictMono.injective (hasRankRaw_unique b'.1.rank b.1.rank),
      denotesE_unique a' di] at z
    obtain ⟨w,q,xs,v⟩ := (framed_iff _).mp h
    obtain ⟨t,f,u,e⟩ := index_reports sS ho h b.1
    refine ⟨(U,xs,q,i,f,N),S (u,i),j,?_,sS _ _ _ _ (t _ _ e) di,z⟩
    simp only [G,tested,read,emit,w,v,e,m]
    rfl

end LogicUnity.CrossRepo.CodexCrossRoot

