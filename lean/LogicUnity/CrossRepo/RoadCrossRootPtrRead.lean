import LogicUnity.CrossRepo.RoadCrossRootPtrLaw
import LogicUnity.CrossRepo.RoadCrossRootTreeJoint

/-!
# CROSS-ROOT: reading interior pointers

`ptrT n` reads `ptrRows U S S'` when the base is described and `S`, `S'` are words of described
steps: it moves the last pointer to the smallest position, reads that row with the exact reader of
the recursive class, and checks the cut. `PtrBase.found`: it succeeds on the whole class once the
leaf budget is large.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Some')
variable {S S' : ℕ → Pat} {U V X R P : Pat} {r r' x y : O} {f f' g : O → O} {n fuel : ℕ} {D E : Desc}
  {a b e : Wd} {B : Tr} {i : CutAddr}

/-! ## Words of described steps move -/

theorem Wd.FineW.moves (h : e.FineW) : ∃ f, Moves e.den f ∧ Reach e f := by
  obtain ⟨N,okN,_,b,_⟩ := max_exists (D:=.low 0) trivial e.trees
  obtain ⟨e',s,k,c,t⟩ := small_top e (fine_small e h b)
  obtain ⟨f,m,q⟩ := e'.moves t.inc
  exact ⟨f,t.den ▸ m,fun X ρ hX hs => q hX (by rw [t.has]; exact hs)⟩

/-- Is `T` a word of described steps from slot `j` on? `D` bounds the parts. -/
def wordB (n : ℕ) (D : Desc) (j : ℕ) (T : Pat) : Bool :=
  let cs : List SCand := none :: (cands (treeD n) j T).map some
  cs.any fun x => (wordT n (treeD n) cs D (T.length+1) false none x.key j T).isSome

theorem treeD_trees (n : ℕ) : TreesT n (treeD n) := fun U D h => (treeD_iff n U D).mp h
theorem treeD_full (n K : ℕ) : FullT n K (treeD n) := fun s D a h _ =>
  (treeD_iff n s.rows D).mpr ⟨s,a,rfl,h⟩

theorem wordB_sound {j : ℕ} {T : Pat} (h : wordB n D j T = true) :
    ∃ e : Wd, e.den j = T ∧ ∃ f, Moves e.den f := by
  obtain ⟨x,_,h⟩ := List.any_eq_true.mp h
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨e,_,de,ie,_⟩ := wordT_tree (treeD_trees n) (steps_ok (treeD_trees n)) _ _ _ _ _ _ h
  obtain ⟨f,m,_⟩ := e.moves ie
  exact ⟨e,de,f,m⟩

theorem wordB_complete {j : ℕ} (ok : D.Ok) (at' : AtT D.rank j) (h : e.FineW)
    (b : Bounds D e.trees) : ∃ N, ∀ n, N ≤ n → wordB n D j (e.den j) = true := by
  obtain ⟨e',s,k,c,t⟩ := small_top e (fine_small e h b)
  obtain ⟨N,ev⟩ := e'.at_ev
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨g,jl⟩ := s.jumps t.key
  have all := e'.in_cands (j:=j) (treeD_full n ((e'.den j).length)) le_rfl (ev n hn)
  obtain ⟨z,hz,kz⟩ := e'.occ g t.inc t.sum.ne
  obtain ⟨x,hx,_,kx,_⟩ := all z hz k kz
  rw [← t.den]
  refine List.any_eq_true.mpr ⟨x,hx,?_⟩
  rw [kx,wordT_complete (treeD_trees n) (treeD_full n _) (steps_ok (treeD_trees n)) ok e' _ _ none k
    _ _ g jl at' (ev n hn) all (fun q => by cases q) rfl t.inc (Nat.lt_succ_self _) le_rfl]
  rfl

/-! ## The reader -/

/-- The row with the last pointer moved to the smallest position. -/
def unptr (R : Pat) : Pat :=
  R.dropLast ++ [nodeRow (slot R.dropLast-1) (slot R.dropLast)]

/-- `R` is `ptrRows` over the base `R.take l` with a first word of length `q`. -/
def cutB (n : ℕ) (D : Desc) (R : Pat) (l q : ℕ) : Bool :=
  let U := R.take l
  let A := (R.drop l).take q
  let C := (R.drop (l+q)).take (R.length-2-(l+q))
  decide (R = closeAt (U ++ A) (C ++ [nodeRow (slot U) (slot (U ++ (A ++ C)))])) &&
    ((treeD n U).isSome && (wordB n D (slot U) A && wordB n D (slot (U ++ A)) C))

def ptrT (n : ℕ) (R : Pat) : Option Desc :=
  (treeD n (unptr R)).bind fun D =>
    if ((List.range R.length).any fun l => (List.range R.length).any fun q => cutB n D R l q) = true
    then some D else none

theorem unptr_rows : unptr (ptrRows U S S') = opRows .inn U (Calc.two S S' (slot U)) := by
  have e : (ptrRows U S S').dropLast = U ++ Calc.two S S' (slot U) ++
      [nodeRow (slot U) (slot (U ++ Calc.two S S' (slot U)))] := by
    rw [ptrRows,closeAt,List.dropLast_concat,two_at]
    simp only [List.append_assoc]
  rw [unptr,e,slot_add _ [_],List.length_singleton,Nat.add_sub_cancel,← List.length_singleton,← slot_add]
  rfl

theorem ptrT_sound (h : ptrT n R = some D) : Reads R D := by
  obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,h⟩ := want_split h
  obtain rfl := Option.some.inj h
  obtain ⟨l,_,c⟩ := List.any_eq_true.mp c
  obtain ⟨q,_,c⟩ := List.any_eq_true.mp c
  obtain ⟨c1,c⟩ := Bool.and_eq_true_iff.mp c
  obtain ⟨c2,c⟩ := Bool.and_eq_true_iff.mp c
  obtain ⟨c3,c4⟩ := Bool.and_eq_true_iff.mp c
  have c1 := of_decide_eq_true c1
  obtain ⟨F,hF⟩ := Option.isSome_iff_exists.mp c2
  obtain ⟨B,_,eB,dB⟩ := (treeD_iff n _ F).mp hF
  have rB := B.reads dB
  rw [eB] at rB
  obtain ⟨a,ea,f,ma⟩ := wordB_sound c3
  obtain ⟨b,eb,g,mb⟩ := wordB_sound c4
  set U := R.take l
  have e : R = ptrRows U a.den b.den := by
    rw [ptrRows,ea,eb,Calc.two,ea]
    rw [slot_add] at eb
    rw [eb]
    exact c1
  obtain ⟨t,_,et,dt⟩ := (treeD_iff n _ E).mp hE
  have rt := t.reads dt
  rw [et,e,unptr_rows] at rt
  refine ⟨?_,rt.ok,by rw [e,ptrRows,closeAt]; simp⟩
  rw [e]
  exact ma.ptr mb rB.block rB.len F.rank_eps rt.block

/-! ## The class -/

def PtrBase (R : Pat) : Prop := ∃ (B : Tr) (D : Desc) (a b : Wd), B.desc = some D ∧ a.FineW ∧
  b.FineW ∧ R = ptrRows B.rows a.den b.den

theorem bounds_of {j : O} (ok : D.Ok) {f : O → O} (q : Reach e f)
    (ej : (ω:O)^j = j) (le : f j ≤ D.rank) : Bounds D e.trees := by
  intro X m w hw
  obtain ⟨Dx,hx,hw⟩ := Option.bind_eq_some_iff.mp hw
  have rX := X.reads hx
  obtain ⟨g,ew⟩ := rX.ok.expr hw
  rw [leB_iff ok g,← ew]
  exact (q rX.block (e.trees_has m) j ej).trans le

/-- **Every interior pointer at a cut between two words of described steps is read.** -/
theorem PtrBase.found (h : PtrBase R) : ∃ D, Reads R D ∧ Some' fun n => ptrT n R := by
  obtain ⟨B,F,a,b,hB,fa,fb,rfl⟩ := h
  have rB := B.reads hB
  obtain ⟨t,et,dt⟩ := every_row (o:=.inn) hB (by decide) (.cat a b) ⟨fa,fb⟩
  obtain ⟨D,dt⟩ := Option.isSome_iff_exists.mp dt
  have rt := t.reads dt
  rw [et] at rt
  obtain ⟨f,ma,qa⟩ := fa.moves
  obtain ⟨g,mb,qb⟩ := fb.moves
  have m := ma.two mb
  have big : g (f F.rank) ≤ D.rank := by
    rw [hasRankRaw_unique rt.block.rank (m.inner rB.block rB.len F.rank_eps).rank]
    refine le_trans ?_ (Ordinal.le_iSup (fun n : ℕ => (limF^[2^(n+1)] (g ∘ f)) F.rank) 0)
    exact m.level_le F.rank (Nat.zero_le _)
  obtain ⟨b1,e1⟩ := ma.run rB.block rB.len F.rank_eps
  have ba : Bounds D a.trees := bounds_of rt.ok qa F.rank_eps ((mb.le _).trans big)
  have bb : Bounds D b.trees := bounds_of rt.ok qb e1 big
  have h4 := slot_gt rB.len
  have lo : slot (B.rows ++ a.den (slot B.rows)) ≤
      slot (opRows .inn B.rows ((Wd.cat a b).den (slot B.rows))) := by
    rw [Wd.den,opRows,closeAt,Calc.two]
    simp only [slot_add,List.length_append]
    omega
  have a1 : AtT D.rank (slot B.rows) := ⟨_,_,rt.block,rt.len,h4,by rw [slot_add] at lo; omega,
    D.rank_eps,le_rfl⟩
  have a2 : AtT D.rank (slot (B.rows ++ a.den (slot B.rows))) := ⟨_,_,rt.block,rt.len,by
    rw [slot_add]; omega,lo,D.rank_eps,le_rfl⟩
  obtain ⟨N1,h1⟩ := wordB_complete rt.ok a1 fa ba
  obtain ⟨N2,h2⟩ := wordB_complete rt.ok a2 fb bb
  obtain ⟨N3,h3⟩ := t.at_ev
  obtain ⟨N4,h5⟩ := B.at_ev
  have all : ∀ n, max (max N1 N2) (max N3 N4) ≤ n →
      ptrT n (ptrRows B.rows a.den b.den) = some D := by
    intro n hn
    have k1 := h1 n (by omega)
    have k2 := h2 n (by omega)
    rw [Wd.den] at et
    rw [ptrT,unptr_rows,(treeD_iff n _ D).mpr ⟨t,h3 n (by omega),et,dt⟩,Option.bind_some,if_pos]
    set A := a.den (slot B.rows) with hA
    set C := b.den (slot (B.rows ++ A)) with hC
    have eq : ptrRows B.rows a.den b.den = closeAt (B.rows ++ A)
        (C ++ [nodeRow (slot B.rows) (slot (B.rows ++ (A ++ C)))]) := by
      rw [ptrRows,Calc.two,← slot_add]
    have long : ptrRows B.rows a.den b.den = B.rows ++ (A ++ (C ++ ([nodeRow (slot B.rows)
        (slot (B.rows ++ (A ++ C)))] ++ [nodeRow (slot (B.rows ++ A)) (slot ((B.rows ++ A) ++
          (C ++ [nodeRow (slot B.rows) (slot (B.rows ++ (A ++ C)))])))]))) := by
      rw [eq,closeAt]; simp only [List.append_assoc]
    have ll := congrArg List.length long
    simp only [List.length_append,List.length_singleton] at ll
    refine List.any_eq_true.mpr ⟨B.rows.length,List.mem_range.mpr (by omega),
      List.any_eq_true.mpr ⟨A.length,List.mem_range.mpr (by omega),?_⟩⟩
    have t1 : (ptrRows B.rows a.den b.den).take B.rows.length = B.rows := by
      rw [long]; exact List.take_left
    have t2 : ((ptrRows B.rows a.den b.den).drop B.rows.length).take A.length = A := by
      rw [long,List.drop_left]; exact List.take_left
    have t3 : ((ptrRows B.rows a.den b.den).drop (B.rows.length+A.length)).take
        ((ptrRows B.rows a.den b.den).length-2-(B.rows.length+A.length)) = C := by
      rw [show (ptrRows B.rows a.den b.den).length-2-(B.rows.length+A.length) = C.length by omega,
        ← List.drop_drop,long,List.drop_left,List.drop_left]
      exact List.take_left
    rw [cutB]
    rw [t1,t2,t3,k1,k2,(treeD_iff n _ F).mpr ⟨B,h5 n (by omega),rfl,hB⟩,decide_eq_true eq]
    rfl
  exact ⟨D,ptrT_sound (all _ le_rfl),_,fun n hn => by dsimp only; rw [all n hn]; rfl⟩

/-! ## A faster reader, checked -/

theorem want_split' {ι : Type} {q : Prop} [Decidable q] {y : Option ι} {t : ι}
    (h : (if q then y else none) = some t) : q ∧ y = some t := by
  split at h
  next e => exact ⟨e,h⟩
  next => cases h

/-- The cuts of a word into two words. -/
def Wd.splits : Wd → List (Wd × Wd)
  | .cat a b => (a,b) :: ((Wd.splits a).map (fun t => (t.1,.cat t.2 b)) ++
      (Wd.splits b).map (fun t => (.cat a t.1,t.2)))
  | _ => []

theorem Wd.splits_inc : ∀ (e : Wd) {D : Desc} {k : SKey} {c : Cnf}, e.inc D k = some c →
    ∀ t ∈ e.splits, (∃ c, t.1.inc D k = some c) ∧ ∃ c, t.2.inc D k = some c
  | .one _, _, _, _, _, _, h => absurd h List.not_mem_nil
  | .put _ _, _, _, _, _, _, h => absurd h List.not_mem_nil
  | .sm _ _ _, _, _, _, _, _, h => absurd h List.not_mem_nil
  | .cap _ _, _, _, _, _, _, h => absurd h List.not_mem_nil
  | .cat a b, D, k, c, h, t, m => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨⟨x,hx⟩,y,hy⟩
    rcases List.mem_append.mp m with m|m
    · obtain ⟨t,m',rfl⟩ := List.mem_map.mp m
      obtain ⟨p,q,hq⟩ := Wd.splits_inc a hx t m'
      exact ⟨p,cnfAdd q y,by rw [Wd.inc,hq,Option.bind_some,hy]; rfl⟩
    · obtain ⟨t,m',rfl⟩ := List.mem_map.mp m
      obtain ⟨⟨p,hp⟩,q⟩ := Wd.splits_inc b hy t m'
      exact ⟨⟨cnfAdd x p,by rw [Wd.inc,hx,Option.bind_some,hp]; rfl⟩,q⟩

def ptrTree (R : Pat) (t : Tr) : Option Desc :=
  let go (B : Tr) (w : Wd) := if unptr R = t.rows ∧
    (w.splits.any fun q => decide (R = ptrRows B.rows q.1.den q.2.den)) = true then t.desc else none
  match t with
  | .row .inn B _ w => go B w
  | .big .inn B _ _ w => go B w
  | _ => none

theorem ptrTree_sound {t : Tr} (h : ptrTree R t = some D) : Reads R D := by
  have core : ∀ {B : Tr} {w : Wd} {E F : Desc} {k : SKey} {c : Cnf}, B.desc = some E →
      w.inc F k = some c → (if unptr R = t.rows ∧ (w.splits.any fun q => decide
        (R = ptrRows B.rows q.1.den q.2.den)) = true then t.desc else none) = some D →
      Reads R D := by
    intro B w E F k c hB hw h
    split at h
    swap
    · cases h
    next q =>
    obtain ⟨et,q⟩ := q
    obtain ⟨q,m,e⟩ := List.any_eq_true.mp q
    have e := of_decide_eq_true e
    obtain ⟨⟨_,h1⟩,_,h2⟩ := w.splits_inc hw q m
    obtain ⟨f,ma,_⟩ := q.1.moves h1
    obtain ⟨g,mb,_⟩ := q.2.moves h2
    have rB := B.reads hB
    have rt := t.reads h
    rw [← et,e,unptr_rows] at rt
    rw [e]
    exact ⟨ma.ptr mb rB.block rB.len E.rank_eps rt.block,rt.ok,by rw [ptrRows,closeAt]; simp⟩
  unfold ptrTree at h
  dsimp only at h
  split at h
  · next B s w =>
    obtain ⟨_,q⟩ := want_split' h
    have q' := q
    rw [Tr.desc] at q
    obtain ⟨E,hE,q⟩ := Option.bind_eq_some_iff.mp q
    obtain ⟨k,_,q⟩ := Option.bind_eq_some_iff.mp q
    obtain ⟨c,hc,_⟩ := Option.bind_eq_some_iff.mp q
    exact core hE hc h
  · next B X s w =>
    obtain ⟨_,q⟩ := want_split' h
    rw [Tr.desc] at q
    obtain ⟨E,hE,q⟩ := Option.bind_eq_some_iff.mp q
    obtain ⟨x,_,q⟩ := Option.bind_eq_some_iff.mp q
    obtain ⟨k,_,q⟩ := Option.bind_eq_some_iff.mp q
    obtain ⟨c,hc,_⟩ := Option.bind_eq_some_iff.mp q
    exact core hE hc h
  · cases h

theorem ptrTree_desc {t : Tr} (h : ptrTree R t = some D) : t.desc = some D := by
  unfold ptrTree at h
  dsimp only at h
  split at h
  · exact (want_split' h).2
  · exact (want_split' h).2
  · cases h

def ptrF (n : ℕ) (R : Pat) : Option Desc := (guessT n ((unptr R).length+1) (unptr R)).bind (ptrTree R)

/-- The fast reader, then the exact one. -/
def ptrG (n : ℕ) (R : Pat) : Option Desc := (ptrF n R).orElse fun _ => ptrT n R

theorem ptrG_sound (h : ptrG n R = some D) : Reads R D := by
  rcases orElse_split h with h|h
  · obtain ⟨t,_,h⟩ := Option.bind_eq_some_iff.mp h
    exact ptrTree_sound h
  · exact ptrT_sound h

/-! ## Names -/

def PtrIn (P : Pat) : Prop := ∃ R, P = stem ++ R ∧ PtrBase R

def ptrC (fuel : ℕ) (P : Pat) : Option CutAddr :=
  if P = stem ++ P.drop 3 then (ptrG fuel (P.drop 3)).bind (nameC fuel) else none

theorem ptrC_sound (h : ptrC fuel P = some i) : ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := by
  unfold ptrC at h
  split at h
  next c =>
    obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
    have r := ptrG_sound hD
    refine ⟨D.rank,?_,nameC_sound r.ok h⟩
    rw [c]
    exact r.block.rank
  next => cases h

theorem ptrC_settles (h : PtrIn P) : Some' fun fuel => ptrC fuel P := by
  obtain ⟨U,rfl,h⟩ := h
  obtain ⟨D,r,N,f⟩ := h.found
  obtain ⟨M,b⟩ := nameC_total r.ok
  refine ⟨max N M,fun fuel hf => ?_⟩
  have d : (stem ++ U).drop 3 = U := rfl
  have f' : (ptrG fuel U).isSome = true := isSome_orElse (f fuel (by omega))
  obtain ⟨D',h'⟩ := Option.isSome_iff_exists.mp f'
  obtain rfl := (ptrG_sound h').unique r
  dsimp only
  rw [ptrC,d,if_pos rfl,h']
  exact b fuel (by omega)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
namespace LogicUnity.CrossRepo.RoadCrossRoot.Joint
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawMacroLeaves
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Trial Compose Compose.Tm OmegaLinedSeeds PointerCover.Stack Mixed.Normal
variable {P Q U D : Pat} {x y : O} {i j : CutAddr} {K K' : Pat → Prop}

open Calc.Gen (PtrIn ptrC ptrC_sound ptrC_settles)

def allY : Clause := fun n P => (allZ n P).orElse fun _ => ptrC n P

theorem allY_sound : SoundOn Low allY := by
  intro P n i l h
  rcases orElse_split h with h|h
  · exact allZ_sound l h
  · exact ptrC_sound h

def WideY (P : Pat) : Prop := WideZ P ∨ PtrIn P

theorem allY_settles : SettlesOn (fun P => Valid P ∧ Low P ∧ WideY P) allY := by
  rintro P ⟨v,l,h|h⟩
  · obtain ⟨N,a⟩ := allZ_settles ⟨v,l,h⟩
    exact ⟨N,fun n hn => orElse_some' (a n hn)⟩
  · obtain ⟨N,a⟩ := ptrC_settles h
    exact ⟨N,fun n hn => orElse_some (a n hn)⟩

def nameY : ℕ → Pat → Option CutAddr := nameJ allY

theorem nameY_sound {f : ℕ} (l : Low P) (h : nameY f P = some i) :
    Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x :=
  nameJ_sound low_closed allY_sound l h

/-- **It names every target in the closure of the recursive class with interior pointers.** -/
theorem nameY_total (h : JointInput WideY P) (t : Target P x) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ i, nameY fuel P = some i ∧ denotesE epsStep i x := by
  have low : Low P := ⟨x,t.2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed allY_sound allY_settles (low_leaves h low) low
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (a n hn)
  obtain ⟨_,y,r,d⟩ := nameY_sound low e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ d⟩

/-- **The rest:** a valid ranked tape outside the closure has a prime part outside `WideY` that
reaches a transient call. -/
theorem translator_restY (v : Valid P) (r : Ranked P) (h : ¬ JointInput WideY P) :
    ∃ Q, Part P Q ∧ Prime Q ∧ ¬ WideY Q ∧ ∃ R, Reaches Q R ∧ Raw.case R = .M := by
  by_contra c
  refine h (joint_of_primes v r fun Q p q => ?_)
  by_contra k
  refine c ⟨Q,p,q,k,?_⟩
  by_contra m
  exact k (.inl (.inl (.inl (.inl (.inr (.inl fun R hR e => m ⟨R,hR,e⟩))))))

end LogicUnity.CrossRepo.RoadCrossRoot.Joint
