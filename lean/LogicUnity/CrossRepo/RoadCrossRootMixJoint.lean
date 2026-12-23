import LogicUnity.CrossRepo.RoadCrossRootMixFast
import LogicUnity.CrossRepo.RoadCrossRootGenGap

/-!
# CROSS-ROOT: the translator with closings over mixed words

`mixD` reads a row over a mixed word; `mixD_iff`: exact at each leaf budget. `mixC` names it, with the
fast reader first.
`nameM` is the joint translator with this clause, total on the enlarged closure.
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
variable {U V P Q S X A B : Pat} {D E : Desc} {i j k m n f K : ℕ} {o : Op} {c d : Cnf}
variable {u v w : Expr} {x : O} {L : ℕ → Pat} {g : Pat → Option Desc} {fuel : ℕ} {a : CutAddr}

/-- The search with the piece reader `g`. -/
def mixG (n : ℕ) (g : Pat → Option Desc) (U : Pat) : Option Desc :=
  (List.range U.length).findSome? fun m => [Op.cls,Op.inn].findSome? fun o =>
    (cutOp o m U).bind fun S => (g (U.take m)).bind fun D =>
      let cs := cands g (slot (U.take m)) S
      cs.findSome? fun x => (mwd n g cs D (S.length+1) x.key (slot (U.take m)) S).bind
        (finM o x.key D)

/-- Shallow pieces first. -/
def mixD (n : ℕ) (U : Pat) : Option Desc :=
  (List.range (U.length+1)).findSome? fun k => mixG n (readG n (k+1)) U

def MRow.At (n : ℕ) (s : MRow) : Prop := s.base.At n ∧ s.pos.At n ∧ s.coef.At n ∧ s.word.At n

theorem mixG_tree (tg : Trees n g) (h : mixG n g U = some E) :
    ∃ s : MRow, s.At n ∧ s.rows = U ∧ s.desc = some E := by
  obtain ⟨m,_,h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨o,_,h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨S,hS,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p,q,ap,aq,_,_,hk⟩ := cands_ok tg hx
  obtain ⟨e,ae,de,ie⟩ := mwd_tree tg (fun x h => cands_ok tg h) _ _ _ _ hc
  obtain ⟨B,aB,eB,dB⟩ := tg _ _ hD
  refine ⟨⟨o,B,x.1,p,q,e⟩,⟨aB,ap,aq,ae⟩,?_,?_⟩
  · rw [MRow.rows]
    dsimp only
    rw [eB,de]
    exact cutOp_some hS
  · rw [MRow.desc]
    dsimp only
    rw [dB,hk,Option.bind_some,Option.bind_some,ie]
    exact h

theorem mixG_complete (tg : Trees n g) (hg : Full n K g) (s : MRow) (a : s.At n)
    (lK : s.rows.length ≤ K) (h : s.desc = some E) : (mixG n g s.rows).isSome = true := by
  obtain ⟨o,B,i,p,q,e⟩ := s
  obtain ⟨aB,_,_,ae⟩ := a
  obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at hD hk hc h aB ae
  have rU := B.reads hD
  obtain ⟨gk,jl⟩ := key_jumps hk
  have ne : ¬ (o = .opn ∨ c.isEmpty = true) := by
    intro q; rw [finM,if_pos q] at h; cases h
  obtain ⟨no,nc⟩ := not_or.mp ne
  change (opRows o B.rows (e.den (slot B.rows))).length ≤ K at lK
  change (mixG n g (opRows o B.rows (e.den (slot B.rows)))).isSome = true
  have long := opRows_long o B.rows (e.den (slot B.rows))
  have pS := e.den_pos (slot B.rows)
  have tk : (opRows o B.rows (e.den (slot B.rows))).take B.rows.length = B.rows := by
    cases o <;> simp [opRows,closeAt]
  have all := e.in_cands (j:=slot B.rows) (K:=K) hg (by omega) ae
  obtain ⟨y,hy,ky⟩ := e.occ gk hc nc
  refine range_hit (m:=B.rows.length) (by omega) ?_
  have oc : o ∈ [Op.cls,Op.inn] := by cases o <;> simp_all
  rw [List.findSome?_isSome_iff]
  refine ⟨o,oc,?_⟩
  rw [cutOp_rows,Option.bind_some,tk,hg B D aB hD (by omega),Option.bind_some]
  dsimp only
  rw [List.findSome?_isSome_iff]
  refine ⟨_,all y hy k ky,?_⟩
  rw [show Cand.key (k.1,k.2.1,k.2.2,y.2.1.rows,y.2.2.rows) = k from rfl,
    mwd_complete tg hg (fun x h => cands_ok tg h) rU.ok e _ k _ _ gk jl
      ⟨_,_,rU.block,rU.len,rfl,D.rank_eps,le_rfl⟩ ae all hc (Nat.lt_succ_self _) (by omega),
    Option.bind_some,h]
  rfl

/-- **Exact at each leaf budget.** -/
theorem mixD_iff (n : ℕ) (U : Pat) (E : Desc) : mixD n U = some E ↔
    ∃ s : MRow, s.At n ∧ s.rows = U ∧ s.desc = some E := by
  constructor
  · intro h
    obtain ⟨k,_,h⟩ := List.exists_of_findSome?_eq_some h
    exact mixG_tree (readG_tree n _) h
  · rintro ⟨s,a,rfl,h⟩
    have r : (mixD n s.rows).isSome = true := range_hit (m:=s.rows.length) (Nat.lt_succ_self _)
      (mixG_complete (readG_tree n _) (readG_complete n _) s a (Nat.le_succ _) h)
    obtain ⟨E',r⟩ := Option.isSome_iff_exists.mp r
    obtain ⟨k,_,r'⟩ := List.exists_of_findSome?_eq_some r
    obtain ⟨s',_,e,h'⟩ := mixG_tree (readG_tree n _) r'
    have q := s'.reads h'
    rw [e] at q
    rw [r,q.unique (s.reads h)]

theorem MW.at_ev : ∀ e : MW, ∃ N, ∀ n, N ≤ n → e.At n
  | .at _ p q e => by
    obtain ⟨a,h⟩ := p.at_ev
    obtain ⟨b,k⟩ := q.at_ev
    obtain ⟨c,l⟩ := e.at_ev
    exact ⟨max a (max b c),fun n hn => ⟨h n (by omega),k n (by omega),l n (by omega)⟩⟩
  | .cap _ p q x => by
    obtain ⟨a,h⟩ := p.at_ev
    obtain ⟨b,k⟩ := q.at_ev
    obtain ⟨c,l⟩ := x.at_ev
    exact ⟨max a (max b c),fun n hn => ⟨h n (by omega),k n (by omega),l n (by omega)⟩⟩
  | .cat x y => by
    obtain ⟨a,h⟩ := x.at_ev
    obtain ⟨b,k⟩ := y.at_ev
    exact ⟨max a b,fun n hn => ⟨h n (by omega),k n (by omega)⟩⟩

theorem MRow.at_ev (s : MRow) : ∃ N, ∀ n, N ≤ n → s.At n := by
  obtain ⟨a,h⟩ := s.base.at_ev
  obtain ⟨b,k⟩ := s.pos.at_ev
  obtain ⟨c,l⟩ := s.coef.at_ev
  obtain ⟨d,m⟩ := s.word.at_ev
  exact ⟨max (max a b) (max c d),fun n hn =>
    ⟨h n (by omega),k n (by omega),l n (by omega),m n (by omega)⟩⟩

/-! ## The clause -/

def MixIn (P : Pat) : Prop := ∃ s : MRow, P = stem ++ s.rows ∧ s.desc.isSome = true

def mixC (fuel : ℕ) (P : Pat) : Option CutAddr :=
  if P = stem ++ P.drop 3 then ((mixF fuel (P.drop 3)).orElse fun _ => mixD fuel (P.drop 3)).bind (nameC fuel) else none

theorem mixC_sound (h : mixC fuel P = some a) : ∃ x, HasRankRaw P x ∧ denotesE epsStep a x := by
  unfold mixC at h
  split at h
  next c =>
    obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
    have r : Reads (P.drop 3) D := by
      rcases orElse_split hD with hD|hD
      · exact mixF_sound hD
      · obtain ⟨s,_,e,d⟩ := (mixD_iff _ _ _).mp hD
        exact e ▸ s.reads d
    refine ⟨D.rank,?_,nameC_sound r.ok h⟩
    rw [c]
    exact r.block.rank
  next => cases h

theorem mixC_settles (h : MixIn P) : Some' fun fuel => mixC fuel P := by
  obtain ⟨s,rfl,h⟩ := h
  obtain ⟨E,h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨N,a⟩ := s.at_ev
  obtain ⟨M,b⟩ := nameC_total (s.reads h).ok
  refine ⟨max N M,fun fuel hf => ?_⟩
  have d : (stem ++ s.rows).drop 3 = s.rows := rfl
  dsimp only
  rw [mixC,d,if_pos rfl,(mixD_iff fuel s.rows E).mpr ⟨s,a fuel (by omega),rfl,h⟩]
  cases q : mixF fuel s.rows with
  | none => exact b fuel (by omega)
  | some E' =>
    obtain rfl := (mixF_sound q).unique (s.reads h)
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

open Calc.Gen (GenIn fastC fastC_sound genC genC_sound genC_settles Syn Wrd GenBase)
open Calc.Gen (MixIn mixC mixC_sound mixC_settles)

def mixAll : Clause := fun n P => (joinC n P).orElse fun _ => mixC n P

theorem mixAll_sound : SoundOn Low mixAll := by
  intro P n i l h
  rcases orElse_split h with h|h
  · exact joinC_sound l h
  · exact mixC_sound h

def WideM (P : Pat) : Prop := WideU P ∨ MixIn P

theorem mixAll_settles : SettlesOn (fun P => Valid P ∧ Low P ∧ WideM P) mixAll := by
  rintro P ⟨v,l,h|h⟩
  · obtain ⟨N,a⟩ := joinC_settles ⟨v,l,h⟩
    exact ⟨N,fun n hn => orElse_some' (a n hn)⟩
  · obtain ⟨N,a⟩ := mixC_settles h
    exact ⟨N,fun n hn => orElse_some (a n hn)⟩

def nameM : ℕ → Pat → Option CutAddr := nameJ mixAll

theorem nameM_sound {f : ℕ} (l : Low P) (h : nameM f P = some i) :
    Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x :=
  nameJ_sound low_closed mixAll_sound l h

/-- **It names every target in the closure**, rows over mixed words included. -/
theorem nameM_total (h : JointInput WideM P) (t : Target P x) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ i, nameM fuel P = some i ∧ denotesE epsStep i x := by
  have low : Low P := ⟨x,t.2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed mixAll_sound mixAll_settles (low_leaves h low) low
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (a n hn)
  obtain ⟨_,y,r,d⟩ := nameM_sound low e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ d⟩

theorem translator_restM (v : Valid P) (r : Ranked P) (h : ¬ JointInput WideM P) :
    ∃ Q, Part P Q ∧ Prime Q ∧ ¬ WideM Q ∧ ∃ R, Reaches Q R ∧ Raw.case R = .M := by
  by_contra c
  refine h (joint_of_primes v r fun Q p q => ?_)
  by_contra k
  refine c ⟨Q,p,q,k,?_⟩
  by_contra m
  exact k (.inl (.inl (.inr (.inl fun R hR e => m ⟨R,hR,e⟩))))

end LogicUnity.CrossRepo.RoadCrossRoot.Joint
