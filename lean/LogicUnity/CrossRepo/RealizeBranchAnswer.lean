import LogicUnity.CrossRepo.RealizeBranchRequest

/-!
# Inserting a genuine image answer in a branch limit

The new stream is the limit of the literal completions. The old and
new comparisons commute on the entire omega iterate. Every answer is
outside the union of all the old stage images.
-/

namespace LogicUnity.CrossRepo.RealizeBranches

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic
open MixedIter (uniform Power prefixIso prefix_seed prefix_elementary liftIndex
  lift_comp lift_seed lift_range emb_el)

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
    {P Q : Pat} {T : Deck}

local notation "s" => seed (M:=U)
variable {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} {C : ComposeLaws E} {j : E.A}
open AppSemanticCompletion ReflectionCompletion AppMixedSuffix RawOrderedCopy

def enlargedSize (P : Pat) (i n : ℕ) := (enlarged P i (i+n)).length

def newNames (C : ComposeLaws E) (j : E.A) (P : Pat) (T : Deck) (i : ℕ) :=
  pin C j ∘ filled P T i

theorem reply_size (P : Pat) (T : Deck) (i : ℕ) : (reply P T i).length = cost P i := by
  simp [reply,ins,inputs,cost,ask]

theorem later (v : Valid P) (l : Raw.case P = .limit) (i n : ℕ) :
    i < width P (i+n) := (Nat.le_add_right i n).trans_lt (long v l _)

theorem filled_bump (P : Pat) (T : Deck) (i k : ℕ) :
    filled P T i (bump (i+1) (cost P i) k) = pointCode P T k := by
  unfold filled bump compPts
  split
  · rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]
  rw [if_pos (by omega)]

theorem filled_reply (P : Pat) (T : Deck) (i : ℕ) :
    (List.range' (i+2) (cost P i)).map (filled P T i) = reply P T i := by
  apply List.ext_getElem
  · simp [reply_size]
  intro k a b
  simp only [List.length_map,List.length_range'] at a
  rw [List.getElem_map,List.getElem_range',filled,compPts,if_neg (by omega),if_pos (by omega)]
  rw [one_mul,show i+2+k-(i+1)-1 = k by omega,List.getD_eq_getElem _ _ b]

namespace AtLimit
variable (h : AtLimit C j P T) {i : ℕ}
local notation "L" => D.onComposition E C
local notation "θ" => D.includeOld h.mono ∘ seed (M:=U)

theorem length_add (h : AtLimit C j P T) (r : Live P i) (n : ℕ) :
    enlargedSize P i n = width P (i+n) + cost P i :=
  r.length h.ok.valid h.lim (later h.ok.valid h.lim i n)

theorem finished (h : AtLimit C j P T) (r : Live P i) :
    Charts (enlargedSize P i) (newNames C j P T i)
      (fun n => (interpret C j (updated P T i (i+n))).1) := by
  have b := later h.ok.valid h.lim i
  refine ⟨?_,fun n => (h.completed r (b n)).mono,?_⟩
  · intro n m e
    rw [h.length_add r n,h.length_add r m]
    exact Nat.add_lt_add_right ((h.tail i).sizes e) _
  intro n k a
  rw [h.length_add r n] at a
  exact congrArg (pin C j) (h.agrees_filled r (b n) k a)

theorem insert (h : AtLimit C j P T) (r : Live P i) :
    let m := (h.finished r).mono
    D.includeOld m ∘ shift U _ (bump_increasing (i+1) (cost P i)) = D.includeOld h.mono ∧
    ∀ x, D.includeOld m x ∈ Set.range (D.includeOld h.mono) ↔ Avoids x (i+1) (cost P i) :=
  D.insert_full h.mono (h.finished r).mono
    (fun k => congrArg (pin C j) (filled_bump P T i k))

theorem axis_eq (n k : ℕ) (e : k ≤ width P n+1) :
    (θ) k = (interpret L j (branch P T n)).1 k := by
  rw [Function.comp_apply,D.chart_action E C j (h.finite n),D.axis,D.axis,h.agree n k e]

theorem row_map (n i : ℕ) (e : i < width P n) :
    (row P i).1.map (θ) =
      (child P n)[i].1.map (interpret L j (branch P T n)).1 := by
  rw [row_eq h.ok.valid h.lim n i e]
  exact List.map_congr_left fun k m => h.axis_eq D n k
    (by have := ((h.finite n).valid.rows i e).entry_le m;omega)

theorem answer (suit : suitable (row P i).1 = true) {us : List Y}
    (q : ReqAt ((row P i).1.map (θ)) (row P i).2 us) :
    Answered (D.onMap E (eval C j (actionCode P T i))) ((θ) (i+2))
      ((row P i).1.map (θ)) (row P i).2 us := by
  have e := long h.ok.valid h.lim i
  have u := row_eq h.ok.valid h.lim i i e
  rw [u] at suit
  rw [h.row_map D i i e,u] at q
  rw [h.axis_eq D i (i+2) (by omega),h.row_map D i i e,u]
  exact D.respond E C j (D.promote E C j (h.finite i)) e suit q

theorem request (r : Live P i) :
    ReqAt ((row P i).1.map (θ)) (row P i).2 ((ins P i).map (θ)) := by
  have e := long h.ok.valid h.lim i
  have t : (ins P i).map (θ) = (ins P i).map (interpret L j (branch P T i)).1 :=
    List.map_congr_left fun k m => h.axis_eq D i k
      (by have := r.low h.ok.valid h.lim k m;omega)
  rw [h.row_map D i i e,row_eq h.ok.valid h.lim i i e,t]
  exact D.actual_request E C j (h.finite i) e (r.suitable_at h.ok.valid h.lim e) r.nonempty

theorem images (r : Live P i) :
    ((ins P i).map (θ)).map (D.onMap E (eval C j (actionCode P T i))) =
      (List.range' (i+2) (cost P i)).map (D.includeOld (h.finished r).mono ∘ seed (M:=U)) := by
  let w : Code → Y := fun c => D.into (s (pin C j c))
  have same : D.includeOld (h.finished r).mono ∘ seed (M:=U) = w ∘ filled P T i :=
    funext fun k => D.axis (h.finished r).mono k
  rw [same]
  conv_rhs => rw [←List.map_map,filled_reply,reply]
  simp only [List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [w,Function.comp_apply,pin_app,D.axis,Representation.onMap,D.along]
  rfl

theorem actual (r : Live P i) :
    let us := (ins P i).map (θ)
    let f := D.onMap E (eval C j (actionCode P T i))
    ReqAt ((row P i).1.map (θ)) (row P i).2 us ∧
    Answered f ((θ) (i+2)) ((row P i).1.map (θ)) (row P i).2 us ∧
    us.map f = (List.range' (i+2) (cost P i)).map
      (D.includeOld (h.finished r).mono ∘ seed (M:=U)) ∧
    ∀ y ∈ us.map f, y ∉ Set.range (D.includeOld h.mono) := by
  intro us f
  have q := h.request D r
  refine ⟨q,h.answer D r.suit q,h.images D r,?_⟩
  change ∀ y ∈ ((ins P i).map (θ)).map (D.onMap E (eval C j (actionCode P T i))), _
  rw [h.images D r]
  intro y hy
  obtain ⟨k,m,rfl⟩ := List.mem_map.mp hy
  have l := List.mem_range'.mp m
  intro mem
  have a := ((h.insert D r).2 _).mp mem
  have g := a k (by rw [slots_seed];simp)
  omega

end AtLimit

end LogicUnity.CrossRepo.RealizeBranches

#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.finished
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.insert
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.row_map
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.answer
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.request
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.images
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.actual
