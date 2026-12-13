import LogicUnity.Lanes.AstraA8.HistoryDemandedAccess

/-! For each old root the set of supported lower cuts on which
transported routes agree is an upper interval. A single finite
frontier per root serves repeated native calls. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
variable {H K : Pat} {L : ℕ→Prop} {f : ℕ→ℕ} {a b x : ℕ}

def CutMatch (H K : Pat) (L : ℕ→Prop) (f : ℕ→ℕ) (x a : ℕ) :=
  (∀ y∈inserted H a x,L y) ∧ inserted K (f a) (f x)=(inserted H a x).map f

private theorem inserted_raise {P : Pat} (v : Valid P) (bounds : a≤b) (top : b<x) (endP : x≤P.length) :
    inserted P b x=(inserted P a x).takeWhile (fun y=>decide (b<y)) := by
  rw [insertion_profile v top endP,insertion_profile v (by omega : a<x) endP,
    takeWhile_cut_twice _ bounds]

theorem CutMatch.upward (F : Ren H.length K.length L f) (v : Valid H) (w : Valid K)
    (aa : L a) (bb : L b) (xx : L x) (below : a≤b) (top : b<x) (endH : x≤H.length)
    (m : CutMatch H K L f x a) : CutMatch H K L f x b := by
  have leF : f a≤f b := by
    rcases below.eq_or_lt with e|l
    · rw [e]
    exact (F.lt aa bb l).le
  rw [CutMatch,inserted_raise v below top endH,inserted_raise w leF (F.lt bb xx top) (F.low xx endH),m.2]
  refine ⟨fun y my=>m.1 _ ((List.takeWhile_sublist _).subset my),?_⟩
  exact (takeWhile_map_supported _ (fun y my=>(F.cmp bb (m.1 _ my)).symm)).symm

def cutMatchCheck (H K : Pat) (support : ℕ→Bool) (f : ℕ→ℕ) (x a : ℕ) : Bool :=
  support a && (inserted H a x).all support &&
    decide (inserted K (f a) (f x)=(inserted H a x).map f)

def safeCut (H K : Pat) (support : ℕ→Bool) (f : ℕ→ℕ) (x : ℕ) : Option ℕ :=
  ((List.range x).filter (cutMatchCheck H K support f x)).min?

theorem cutMatchCheck_iff {S : ℕ→Bool} :
    cutMatchCheck H K S f x a=true ↔ S a=true ∧ CutMatch H K (fun z=>S z=true) f x a := by
  simp only [cutMatchCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,CutMatch,and_assoc]

/-- For any supported cutoff below a tracked old root, the one
precomputed threshold decides route agreement exactly. Missing
threshold means no supported lower cutoff works. -/
theorem safeCut_iff {S : ℕ→Bool} (F : Ren H.length K.length (fun z=>S z=true) f)
    (v : Valid H) (w : Valid K) (sx : S x=true) (sa : S a=true) (ax : a<x) (old : x≤H.length) :
    CutMatch H K (fun z=>S z=true) f x a ↔ ∃ c≤a,safeCut H K S f x=some c := by
  let D := (List.range x).filter (cutMatchCheck H K S f x)
  have mem (c : ℕ) :
      c∈D ↔ c<x ∧ S c=true ∧ CutMatch H K (fun z=>S z=true) f x c := by
    simp only [D,List.mem_filter,List.mem_range,cutMatchCheck_iff]
  constructor
  · intro m
    have here := (mem a).mpr ⟨ax,sa,m⟩
    cases h : D.min? with
    | none =>
      have e := List.min?_eq_none_iff.mp h
      simp [e] at here
    | some c =>
      exact ⟨c,(List.min?_eq_some_iff.mp h).2 _ here,h⟩
  rintro ⟨c,le,e⟩
  have m := (mem c).mp (List.min?_mem (show D.min?=some c from e))
  exact m.2.2.upward F v w m.2.1 sa sx le ax old

/-- The old part already tested by SeamDemand. This is computed
from the native route and does not read the receiving tape. -/
def firstOld (cap : ℕ) : ℕ → Row → Option (ℕ×Row)
  | x,[] => if x≤cap then some (x,[]) else none
  | x,y::ys => if x≤cap then some (x,y::ys) else firstOld cap y ys

theorem firstOld_native {P : Pat} {cap lo src u : ℕ} {T U : Row}
    (above : lo<src) (path : Wide.Path P lo src T)
    (out : firstOld cap src T=some (u,U)) :
    u≤cap ∧ lo<u ∧ Wide.Path P lo u U ∧ u∈src::T ∧ U⊆T := by
  induction T generalizing src with
  | nil =>
    by_cases old : src≤cap
    · simp [firstOld,old] at out
      obtain ⟨rfl,rfl⟩ := out
      exact ⟨old,above,path,by simp,by simp⟩
    simp [firstOld,old] at out
  | cons y ys ih =>
    by_cases old : src≤cap
    · simp [firstOld,old] at out
      obtain ⟨rfl,rfl⟩ := out
      exact ⟨old,above,path,by simp,fun _ h=>h⟩
    rw [firstOld,if_neg old] at out
    obtain ⟨a,b,c,d,e⟩ := ih path.2.1 path.2.2 out
    exact ⟨a,b,c,List.mem_cons_of_mem _ d,fun _ h=>List.mem_cons_of_mem _ (e h)⟩

theorem seam_firstOld {Q : Pat} {cap lo src : ℕ} {T : Row} :
    SeamDemand Q cap lo f src T ↔
      match firstOld cap src T with
      | none => True
      | some (u,U) => Wide.Path Q (f lo) (f u) (U.map f) := by
  induction T generalizing src with
  | nil =>
    by_cases old : src≤cap <;> simp [SeamDemand,firstOld,old]
  | cons y ys ih =>
    by_cases old : src≤cap
    · simp [SeamDemand,firstOld,old]
    rw [SeamDemand,firstOld,if_neg old,if_neg old]
    exact ih

theorem safeCut_prefix {P Q : Pat} {S : ℕ→Bool}
    (v : Valid H) (w : Valid K) (p : H<+:P) (q : K<+:Q) (hx : x≤H.length) (fx : f x≤K.length) :
    safeCut H K S f x=safeCut P Q S f x := by
  unfold safeCut
  congr 1
  apply congrArg (fun test=>List.filter test (List.range x))
  funext a
  simp only [cutMatchCheck,RawCompletionPrefix.inserted_prefix v p hx,
    RawCompletionPrefix.inserted_prefix w q fx]

/-- All possible older-context route tests for a fixed pair of
prefixes are answered by the same finite table. The native path
merely identifies the first old root, or certifies there is none. -/
theorem demanded_routes_iff_safe_cut {B : Pat} {S : ℕ→Bool}
    (F : Ren H.length K.length (fun z=>S z=true) f)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f))) (on : OnRows (fun z=>S z=true) B) :
    DemandedRoutes H K (fun z=>S z=true) f B ↔
      ∀ r∈B, suitable r.1=true →
        (∀ y∈names (H++B) r,S y=true) ∧
        match firstOld H.length (gapHi r) (names (H++B) r).reverse with
        | none => True
        | some (u,_) => ∃ c≤gapLo r,safeCut H K S f u=some c := by
  rw [demanded_routes_iff_seams F v w on]
  apply forall_congr' fun r=>forall_congr' fun m=>forall_congr' fun su=>?_
  apply and_congr_right
  intro support
  rw [seam_firstOld]
  split
  next => rfl
  next u U e =>
    obtain ⟨j,hj,t⟩ := List.getElem_of_mem (List.mem_append_right H m)
    have row := v.rows j hj
    rw [t] at row
    have b := gap_bounds row su
    have sz := suitable_size row su
    have a : S (gapLo r)=true := by
      unfold gapLo
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact on _ m _ (List.getElem_mem _)
    have h : S (gapHi r)=true := by
      unfold gapHi
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact on _ m _ (List.getElem_mem _)
    have hiB : gapHi r≤(H++B).length := by omega
    have path := (names_iff v b.1 hiB).mp rfl
    obtain ⟨old,low,native,hit,tail⟩ := firstOld_native b.1 path e
    have marked : S u=true := by
      rcases List.mem_cons.mp hit with rfl|m
      · exact h
      exact support _ (List.mem_reverse.mp m)
    have vH : Valid H := v.prefix
      (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) (by change 2≤H.length;exact F.baseLen))
      (List.prefix_append ..)
    have wK : Valid K := w.prefix
      (List.prefix_of_prefix_length_le w.starts (List.prefix_append ..) (by change 2≤K.length;have := F.baseLen;have := F.le;omega))
      (List.prefix_append ..)
    have hiK := F.low marked old
    have source : inserted H (gapLo r) u=U := by
      rw [RawCompletionPrefix.inserted_prefix vH (List.prefix_append H B) old]
      exact (path_iff v low (old.trans (List.prefix_append H B).length_le) le_rfl).mp native
    have Uok : ∀ y∈U,S y=true := fun y hy=>support _ (List.mem_reverse.mp (tail hy))
    rw [path_iff w (F.lt a marked low) (hiK.trans (List.prefix_append K (B.map (mapRow f))).length_le) le_rfl]
    change inserted (K++B.map (mapRow f)) (f (gapLo r)) (f u)=U.map f ↔ _
    rw [←RawCompletionPrefix.inserted_prefix wK (List.prefix_append ..) hiK,
      ←safeCut_iff F vH wK marked a low old,CutMatch,source]
    exact ⟨fun h=>⟨Uok,h⟩,And.right⟩

#print axioms safeCut_prefix
#print axioms demanded_routes_iff_safe_cut
#print axioms CutMatch.upward
#print axioms safeCut_iff
#print axioms firstOld_native
#print axioms seam_firstOld
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
