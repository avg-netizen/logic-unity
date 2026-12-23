import LogicUnity.CrossRepo.RoadCrossRootWqoTape

/-!
# CROSS-ROOT: a tree computed from a tape of the class

`descT` returns a description, not a tree. `pickTr U` returns a described tree with the rows `U`: the
answer of the fast reader `guessT`, or else the first tree in the enumeration `treesN`.
* `pickTr_iff`: it answers exactly on the class; `pickTr_spec`: the answer is right.
* `own U V`: the embedding `Tr.le` of the two chosen trees, a decidable well-quasi-order on the class,
  monotone for the ranks. It sees the tapes, not only the ranks, but it depends on the choice.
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
variable {D E : Desc} {U V W : Pat} {x y : O}

/-! ## An enumeration of the trees -/

def patsN (n : ℕ) : List Pat := (List.range n).filterMap fun k => (Encodable.decode k : Option Pat)

def srcsN : ℕ → List Src
  | 0 => []
  | n+1 => .seed :: (srcsN n).flatMap fun p => (srcsN n).map fun q => .mv p q

def dirsN : ℕ → List (List Dir)
  | 0 => []
  | n+1 => [] :: (dirsN n).flatMap fun p => [Dir.l :: p,Dir.r :: p,Dir.c :: p,Dir.s :: p]

structure Lists where
  ts : List Tr
  ss : List Sp
  ws : List Wd

def nextT (n : ℕ) (L : Lists) : List Tr :=
  ((patsN n).flatMap fun U => (List.range n).map fun m => .leaf U m) ++
  ((srcsN n).map .src ++ (L.ts.map .stub ++
  (([Op.opn,Op.cls,Op.inn].flatMap fun o => L.ts.flatMap fun U => L.ss.flatMap fun s =>
    L.ws.map fun w => .row o U s w) ++
  ([Op.opn,Op.cls,Op.inn].flatMap fun o => L.ts.flatMap fun U => L.ts.flatMap fun X =>
    L.ss.flatMap fun s => L.ws.map fun w => .big o U X s w))))

def nextS (n : ℕ) (L : Lists) : List Sp :=
  .eps :: (List.range n).flatMap fun i => L.ts.flatMap fun p => L.ts.map fun q => .ins i p q

def nextW (n : ℕ) (L : Lists) : List Wd :=
  L.ss.map .one ++ ((L.ss.flatMap fun s => L.ts.map fun X => .put s X) ++
  ((L.ss.flatMap fun s => (patsN n).flatMap fun X => (List.range n).map fun m => .sm s X m) ++
  ((L.ws.flatMap fun a => L.ws.map fun b => .cat a b) ++
  ((L.ss.flatMap fun s => L.ws.map fun a => .cap s a) ++
  ((L.ss.flatMap fun s => L.ws.map fun a => .inn s a) ++
  ((L.ss.flatMap fun s => L.ws.flatMap fun a => L.ws.map fun b => .ptr s a b) ++
  ((L.ss.flatMap fun s => L.ws.flatMap fun a => (patsN n).flatMap fun X =>
      (List.range n).map fun m => .ovr s a X m) ++
  ((L.ss.flatMap fun s => L.ws.flatMap fun a => L.ws.flatMap fun b => L.ws.map fun c => .nst s a b c) ++
  ((L.ss.flatMap fun s => L.ws.flatMap fun w => (List.range n).map fun N => .hi s w N) ++
  (L.ss.flatMap fun s => L.ws.flatMap fun w => (dirsN n).flatMap fun p =>
      (List.range n).map fun v => .mk s w p v))))))))))

/-- The trees, steps and words of level `n`. -/
def treesN : ℕ → Lists
  | 0 => ⟨[],[],[]⟩
  | n+1 => ⟨nextT n (treesN n),nextS n (treesN n),nextW n (treesN n)⟩

theorem patsN_ev (U : Pat) : ∃ N, ∀ n, N ≤ n → U ∈ patsN n :=
  ⟨Encodable.encode U+1,fun n h => List.mem_filterMap.mpr
    ⟨Encodable.encode U,List.mem_range.mpr h,Encodable.encodek U⟩⟩

theorem srcsN_ev : ∀ p : Src, ∃ N, ∀ n, N ≤ n → p ∈ srcsN n
  | .seed => ⟨1,fun n h => by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [srcsN]; exact List.mem_cons_self⟩
  | .mv p q => by
    obtain ⟨a,ha⟩ := srcsN_ev p
    obtain ⟨b,hb⟩ := srcsN_ev q
    refine ⟨a+b+1,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [srcsN]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,ha n (by omega),
      List.mem_map.mpr ⟨q,hb n (by omega),rfl⟩⟩)

theorem dirsN_ev : ∀ p : List Dir, ∃ N, ∀ n, N ≤ n → p ∈ dirsN n
  | [] => ⟨1,fun n h => by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [dirsN]; exact List.mem_cons_self⟩
  | d::p => by
    obtain ⟨a,ha⟩ := dirsN_ev p
    refine ⟨a+1,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [dirsN]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,ha n (by omega),by cases d <;> simp⟩)

theorem op_mem (o : Op) : o ∈ [Op.opn,Op.cls,Op.inn] := by cases o <;> simp

mutual
/-- Every tree is in all late levels. -/
theorem Tr.ev : ∀ t : Tr, ∃ N, ∀ n, N ≤ n → t ∈ (treesN n).ts
  | .leaf U m => by
    obtain ⟨a,ha⟩ := patsN_ev U
    refine ⟨a+m+2,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [treesN]; simp only [nextT,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inl ⟨U,ha n (by omega),m,List.mem_range.mpr (by omega),rfl⟩
  | .src p => by
    obtain ⟨a,ha⟩ := srcsN_ev p
    refine ⟨a+1,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [treesN]; simp only [nextT,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inr (.inl ⟨p,ha n (by omega),rfl⟩)
  | .stub U => by
    obtain ⟨a,ha⟩ := U.ev
    refine ⟨a+1,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [treesN]; simp only [nextT,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inr (.inr (.inl ⟨U,ha n (by omega),rfl⟩))
  | .row o U s w => by
    obtain ⟨a,ha⟩ := U.ev
    obtain ⟨b,hb⟩ := s.ev
    obtain ⟨c,hc⟩ := w.ev
    refine ⟨a+b+c+1,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [treesN]; simp only [nextT,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inr (.inr (.inr (.inl ⟨o,op_mem o,U,ha n (by omega),s,hb n (by omega),w,hc n (by omega),rfl⟩)))
  | .big o U X s w => by
    obtain ⟨a,ha⟩ := U.ev
    obtain ⟨d,hd⟩ := X.ev
    obtain ⟨b,hb⟩ := s.ev
    obtain ⟨c,hc⟩ := w.ev
    refine ⟨a+b+c+d+1,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [treesN]; simp only [nextT,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inr (.inr (.inr (.inr ⟨o,op_mem o,U,ha n (by omega),X,hd n (by omega),s,hb n (by omega),
      w,hc n (by omega),rfl⟩)))
theorem Sp.ev : ∀ s : Sp, ∃ N, ∀ n, N ≤ n → s ∈ (treesN n).ss
  | .eps => ⟨1,fun n h => by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [treesN]; exact List.mem_cons_self⟩
  | .ins i p q => by
    obtain ⟨a,ha⟩ := p.ev
    obtain ⟨b,hb⟩ := q.ev
    refine ⟨a+b+i+2,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [treesN]; simp only [nextS,List.mem_cons,List.mem_flatMap,List.mem_map]
    exact .inr ⟨i,List.mem_range.mpr (by omega),p,ha n (by omega),q,hb n (by omega),rfl⟩
theorem Wd.ev : ∀ e : Wd, ∃ N, ∀ n, N ≤ n → e ∈ (treesN n).ws
  | .one s => by
    obtain ⟨ns,hs⟩ := s.ev
    refine ⟨ns+1,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [treesN]; simp only [nextW,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inl ⟨s,hs n (by omega),rfl⟩
  | .put s X => by
    obtain ⟨ns,hs⟩ := s.ev
    obtain ⟨nX,hX⟩ := X.ev
    refine ⟨ns+nX+1,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [treesN]; simp only [nextW,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inr (.inl ⟨s,hs n (by omega),X,hX n (by omega),rfl⟩)
  | .sm s P m => by
    obtain ⟨ns,hs⟩ := s.ev
    obtain ⟨nP,hP⟩ := patsN_ev P
    refine ⟨ns+nP+m+1+1,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [treesN]; simp only [nextW,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inr (.inr (.inl ⟨s,hs n (by omega),P,hP n (by omega),m,List.mem_range.mpr (by omega),rfl⟩))
  | .cat a b => by
    obtain ⟨na,ha⟩ := a.ev
    obtain ⟨nb,hb⟩ := b.ev
    refine ⟨na+nb+1,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [treesN]; simp only [nextW,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inr (.inr (.inr (.inl ⟨a,ha n (by omega),b,hb n (by omega),rfl⟩)))
  | .cap s a => by
    obtain ⟨ns,hs⟩ := s.ev
    obtain ⟨na,ha⟩ := a.ev
    refine ⟨ns+na+1,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [treesN]; simp only [nextW,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inr (.inr (.inr (.inr (.inl ⟨s,hs n (by omega),a,ha n (by omega),rfl⟩))))
  | .inn s a => by
    obtain ⟨ns,hs⟩ := s.ev
    obtain ⟨na,ha⟩ := a.ev
    refine ⟨ns+na+1,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [treesN]; simp only [nextW,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨s,hs n (by omega),a,ha n (by omega),rfl⟩)))))
  | .ptr s a b => by
    obtain ⟨ns,hs⟩ := s.ev
    obtain ⟨na,ha⟩ := a.ev
    obtain ⟨nb,hb⟩ := b.ev
    refine ⟨ns+na+nb+1,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [treesN]; simp only [nextW,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s,hs n (by omega),a,ha n (by omega),b,hb n (by omega),rfl⟩))))))
  | .ovr s a P m => by
    obtain ⟨ns,hs⟩ := s.ev
    obtain ⟨na,ha⟩ := a.ev
    obtain ⟨nP,hP⟩ := patsN_ev P
    refine ⟨ns+na+nP+m+1+1,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [treesN]; simp only [nextW,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s,hs n (by omega),a,ha n (by omega),P,hP n (by omega),m,List.mem_range.mpr (by omega),rfl⟩)))))))
  | .nst s a b c => by
    obtain ⟨ns,hs⟩ := s.ev
    obtain ⟨na,ha⟩ := a.ev
    obtain ⟨nb,hb⟩ := b.ev
    obtain ⟨nc,hc⟩ := c.ev
    refine ⟨ns+na+nb+nc+1,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [treesN]; simp only [nextW,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s,hs n (by omega),a,ha n (by omega),b,hb n (by omega),c,hc n (by omega),rfl⟩))))))))
  | .hi s a m => by
    obtain ⟨ns,hs⟩ := s.ev
    obtain ⟨na,ha⟩ := a.ev
    refine ⟨ns+na+m+1+1,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [treesN]; simp only [nextW,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s,hs n (by omega),a,ha n (by omega),m,List.mem_range.mpr (by omega),rfl⟩)))))))))
  | .mk s a p m => by
    obtain ⟨ns,hs⟩ := s.ev
    obtain ⟨na,ha⟩ := a.ev
    obtain ⟨np,hp⟩ := dirsN_ev p
    refine ⟨ns+na+np+m+1+1,fun n h => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [treesN]; simp only [nextW,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨s,hs n (by omega),a,ha n (by omega),p,hp n (by omega),m,List.mem_range.mpr (by omega),rfl⟩)))))))))
end

/-! ## The chosen tree -/

/-- A described tree with the rows `U`. -/
def isTr (U : Pat) (s : Tr) : Bool := decide (s.rows = U) && s.desc.isSome

theorem isTr_iff {s : Tr} : isTr U s = true ↔ s.rows = U ∧ s.desc.isSome = true := by
  rw [isTr,Bool.and_eq_true,decide_eq_true_eq]

theorem found (h : TreeBase U) : ∃ n, ((treesN n).ts.find? (isTr U)).isSome = true := by
  obtain ⟨s,e,d⟩ := h
  obtain ⟨N,h⟩ := s.ev
  exact ⟨N,List.find?_isSome.mpr ⟨s,h N le_rfl,isTr_iff.mpr ⟨e,d⟩⟩⟩

/-- **The tree of a tape**: the fast reader first, then the enumeration. -/
def pickTr (U : Pat) : Option Tr :=
  ((guessT 60 (U.length+1) U).filter (isTr U)).orElse fun _ =>
    if h : TreeBase U then (treesN (Nat.find (found h))).ts.find? (isTr U) else none

/-- The chosen tree has the rows of the tape and a description. -/
theorem pickTr_spec {s : Tr} (h : pickTr U = some s) : s.rows = U ∧ s.desc.isSome = true := by
  unfold pickTr at h
  rcases orElse_split h with h|h
  · exact isTr_iff.mp (Option.filter_eq_some_iff.mp h).2
  · split at h
    · exact isTr_iff.mp (List.find?_some h)
    · cases h

/-- **It answers exactly on the class.** -/
theorem pickTr_iff (U : Pat) : (pickTr U).isSome = true ↔ TreeBase U := by
  constructor
  · intro h
    obtain ⟨s,h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨s,pickTr_spec h⟩
  · intro h
    unfold pickTr
    cases (guessT 60 (U.length+1) U).filter (isTr U) with
    | some s => rfl
    | none =>
      change (dite _ _ _ : Option Tr).isSome = true
      rw [dif_pos h]
      exact Nat.find_spec (found h)

/-! ## The embedding of the chosen trees -/

def own (U V : Pat) : Bool := match pickTr U, pickTr V with
  | some s, some t => s.le t
  | _, _ => false

theorem own_some (h : own U V = true) : ∃ s t, pickTr U = some s ∧ pickTr V = some t ∧ s.le t = true := by
  unfold own at h
  split at h
  next s t a b => exact ⟨s,t,a,b,h⟩
  next => cases h

theorem own_eq {s t : Tr} (h : pickTr U = some s) (k : pickTr V = some t) : own U V = s.le t := by
  unfold own; simp only [h,k]

theorem own_tapes (h : own U V = true) : TapeLe U V := by
  obtain ⟨s,t,a,b,l⟩ := own_some h
  exact ⟨s,t,(pickTr_spec a).1,(pickTr_spec b).1,(pickTr_spec a).2,(pickTr_spec b).2,l⟩

theorem own_refl_iff (U : Pat) : own U U = true ↔ TreeBase U := by
  constructor
  · intro h
    obtain ⟨s,_,a,_⟩ := own_some h
    exact ⟨s,pickTr_spec a⟩
  · intro h
    obtain ⟨s,a⟩ := Option.isSome_iff_exists.mp ((pickTr_iff U).mpr h)
    rw [own_eq a a]; exact Tr.le_refl s

theorem own_trans (h : own U V = true) (k : own V W = true) : own U W = true := by
  obtain ⟨s,t,a,b,l⟩ := own_some h
  obtain ⟨t',r,b',c,m⟩ := own_some k
  obtain rfl := Option.some.inj (b.symm.trans b')
  rw [own_eq a c]
  exact Tr.le_trans _ l m

theorem own_wqo (f : ℕ → Pat) (h : ∀ n, TreeBase (f n)) : ∃ i j, i < j ∧ own (f i) (f j) = true := by
  choose t ht using fun n => Option.isSome_iff_exists.mp ((pickTr_iff (f n)).mpr (h n))
  obtain ⟨i,j,l,q⟩ := Tr.le_wqo t
  exact ⟨i,j,l,by rw [own_eq (ht i) (ht j)]; exact q⟩

theorem own_rank (h : own U V = true) (a : HasRankRaw (stem ++ U) x) (b : HasRankRaw (stem ++ V) y) :
    x ≤ y := by
  obtain ⟨s,t,hs,ht,l⟩ := own_some h
  obtain ⟨rfl,ds⟩ := pickTr_spec hs
  obtain ⟨rfl,dt⟩ := pickTr_spec ht
  obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp ds
  obtain ⟨E,hE⟩ := Option.isSome_iff_exists.mp dt
  rw [hasRankRaw_unique a (s.reads hD).block.rank,hasRankRaw_unique b (t.reads hE).block.rank]
  exact Tr.le_rank _ l hD hE

/-! ## What `Tr.le` does not see: the markers -/

/-- `row` and `big`, and the marked steps, make no difference. -/
theorem le_marks (o : Op) (U X : Tr) (s s' : Sp) (w : Wd) :
    (Tr.row o U s w).le (.row o U s' w) = true ∧ (Tr.row o U s w).le (.big o U X s' w) = true ∧
    (Tr.big o U X s w).le (.row o U s' w) = true ∧ (Tr.big o U X s w).le (.big o U X s' w) = true := by
  refine ⟨?_,?_,?_,?_⟩ <;> rw [Tr.le.eq_def] <;> simp [Tr.le_refl U,Wd.le_refl w,opLe_refl]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
