import LogicUnity.CrossRepo.RoadCrossRootFastCut

/-!
# CROSS-ROOT: closings, atoms and words

`run_wordM`: the program for a word gives the answer `V`, for one call.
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
open BOGainMultiplication (stub)
variable {S T P Q : Pat} {D : Desc} {i j m n a d z f r L N : ℕ} {w : WC} {g : Pat → PM (Option Desc)} {h : Option Pat} {b : Bool} {k : NKey}
  {rec : Rec}

/-- `rec` reads the words with fewer than `L` rows for one call each. -/
def RecB' (w : WC) (rec : Rec) (L : ℕ) : Prop :=
  ∀ (b : Bool) (h : Option Pat) (k : NKey) (j : ℕ) (T : Pat) (r : ℕ), w.Key k → h ∈ w.hs → w.Sg j T → T.length < L → 2*T.length < r →
    Run (w.sys r) (rec b h k j T) (· = w.V b h k.2 j T) 1

theorem run_spM (hrec : RecB' w rec L) (hk : w.Key k) : ∀ (l : List ℕ) (h : Option Pat) (j : ℕ) (R : Pat), h ∈ w.hs → w.Sg j R →
    R.length < L → 2*R.length < r →
      Run (w.sys r) (spM (fun h j S => rec false h k j S) l h j R) (· = readSp (fun h j S => w.V false h k.2 j S) l h j R)
        (if h = none then l.length else l.length*l.length+l.length+1)
  | [], _, _, _, _, _, _, _ => .ret rfl _
  | [s], h, j, R, hh, hs, hl, hr => by
    rw [spM,readSp]
    refine Run.ite (fun _ => (hrec _ _ _ _ _ _ hk hh hs hl hr).mono (by split <;> simp)) fun _ => .ret rfl _
  | s::s'::t, h, j, R, hh, hs, hl, hr => by
    rw [spM,readSp]
    refine Run.ite (fun e => ?_) fun _ => .ret rfl _
    have t1 : (R.take (s'-j)).length ≤ R.length := by simp
    have t2 : (R.drop (s'-j)).length ≤ R.length := by simp
    have s2 := hs.drop (m:=s'-j) (by omega)
    rw [show j+(s'-j) = s' by omega] at s2
    have one : ∀ u ∈ splits h, Run (w.sys r) ((rec false u.1 k j (R.take (s'-j))).bnd fun a =>
        (spM (fun h j S => rec false h k j S) (s'::t) u.2 s' (R.drop (s'-j))).bnd fun b => ret (some (cnfAdd a b)))
        (· = (w.V false u.1 k.2 j (R.take (s'-j))).bind fun a => (readSp (fun h j S => w.V false h k.2 j S) (s'::t) u.2 s' (R.drop (s'-j))).bind fun b => some (cnfAdd a b))
        (1+((if u.2 = none then (s'::t).length else (s'::t).length*(s'::t).length+(s'::t).length+1)+0)) := fun u hu => by
      obtain ⟨u1,u2⟩ := WC.splits_hs hh u hu
      exact (hrec _ _ _ _ _ _ hk u1 (hs.take _) (by omega) (by omega)).bnd fun a _ =>
        (run_spM hrec hk (s'::t) _ _ _ u2 s2 (by omega) (by omega)).bnd fun b _ => .ret rfl _
    have q : ∀ (x y : Option Cnf), (x.bind fun x => y.bind fun y => some (cnfAdd x y)) = x.bind fun x => y.map fun y => cnfAdd x y :=
      fun x y => by cases x <;> cases y <;> rfl
    simp only [q] at one
    cases h with
    | none =>
      refine ((one _ (List.mem_singleton_self _)).els (c':=0) (g:=fun _ => none) fun _ => .ret rfl _).mono ?_ |>.eq ?_
      · simp; omega
      · rw [splits,List.findSome?_cons]; cases (w.V false none k.2 j (R.take (s'-j))).bind _ <;> rfl
    | some X =>
      have two := (one _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))).els (f:=fun _ => fst1 (fun u : Option Pat × Option Pat =>
        (rec false u.1 k j (R.take (s'-j))).bnd fun a => (spM (fun h j S => rec false h k j S) (s'::t) u.2 s' (R.drop (s'-j))).bnd fun b =>
          ret (some (cnfAdd a b))) []) (c':=0) (g:=fun _ => none) fun _ => .ret rfl _
      refine ((one _ List.mem_cons_self).els (g:=fun _ => _) fun _ => two).mono ?_ |>.eq ?_
      · simp only [if_true,reduceCtorEq,if_false,List.length_cons]
        ring_nf; omega
      · simp only [splits,List.findSome?_cons,List.findSome?_nil]
        cases (w.V false (some X) k.2 j (R.take (s'-j))).bind _ with
        | some _ => rfl
        | none => cases (w.V false none k.2 j (R.take (s'-j))).bind _ <;> rfl

theorem heads3_len (S : Pat) (q : ℕ) : (heads3 S q).length = S.length-q := by simp [heads3]

/-- **Closings.** -/
theorem run_shutM (ok : w.Ok N g) (hrec : RecB' w rec S.length) (hh : h ∈ w.hs) (hs : w.Sg j S) (hr : 2*S.length ≤ r) :
    Run (w.sys r) (shutM (smallG w.n) rec w.cs w.D b h k j S) (· = shutT w.n (w.V) w.sc w.D b h k.2 j S) (24*N^4) := by
  have sN := hs.lt ok
  rw [shutT_eq ok.nil,WC.fi_sc]
  unfold shutM
  dsimp only
  refine Run.mono (c:=N*(1+0+((1+0+N*(2*(1+(1+0))))+(N*(1+(1+0))+(N*(N*(2*(2*(1+(1+(1+0))))))+(N*((N*N+N+1)+0)+N*(1+0)))))))
    (Run.fst1 _ (fun x hx => Run.ite (fun _ => .ret rfl _) fun _ => ?_) ok.hc) ?_
  swap
  · obtain ⟨p1,p2,p3,p4⟩ := pows (N:=N) (Nat.zero_lt_of_lt sN)
    ring_nf
    omega
  have kx := WC.key_of hx
  have l1 : S.dropLast.length = S.length-1 := List.length_dropLast
  have l2 : S.dropLast.dropLast.length = S.length-1-1 := by rw [List.length_dropLast,l1]
  have l3 : S.dropLast.dropLast.dropLast.length = S.length-1-1-1 := by rw [List.length_dropLast,l2]
  have pos : ∀ {x} {T : Pat}, S = T ++ [x] → 0 < S.length := fun {x T} e => by rw [e]; simp
  refine Run.els ?_ fun _ => Run.els ?_ fun _ => Run.els ?_ fun _ => Run.els ?_ fun _ => Run.els ?_ fun _ => ?_
  · refine Run.ite (fun e => ?_) fun _ => .ret rfl _
    have := pos e
    exact (hrec _ _ _ _ _ _ kx hh hs.init (by omega) (by omega)).bnd fun c _ => .ret rfl _
  · refine Run.ite (fun e => ?_) fun _ => .ret rfl _
    have p : 1 < S.length := by have := congrArg List.length e; rw [List.length_append,List.length_singleton] at this; omega
    refine Run.els (Run.ite (fun _ => (hrec _ _ _ _ _ _ kx hh hs.init.init (by omega) (by omega)).bnd fun c _ => .ret rfl _) fun _ => .ret rfl _) fun _ => ?_
    refine Run.fst1 _ (fun q hq => Run.ite (fun _ => Run.fst1 _ (fun t ht => ?_) (splits_len h)) fun _ => .ret rfl _) (by rw [List.length_range]; omega)
    have ql := List.mem_range.mp hq
    obtain ⟨u1,u2⟩ := WC.splits_hs hh t ht
    have t1 := take_len hq
    have t2 : (S.dropLast.dropLast.drop q).length = S.dropLast.dropLast.length-q := List.length_drop
    exact (hrec _ _ _ _ _ _ kx u1 (hs.init.init.take _) (by omega) (by omega)).bnd fun a _ =>
      (hrec _ _ _ _ _ _ kx u2 (hs.init.init.drop ql.le) (by omega) (by omega)).bnd fun b _ => .ret rfl _
  · have lN : (cutO j S).length ≤ N := (List.length_filter_le _ _).trans (by rw [List.length_range]; exact sN.le)
    refine Run.fst1 _ (fun m hm => ?_) lN
    have hm := (List.mem_filter.mp hm).1
    have ml := List.mem_range.mp hm
    have t1 := take_len hm
    exact (hrec _ _ _ _ _ _ kx hh (hs.take _) (by omega) (by omega)).bnd fun c _ =>
      (run_smM _).lift.bnd fun f _ => Run.ite (fun _ => .ret rfl _) fun _ => .ret rfl _
  · have lN : (cutN j S).length ≤ N := (List.length_filter_le _ _).trans (by rw [List.length_range]; omega)
    refine Run.fst1 _ (fun q hq => ?_) lN
    have hq := (List.mem_filter.mp hq).1
    have ql := List.mem_range.mp hq
    have t1 := take_len hq
    have t2 : (S.dropLast.dropLast.dropLast.drop q).length = S.dropLast.dropLast.dropLast.length-q := List.length_drop
    refine Run.fst1 _ (fun p hp => Run.ite (fun _ => Run.fst1 _ (fun t ht => Run.fst1 _ (fun u hu => ?_) (splits_len _)) (splits_len h)) fun _ => .ret rfl _)
      (by rw [List.length_range]; omega)
    have pl := List.mem_range.mp hp
    have t3 := take_len hp
    have t4 : ((S.dropLast.dropLast.dropLast.drop q).drop p).length = (S.dropLast.dropLast.dropLast.drop q).length-p := List.length_drop
    obtain ⟨u1,u2⟩ := WC.splits_hs hh t ht
    obtain ⟨v1,v2⟩ := WC.splits_hs u1 u hu
    have sR := hs.init.init.init
    have sq := sR.drop ql.le
    exact (hrec _ _ _ _ _ _ kx v1 (sR.take _) (by omega) (by omega)).bnd fun a _ =>
      (hrec _ _ _ _ _ _ kx v2 (sq.take _) (by omega) (by omega)).bnd fun b _ =>
        (hrec _ _ _ _ _ _ kx u2 (sq.drop pl.le) (by omega) (by omega)).bnd fun c _ => .ret rfl _
  · have lN : (cutH j S).length ≤ N := (List.length_filter_le _ _).trans (by rw [List.length_range]; exact sN.le)
    refine Run.fst1 _ (fun q hq => ?_) lN
    have hq := (List.mem_filter.mp hq).1
    have ql := List.mem_range.mp hq
    have t1 := take_len hq
    refine Run.bnd ((run_spM hrec kx _ _ _ _ hh (hs.take _) (by omega) (by omega)).mono ?_) fun c _ => .ret rfl _
    have : ((heads3 S q).dropLast.reverse ++ [(heads3 S q).getLastD 0]).length ≤ N := by
      rw [List.length_append,List.length_reverse,List.length_dropLast,heads3_len,List.length_singleton]; omega
    have q2 := Nat.mul_le_mul this this
    split <;> omega
  · have lN : (cutR j S).length ≤ N := (List.length_filter_le _ _).trans (by rw [List.length_range]; exact sN.le)
    refine Run.fst1 _ (fun q hq => ?_) lN
    have hq := (List.mem_filter.mp hq).1
    have ql := List.mem_range.mp hq
    have t1 := take_len hq
    have hrec' : RecOK w (rec false) (S.length-1) := fun h k j T r a b c d e => hrec _ _ _ _ _ _ a b c (by omega) e
    refine (run_rt ok hrec' (q+1) _ _ _ _ _ _ (by omega) (by omega) kx hh (hs.take _) (hs.last (by omega)) (by omega)).next fun l hl => .ret ?_ _
    have e : ∀ d z, at? l (d,z) = TF (w.V false) w.sc w.D d z h x.1.key j (S.take q) ((S.getLastD ([],0)).1.getD 3 0) := fun d z => hl.1 (d,z)
    split
    next q =>
      symm
      rw [List.findSome?_eq_none_iff]; intro d _
      rw [List.findSome?_eq_none_iff]; intro z _
      rw [← e,List.isEmpty_iff.mp q]; rfl
    next q => exact fiE _ fun d _ => fiE _ fun z _ => by rw [e]

/-- Letters are in the family. -/
theorem lett_mem (ok : w.Ok N g) (hs : w.Sg j S) {l : ℕ} {X : Pat} (l0 : 0 < l) (hl : l ≤ S.length) (e : relabel (j-3) (j-4+l) X = (S.drop l).take X.length)
    (hX : l+X.length ≤ S.length) : X ∈ w.fam ∧ X.length < w.U.length := by
  obtain ⟨a,b,c⟩ := hs
  refine ⟨ok.mem (j-4+l) (j-3) X (by omega) (by omega) (by omega) (by omega) ?_,by omega⟩
  rw [e]
  conv_lhs => rw [c]
  rw [List.drop_take,List.drop_drop,List.take_take]
  congr 1
  omega

theorem run_atomM (ok : w.Ok N g) (hs : w.Sg j S) {x : SCand} (hx : x ∈ w.sc) {k : SKey} :
    Run (w.sys r) (atomM (smallG w.n) g w.D h k x j S) (· = atomT w.n (treeD w.n) w.D h k x j S) 2 := by
  unfold atomM atomT
  simp only [SCand.stepF_eq]
  refine Run.ite (fun _ => .ret rfl _) fun _ => ?_
  refine Run.ite (fun e => ?_) fun _ => .ret rfl _
  refine Run.els (c:=1) (c':=1) (Run.ite (fun _ => ?_) fun _ => .ret rfl _) fun _ => Run.ite (fun _ => ?_) fun _ => .ret rfl _
  · have p : 0 < (x.step j).length := List.length_pos_iff.mpr (full_of ok.ok x hx j)
    generalize unl (j-3) (j-4+(x.step j).length) (S.drop (x.step j).length) = X at e ⊢
    have len := congrArg List.length e
    rw [List.length_append,relabel_len] at len
    have dr : S.drop (x.step j).length = relabel (j-3) (j-4+(x.step j).length) X := by
      conv_lhs => rw [e,List.drop_left]
    obtain ⟨m,l⟩ := lett_mem ok hs p (by omega) (X:=X) (by rw [dr,List.take_of_length_le (by rw [relabel_len])]) (by omega)
    refine ((ok.rd _ m l).lift.bnd (c':=0) fun E _ => .ret rfl _).eq ?_
    rw [Option.bind_assoc]
    exact biE rfl fun E => by cases asExpr E <;> rfl
  · exact ((run_smM _).lift.bnd (c':=0) fun f _ => .ret rfl _)

/-- **Words.** -/
theorem run_wordM (ok : w.Ok N g) : ∀ (f : ℕ) (b : Bool) (h : Option Pat) (k : NKey) (j : ℕ) (S : Pat) (r : ℕ), S.length < f → w.Key k → h ∈ w.hs →
    w.Sg j S → 2*S.length < r → Run (w.sys r) (wordM (smallG w.n) g w.cs w.D f b h k j S) (· = w.V b h k.2 j S) 1
  | 0, _, _, _, _, _, _, l, _, _, _, _ => absurd l (Nat.not_lt_zero _)
  | f+1, b, h, k, j, S, r, l, hk, hh, hs, hr => by
    rw [wordM]
    split
    next q => exact .ret (wordV_head (treeD_trees _) ok.ok hs.1 q).symm _
    next =>
    have hrec : RecB' w (wordM (smallG w.n) g w.cs w.D f) S.length := fun b h k j T r a c d e g => run_wordM ok f b h k j T r (by omega) a c d g
    refine run_wdM hk (ok.kfn hk) (ok.kw hk hh hs) hr (Run.mono (c:=N*2+(24*N^4+N*(2*(1+(1+0))))) ?_ ?_)
    swap
    · obtain ⟨p1,p2,p3,p4⟩ := pows (N:=N) (Nat.zero_lt_of_lt (hs.lt ok))
      have := ok.hB
      omega
    rw [show w.V b h k.2 j S = _ from wordV_eq (full_of ok.ok),WC.fi_sc]
    refine Run.els (Run.fst1 _ (fun x hx => Run.ite (fun _ => .ret rfl _) fun _ => run_atomM ok hs (List.mem_map_of_mem hx)) ok.hc) fun _ =>
      Run.els (run_shutM ok hrec hh hs le_rfl) fun _ => ?_
    refine Run.fst1 _ (fun m hm => Run.ite (fun _ => .ret rfl _) fun m0 => Run.fst1 _ (fun t ht => ?_) (splits_len h))
      (by rw [List.length_range]; exact (hs.lt ok).le)
    have ml := List.mem_range.mp hm
    have t1 := take_len hm
    have t2 : (S.drop m).length = S.length-m := List.length_drop
    obtain ⟨u1,u2⟩ := WC.splits_hs hh t ht
    refine ((hrec _ _ _ _ _ _ hk u1 (hs.take _) (by omega) (by omega)).bnd fun a _ =>
      ((hrec _ _ _ _ _ _ hk u2 (hs.drop ml.le) (by omega) (by omega)).bnd fun b _ => .ret rfl _).eq ?_)
    exact (Option.map_eq_bind).symm

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
