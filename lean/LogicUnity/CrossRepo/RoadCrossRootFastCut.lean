import LogicUnity.CrossRepo.RoadCrossRootFastForm

/-!
# CROSS-ROOT: the programs for words

`run_wordM`: over tables for one row and one value, a word costs one call, and the price `30*N^4` of a missing word covers its reading.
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
variable {S T P Q : Pat} {D : Desc} {i j k m n a d z f r L N : ℕ} {w : WC} {g : Pat → PM (Option Desc)} {h : Option Pat} {o : Option Bool}

theorem orA {ι : Type} (a b c : Option ι) : ((a.orElse fun _ => b).orElse fun _ => c) = a.orElse fun _ => b.orElse fun _ => c := by
  cases a <;> rfl

namespace WC
variable (w)

/-- The rows from the slot `j` on. -/
def Sg (j : ℕ) (S : Pat) : Prop := 4 < j ∧ j-4+S.length ≤ w.U.length ∧ S = (w.U.drop (j-4)).take S.length

/-- What the reading of words needs. -/
structure Ok (N : ℕ) (g : Pat → PM (Option Desc)) : Prop where
  hU : w.U.length < N
  hc : w.cs.length ≤ N
  ok : ∀ x ∈ w.sc, StepOK w.n x
  fn : ∀ x ∈ w.cs, ∀ y ∈ w.cs, x.2 = y.2 → x = y
  num : ∀ x ∈ w.cs, x.2 < w.cs.length
  rd : ∀ X ∈ w.fam, X.length < w.U.length → Run (tapeSys w.n w.fam w.Q w.R) (g X) (· = treeD w.n X) 1
  mem : ∀ A p Y, 0 < p → 0 < A → p ≤ A+1 → A+Y.length ≤ w.U.length → relabel p A Y = (w.U.drop A).take Y.length → Y ∈ w.fam
  hB : 30*N^4 ≤ w.B

variable {w}

theorem Sg.take (h : w.Sg j S) (m : ℕ) : w.Sg j (S.take m) := by
  obtain ⟨a,b,c⟩ := h
  have l : (S.take m).length = min m S.length := List.length_take
  refine ⟨a,by omega,?_⟩
  conv_lhs => rw [c]
  rw [List.take_take,l]
theorem Sg.drop (h : w.Sg j S) {m : ℕ} (l : m ≤ S.length) : w.Sg (j+m) (S.drop m) := by
  obtain ⟨a,b,c⟩ := h
  have l : (S.drop m).length = S.length-m := List.length_drop
  refine ⟨by omega,by omega,?_⟩
  conv_lhs => rw [c]
  rw [List.drop_take,List.drop_drop,l,show j+m-4 = j-4+m by omega]
theorem Sg.init (h : w.Sg j S) : w.Sg j S.dropLast := by rw [List.dropLast_eq_take]; exact h.take _
theorem Sg.lt (h : w.Sg j S) (o : w.Ok N g) : S.length < N := by have := o.hU; have := h.2.1; omega

theorem Sg.segs (h : w.Sg j S) : (j,S) ∈ w.segs := by
  obtain ⟨a,b,c⟩ := h
  refine Finset.mem_image.mpr ⟨(j-4,S.length),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),Finset.mem_range.mpr (by dsimp only; omega)⟩,?_⟩
  dsimp only
  rw [← c,show j-4+4 = j by omega]

theorem Ok.kfn (o : w.Ok N g) {k : NKey} (hk : w.Key k) : ∀ k', w.Key k' → k'.1 = k.1 → k' = k := by
  obtain ⟨x,hx,rfl⟩ := hk
  rintro _ ⟨y,hy,rfl⟩ e
  rw [o.fn y hy x hx e]
theorem Ok.knum (o : w.Ok N g) {k : NKey} (hk : w.Key k) : k.1 < w.cs.length := by
  obtain ⟨x,hx,rfl⟩ := hk
  exact o.num x hx
theorem Ok.nil (o : w.Ok N g) : Nil (w.V false) := fun _ _ _ => wordV_nil (full_of o.ok)
theorem Ok.kw (o : w.Ok N g) {b : Bool} {k : NKey} (hk : w.Key k) (hh : h ∈ w.hs) (s : w.Sg j S) : (b,h,k.1,j,S) ∈ w.Kw :=
  Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨hh,Finset.mem_product.mpr ⟨Finset.mem_range.mpr (o.knum hk),s.segs⟩⟩⟩
theorem Ok.kt (o : w.Ok N g) {k : NKey} (hk : w.Key k) (hh : h ∈ w.hs) (s : w.Sg j S) (ha : a ∈ w.vs) : (h,k.1,j,S,a) ∈ w.Kt :=
  Finset.mem_image.mpr ⟨(h,k.1,(j,S),a),Finset.mem_product.mpr ⟨hh,Finset.mem_product.mpr ⟨Finset.mem_range.mpr (o.knum hk),
    Finset.mem_product.mpr ⟨s.segs,ha⟩⟩⟩,rfl⟩
theorem Ok.ka (ok : w.Ok N g) {k : NKey} (hk : w.Key k) (hh : h ∈ w.hs) (s : w.Sg j S) (ha : a ∈ w.vs) : (o,h,k.1,j,S,a) ∈ w.Ka :=
  Finset.mem_product.mpr ⟨Finset.mem_univ _,ok.kt hk hh s ha⟩
theorem key_of {x : NCand} (h : x ∈ w.cs) : w.Key x.key := ⟨x,h,rfl⟩
theorem none_hs : none ∈ w.hs := Finset.mem_insert_self _ _
theorem splits_hs (h' : h ∈ w.hs) : ∀ u ∈ splits h, u.1 ∈ w.hs ∧ u.2 ∈ w.hs := by
  intro u hu
  cases h with
  | none => obtain rfl := List.mem_singleton.mp hu; exact ⟨h',h'⟩
  | some X =>
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ⟨h',none_hs⟩
    · obtain rfl := List.mem_singleton.mp hu; exact ⟨none_hs,h'⟩
theorem fi_sc {β : Type} (f : SCand → Option β) : w.sc.findSome? f = w.cs.findSome? fun x => f x.1 := by
  rw [sc,List.findSome?_map]; rfl
theorem Sg.last (h : w.Sg j S) (p : 0 < S.length) : (S.getLastD ([],0)).1.getD 3 0 ∈ w.vs := by
  have ne : S ≠ [] := by rintro rfl; exact Nat.lt_irrefl _ p
  have m : S.getLastD ([],0) ∈ S := by
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast ne]; exact List.getLast_mem ne
  have sub : ∀ x ∈ S, x ∈ w.U := fun x hx => by
    rw [h.2.2] at hx; exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (sub _ m))
end WC

theorem splits_len (h : Option Pat) : (splits h).length ≤ 2 := by cases h <;> simp [splits]

theorem pows (l : 0 < N) : 1 ≤ N ∧ N ≤ N^2 ∧ N^2 ≤ N^3 ∧ N^3 ≤ N^4 :=
  ⟨l,by have := Nat.pow_le_pow_right l (show 1 ≤ 2 by omega); rwa [Nat.pow_one] at this,Nat.pow_le_pow_right l (by omega),Nat.pow_le_pow_right l (by omega)⟩

/-- `rec` reads the words of at most `L` rows for one call each. -/
def RecOK (w : WC) (rec : Option Pat → NKey → ℕ → Pat → PM (Option Cnf)) (L : ℕ) : Prop :=
  ∀ (h : Option Pat) (k : NKey) (j : ℕ) (T : Pat) (r : ℕ), w.Key k → h ∈ w.hs → w.Sg j T → T.length ≤ L → 2*T.length < r →
    Run (w.sys r) (rec h k j T) (· = w.V false h k.2 j T) 1

variable {rec : Option Pat → NKey → ℕ → Pat → PM (Option Cnf)} {k : NKey} {κ : Type} [DecidableEq κ]

/-- The loop over a last part without the cut. -/
theorem run_left (ok : w.Ok N g) (hrec : RecOK w rec L) (hL : S.length ≤ L) (hk : w.Key k) (hh : h ∈ w.hs) (hs : w.Sg j S) (hr : 2*S.length < r)
    {pr : Option Pat → ℕ → PM (List (κ × Cnf))} {G : Option Pat → ℕ → κ → Option Cnf}
    (sub : ∀ u m, u ∈ w.hs → 0 < m → m < S.length → Run (w.sys r) (pr u m) (Holds · (G u m)) 1) :
    Run (w.sys r) (allL (fun m => if m = 0 then ret [] else allL (fun u : Option Pat × Option Pat => (rec u.2 k (j+m) (S.drop m)).sel fun y =>
      (pr u.1 m).next fun l => ret (l.map fun x => (x.1,cnfAdd x.2 y))) (splits h)) (List.range S.length))
      (Holds · fun i => (List.range S.length).findSome? fun m => if m = 0 then none else (splits h).findSome? fun u =>
        (w.V false u.2 k.2 (j+m) (S.drop m)).bind fun y => (G u.1 m i).map fun x => cnfAdd x y) (N*(2*(1+(1+0)))) := by
  have lN : (List.range S.length).length ≤ N := by rw [List.length_range]; exact (hs.lt ok).le
  refine Run.allL (g:=fun m i => if m = 0 then none else (splits h).findSome? fun u =>
    (w.V false u.2 k.2 (j+m) (S.drop m)).bind fun y => (G u.1 m i).map fun x => cnfAdd x y) _ (fun m hm => ?_) lN
  have ml := List.mem_range.mp hm
  refine Run.itH (g:=fun _ => none) (fun _ => .ret (fun _ => rfl) _) fun m0 => ?_
  refine Run.allL (g:=fun (u : Option Pat × Option Pat) i => (w.V false u.2 k.2 (j+m) (S.drop m)).bind fun y => (G u.1 m i).map fun x => cnfAdd x y)
    _ (fun u hu => ?_) (splits_len h)
  obtain ⟨u1,u2⟩ := WC.splits_hs hh u hu
  have t2 : (S.drop m).length = S.length-m := List.length_drop
  refine Run.sel (g:=fun y i => (G u.1 m i).map fun x => cnfAdd x y)
    (hrec _ _ _ _ _ hk u2 (hs.drop ml.le) (by omega) (by omega)) fun y _ => ?_
  exact (sub _ _ u1 (Nat.pos_of_ne_zero m0) ml).next fun l hl => .ret (by exact hl.map fun x => cnfAdd x y) _

/-- The loop over a first part without the cut. -/
theorem run_right (ok : w.Ok N g) (hrec : RecOK w rec L) (hL : S.length ≤ L) (hk : w.Key k) (hh : h ∈ w.hs) (hs : w.Sg j S) (hr : 2*S.length < r)
    {pr : Option Pat → ℕ → PM (List (κ × Cnf))} {G : Option Pat → ℕ → κ → Option Cnf}
    (sub : ∀ u m, u ∈ w.hs → 0 < m → m < S.length → Run (w.sys r) (pr u m) (Holds · (G u m)) 1) :
    Run (w.sys r) (allL (fun m => if m = 0 then ret [] else allL (fun u : Option Pat × Option Pat => (rec u.1 k j (S.take m)).sel fun x =>
      (pr u.2 m).next fun l => ret (l.map fun y => (y.1,cnfAdd x y.2))) (splits h)) (List.range S.length))
      (Holds · fun i => (List.range S.length).findSome? fun m => if m = 0 then none else (splits h).findSome? fun u =>
        (w.V false u.1 k.2 j (S.take m)).bind fun x => (G u.2 m i).map fun y => cnfAdd x y) (N*(2*(1+(1+0)))) := by
  have lN : (List.range S.length).length ≤ N := by rw [List.length_range]; exact (hs.lt ok).le
  refine Run.allL (g:=fun m i => if m = 0 then none else (splits h).findSome? fun u =>
    (w.V false u.1 k.2 j (S.take m)).bind fun x => (G u.2 m i).map fun y => cnfAdd x y) _ (fun m hm => ?_) lN
  have ml := List.mem_range.mp hm
  refine Run.itH (g:=fun _ => none) (fun _ => .ret (fun _ => rfl) _) fun m0 => ?_
  refine Run.allL (g:=fun (u : Option Pat × Option Pat) i => (w.V false u.1 k.2 j (S.take m)).bind fun x => (G u.2 m i).map fun y => cnfAdd x y)
    _ (fun u hu => ?_) (splits_len h)
  obtain ⟨u1,u2⟩ := WC.splits_hs hh u hu
  have t1 := take_len hm
  refine Run.sel (g:=fun x i => (G u.2 m i).map fun y => cnfAdd x y)
    (hrec _ _ _ _ _ hk u1 (hs.take _) (by omega) (by omega)) fun x _ => ?_
  exact (sub _ _ u2 (Nat.pos_of_ne_zero m0) ml).next fun l hl => .ret (by exact hl.map fun y => cnfAdd x y) _

/-- The loop over the steps. -/
theorem run_steps (ok : w.Ok N g) {c : ℕ} {Y : Sys Mem} {pr : NCand → PM (List (κ × Cnf))} {G : SCand → κ → Option Cnf}
    (sub : ∀ x ∈ w.cs, Run Y (pr x) (Holds · (G x.1)) c) : Run Y (allL pr w.cs) (Holds · fun i => w.sc.findSome? fun x => G x i) (N*c) :=
  (Run.allL (g:=fun x => G x.1) _ sub ok.hc).imp fun _ hv => hv.cast fun i => (WC.fi_sc fun x => G x i).symm

/-- The cut in the slot `a` itself. -/
theorem run_here (hrec : RecOK w rec L) (hL : S.length ≤ L) (hk : w.Key k) (hh : h ∈ w.hs) (hs : w.Sg j S) (hr : 2*S.length < r) :
    Run (w.sys r) (if o ≠ none ∧ j ≤ a ∧ a ≤ j+S.length then (fst1 (fun u : Option Pat × Option Pat =>
      (rec u.1 k j (S.take (a-j))).bnd fun x => (rec u.2 k a (S.drop (a-j))).bnd fun y => ret (some (cnfAdd x y))) (splits h)).sel
        fun c => ret [(0,c)] else ret [])
      (Holds · fun d => if o ≠ none ∧ j ≤ a ∧ a ≤ j+S.length then if d = 0 then (splits h).findSome? fun u =>
        (w.V false u.1 k.2 j (S.take (a-j))).bind fun x => (w.V false u.2 k.2 a (S.drop (a-j))).map fun y => cnfAdd x y else none else none)
      (2*(1+(1+0))+0) := by
  refine (Run.itH (g':=fun _ => none) (fun q => ?_) fun _ => .ret (fun _ => rfl) _)
  refine (Run.sel (g:=fun c d => if d = 0 then some c else none) (Run.fst1 (g:=fun u : Option Pat × Option Pat =>
    (w.V false u.1 k.2 j (S.take (a-j))).bind fun x => (w.V false u.2 k.2 a (S.drop (a-j))).bind fun y => some (cnfAdd x y)) _
    (fun u hu => ?_) (splits_len h)) fun c _ => .ret (fun d => ?_) _).imp fun v hv => hv.cast fun d => ?_
  · obtain ⟨u1,u2⟩ := WC.splits_hs hh u hu
    have t1 : (S.take (a-j)).length ≤ S.length := by simp
    have t2 : (S.drop (a-j)).length ≤ S.length := by simp
    have s2 := hs.drop (m:=a-j) (by omega)
    rw [show j+(a-j) = a by omega] at s2
    exact (hrec _ _ _ _ _ hk u1 (hs.take _) (t1.trans hL) (by omega)).bnd fun x _ =>
      (hrec _ _ _ _ _ hk u2 s2 (t2.trans hL) (by omega)).bnd fun y _ => .ret rfl _
  · rw [at_cons]
    by_cases e : d = 0
    · subst e; rfl
    · dsimp only; rw [if_neg (Ne.symm e),if_neg e]; rfl
  · have q : ∀ (x y : Option Cnf), (x.bind fun x => y.bind fun y => some (cnfAdd x y)) = x.bind fun x => y.map fun y => cnfAdd x y :=
      fun x y => by cases x <;> cases y <;> rfl
    simp only [q]
    by_cases e : d = 0
    · simp only [if_pos e]
      cases (splits h).findSome? fun u => (w.V false u.1 k.2 j (S.take (a-j))).bind fun x => (w.V false u.2 k.2 a (S.drop (a-j))).map fun y => cnfAdd x y <;> rfl
    · simp only [if_neg e]
      cases (splits h).findSome? fun u => (w.V false u.1 k.2 j (S.take (a-j))).bind fun x => (w.V false u.2 k.2 a (S.drop (a-j))).map fun y => cnfAdd x y <;> rfl

/-- The depth after a closing. -/
theorem shut_ra {l : List (ℕ × Cnf)} {G : ℕ → Option Cnf} (hl : Holds l G ∧ Single l) (F : Cnf → Option Cnf) :
    Holds (l.filterMap fun c => (F c.2).map fun c' => (if o = some false then c.1+1 else c.1,c')) fun d => (cdn o d).bind fun d' => (G d').bind F := by
  intro d
  have inj : Function.Injective fun d : ℕ => if o = some false then d+1 else d := fun x y e => by
    dsimp only at e; split_ifs at e <;> omega
  obtain ⟨s1,s2⟩ := hl.2.sel _ inj fun _ c => F c
  by_cases e : o = some false
  · subst e
    cases d with
    | zero => exact s2 0 fun i => by rw [if_pos rfl]; omega
    | succ d =>
      have := s1 d
      rw [if_pos rfl] at this
      exact this.trans (by rw [hl.1 d]; rfl)
  · have := s1 d
    rw [if_neg e] at this
    refine this.trans ?_
    rw [hl.1 d]
    have : cdn o d = some d := by
      rcases o with _|_|_
      · rfl
      · exact absurd rfl e
      · rfl
    dsimp only; rw [this]; rfl

theorem run_ra (ok : w.Ok N g) (hrec : RecOK w rec L) : ∀ (f : ℕ) (o : Option Bool) (h : Option Pat) (k : NKey) (j : ℕ) (S : Pat) (a r : ℕ),
    S.length < f → S.length ≤ L → w.Key k → h ∈ w.hs → w.Sg j S → a ∈ w.vs → 2*S.length+1 < r →
      Run (w.sys r) (raM rec w.cs w.D f o h k j S a) (fun v => Holds v (fun d => w.VA d o h k.2 j S a) ∧ Single v) 1
  | 0, _, _, _, _, _, _, _, l, _, _, _, _, _, _ => absurd l (Nat.not_lt_zero _)
  | f+1, o, h, k, j, S, a, r, l, hL, hk, hh, hs, ha, hr => by
    rw [raM]
    refine run_raM hk (ok.kfn hk) (ok.ka hk hh hs ha) hr (Run.mono (c:=2*(1+(1+0))+0+(N*(2*(1+(1+0)))+(N*(2*(1+(1+0)))+(N*(1+0)+0)))) ?_ ?_)
    swap
    · obtain ⟨p1,p2,p3,p4⟩ := pows (N:=N) (Nat.zero_lt_of_lt (hs.lt ok))
      have := ok.hB
      omega
    refine (run_here hrec hL hk hh hs (Nat.lt_succ_self _)).next fun l1 h1 => ?_
    refine (run_left ok hrec hL hk hh hs (Nat.lt_succ_self _) (pr:=fun u m => raM rec w.cs w.D f o u k j (S.take m) a)
      (G:=fun u m d => w.VA d o u k.2 j (S.take m) a) fun u m hu p ml => ?_).next fun l2 h2 => ?_
    · have t1 := take_len (List.mem_range.mpr ml)
      exact (run_ra ok hrec f _ _ _ _ _ _ _ (by omega) (by omega) hk hu (hs.take _) ha (by omega)).imp fun _ h => h.1
    refine (Run.itH (g:=fun _ => none) (fun _ => .ret (fun _ => rfl) _) fun _ =>
      run_right ok hrec hL hk hh hs (Nat.lt_succ_self _) (pr:=fun u m => raM rec w.cs w.D f (some false) u k (j+m) (S.drop m) a)
      (G:=fun u m d => w.VA d (some false) u k.2 (j+m) (S.drop m) a) fun u m hu p ml => ?_).next fun l3 h3 => ?_
    · have t2 : (S.drop m).length = S.length-m := List.length_drop
      exact (run_ra ok hrec f _ _ _ _ _ _ _ (by omega) (by omega) hk hu (hs.drop ml.le) ha (by omega)).imp fun _ h => h.1
    refine (Run.itH (g':=fun _ => none) (fun e => run_steps ok (G:=fun x d => (cdn o d).bind fun d' =>
      (w.VA d' (some true) h x.key j S.dropLast a).bind (shutC w.D k.2 x.key nOne)) fun x hx => ?_) fun _ => .ret (fun _ => rfl) _).next
      fun l4 h4 => .ret ⟨?_,single_heads _⟩ _
    · have q := congrArg List.length e
      rw [List.length_append,List.length_singleton] at q
      exact (run_ra ok hrec f _ _ _ _ _ _ _ (by omega) (by omega) (WC.key_of hx) hh hs.init ha (by omega)).next fun l hl => .ret (shut_ra hl _) _
    · refine (((h1.append h2).append h3).append h4).heads.cast fun d => ?_
      rw [orA,orA]
      exact (AF_eq ok.nil).symm

/-- Closings after the depths and the numbers of rows are joined. -/
theorem shut_rt {l : List (ℕ × Cnf)} {l' : TVal} {G : ℕ → Option Cnf} {G' : ℕ × ℕ → Option Cnf} (hl : Holds l G ∧ Single l) (hl' : Holds l' G')
    (F : Cnf → Option Cnf) : Holds ((heads (l.map (fun c => ((c.1,0),c.2)) ++ l')).filterMap fun c => (F c.2).map fun c' => (c.1,c'))
      fun i => ((if i.2 = 0 then G i.1 else none).orElse fun _ => G' i).bind F := by
  have h0 : Holds (l.map fun c => ((c.1,0),c.2)) fun i : ℕ × ℕ => if i.2 = 0 then G i.1 else none := by
    obtain ⟨s1,s2⟩ := hl.2.sel (fun d : ℕ => (d,0)) (fun x y e => congrArg Prod.fst e) fun _ c => some c
    have e : (l.filterMap fun c => (some c.2 : Option Cnf).map fun c' => ((c.1,0),c')) = l.map fun c => ((c.1,(0:ℕ)),c.2) := by
      induction l with
      | nil => rfl
      | cons x l ih => rw [List.filterMap_cons]; simp
    rw [e] at s1 s2
    rintro ⟨d,z⟩
    by_cases z0 : z = 0
    · subst z0
      rw [s1 d,hl.1 d]; dsimp only; rw [if_pos rfl]; cases G d <;> rfl
    · rw [s2 (d,z) fun i e => z0 (congrArg Prod.snd e).symm]; dsimp only; rw [if_neg z0]
  obtain ⟨s1,_⟩ := (single_heads (l.map (fun c => ((c.1,0),c.2)) ++ l')).sel (fun i : ℕ × ℕ => i) (fun _ _ e => e) fun _ c => F c
  intro i
  refine (s1 i).trans ?_
  rw [(h0.append hl').heads i]

/-- More rows. -/
theorem more_rt {l : TVal} {G : ℕ → ℕ → Option Cnf} (hl : Holds l (fun i => G i.1 i.2) ∧ Single l) (v : ℕ) (F : ℕ → ℕ → Cnf → Option Cnf) :
    Holds (l.filterMap fun c => (F c.1.1 (c.1.2+v) c.2).map fun c' => ((c.1.1,c.1.2+(v+1)),c'))
      fun i => if v+1 ≤ i.2 then (G i.1 (i.2-(v+1))).bind (F i.1 (i.2-(v+1)+v)) else none := by
  obtain ⟨s1,s2⟩ := hl.2.sel (fun i : ℕ × ℕ => (i.1,i.2+(v+1))) (fun x y e => by
    obtain ⟨e1,e2⟩ := Prod.mk.inj e; exact Prod.ext e1 (Nat.add_right_cancel e2)) fun i c => F i.1 (i.2+v) c
  rintro ⟨d,z⟩
  by_cases le : v+1 ≤ z
  · have := s1 (d,z-(v+1))
    dsimp only at this ⊢
    rw [Nat.sub_add_cancel le] at this
    rw [if_pos le]
    refine this.trans ?_
    rw [hl.1 (d,z-(v+1))]
  · dsimp only
    rw [if_neg le]
    exact s2 (d,z) fun i e => le (by have := congrArg Prod.snd e; dsimp only at this; omega)

theorem run_rt (ok : w.Ok N g) (hrec : RecOK w rec L) : ∀ (f : ℕ) (h : Option Pat) (k : NKey) (j : ℕ) (S : Pat) (a r : ℕ),
    S.length < f → S.length ≤ L → w.Key k → h ∈ w.hs → w.Sg j S → a ∈ w.vs → 2*S.length+1 < r →
      Run (w.sys r) (rtM rec w.cs w.D f h k j S a) (fun v => Holds v (fun i => w.VT i.1 i.2 h k.2 j S a) ∧ Single v) 1
  | 0, _, _, _, _, _, _, l, _, _, _, _, _, _ => absurd l (Nat.not_lt_zero _)
  | f+1, h, k, j, S, a, r, l, hL, hk, hh, hs, ha, hr => by
    rw [rtM]
    refine run_rtM hk (ok.kfn hk) (ok.kt hk hh hs ha) hr (Run.mono (c:=N*(2*(1+(1+0)))+(N*(1+(1+0))+(N*(N*(1+0))+0))) ?_ ?_)
    swap
    · obtain ⟨p1,p2,p3,p4⟩ := pows (N:=N) (Nat.zero_lt_of_lt (hs.lt ok))
      have := ok.hB
      rw [show N*(N*(1+0)) = N^2 by ring]
      omega
    refine (run_left ok hrec hL hk hh hs (Nat.lt_succ_self _) (pr:=fun u m => rtM rec w.cs w.D f u k j (S.take m) a)
      (G:=fun u m (i : ℕ × ℕ) => w.VT i.1 i.2 u k.2 j (S.take m) a) fun u m hu p ml => ?_).next fun l1 h1 => ?_
    · have t1 := take_len (List.mem_range.mpr ml)
      exact (run_rt ok hrec f _ _ _ _ _ _ (by omega) (by omega) hk hu (hs.take _) ha (by omega)).imp fun _ h => h.1
    refine (Run.itH (g':=fun _ => none) (fun e => run_steps ok (G:=fun x (i : ℕ × ℕ) => ((if i.2 = 0 then w.VA i.1 (some true) h x.key j S.dropLast a else none).orElse
      fun _ => w.VT i.1 i.2 h x.key j S.dropLast a).bind (shutC w.D k.2 x.key nOne)) fun x hx => ?_) fun _ => .ret (fun _ => rfl) _).next fun l2 h2 => ?_
    · have q := congrArg List.length e
      rw [List.length_append,List.length_singleton] at q
      exact (run_ra ok hrec (f+1) _ _ _ _ _ _ _ (by omega) (by omega) (WC.key_of hx) hh hs.init ha (by omega)).next fun l hl =>
        (run_rt ok hrec f _ _ _ _ _ _ (by omega) (by omega) (WC.key_of hx) hh hs.init ha (by omega)).next fun l' hl' => .ret (shut_rt hl hl'.1 _) _
    refine (Run.allL (g:=fun q (i : ℕ × ℕ) => if S = S.take q ++ rowsTo a (j+q) (S.length-q-1+1) then
        w.sc.findSome? fun x => if S.length-q-1+1 ≤ i.2 then (w.VT i.1 (i.2-(S.length-q-1+1)) h x.key j (S.take q) a).bind
          (shutC w.D k.2 x.key (rpN i.1 (i.2-(S.length-q-1+1)+(S.length-q-1)))) else none else none) (c:=N*(1+0)) (L:=N) _ (fun q hq => ?_)
        (by rw [List.length_range]; exact (hs.lt ok).le)).next fun l3 h3 => .ret ⟨?_,single_heads _⟩ _
    · have ml := List.mem_range.mp hq
      have t1 := take_len hq
      refine Run.itH (g':=fun _ => none) (fun e => run_steps ok (G:=fun x (i : ℕ × ℕ) => if S.length-q-1+1 ≤ i.2 then
        (w.VT i.1 (i.2-(S.length-q-1+1)) h x.key j (S.take q) a).bind (shutC w.D k.2 x.key (rpN i.1 (i.2-(S.length-q-1+1)+(S.length-q-1)))) else none)
          fun x hx => ?_) fun _ => .ret (fun _ => rfl) _
      exact (run_rt ok hrec f _ _ _ _ _ _ (by omega) (by omega) (WC.key_of hx) hh (hs.take _) ha (by omega)).next fun l hl =>
        .ret (more_rt (G:=fun d z => w.VT d z h x.1.key j (S.take q) a) hl (S.length-q-1) fun d z c => shutC w.D k.2 x.1.key (rpN d z) c) _
    · refine ((h1.append h2).append h3).heads.cast fun d => ?_
      rw [orA]
      exact (TF_eq ok.nil).symm

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
