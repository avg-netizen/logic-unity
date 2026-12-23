import LogicUnity.CrossRepo.RoadCrossRootGenBudget
import LogicUnity.CrossRepo.RoadCrossRootGenName

/-!
# CROSS-ROOT: a complete reader for the general closings, by bounded search

`readG n k U` tries every way to cut `U` into a base, an operation, a step (stage, position,
coefficient) and a word. All candidates are pieces of `U`, so nothing is enumerated by code.
* `readG_tree`: what it returns is the description of a tree with the rows `U`.
* `readG_complete`: it returns on every tree whose leaves use the budget at most `n`, with fuel
  `U.length + 1`. `readG_iff`: the two together.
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
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Some')
variable {U V P Q S X : Pat} {D E : Desc} {i j k m n f K : ℕ} {o : Op} {c d : Cnf}
variable {L : ℕ → Pat} {g : Pat → Option Desc}

/-! ## Undoing a placement -/

def unl (p d : ℕ) (X : Pat) : Pat :=
  X.map (mapRow fun x => if x < 3 then x else if x = 3 + min p d then 3 else x-d)

theorem unl_relabel (p d : ℕ) (X : Pat) : unl p d (relabel p d X) = X := by
  have e : (fun x => if x < 3 then x else if x = 3 + min p d then 3 else x-d) ∘ jump p d = id := by
    funext x
    simp only [Function.comp_apply,jump,sh,id]
    split_ifs <;> omega
  unfold unl relabel
  rw [List.map_map]
  refine (List.map_congr_left fun r _ => ?_).trans (List.map_id X)
  simp [mapRow,List.map_map,e]

theorem relabel_len (p d : ℕ) (X : Pat) : (relabel p d X).length = X.length := by simp [relabel]

/-! ## The search -/

def srcG (X : Pat) : Option Desc :=
  (stepS (inscribe (atBlock X) (Src.im4 epsStep .seed) epsStep 5)).bind fun r =>
    if Src.im4 epsStep r.1 = X ∧ r.1.lv4.isSome = true then some (pureD (form r.1.term)) else none

/-- The increment of a word in the step `L` at slot `j`. -/
def wd (n : ℕ) (g : Pat → Option Desc) (L : ℕ → Pat) : ℕ → ℕ → Pat → Option Cnf
  | 0, _, _ => none
  | f+1, j, S =>
    if S = L j then some [(none,0)] else
    if S.take (L j).length = L j then
      let X := unl (j-3) (j-4+(L j).length) (S.drop (L j).length)
      (if S = Product.placed L X j then
        (((g X).bind asExpr).map fun w => [(some w,0)]).orElse fun _ =>
          (smallG n X).map fun f => [(none,f)] else none).orElse fun _ =>
      (if S = S.dropLast ++ [nodeRow j (j+S.dropLast.length)] then
        (wd n g L f j S.dropLast).map fun c => cnfMulPow c nOne else none).orElse fun _ =>
      (List.range S.length).findSome? fun m =>
        if (S.drop m).take (L (j+m)).length = L (j+m) then
          (wd n g L f j (S.take m)).bind fun a => (wd n g L f (j+m) (S.drop m)).map
            fun b => cnfAdd a b else none
    else none

/-- The word part, if `U` is the operation `o` on the base of length `m`. -/
def cutRows : Op → Pat → Pat
  | .opn, S => S
  | .cls, S => S.dropLast
  | .inn, S => S.dropLast.dropLast

def cutOp (o : Op) (m : ℕ) (U : Pat) : Option Pat :=
  if opRows o (U.take m) (cutRows o (U.drop m)) = U then some (cutRows o (U.drop m)) else none

def finish (o : Op) (i : ℕ) (u v : Expr) (D : Desc) (c : Cnf) : Option Desc :=
  (opAmt o c).bind fun d => if (fineB i u && fineB i v && fineSumB i d) = true then
    some (pureD (headS i u v (cnfAdd (idxDS i u v D) d))) else none

/-- Try `F i, F (i+1), …` as long as `p` holds. -/
def climb {ι : Type} (p : ℕ → Bool) (F : ℕ → Option ι) : ℕ → ℕ → Option ι
  | 0, _ => none
  | f+1, i => if p i = true then (F i).orElse fun _ => climb p F f (i+1) else none

theorem climb_some {ι : Type} {p : ℕ → Bool} {F : ℕ → Option ι} {x : ι} :
    ∀ {f i : ℕ}, climb p F f i = some x → ∃ i, F i = some x
  | 0, _, h => by cases h
  | f+1, i, h => by
    rw [climb] at h
    split at h
    · rcases orElse_split h with h|h
      · exact ⟨i,h⟩
      · exact climb_some h
    · cases h

theorem climb_hit {ι : Type} {p : ℕ → Bool} {F : ℕ → Option ι} {i : ℕ}
    (hF : (F i).isSome = true) : ∀ {f a : ℕ}, a ≤ i → i < a+f → (∀ b ≤ i, p b = true) →
    (climb p F f a).isSome = true
  | 0, _, h, l, _ => by omega
  | f+1, a, h, l, hp => by
    rw [climb,if_pos (hp a h)]
    rcases h.eq_or_lt with rfl|h
    · obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hF
      rw [hx]; rfl
    · have r := climb_hit hF (f:=f) (a:=a+1) h (by omega) hp
      cases F a
      · exact r
      · rfl

def stepG (n : ℕ) (g : Pat → Option Desc) (o : Op) (B S : Pat) : Option Desc :=
  climb (fun i => decide (S.take (lifted epsStep i (slot B)).length = lifted epsStep i (slot B)))
      (fun i =>
    let k := slot B + (lifted epsStep i (slot B)).length
    if S.take (k - slot B) = lifted epsStep i (slot B) then
      (List.range (S.length+1)).findSome? fun v =>
        let P := unl (k-1) (k-2+2) ((S.drop (k-slot B+4)).take v)
        ((g P).bind asExpr).bind fun u => (List.range (S.length+1)).findSome? fun w =>
          let Q := unl (k-3) (k-4+(4+v)) ((S.drop (k-slot B+4+v)).take w)
          ((g Q).bind asExpr).bind fun v' => (g B).bind fun D =>
            (wd n g (inscribe (atBlock P) Q (lifted epsStep i)) (S.length+1) (slot B) S).bind
              (finish o i u v' D)
    else none) (S.length+1) 0

def readG (n : ℕ) : ℕ → Pat → Option Desc
  | 0, _ => none
  | k+1, U =>
    (leafG n U).orElse fun _ => (srcG U).orElse fun _ =>
    (if U = innRows (U.take (U.length-3)) then
      (readG n k (U.take (U.length-3))).map fun D => D.add [(none,omegaNote)] else none).orElse fun _ =>
    (List.range U.length).findSome? fun m => [Op.opn,Op.cls,Op.inn].findSome? fun o =>
      (cutOp o m U).bind fun S => if S.take 2 = epsStep (slot (U.take m)) then
        ((wd n (readG n k) epsStep (S.length+1) (slot (U.take m)) S).bind fun c =>
          (readG n k (U.take m)).bind fun D => (opAmt o c).map D.add).orElse fun _ =>
        stepG n (readG n k) o (U.take m) S else none

/-! ## Every answer comes from a tree -/

mutual
def Syn.At (n : ℕ) : Syn → Prop
  | .leaf _ m => m ≤ n
  | .src _ => True
  | .eps _ U e => U.At n ∧ e.At n
  | .stub U => U.At n
  | .step _ _ U p q e => U.At n ∧ p.At n ∧ q.At n ∧ e.At n
def Wrd.At (n : ℕ) : Wrd → Prop
  | .one => True
  | .put X => X.At n
  | .sm _ m => m ≤ n
  | .cat a b => a.At n ∧ b.At n
  | .rep a _ => a.At n
  | .cap a => a.At n
end

def Trees (n : ℕ) (g : Pat → Option Desc) : Prop :=
  ∀ U D, g U = some D → ∃ s : Syn, s.At n ∧ s.rows = U ∧ s.desc = some D

theorem srcG_tree (h : srcG X = some D) : ∃ s : Syn, s.At n ∧ s.rows = X ∧ s.desc = some D := by
  obtain ⟨r,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next e =>
    refine ⟨.src r.1,by rw [Syn.At]; trivial,by rw [Syn.rows]; exact e.1,?_⟩
    rw [Syn.desc,if_pos e.2]; exact h
  next => cases h

theorem wd_tree (tg : Trees n g) : ∀ f j S {c : Cnf}, wd n g L f j S = some c →
    ∃ e : Wrd, e.At n ∧ e.den L j = S ∧ e.inc = some c
  | 0, _, _, _, h => by cases h
  | f+1, j, S, c, h => by
    rw [wd] at h
    split at h
    next e =>
      obtain rfl := Option.some.inj h
      exact ⟨.one,by rw [Wrd.At]; trivial,by rw [Wrd.den]; exact e.symm,by rw [Wrd.inc]⟩
    split at h
    swap
    · cases h
    rcases orElse_split h with h|h
    · split at h
      swap
      · cases h
      next e =>
      rcases orElse_split h with h|h
      · obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨D,hD,hw⟩ := Option.bind_eq_some_iff.mp hw
        obtain ⟨s,as,hs,hd⟩ := tg _ _ hD
        refine ⟨.put s,by rw [Wrd.At]; exact as,by rw [Wrd.den,hs]; exact e.symm,?_⟩
        rw [Wrd.inc,hd,Option.bind_some,hw]; rfl
      · exact ⟨.sm (unl (j-3) (j-4+(L j).length) (S.drop (L j).length)) n,by rw [Wrd.At],by rw [Wrd.den]; exact e.symm,by rw [Wrd.inc]; exact h⟩
    rcases orElse_split h with h|h
    · split at h
      swap
      · cases h
      next e =>
      obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨w,aw,hw,hi⟩ := wd_tree tg f _ _ ha
      refine ⟨.cap w,by rw [Wrd.At]; exact aw,?_,by rw [Wrd.inc,hi]; rfl⟩
      rw [Wrd.den,capStep,hw]; exact e.symm
    · obtain ⟨m,hm,h⟩ := List.exists_of_findSome?_eq_some h
      split at h
      swap
      · cases h
      obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x,ax,hx,ix⟩ := wd_tree tg f _ _ ha
      obtain ⟨y,ay,hy,iy⟩ := wd_tree tg f _ _ hb
      refine ⟨.cat x y,by rw [Wrd.At]; exact ⟨ax,ay⟩,?_,by rw [Wrd.inc,ix,iy]; rfl⟩
      have l : (S.take m).length = m := by
        rw [List.length_take]; exact min_eq_left (List.mem_range.mp hm).le
      rw [Wrd.den,two,hx,l,hy,List.take_append_drop]

theorem cutOp_some (h : cutOp o m U = some S) : opRows o (U.take m) S = U := by
  unfold cutOp at h
  split at h
  next e => rw [← Option.some.inj h]; exact e
  next => cases h

theorem readG_tree (n : ℕ) : ∀ k, Trees n (readG n k)
  | 0, _, _, h => by cases h
  | k+1, U, D, h => by
    have ih := readG_tree n k
    rw [readG] at h
    rcases orElse_split h with h|h
    · exact ⟨.leaf U n,by rw [Syn.At],by rw [Syn.rows],by rw [Syn.desc]; exact h⟩
    rcases orElse_split h with h|h
    · exact srcG_tree h
    rcases orElse_split h with h|h
    · split at h
      swap
      · cases h
      next e =>
      obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨s,as,hs,hd⟩ := ih _ _ hE
      exact ⟨.stub s,by rw [Syn.At]; exact as,by rw [Syn.rows,hs]; exact e.symm,by rw [Syn.desc,hd]; rfl⟩
    obtain ⟨m,_,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨o,_,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨S,hS,h⟩ := Option.bind_eq_some_iff.mp h
    have eU := cutOp_some hS
    split at h
    swap
    · cases h
    rcases orElse_split h with h|h
    · obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨e,ae,he,hi⟩ := wd_tree ih _ _ _ hc
      obtain ⟨b,ab,hb,hd⟩ := ih _ _ hE
      refine ⟨.eps o b e,by rw [Syn.At]; exact ⟨ab,ae⟩,by rw [Syn.rows,hb,he]; exact eU,?_⟩
      rw [Syn.desc,hd,hi]; exact h
    · obtain ⟨i,h⟩ := climb_some h
      dsimp only at h
      split at h
      swap
      · cases h
      obtain ⟨v,_,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w,_,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨v',hv,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A,hA,hu⟩ := Option.bind_eq_some_iff.mp hu
      obtain ⟨B,hB,hv⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨p,ap,hp,dp⟩ := ih _ _ hA
      obtain ⟨q,aq,hq,dq⟩ := ih _ _ hB
      obtain ⟨b,ab,hb,db⟩ := ih _ _ hE
      obtain ⟨e,ae,he,hi⟩ := wd_tree ih _ _ _ hc
      refine ⟨.step i o b p q e,by rw [Syn.At]; exact ⟨ab,ap,aq,ae⟩,by rw [Syn.rows,hb,hp,hq,he]; exact eU,?_⟩
      rw [Syn.desc,db,dp,dq,hi]
      simp only [Option.bind_some,hu,hv]
      exact h

/-! ## It returns on every tree with the leaf budget `n` -/

/-- `g` reads every tree with fewer than `K` rows. -/
def Full (n K : ℕ) (g : Pat → Option Desc) : Prop :=
  ∀ (s : Syn) D, s.At n → s.desc = some D → s.rows.length < K → g s.rows = some D

theorem range_hit {β : Type} {f : ℕ → Option β} {N m : ℕ} (l : m < N) (h : (f m).isSome = true) :
    ((List.range N).findSome? f).isSome = true := by
  rw [List.findSome?_isSome_iff]
  exact ⟨m,List.mem_range.mpr l,h⟩

theorem many_prefix {T : ℕ → Pat} (h : L j <+: T j) : ∀ m, L j <+: many T m j
  | 0 => h
  | m+1 => (many_prefix h m).trans (List.prefix_append _ _)

theorem den_prefix (L : ℕ → Pat) (j : ℕ) : ∀ e : Wrd, L j <+: e.den L j
  | .one => by rw [Wrd.den]
  | .put X => by rw [Wrd.den]; exact List.prefix_append _ _
  | .sm X n => by rw [Wrd.den]; exact List.prefix_append _ _
  | .cat a b => by rw [Wrd.den]; exact (den_prefix L j a).trans (List.prefix_append _ _)
  | .rep a m => by rw [Wrd.den]; exact many_prefix (den_prefix L j a) m
  | .cap a => by rw [Wrd.den]; exact (den_prefix L j a).trans (List.prefix_append _ _)

theorem isSome_orElse {ι : Type} {a : Option ι} {b : Unit → Option ι}
    (h : (b ()).isSome = true) : (a.orElse b).isSome = true := by
  cases a
  · exact h
  · rfl

theorem isSome_orElse' {ι : Type} {a : Option ι} {b : Unit → Option ι}
    (h : a.isSome = true) : (a.orElse b).isSome = true := by
  cases a
  · cases h
  · rfl

theorem wd_open {S : Pat} (pre : L j <+: S)
    (h : ((if S = Product.placed L (unl (j-3) (j-4+(L j).length) (S.drop (L j).length)) j then
        (((g (unl (j-3) (j-4+(L j).length) (S.drop (L j).length))).bind asExpr).map
          fun w => [(some w,(0:NONote))]).orElse fun _ =>
          (smallG n (unl (j-3) (j-4+(L j).length) (S.drop (L j).length))).map
            fun f => [(none,f)] else none).orElse fun _ =>
      (if S = S.dropLast ++ [nodeRow j (j+S.dropLast.length)] then
        (wd n g L f j S.dropLast).map fun c => cnfMulPow c nOne else none).orElse fun _ =>
      (List.range S.length).findSome? fun m =>
        if (S.drop m).take (L (j+m)).length = L (j+m) then
          (wd n g L f j (S.take m)).bind fun a => (wd n g L f (j+m) (S.drop m)).map
            fun b => cnfAdd a b else none).isSome = true) :
    (wd n g L (f+1) j S).isSome = true := by
  rw [wd]
  by_cases h1 : S = L j
  · rw [if_pos h1]; rfl
  · rw [if_neg h1,if_pos (List.prefix_iff_eq_take.mp pre).symm]
    exact h

theorem wd_two {A B : Pat} (hA : (wd n g L f j A).isSome = true)
    (hB : (wd n g L f (j+A.length) B).isSome = true) (pA : L j <+: A)
    (pB : L (j+A.length) <+: B) (lB : 0 < B.length) :
    (wd n g L (f+1) j (A++B)).isSome = true := by
  refine wd_open (pA.trans (List.prefix_append _ _)) ?_
  · refine isSome_orElse (isSome_orElse (range_hit (m:=A.length) (by simp; omega) ?_))
    rw [List.take_left,List.drop_left,if_pos (List.prefix_iff_eq_take.mp pB).symm]
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hA
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hB
    rw [ha,hb]; rfl

theorem wd_complete (hL : ∀ j, 0 < (L j).length) (hg : Full n K g) :
    ∀ (e : Wrd) (j f : ℕ), e.At n → e.inc.isSome = true → (e.den L j).length < f →
      (e.den L j).length ≤ K → (wd n g L f j (e.den L j)).isSome = true
  | .one, j, f, _, _, lf, _ => by
    obtain _|f := f
    · omega
    rw [wd,Wrd.den,if_pos rfl]; rfl
  | .put X, j, f, ha, hi, lf, lK => by
    obtain _|f := f
    · omega
    rw [Wrd.At] at ha
    rw [Wrd.inc,Option.isSome_map] at hi
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hi
    obtain ⟨D,hD,hw⟩ := Option.bind_eq_some_iff.mp hw
    have pre := den_prefix L j (.put X)
    rw [Wrd.den] at pre lf lK ⊢
    have h0 := hL j
    have len : (Product.placed L X.rows j).length = (L j).length + X.rows.length := by
      rw [Product.placed,List.length_append,relabel_len]
    refine wd_open pre ?_
    · refine isSome_orElse' ?_
      have dr : (Product.placed L X.rows j).drop (L j).length =
          relabel (j-3) (j-4+(L j).length) X.rows := List.drop_left
      rw [dr,unl_relabel,if_pos rfl,hg X D ha hD (by omega),Option.bind_some,hw]
      rfl
  | .sm X m, j, f, ha, hi, lf, lK => by
    obtain _|f := f
    · omega
    rw [Wrd.At] at ha
    rw [Wrd.inc,Option.isSome_map] at hi
    have pre := den_prefix L j (.sm X m)
    rw [Wrd.den] at pre lf lK ⊢
    refine wd_open pre ?_
    · refine isSome_orElse' ?_
      have dr : (Product.placed L X j).drop (L j).length =
          relabel (j-3) (j-4+(L j).length) X := List.drop_left
      rw [dr,unl_relabel,if_pos rfl]
      obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp hi
      rw [smallG_mono ha ht]
      exact isSome_orElse rfl
  | .cap a, j, f, ha, hi, lf, lK => by
    obtain _|f := f
    · omega
    rw [Wrd.At] at ha
    rw [Wrd.inc,Option.isSome_map] at hi
    have pre := den_prefix L j (.cap a)
    rw [Wrd.den,capStep] at pre lf lK ⊢
    rw [List.length_append,List.length_singleton] at lf lK
    have r := wd_complete hL hg a j f ha hi (by omega) (by omega)
    refine wd_open pre ?_
    · refine isSome_orElse (isSome_orElse' ?_)
      rw [List.dropLast_concat,if_pos rfl,Option.isSome_map]
      exact r
  | .cat a b, j, f, ha, hi, lf, lK => by
    obtain _|f := f
    · omega
    rw [Wrd.At] at ha
    rw [Wrd.inc] at hi
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp hi
    obtain ⟨x,hx,hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp hc
    have pa := (den_prefix L j a).length_le
    have pb := (den_prefix L (j+(a.den L j).length) b).length_le
    have h0 := hL j
    have h1 := hL (j+(a.den L j).length)
    rw [Wrd.den,two] at lf lK ⊢
    rw [List.length_append] at lf lK
    exact wd_two (wd_complete hL hg a j f ha.1 (by rw [hx]; rfl) (by omega) (by omega))
      (wd_complete hL hg b _ f ha.2 (by rw [hy]; rfl) (by omega) (by omega))
      (den_prefix L j a) (den_prefix L _ b) (by omega)
  | .rep a m, j, f, ha, hi, lf, lK => by
    rw [Wrd.At] at ha
    rw [Wrd.inc,Option.isSome_map] at hi
    rw [Wrd.den] at lf lK ⊢
    induction m generalizing f with
    | zero => exact wd_complete hL hg a j f ha hi lf lK
    | succ m ih =>
      obtain _|f := f
      · omega
      have pa := (many_prefix (den_prefix L j a) m).length_le
      have pb := (den_prefix L (j+(many (a.den L) m j).length) a).length_le
      have h0 := hL j
      have h1 := hL (j+(many (a.den L) m j).length)
      rw [many,two] at lf lK ⊢
      rw [List.length_append] at lf lK
      exact wd_two (ih f (by omega) (by omega))
        (wd_complete hL hg a _ f ha hi (by omega) (by omega))
        (many_prefix (den_prefix L j a) m) (den_prefix L _ a) (by omega)

/-! ## The amount does not depend on the parse -/

theorem amount_unique {G : O → O} {z : O} (jl : Jumps L G) (hU : Block U z)
    (ez : (ω:O)^z = z) (l : 0 < U.length) {e e' : Wrd} {c' : Cnf}
    (he : e.inc = some c) (he' : e'.inc = some c')
    (same : e.den L (slot U) = e'.den L (slot U)) : opAmt o c = some d → opAmt o c' = some d := by
  intro h
  obtain ⟨gc,pc,sp⟩ := Wrd.spec e he
  obtain ⟨gc',pc',sp'⟩ := Wrd.spec e' he'
  obtain ⟨gd,pd,nd,vd⟩ := opAmt_spec h gc pc
  have om := omega_le_sum pd nd
  have key : ∀ o : Op, ω ≤ opAdd o (cnfVal εF c) → ω ≤ opAdd o (cnfVal εF c') →
      opAdd o (cnfVal εF c) = opAdd o (cnfVal εF c') := by
    intro o h1 h2
    have b1 := jump_op jl hU ez l o (S:=e.den L) sp pc h1
    have b2 := jump_op jl hU ez l o (S:=e'.den L) sp' pc' h2
    rw [same] at b1
    exact add_left_cancel (jl.normal.strictMono.injective (hasRankRaw_unique b1.rank b2.rank))
  have uniq : ∀ {a b : Cnf}, Good a → Good b → cnfVal εF a = cnfVal εF b → a = b :=
    fun {a b} ga gb e => (unique_pair epsilon_jump (cnfWt a+1)).2 a b (Nat.lt_succ_self _)
      ga.clean gb.clean ga.sorted gb.sorted e
  have big : ∀ {b : O}, 0 < b → ω ≤ b*ω := fun {b} h => le_mul_of_one_le_left zero_le
    (Order.one_le_iff_pos.mpr h)
  cases o with
  | opn =>
    have om' : ω ≤ cnfVal εF c' := by
      by_contra q
      obtain ⟨k,hk⟩ := lt_omega0.mp (not_le.mp q)
      have e1 := key .cls (big pc) (big pc')
      change cnfVal εF c * ω = cnfVal εF c' * ω at e1
      have pk : 0 < k := by
        have := pc'; rw [hk] at this; exact_mod_cast this
      rw [hk,natCast_mul_omega0 pk] at e1
      have lt : cnfVal εF c * 1 < cnfVal εF c * ω :=
        (mul_lt_mul_iff_right₀ pc).mpr one_lt_omega0
      rw [mul_one,e1] at lt
      rw [vd] at om
      exact absurd (om : ω ≤ cnfVal εF c) (not_le.mpr lt)
    rw [vd] at om
    rw [← uniq gc gc' (key .opn om om')]
    exact h
  | cls =>
    obtain rfl := Option.some.inj h
    have h' : opAmt .cls c' = some (cnfMulPow c' nOne) := rfl
    obtain ⟨gd',pd',nd',vd'⟩ := opAmt_spec h' gc' pc'
    rw [h',uniq gd' gd (by rw [vd,vd']; exact (key .cls (big pc) (big pc')).symm)]
  | inn =>
    obtain rfl := Option.some.inj h
    have h' : opAmt .inn c' = some (cnfMulPow c' omegaNote) := rfl
    obtain ⟨gd',pd',nd',vd'⟩ := opAmt_spec h' gc' pc'
    have o1 := omega_le_sum pd nd
    have o2 := omega_le_sum pd' nd'
    rw [vd] at o1; rw [vd'] at o2
    rw [h',uniq gd' gd (by rw [vd,vd']; exact (key .inn o1 o2).symm)]

/-! ## Completeness -/

theorem lifted_len (T : ℕ → Pat) (j : ℕ) : ∀ i, (T j).length + i ≤ (lifted T i j).length
  | 0 => le_rfl
  | i+1 => by
    have h := lifted_len T j i
    have e : lifted T (i+1) = largeRows (lifted T i) := Function.iterate_succ_apply' _ _ _
    rw [e,largeRows,capStep,Product.movePosition,Product.attach]
    simp only [List.length_append,List.length_singleton]
    omega

theorem lifted_next (j i : ℕ) : lifted epsStep i j <+: lifted epsStep (i+1) j := by
  have e : lifted epsStep (i+1) = largeRows (lifted epsStep i) :=
    Function.iterate_succ_apply' _ _ _
  rw [e,largeRows,capStep,Product.movePosition,Product.attach]
  simp only [List.append_assoc]
  exact List.prefix_append _ _

theorem lifted_up (j : ℕ) {a b : ℕ} (h : a ≤ b) : lifted epsStep a j <+: lifted epsStep b j := by
  induction b, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ b _ ih => exact ih.trans (lifted_next j b)

theorem lifted_prefix (j i : ℕ) : epsStep j <+: lifted epsStep i j := lifted_up j (Nat.zero_le i)

theorem inscribe_rows (P Q : Pat) (T : ℕ → Pat) (j : ℕ) : ∃ M : Pat, M.length = 4 ∧
    inscribe (atBlock P) Q T j = T j ++ (M ++ (relabel (j+(T j).length-1) (j+(T j).length-2+2) P ++
      relabel (j+(T j).length-3) (j+(T j).length-4+(4+P.length)) Q)) := by
  refine ⟨pairAt j (j+(T j).length) ++ arityPair j (j+(T j).length) (j+(T j).length+2),rfl,?_⟩
  simp only [inscribe,Product.attach,writeAt,atBlock,extendBy,Product.placed,List.append_assoc]
  have a : (pairAt j (j+(T j).length)).length = 2 := rfl
  have b : ∀ x, (arityPair j (j+(T j).length) x).length = 2 := fun _ => rfl
  have c1 : j+(T j).length+2-3 = j+(T j).length-1 := by omega
  have c2 : j+(T j).length+2-4 = j+(T j).length-2 := by omega
  simp only [List.length_append,a,b,relabel_len,c1,c2]
  rw [show 2+(2+P.length) = 4+P.length by omega]

theorem cutOp_rows (o : Op) (U S : Pat) : cutOp o U.length (opRows o U S) = some S := by
  have t : ∀ X : Pat, (U ++ X).take U.length = U := fun X => List.take_left
  have d : ∀ X : Pat, (U ++ X).drop U.length = X := fun X => List.drop_left
  cases o with
  | opn => simp only [cutOp,opRows,t,d,cutRows,if_true]
  | cls =>
    have e : opRows .cls U S = U ++ (S ++ [nodeRow (slot U) (slot (U++S))]) := by
      simp [opRows,closeAt]
    have c : cutRows .cls (S ++ [nodeRow (slot U) (slot (U++S))]) = S := List.dropLast_concat
    rw [cutOp,e,t,d,c,if_pos e]
  | inn =>
    obtain ⟨x,y,e⟩ : ∃ x y, opRows .inn U S = U ++ ((S ++ [x]) ++ [y]) :=
      ⟨_,_,by simp only [opRows,closeAt,List.append_assoc]; rfl⟩
    have c : cutRows .inn ((S ++ [x]) ++ [y]) = S := by
      rw [cutRows,List.dropLast_concat,List.dropLast_concat]
    rw [cutOp,e,t,d,c,if_pos e]

theorem opRows_long (o : Op) (U S : Pat) : U.length + S.length ≤ (opRows o U S).length := by
  cases o <;> simp [opRows,closeAt]

theorem srcG_complete {p : Src} (l : p.lv4.isSome = true) :
    (srcG (Src.im4 epsStep p)).isSome = true := by
  have s : stepS (inscribe (atBlock (Src.im4 epsStep p)) (Src.im4 epsStep .seed) epsStep 5) =
    some (p,.seed) := stepS_complete p .seed (.atom none) 5
  rw [srcG,s,Option.bind_some,if_pos ⟨rfl,l⟩]; rfl

theorem step_found {U P Q : Pat} {e : Wrd} {u v : Expr} {r : Desc}
    (hg : Full n K g) (tg : Trees n g) (rU : Reads U D) (gU : g U = some D)
    (gP : (g P).bind asExpr = some u) (gQ : (g Q).bind asExpr = some v)
    (ea : e.At n) (he : e.inc = some c)
    (lK : (e.den (inscribe (atBlock P) Q (lifted epsStep i)) (slot U)).length ≤ K)
    (h : finish o i u v D c = some r) :
    (stepG n g o U (e.den (inscribe (atBlock P) Q (lifted epsStep i)) (slot U))).isSome = true := by
  set L := inscribe (atBlock P) Q (lifted epsStep i) with hLdef
  obtain ⟨M,lM,row⟩ := inscribe_rows P Q (lifted epsStep i) (slot U)
  obtain ⟨R,hR⟩ := den_prefix L (slot U) e
  have lt := lifted_len epsStep (slot U) i
  have l2 : (epsStep (slot U)).length = 2 := rfl
  have hR2 := hR
  rw [hLdef,row,← hLdef] at hR
  set S := e.den L (slot U) with hS
  set T := lifted epsStep i (slot U) with hT
  have lenS := congrArg List.length hR
  simp only [List.length_append,relabel_len,lM] at lenS
  have hk : slot U + T.length - slot U = T.length := by omega
  have dP : (S.drop (T.length+4)).take P.length =
      relabel (slot U+T.length-1) (slot U+T.length-2+2) P := by
    rw [← hR]
    simp only [List.append_assoc]
    rw [← List.drop_drop,List.drop_left,← lM,List.drop_left,
      List.take_left' (relabel_len _ _ _)]
  have dQ : (S.drop (T.length+4+P.length)).take Q.length =
      relabel (slot U+T.length-3) (slot U+T.length-4+(4+P.length)) Q := by
    rw [← hR]
    simp only [List.append_assoc]
    rw [← List.drop_drop,← List.drop_drop,List.drop_left,← lM,List.drop_left,
      List.drop_left' (relabel_len _ _ _),List.take_left' (relabel_len _ _ _)]
  have pos : ∀ j, 0 < (L j).length := by
    intro j
    obtain ⟨M',_,r'⟩ := inscribe_rows P Q (lifted epsStep i) j
    have := lifted_len epsStep j i
    have l2 : (epsStep j).length = 2 := rfl
    rw [hLdef,r',List.length_append]; omega
  have pT : T <+: S := by rw [← hR]; simp only [List.append_assoc]; exact List.prefix_append _ _
  refine climb_hit (i:=i) ?_ (Nat.zero_le _) (by omega) fun b hb => decide_eq_true
    (List.prefix_iff_eq_take.mp ((lifted_up (slot U) hb).trans pT)).symm
  dsimp only
  rw [← hT,hk,if_pos (by
    rw [← hR]; simp only [List.append_assoc]; exact List.take_left)]
  refine range_hit (m:=P.length) (by omega) ?_
  rw [dP,unl_relabel,gP,Option.bind_some]
  refine range_hit (m:=Q.length) (by omega) ?_
  rw [dQ,unl_relabel,gQ,gU,Option.bind_some,Option.bind_some,← hLdef]
  obtain ⟨c',hc'⟩ := Option.isSome_iff_exists.mp
    (wd_complete pos hg e (slot U) (S.length+1) ea (by rw [he]; rfl) (Nat.lt_succ_self _) lK)
  rw [← hS] at hc'
  rw [hc',Option.bind_some]
  obtain ⟨e',_,de,ie⟩ := wd_tree tg _ _ _ hc'
  obtain ⟨Dp,hp,up⟩ := Option.bind_eq_some_iff.mp gP
  obtain ⟨Dq,hq,uq⟩ := Option.bind_eq_some_iff.mp gQ
  obtain ⟨sp,_,rfl,ep⟩ := tg _ _ hp
  obtain ⟨sq,_,rfl,eq⟩ := tg _ _ hq
  have rp := sp.reads ep
  have rq := sq.reads eq
  have j := linked_level ((rp.ok.expr up).2 ▸ rp.block) ((rq.ok.expr uq).2 ▸ rq.block)
    (support epsilon_jump i)
  obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
  rw [finish,amount_unique j rU.block D.rank_eps rU.len he ie de.symm hd,Option.bind_some,h]
  rfl

/-- **The search returns on every tree with leaf budgets at most `n`.** -/
theorem readG_complete (n : ℕ) : ∀ k, Full n k (readG n k)
  | 0, _, _, _, _, l => by omega
  | k+1, s, D, ha, hd, l => by
    have ih := readG_complete n k
    have tr := readG_tree n k
    suffices h : (readG n (k+1) s.rows).isSome = true by
      obtain ⟨D',h⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨s',_,e,h'⟩ := readG_tree n _ _ _ h
      have r := s'.reads h'
      rw [e] at r
      rw [h,r.unique (s.reads hd)]
    rw [readG]
    cases s with
    | leaf U m =>
      rw [Syn.At] at ha
      rw [Syn.desc] at hd
      rw [Syn.rows]
      exact isSome_orElse' (by rw [leafG_mono ha hd]; rfl)
    | src p =>
      rw [Syn.desc] at hd
      rw [Syn.rows]
      split at hd
      next q => exact isSome_orElse (isSome_orElse' (srcG_complete q))
      next => cases hd
    | stub U =>
      rw [Syn.At] at ha
      rw [Syn.desc] at hd
      obtain ⟨E,hE,_⟩ := Option.map_eq_some_iff.mp hd
      rw [Syn.rows] at l ⊢
      have e : innRows U.rows = U.rows ++ (innRows U.rows).drop U.rows.length := by
        simp [innRows,closeAt]
      have len : (innRows U.rows).length = U.rows.length + 3 := by simp [innRows,closeAt]
      have t : (innRows U.rows).take ((innRows U.rows).length-3) = U.rows := by
        rw [len,Nat.add_sub_cancel]
        conv_lhs => rw [e]
        exact List.take_left
      refine isSome_orElse (isSome_orElse (isSome_orElse' ?_))
      rw [t,if_pos rfl,ih U E ha hE (by omega)]; rfl
    | eps o U e =>
      rw [Syn.At] at ha
      rw [Syn.desc] at hd
      obtain ⟨E,hE,hd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨c,hc,hd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨d,hd,_⟩ := Option.map_eq_some_iff.mp hd
      rw [Syn.rows] at l ⊢
      set S := e.den epsStep (slot U.rows) with hS
      have lo := opRows_long o U.rows S
      have pre := den_prefix epsStep (slot U.rows) e
      have l2 : (epsStep (slot U.rows)).length = 2 := rfl
      have lp := pre.length_le
      rw [← hS] at pre lp
      have tk : (opRows o U.rows S).take U.rows.length = U.rows :=
        (congrArg _ (cutOp_some (cutOp_rows o U.rows S)).symm).trans <| by
          cases o <;> simp [opRows,closeAt]
      have rU := U.reads hE
      refine isSome_orElse (isSome_orElse (isSome_orElse (range_hit (m:=U.rows.length)
        (by omega) ?_)))
      rw [List.findSome?_isSome_iff]
      refine ⟨o,by cases o <;> simp,?_⟩
      rw [cutOp_rows,Option.bind_some,tk,if_pos (by rw [← l2]; exact (List.prefix_iff_eq_take.mp pre).symm)]
      refine isSome_orElse' ?_
      obtain ⟨c',hc'⟩ := Option.isSome_iff_exists.mp
        (wd_complete (L:=epsStep) (fun _ => show 0 < 2 by omega) ih e (slot U.rows) (S.length+1)
          ha.2 (by rw [hc]; rfl) (Nat.lt_succ_self _) (by rw [← hS]; omega))
      rw [← hS] at hc'
      obtain ⟨e',_,de,ie⟩ := wd_tree tr _ _ _ hc'
      rw [hc',Option.bind_some,ih U E ha.1 hE (by omega),Option.bind_some,
        amount_unique epsilon_jump rU.block E.rank_eps rU.len hc ie de.symm hd]
      rfl
    | step i o U p q e =>
      rw [Syn.At] at ha
      rw [Syn.desc] at hd
      obtain ⟨E,hE,hd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨u,hu,hd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨v,hv,hd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨c,hc,hd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨Dp,hp,up⟩ := Option.bind_eq_some_iff.mp hu
      obtain ⟨Dq,hq,uq⟩ := Option.bind_eq_some_iff.mp hv
      rw [Syn.rows] at l ⊢
      set L := inscribe (atBlock p.rows) q.rows (lifted epsStep i) with hL
      set S := e.den L (slot U.rows) with hS
      have lo := opRows_long o U.rows S
      have pre := den_prefix L (slot U.rows) e
      have lp := pre.length_le
      obtain ⟨M,lM,row⟩ := inscribe_rows p.rows q.rows (lifted epsStep i) (slot U.rows)
      have ll := congrArg List.length row
      simp only [List.length_append,relabel_len,lM,← hL] at ll
      have lt := lifted_len epsStep (slot U.rows) i
      have l2 : (epsStep (slot U.rows)).length = 2 := rfl
      rw [← hS] at pre lp
      have pe : epsStep (slot U.rows) <+: S := by
        refine List.IsPrefix.trans ?_ pre
        rw [hL,row]
        exact (lifted_prefix (slot U.rows) i).trans (List.prefix_append _ _)
      have tk : (opRows o U.rows S).take U.rows.length = U.rows :=
        (congrArg _ (cutOp_some (cutOp_rows o U.rows S)).symm).trans <| by
          cases o <;> simp [opRows,closeAt]
      have rU := U.reads hE
      refine isSome_orElse (isSome_orElse (isSome_orElse (range_hit (m:=U.rows.length)
        (by omega) ?_)))
      rw [List.findSome?_isSome_iff]
      refine ⟨o,by cases o <;> simp,?_⟩
      rw [cutOp_rows,Option.bind_some,tk,if_pos (by rw [← l2]; exact (List.prefix_iff_eq_take.mp pe).symm)]
      refine isSome_orElse ?_
      exact step_found (K:=k) ih tr rU (ih U E ha.1 hE (by omega))
        (by rw [ih p Dp ha.2.1 hp (by omega)]; exact up)
        (by rw [ih q Dq ha.2.2.1 hq (by omega)]; exact uq) ha.2.2.2 hc
        (by rw [← hL,← hS]; omega) hd

/-- **Exact:** the search returns `D` exactly when `U` has a tree with leaf budgets at most `n` and
description `D`. The search looks only at pieces of `U`. -/
theorem readG_iff (n : ℕ) (U : Pat) (D : Desc) : readG n (U.length+1) U = some D ↔
    ∃ s : Syn, s.At n ∧ s.rows = U ∧ s.desc = some D := by
  refine ⟨readG_tree n _ _ _,?_⟩
  rintro ⟨s,a,rfl,h⟩
  exact readG_complete n _ s D a h (Nat.lt_succ_self _)

/-- Having a tree below a given leaf budget is decidable. -/
instance (n : ℕ) (U : Pat) : Decidable (∃ D, ∃ s : Syn, s.At n ∧ s.rows = U ∧ s.desc = some D) :=
  decidable_of_iff ((readG n (U.length+1) U).isSome = true) <| by
    rw [Option.isSome_iff_exists]
    exact exists_congr fun D => readG_iff n U D

/-! ## Shallow trees first -/

mutual
theorem Syn.at_ev : ∀ s : Syn, ∃ N, ∀ n, N ≤ n → s.At n
  | .leaf _ m => ⟨m,fun _ h => by rw [Syn.At]; exact h⟩
  | .src _ => ⟨0,fun _ _ => by rw [Syn.At]; trivial⟩
  | .eps _ U e => by
    obtain ⟨N,h⟩ := U.at_ev
    obtain ⟨M,k⟩ := e.at_ev
    exact ⟨max N M,fun n l => by rw [Syn.At]; exact ⟨h n (by omega),k n (by omega)⟩⟩
  | .stub U => by
    obtain ⟨N,h⟩ := U.at_ev
    exact ⟨N,fun n l => by rw [Syn.At]; exact h n l⟩
  | .step _ _ U p q e => by
    obtain ⟨a,h⟩ := U.at_ev
    obtain ⟨b,k⟩ := p.at_ev
    obtain ⟨c,j⟩ := q.at_ev
    obtain ⟨d,i⟩ := e.at_ev
    exact ⟨max (max a b) (max c d),fun n l => by
      rw [Syn.At]; exact ⟨h n (by omega),k n (by omega),j n (by omega),i n (by omega)⟩⟩
theorem Wrd.at_ev : ∀ e : Wrd, ∃ N, ∀ n, N ≤ n → e.At n
  | .one => ⟨0,fun _ _ => by rw [Wrd.At]; trivial⟩
  | .put X => by
    obtain ⟨N,h⟩ := X.at_ev
    exact ⟨N,fun n l => by rw [Wrd.At]; exact h n l⟩
  | .sm _ m => ⟨m,fun _ h => by rw [Wrd.At]; exact h⟩
  | .cat a b => by
    obtain ⟨N,h⟩ := a.at_ev
    obtain ⟨M,k⟩ := b.at_ev
    exact ⟨max N M,fun n l => by rw [Wrd.At]; exact ⟨h n (by omega),k n (by omega)⟩⟩
  | .rep a _ => by
    obtain ⟨N,h⟩ := a.at_ev
    exact ⟨N,fun n l => by rw [Wrd.At]; exact h n l⟩
  | .cap a => by
    obtain ⟨N,h⟩ := a.at_ev
    exact ⟨N,fun n l => by rw [Wrd.At]; exact h n l⟩
end

/-- The search by increasing depth. -/
def deepG (n : ℕ) (U : Pat) : Option Desc :=
  (List.range (U.length+1)).findSome? fun k => readG n (k+1) U

theorem deepG_iff (n : ℕ) (U : Pat) (D : Desc) : deepG n U = some D ↔
    ∃ s : Syn, s.At n ∧ s.rows = U ∧ s.desc = some D := by
  constructor
  · intro h
    obtain ⟨k,_,h⟩ := List.exists_of_findSome?_eq_some h
    exact readG_tree n _ _ _ h
  · rintro ⟨s,a,rfl,h⟩
    have r : (deepG n s.rows).isSome = true := range_hit (m:=s.rows.length) (Nat.lt_succ_self _)
      (by rw [readG_complete n _ s D a h (Nat.lt_succ_self _)]; rfl)
    obtain ⟨D',r⟩ := Option.isSome_iff_exists.mp r
    obtain ⟨k,_,r'⟩ := List.exists_of_findSome?_eq_some r
    obtain ⟨s',_,e,h'⟩ := readG_tree n _ _ _ r'
    have q := s'.reads h'
    rw [e] at q
    rw [r,q.unique (s.reads h)]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
