import TreeSyn

/-!
# CROSS-ROOT: an exact reader for the recursive class

`readT` searches the pieces of the tape. `readT_tree`: every answer comes from a tree.
`readT_complete`, `treeD_iff`: at each leaf budget it answers exactly on the described trees.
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
variable {U V X S : Pat} {D E : Desc} {i j n f K : ℕ} {o : Op} {c d : Cnf} {u v w : Expr}
variable {G : O → O} {z r p α β : O} {L : ℕ → Pat} {k k' : SKey} {b : Bool} {g : Pat → Option Desc}

/-! ## The search -/

/-- A step found in a word; `none` is the ε-step. -/
abbrev SCand := Option Cand

def SCand.key (x : SCand) : SKey := Option.map Cand.key x
def SCand.step : SCand → ℕ → Pat
  | none => epsStep
  | some x => Cand.step x

/-- A step, alone or with a letter. -/
def atomT (n : ℕ) (g : Pat → Option Desc) (D : Desc) (k : SKey) (x : SCand) (j : ℕ) (S : Pat) :
    Option Cnf :=
  if S = x.step j then absorbS D k x.key [(none,0)] else
    let X := unl (j-3) (j-4+(x.step j).length) (S.drop (x.step j).length)
    if S = Product.placed x.step X j then
      (((g X).bind asExpr).bind fun w => absorbS D k x.key [(some w,0)]).orElse fun _ =>
        (smallG n X).bind fun f => absorbS D k x.key [(none,f)] else none

/-- Read a word relative to the step `k`. With `b`, its last part must be in the step `k`. -/
def wordT (n : ℕ) (g : Pat → Option Desc) (cs : List SCand) (D : Desc) :
    ℕ → Bool → SKey → ℕ → Pat → Option Cnf
  | 0, _, _, _, _ => none
  | f+1, b, k, j, S =>
    (cs.findSome? fun x => if b = true ∧ sameS k x.key = false then none else
      atomT n g D k x j S).orElse fun _ =>
    (if S = S.dropLast ++ [nodeRow j (j+S.dropLast.length)] then
      cs.findSome? fun x => if b = true ∧ sameS k x.key = false then none else
        (wordT n g cs D f false x.key j S.dropLast).bind fun c =>
          if c.isEmpty = true then none else absorbS D k x.key (cnfMulPow c nOne)
      else none).orElse fun _ =>
    (List.range S.length).findSome? fun m =>
      (wordT n g cs D f false k j (S.take m)).bind fun a =>
        (wordT n g cs D f b k (j+m) (S.drop m)).map fun b => cnfAdd a b

def readT (n : ℕ) : ℕ → Pat → Option Desc
  | 0, _ => none
  | k+1, U =>
    (leafG n U).orElse fun _ => (srcG U).orElse fun _ =>
    (if U = innRows (U.take (U.length-3)) then
      (readT n k (U.take (U.length-3))).map fun D => D.add [(none,omegaNote)] else none).orElse fun _ =>
    (List.range U.length).findSome? fun m => [Op.opn,Op.cls,Op.inn].findSome? fun o =>
      (cutOp o m U).bind fun S => (readT n k (U.take m)).bind fun D =>
        let cs : List SCand := none :: (cands (readT n k) (slot (U.take m)) S).map some
        cs.findSome? fun x => (wordT n (readT n k) cs D (S.length+1) (decide (o = .opn)) x.key
          (slot (U.take m)) S).bind (finS o x.key D)

/-! ## Every answer comes from a tree -/

mutual
def Tr.At (n : ℕ) : Tr → Prop
  | .leaf _ m => m ≤ n
  | .src _ => True
  | .stub U => U.At n
  | .row _ U s w => U.At n ∧ s.At n ∧ w.At n
def Sp.At (n : ℕ) : Sp → Prop
  | .eps => True
  | .ins _ p q => p.At n ∧ q.At n
def Wd.At (n : ℕ) : Wd → Prop
  | .one s => s.At n
  | .put s X => s.At n ∧ X.At n
  | .sm s _ m => s.At n ∧ m ≤ n
  | .cat a b => a.At n ∧ b.At n
  | .cap s a => s.At n ∧ a.At n
end

def TreesT (n : ℕ) (g : Pat → Option Desc) : Prop :=
  ∀ U D, g U = some D → ∃ s : Tr, s.At n ∧ s.rows = U ∧ s.desc = some D

def StepOK (n : ℕ) (x : SCand) : Prop :=
  ∃ s : Sp, s.At n ∧ s.step = x.step ∧ s.key = some x.key

theorem step_none : StepOK n none :=
  ⟨.eps,by rw [Sp.At]; trivial,by rw [Sp.step]; rfl,by rw [Sp.key]; rfl⟩

theorem cand_ok (tg : TreesT n g) {x : Cand} (h : x ∈ cands g j S) : StepOK n (some x) := by
  simp only [cands,List.mem_flatMap,List.mem_filterMap] at h
  obtain ⟨_,_,i,_,_,_,_,_,h⟩ := h
  unfold candAt at h
  dsimp only at h
  split at h
  swap
  · cases h
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨sp,ap,ep,dp⟩ := tg _ _ hp
  obtain ⟨sq,aq,eq,dq⟩ := tg _ _ hq
  refine ⟨.ins i sp sq,by rw [Sp.At]; exact ⟨ap,aq⟩,by rw [Sp.step,ep,eq]; rfl,?_⟩
  rw [Sp.key,dp,dq,Option.bind_some,hu,Option.bind_some,Option.bind_some,hv]
  rfl

theorem steps_ok (tg : TreesT n g) :
    ∀ x ∈ (none :: (cands g j S).map some : List SCand), StepOK n x := by
  intro x h
  rcases List.mem_cons.mp h with rfl|h
  · exact step_none
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact cand_ok tg hy

theorem atomT_tree (tg : TreesT n g) {x : SCand} (hx : StepOK n x)
    (h : atomT n g D k x j S = some c) : ∃ e : Wd, e.At n ∧ e.den j = S ∧ e.inc D k = some c ∧
      e.fin k = sameS k x.key := by
  obtain ⟨s,as,es,ks⟩ := hx
  unfold atomT at h
  split at h
  next e =>
    exact ⟨.one s,by rw [Wd.At]; exact as,by rw [Wd.den,es]; exact e.symm,by
      rw [Wd.inc,ks]; exact h,by rw [Wd.fin,key_fin ks]⟩
  dsimp only at h
  split at h
  swap
  · cases h
  next e =>
  rcases orElse_split h with h|h
  · obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Dx,hD,hw⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨t,at',et,dt⟩ := tg _ _ hD
    refine ⟨.put s t,by rw [Wd.At]; exact ⟨as,at'⟩,by rw [Wd.den,es,et]; exact e.symm,?_,by
      rw [Wd.fin,key_fin ks]⟩
    rw [Wd.inc,ks,dt,Option.bind_some,Option.bind_some,hw]; exact h
  · obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨.sm s (unl (j-3) (j-4+(x.step j).length) (S.drop (x.step j).length)) n,by rw [Wd.At]; exact ⟨as,le_rfl⟩,by rw [Wd.den,es]; exact e.symm,?_,by
      rw [Wd.fin,key_fin ks]⟩
    rw [Wd.inc,ks,Option.bind_some,hf]; exact h

theorem guard_split {ι : Type} {x : SKey} {y : Option ι} {t : ι}
    (h : (if b = true ∧ sameS k x = false then none else y) = some t) :
    y = some t ∧ (b = true → sameS k x = true) := by
  split at h
  · cases h
  next q =>
    refine ⟨h,fun hb => ?_⟩
    cases e : sameS k x with
    | true => rfl
    | false => exact absurd ⟨hb,e⟩ q

theorem guard_pass {ι : Type} {x : SKey} {y : Option ι} (h : b = true → sameS k x = true) :
    (if b = true ∧ sameS k x = false then none else y) = y := by
  refine if_neg fun q => ?_
  rw [h q.1] at q
  exact Bool.noConfusion q.2

theorem wordT_tree (tg : TreesT n g) {cs : List SCand} (hc : ∀ x ∈ cs, StepOK n x) :
    ∀ f b k j S {c : Cnf}, wordT n g cs D f b k j S = some c →
      ∃ e : Wd, e.At n ∧ e.den j = S ∧ e.inc D k = some c ∧ (b = true → e.fin k = true)
  | 0, _, _, _, _, _, h => by cases h
  | f+1, b, k, j, S, c, h => by
    rw [wordT] at h
    rcases orElse_split h with h|h
    · obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨h,q⟩ := guard_split h
      obtain ⟨e,ae,de,ie,fe⟩ := atomT_tree tg (hc x hx) h
      exact ⟨e,ae,de,ie,fun hb => fe.trans (q hb)⟩
    rcases orElse_split h with h|h
    · split at h
      swap
      · cases h
      next er =>
      obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨h,q⟩ := guard_split h
      obtain ⟨s,as,es,ks⟩ := hc x hx
      obtain ⟨c',hw,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a,aa,da,ia,_⟩ := wordT_tree tg hc f _ _ _ _ hw
      refine ⟨.cap s a,by rw [Wd.At]; exact ⟨as,aa⟩,by rw [Wd.den,capStep,da]; exact er.symm,?_,
        fun hb => by rw [Wd.fin,key_fin ks]; exact q hb⟩
      rw [Wd.inc,ks,Option.bind_some,ia]; exact h
    · obtain ⟨m,hm,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b',hb,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x,ax,hx,ix,_⟩ := wordT_tree tg hc f _ _ _ _ ha
      obtain ⟨y,ay,hy,iy,fy⟩ := wordT_tree tg hc f _ _ _ _ hb
      refine ⟨.cat x y,by rw [Wd.At]; exact ⟨ax,ay⟩,?_,by rw [Wd.inc,ix,iy]; rfl,
        fun hb => by rw [Wd.fin]; exact fy hb⟩
      have l : (S.take m).length = m := by
        rw [List.length_take]; exact min_eq_left (List.mem_range.mp hm).le
      rw [Wd.den,two,hx,l,hy,List.take_append_drop]

theorem readT_tree (n : ℕ) : ∀ k, TreesT n (readT n k)
  | 0, _, _, h => by cases h
  | k+1, U, D, h => by
    have ih := readT_tree n k
    rw [readT] at h
    rcases orElse_split h with h|h
    · exact ⟨.leaf U n,by rw [Tr.At],by rw [Tr.rows],by rw [Tr.desc]; exact h⟩
    rcases orElse_split h with h|h
    · obtain ⟨r,_,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      next e =>
        refine ⟨.src r.1,by rw [Tr.At]; trivial,by rw [Tr.rows]; exact e.1,?_⟩
        rw [Tr.desc,if_pos e.2]; exact h
      next => cases h
    rcases orElse_split h with h|h
    · split at h
      swap
      · cases h
      next e =>
      obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨s,as,hs,hd⟩ := ih _ _ hE
      exact ⟨.stub s,by rw [Tr.At]; exact as,by rw [Tr.rows,hs]; exact e.symm,by rw [Tr.desc,hd]; rfl⟩
    obtain ⟨m,_,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨o,_,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨S,hS,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    have eU := cutOp_some hS
    obtain ⟨s,as,es,ks⟩ := steps_ok ih x hx
    obtain ⟨B,aB,eB,dB⟩ := ih _ _ hE
    obtain ⟨e,ae,de,ie,fe⟩ := wordT_tree ih (steps_ok ih) _ _ _ _ _ hc
    refine ⟨.row o B s e,by rw [Tr.At]; exact ⟨aB,as,ae⟩,by rw [Tr.rows,eB,de]; exact eU,?_⟩
    rw [Tr.desc,dB,Option.bind_some,ks,Option.bind_some,ie,Option.bind_some,if_neg ?_]
    · exact h
    · rintro ⟨ho,q⟩
      rw [fe (decide_eq_true ho)] at q
      cases q

/-! ## Steps and lengths -/

def Wd.atoms : Wd → List Sp
  | .one s => [s]
  | .put s _ => [s]
  | .sm s _ _ => [s]
  | .cat a b => a.atoms ++ b.atoms
  | .cap _ a => a.atoms

theorem Sp.pos (s : Sp) (j : ℕ) : 0 < (s.step j).length := by
  cases s with
  | eps => rw [Sp.step]; exact Nat.succ_pos _
  | ins i p q => rw [Sp.step]; exact stp_pos i p.rows q.rows j

theorem Wd.pos : ∀ (e : Wd) (j : ℕ), 0 < (e.den j).length
  | .one s, j => by rw [Wd.den]; exact s.pos j
  | .put s X, j => by
    rw [Wd.den,Product.placed,List.length_append]; exact Nat.add_pos_left (s.pos j) _
  | .sm s X _, j => by
    rw [Wd.den,Product.placed,List.length_append]; exact Nat.add_pos_left (s.pos j) _
  | .cat a b, j => by
    rw [Wd.den,two,List.length_append]; exact Nat.add_pos_left (a.pos j) _
  | .cap _ a, j => by rw [Wd.den,capStep,List.length_append]; exact Nat.succ_pos _

theorem absorbS_ne (gk : KGoodS k) (g' : KGoodS k') (h : absorbS D k k' c = some d)
    (ne : d.isEmpty ≠ true) : k' = k := by
  cases k with
  | none => cases k' with
    | none => rfl
    | some k' => cases h
  | some k => cases k' with
    | none =>
      change (if lowLead D k.2.1 k.2.2 c = true then some [] else none) = some d at h
      split at h
      · obtain rfl := Option.some.inj h; exact absurd rfl ne
      · cases h
    | some k' =>
      have h : absorb D k k' c = some d := h
      unfold absorb at h
      split at h
      next s => rw [sameK_eq gk g' s]
      split at h
      · obtain rfl := Option.some.inj h; exact absurd rfl ne
      · cases h

/-- A word with a nonzero sum contains the step. -/
theorem Wd.occ : ∀ (e : Wd) {k : SKey} {c : Cnf}, KGoodS k → e.inc D k = some c →
    c.isEmpty ≠ true → ∃ s ∈ e.atoms, s.key = some k
  | .one s, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := absorbS_ne gk (s.jumps hk).1 h ne
    exact ⟨s,List.mem_singleton_self _,hk⟩
  | .put s X, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := absorbS_ne gk (s.jumps hk).1 h ne
    exact ⟨s,List.mem_singleton_self _,hk⟩
  | .sm s X _, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := absorbS_ne gk (s.jumps hk).1 h ne
    exact ⟨s,List.mem_singleton_self _,hk⟩
  | .cat a b, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    by_cases ea : x.isEmpty = true
    · by_cases eb : y.isEmpty = true
      · rw [List.isEmpty_iff] at ea eb
        subst ea eb
        exact absurd rfl ne
      · obtain ⟨t,m,e⟩ := Wd.occ b gk hy eb
        exact ⟨t,List.mem_append_right _ m,e⟩
    · obtain ⟨t,m,e⟩ := Wd.occ a gk hx ea
      exact ⟨t,List.mem_append_left _ m,e⟩
  | .cap s a, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne' =>
    obtain rfl := absorbS_ne gk (s.jumps hk).1 h ne
    exact Wd.occ a gk hc ne'

theorem Wd.occ_rows : ∀ (e : Wd) {s : Sp}, s ∈ e.atoms → ∀ j, ∃ A R,
    A ++ s.step (j+A.length) ++ R = e.den j
  | .one s, t, h, j => by
    obtain rfl := List.mem_singleton.mp h
    exact ⟨[],[],by rw [Wd.den]; simp⟩
  | .put s X, t, h, j => by
    obtain rfl := List.mem_singleton.mp h
    exact ⟨[],_,by rw [Wd.den]; rfl⟩
  | .sm s X _, t, h, j => by
    obtain rfl := List.mem_singleton.mp h
    exact ⟨[],_,by rw [Wd.den]; rfl⟩
  | .cat a b, x, h, j => by
    rcases List.mem_append.mp h with h|h
    · obtain ⟨A,R,e⟩ := Wd.occ_rows a h j
      exact ⟨A,R ++ b.den (j+(a.den j).length),by rw [Wd.den,two,← List.append_assoc,e]⟩
    · obtain ⟨A,R,e⟩ := Wd.occ_rows b h (j+(a.den j).length)
      refine ⟨a.den j ++ A,R,?_⟩
      rw [Wd.den,two,← e,List.length_append,← add_assoc]
      simp only [List.append_assoc]
  | .cap _ a, x, h, j => by
    obtain ⟨A,R,e⟩ := Wd.occ_rows a h j
    exact ⟨A,R ++ [nodeRow j (j+(a.den j).length)],by rw [Wd.den,capStep,← List.append_assoc,e]⟩

theorem Wd.at_atoms : ∀ (e : Wd) {s : Sp}, e.At n → s ∈ e.atoms → s.At n
  | .one s, _, a, h => by obtain rfl := List.mem_singleton.mp h; rw [Wd.At] at a; exact a
  | .put s _, _, a, h => by obtain rfl := List.mem_singleton.mp h; rw [Wd.At] at a; exact a.1
  | .sm s _ _, _, a, h => by obtain rfl := List.mem_singleton.mp h; rw [Wd.At] at a; exact a.1
  | .cat x y, _, a, h => by
    rw [Wd.At] at a
    exact (List.mem_append.mp h).elim (x.at_atoms a.1) (y.at_atoms a.2)
  | .cap _ x, _, a, h => by rw [Wd.At] at a; exact x.at_atoms a.2 h

/-! ## Completeness -/

/-- `g` reads every tree with fewer than `K` rows. -/
def FullT (n K : ℕ) (g : Pat → Option Desc) : Prop :=
  ∀ (s : Tr) D, s.At n → s.desc = some D → s.rows.length < K → g s.rows = some D

/-- All steps of the word are in the list. -/
def Wd.In (cs : List SCand) (e : Wd) : Prop := ∀ s ∈ e.atoms, ∀ k, s.key = some k →
  ∃ x ∈ cs, x.step = s.step ∧ x.key = k

theorem read_tr (hg : FullT n K g) {s : Tr} (a : s.At n) (l : s.rows.length < K)
    (h : s.desc.bind asExpr = some u) : (g s.rows).bind asExpr = some u := by
  obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
  rw [hg s D a hD l]; exact h

theorem Wd.in_cands (hg : FullT n K g) (e : Wd) (lK : (e.den j).length ≤ K) (a : e.At n) :
    e.In (none :: (cands g j (e.den j)).map some) := by
  intro s hs k hk
  obtain ⟨A,R,h⟩ := e.occ_rows hs j
  have as := e.at_atoms a hs
  cases s with
  | eps =>
    rw [Sp.key] at hk
    obtain rfl := Option.some.inj hk
    exact ⟨none,List.mem_cons_self,by rw [Sp.step]; rfl,rfl⟩
  | ins i p q =>
    rw [Sp.key] at hk
    rw [Sp.At] at as
    rw [Sp.step] at h ⊢
    obtain ⟨u,hu,hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hk
    have len := congrArg List.length h
    simp only [List.length_append] at len
    have ⟨l1,l2⟩ := stp_parts i p.rows q.rows (j+A.length)
    exact ⟨some (i,u,v,p.rows,q.rows),List.mem_cons_of_mem _ (List.mem_map_of_mem
      (cand_mem (A:=A) R (read_tr hg as.1 (by omega) hu) (read_tr hg as.2 (by omega) hv) h)),
      rfl,rfl⟩

theorem wordT_value (tg : TreesT n g) {cs : List SCand} (hc : ∀ x ∈ cs, StepOK n x) (ok : D.Ok)
    (gk : KGoodS k) (jl : Jumps L (fnS k)) (h : At D.rank j) {e : Wd} (he : e.inc D k = some c)
    (hr : (wordT n g cs D f b k j (e.den j)).isSome = true) :
    wordT n g cs D f b k j (e.den j) = some c := by
  obtain ⟨c',h'⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨e',_,de,ie,_⟩ := wordT_tree tg hc _ _ _ _ _ h'
  have gc := (e.spec ok gk jl le_rfl D.rank_eps he).good
  have gc' := (e'.spec ok gk jl le_rfl D.rank_eps ie).good
  rw [h',good_unique gc' gc (Pass.unique jl h (fun r a b => (e'.spec ok gk jl a b ie).pass)
    (fun r a b => (e.spec ok gk jl a b he).pass) de)]

theorem atomT_letter {x : SCand} {X : Pat}
    (h : ((((g X).bind asExpr).bind fun w => absorbS D k x.key [(some w,0)]).orElse fun _ =>
      (smallG n X).bind fun f => absorbS D k x.key [(none,f)]).isSome = true) :
    (atomT n g D k x j (Product.placed x.step X j)).isSome = true ∨
      Product.placed x.step X j = x.step j := by
  by_cases e : Product.placed x.step X j = x.step j
  · exact .inr e
  refine .inl ?_
  have dr : (Product.placed x.step X j).drop (x.step j).length =
      relabel (j-3) (j-4+(x.step j).length) X := List.drop_left
  rw [atomT,if_neg e]
  dsimp only
  rw [dr,unl_relabel,if_pos rfl]
  exact h

theorem placed_ne {T : ℕ → Pat} (h : 0 < X.length) : Product.placed T X j ≠ T j := by
  intro e
  have := congrArg List.length e
  rw [Product.placed,List.length_append,relabel_len] at this
  omega

/-- Whether a digit without an expression is absorbed does not depend on its exponent. -/
theorem absorbS_digit {f e : NONote} (h : (absorbS D k k' [(none,f)]).isSome = true) :
    (absorbS D k k' [(none,e)]).isSome = true := by
  cases k with
  | none => cases k' with
    | none => rfl
    | some k' => cases h
  | some k => cases k' with
    | none => rfl
    | some k' =>
      change (absorb D k k' [(none,f)]).isSome = true at h
      change (absorb D k k' [(none,e)]).isSome = true
      unfold absorb at h ⊢
      split at h
      next s => rw [if_pos s]; rfl
      next s =>
      rw [if_neg s]
      split at h
      next t =>
        have t : lowOK D k.1 k.2.1 k.2.2 k'.1 k'.2.1 k'.2.2 [(none,e)] = true := t
        rw [if_pos t]; rfl
      next => cases h

theorem wordT_complete (tg : TreesT n g) (hg : FullT n K g) {cs : List SCand}
    (hc : ∀ x ∈ cs, StepOK n x) (ok : D.Ok) :
    ∀ (e : Wd) (f : ℕ) (b : Bool) (k : SKey) (L : ℕ → Pat) (j : ℕ) {c : Cnf}, KGoodS k →
      Jumps L (fnS k) → At D.rank j → e.At n → e.In cs → (b = true → e.fin k = true) →
      e.inc D k = some c → (e.den j).length < f → (e.den j).length ≤ K →
      wordT n g cs D f b k j (e.den j) = some c
  | e, 0, _, _, _, _, _, _, _, _, _, _, _, _, l, _ => by omega
  | .one s, f+1, b, k, L, j, c, gk, jl, h, a, mem, fi, he, _, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨x,hx,ex,kx⟩ := mem s (List.mem_singleton_self _) k' hk
    rw [Wd.fin,key_fin hk] at fi
    rw [wordT]
    refine isSome_orElse' ?_
    rw [List.findSome?_isSome_iff]
    refine ⟨x,hx,?_⟩
    rw [guard_pass (by rw [kx]; exact fi),Wd.den,atomT,ex,if_pos rfl,kx,he]
    rfl
  | .put s X, f+1, b, k, L, j, c, gk, jl, h, a, mem, fi, he, _, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨w,hw,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨x,hx,ex,kx⟩ := mem s (List.mem_singleton_self _) k' hk
    rw [Wd.fin,key_fin hk] at fi
    rw [Wd.At] at a
    obtain ⟨Dx,hD,_⟩ := Option.bind_eq_some_iff.mp hw
    have lX := (X.reads hD).len
    have ps := s.pos j
    rw [Wd.den] at lK ⊢
    rw [Product.placed,List.length_append,relabel_len] at lK
    rw [wordT]
    refine isSome_orElse' ?_
    rw [List.findSome?_isSome_iff]
    refine ⟨x,hx,?_⟩
    rw [guard_pass (by rw [kx]; exact fi),← ex]
    refine (atomT_letter ?_).resolve_right (placed_ne lX)
    refine isSome_orElse' ?_
    rw [read_tr hg a.2 (by omega) hw,Option.bind_some,kx,he]
    rfl
  | .sm s X m, f+1, b, k, L, j, c, gk, jl, h, a, mem, fi, he, _, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨t,ht,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨x,hx,ex,kx⟩ := mem s (List.mem_singleton_self _) k' hk
    rw [Wd.fin,key_fin hk] at fi
    rw [Wd.At] at a
    rw [Wd.den] at lK ⊢
    rw [wordT]
    refine isSome_orElse' ?_
    rw [List.findSome?_isSome_iff]
    refine ⟨x,hx,?_⟩
    rw [guard_pass (by rw [kx]; exact fi),← ex]
    have yes : (absorbS D k x.key [(none,t)]).isSome = true := by rw [kx,he]; rfl
    rcases atomT_letter (g:=g) (n:=n) (D:=D) (k:=k) (x:=x) (X:=X) (j:=j)
      (isSome_orElse (by rw [smallG_mono a.2 ht]; exact yes)) with q|q
    · exact q
    · rw [atomT,if_pos q]; exact absorbS_digit yes
  | .cap s x, f+1, b, k, L, j, c, gk, jl, h, a, mem, fi, he, l, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    rw [Wd.fin,key_fin hk] at fi
    rw [Wd.At] at a
    obtain ⟨g',j'⟩ := s.jumps hk
    obtain ⟨y,hy,ky⟩ := x.occ g' hc' ne
    obtain ⟨t,ht,_,kt⟩ := mem y hy k' ky
    have e1 : (Wd.cap s x).den j = x.den j ++ [nodeRow j (j+(x.den j).length)] := by
      rw [Wd.den]; rfl
    rw [e1] at l lK ⊢
    rw [List.length_append,List.length_singleton] at l lK
    rw [wordT]
    refine isSome_orElse (isSome_orElse' ?_)
    rw [List.dropLast_concat,if_pos rfl,List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [guard_pass (by rw [kt]; exact fi),kt,
      wordT_complete tg hg hc ok x f false k' _ j g' j' h a.2 mem (fun q => by cases q) hc'
        (by omega) (by omega),Option.bind_some,if_neg ne,he]
    rfl
  | .cat x y, f+1, b, k, L, j, c, gk, jl, h, a, mem, fi, he, l, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [Wd.inc] at he
    obtain ⟨d1,h1,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨d2,h2,he⟩ := Option.map_eq_some_iff.mp he
    rw [Wd.fin] at fi
    rw [Wd.At] at a
    have e1 : (Wd.cat x y).den j = x.den j ++ y.den (j+(x.den j).length) := by rw [Wd.den]; rfl
    have px := x.pos j
    have py := y.pos (j+(x.den j).length)
    rw [e1] at l lK ⊢
    rw [List.length_append] at l lK
    rw [wordT]
    refine isSome_orElse (isSome_orElse
      (range_hit (m:=(x.den j).length) (by rw [List.length_append]; omega) ?_))
    rw [List.take_left,List.drop_left,wordT_complete tg hg hc ok x f false k L j gk jl h a.1
      (fun z hz => mem z (List.mem_append_left _ hz)) (fun q => by cases q) h1 (by omega) (by omega),
      Option.bind_some,wordT_complete tg hg hc ok y f b k L _ gk jl
      (h.next jl fun r a b => (x.spec ok gk jl a b h1).pass) a.2
      (fun z hz => mem z (List.mem_append_right _ hz)) fi h2 (by omega) (by omega)]
    rfl

/-- **The search returns on every tree with leaf budgets at most `n`.** -/
theorem readT_complete (n : ℕ) : ∀ k, FullT n k (readT n k)
  | 0, _, _, _, _, l => by omega
  | k+1, s, D, ha, hd, l => by
    have ih := readT_complete n k
    have tr := readT_tree n k
    suffices h : (readT n (k+1) s.rows).isSome = true by
      obtain ⟨D',h⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨s',_,e,h'⟩ := readT_tree n _ _ _ h
      have r := s'.reads h'
      rw [e] at r
      rw [h,r.unique (s.reads hd)]
    rw [readT]
    cases s with
    | leaf U m =>
      rw [Tr.At] at ha
      rw [Tr.desc] at hd
      rw [Tr.rows]
      exact isSome_orElse' (by rw [leafG_mono ha hd]; rfl)
    | src p =>
      rw [Tr.desc] at hd
      rw [Tr.rows]
      split at hd
      next q => exact isSome_orElse (isSome_orElse' (srcG_complete q))
      next => cases hd
    | stub U =>
      rw [Tr.At] at ha
      rw [Tr.desc] at hd
      obtain ⟨E,hE,_⟩ := Option.map_eq_some_iff.mp hd
      rw [Tr.rows] at l ⊢
      have e : innRows U.rows = U.rows ++ (innRows U.rows).drop U.rows.length := by
        simp [innRows,closeAt]
      have len : (innRows U.rows).length = U.rows.length + 3 := by simp [innRows,closeAt]
      have t : (innRows U.rows).take ((innRows U.rows).length-3) = U.rows := by
        rw [len,Nat.add_sub_cancel]
        conv_lhs => rw [e]
        exact List.take_left
      refine isSome_orElse (isSome_orElse (isSome_orElse' ?_))
      rw [t,if_pos rfl,ih U E ha hE (by omega)]; rfl
    | row o U s e =>
      rw [Tr.At] at ha
      obtain ⟨aU,_,ae⟩ := ha
      rw [Tr.desc] at hd
      obtain ⟨E,hE,hd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨q,hq,hd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨c,hc,hd⟩ := Option.bind_eq_some_iff.mp hd
      split at hd
      · cases hd
      next no =>
      have ne : c.isEmpty ≠ true := by
        intro q; unfold finS at hd; rw [if_pos q] at hd; cases hd
      have rU := U.reads hE
      obtain ⟨gk,jl⟩ := s.jumps hq
      rw [Tr.rows] at l ⊢
      have lo := opRows_long o U.rows (e.den (slot U.rows))
      have pS := e.pos (slot U.rows)
      have tk : (opRows o U.rows (e.den (slot U.rows))).take U.rows.length = U.rows := by
        cases o <;> simp [opRows,closeAt]
      have all := e.in_cands (j:=slot U.rows) ih (by omega) ae
      obtain ⟨y,hy,ky⟩ := e.occ gk hc ne
      obtain ⟨x,hx,_,kx⟩ := all y hy q ky
      refine isSome_orElse (isSome_orElse (isSome_orElse (range_hit (m:=U.rows.length)
        (by omega) ?_)))
      rw [List.findSome?_isSome_iff]
      refine ⟨o,by cases o <;> simp,?_⟩
      rw [cutOp_rows,Option.bind_some,tk,ih U E aU hE (by omega),Option.bind_some]
      dsimp only
      rw [List.findSome?_isSome_iff]
      refine ⟨x,hx,?_⟩
      have fi : decide (o = .opn) = true → e.fin q = true := by
        intro ho
        cases f : e.fin q with
        | true => rfl
        | false => exact absurd ⟨of_decide_eq_true ho,f⟩ no
      rw [kx,wordT_complete tr ih (steps_ok tr) rU.ok e _ _ q _ _ gk jl
        ⟨_,_,rU.block,rU.len,rfl,E.rank_eps,le_rfl⟩ ae all fi hc (Nat.lt_succ_self _) (by omega),
        Option.bind_some,hd]
      rfl

/-- The search by increasing depth. -/
def treeD (n : ℕ) (U : Pat) : Option Desc :=
  (List.range (U.length+1)).findSome? fun k => readT n (k+1) U

/-- **Exact at each leaf budget.** -/
theorem treeD_iff (n : ℕ) (U : Pat) (D : Desc) : treeD n U = some D ↔
    ∃ s : Tr, s.At n ∧ s.rows = U ∧ s.desc = some D := by
  constructor
  · intro h
    obtain ⟨k,_,h⟩ := List.exists_of_findSome?_eq_some h
    exact readT_tree n _ _ _ h
  · rintro ⟨s,a,rfl,h⟩
    have r : (treeD n s.rows).isSome = true := range_hit (m:=s.rows.length) (Nat.lt_succ_self _)
      (by rw [readT_complete n _ s D a h (Nat.lt_succ_self _)]; rfl)
    obtain ⟨D',r⟩ := Option.isSome_iff_exists.mp r
    obtain ⟨k,_,r'⟩ := List.exists_of_findSome?_eq_some r
    obtain ⟨s',_,e,h'⟩ := readT_tree n _ _ _ r'
    have q := s'.reads h'
    rw [e] at q
    rw [r,q.unique (s.reads h)]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
