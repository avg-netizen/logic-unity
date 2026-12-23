import LogicUnity.CrossRepo.RoadCrossRootWqoClass
/-!
# CROSS-ROOT: the word of a computed amount, as a program

`WqoSound` and `WqoSnd` prove that every amount found by `Co.am` comes from a word. Here the word is built: the same steps, with the
data in place of the existence statements. `Got g`: a tree for every answer of the test `g`. Every part and letter is built once; the
closing rows use the step that the word below them already has.
* **`Co.amW`**: from `Co.am … C j k = some c`, a word with the rows of `C` and the amount `c`, and its cuts.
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
variable {U V X Y Z T : Pat} {D E : Desc} {i j n m x : ℕ} {c d : Cnf} {u v w : Expr} {k k' : SKey} {f h : NONote}
variable {g : Rdr}

/-! ## Data from an answer -/

def bindE {α β : Type} : {x : Option α} → {f : α → Option β} → {b : β} → x.bind f = some b → {a // x = some a ∧ f a = some b}
  | none, _, _, h => nomatch h
  | some a, _, _, h => ⟨a,rfl,h⟩
def mapE {α β : Type} : {x : Option α} → {f : α → β} → {b : β} → x.map f = some b → {a // x = some a ∧ f a = b}
  | none, _, _, h => nomatch h
  | some a, _, _, h => ⟨a,rfl,Option.some.inj h⟩
def orS {α : Type} : {a : Option α} → {b : Unit → Option α} → {r : α} → a.orElse b = some r → (a = some r) ⊕' (a = none ∧ b () = some r)
  | none, _, _, h => .inr ⟨rfl,h⟩
  | some _, _, _, h => .inl h
def fsE {α β : Type} {f : α → Option β} {b : β} : (l : List α) → l.findSome? f = some b → {a // a ∈ l ∧ f a = some b}
  | [], h => nomatch h
  | a::l, h => match e : f a with
    | some r => ⟨a,List.mem_cons_self,by rw [List.findSome?_cons,e] at h; exact h ▸ e⟩
    | none => let r := fsE l (by rw [List.findSome?_cons,e] at h; exact h); ⟨r.1,List.mem_cons_of_mem _ r.2.1,r.2.2⟩
def fnE {α : Type} {p : α → Bool} : (l : List α) → (∃ a ∈ l, p a = true) → {a // a ∈ l ∧ p a = true}
  | [], h => absurd h (by simp)
  | a::l, h => if e : p a = true then ⟨a,List.mem_cons_self,e⟩ else
    let r := fnE l (by
      obtain ⟨b,m,q⟩ := h
      rcases List.mem_cons.mp m with rfl|m
      · exact absurd q e
      · exact ⟨b,m,q⟩)
    ⟨r.1,List.mem_cons_of_mem _ r.2.1,r.2.2⟩

/-- A tree for every answer of the test for tapes, and the fuel for every small block. -/
structure Got (g : Rdr) where
  sm : ∀ X f, g.sm X = some f → {n // smallG n X = some f}
  tp : ∀ U D, g.tp U = some D → {s : Tr // s.rows = U ∧ s.desc = some D}

theorem Got.snd (G : Got g) : SndR g := ⟨fun X f h => ⟨_,(G.sm X f h).2⟩,fun U D h => ⟨_,(G.tp U D h).2⟩⟩

/-! ## The parts and letters of a word -/

def Sp.kids : Sp → List Tr
  | .eps => []
  | .ins _ p q => [p,q]
def Wd.kids : Wd → List Tr
  | .one s => s.kids
  | .put s X => X::s.kids
  | .sm s _ _ => s.kids
  | .cat a b => a.kids ++ b.kids
  | .cap _ a => a.kids
  | .inn _ a => a.kids
  | .ptr _ a b => a.kids ++ b.kids
  | .ovr _ a _ _ => a.kids
  | .nst _ a b c => (a.kids ++ b.kids) ++ c.kids
  | .hi _ w _ => w.kids
  | .mk _ w _ _ => w.kids

theorem Sp.kid_has {X : Tr} : ∀ {s : Sp}, X ∈ s.kids → s.has X.rows = true
  | .eps, h => absurd h List.not_mem_nil
  | .ins _ p q, h => by
    rcases List.mem_cons.mp h with rfl|h
    · simp [Sp.has]
    · rw [List.mem_singleton.mp h]; simp [Sp.has]
theorem Wd.kid_has {X : Tr} : ∀ {w : Wd}, X ∈ w.kids → w.has X.rows = true
  | .one s, h => s.kid_has h
  | .put s Y, h => by
    rcases List.mem_cons.mp h with rfl|h
    · simp [Wd.has]
    · rw [Wd.has,s.kid_has h]; rfl
  | .sm s _ _, h => s.kid_has h
  | .cat a b, h => by
    rw [Wd.has]
    rcases List.mem_append.mp h with h|h
    · rw [a.kid_has h]; rfl
    · rw [b.kid_has h,Bool.or_true]
  | .cap _ a, h => a.kid_has h
  | .inn _ a, h => a.kid_has h
  | .ptr _ a b, h => by
    rw [Wd.has]
    rcases List.mem_append.mp h with h|h
    · rw [a.kid_has h]; rfl
    · rw [b.kid_has h,Bool.or_true]
  | .ovr _ a _ _, h => a.kid_has h
  | .nst _ a b c, h => by
    rw [Wd.has]
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · rw [a.kid_has h]; rfl
      · rw [b.kid_has h,Bool.or_true]; rfl
    · rw [c.kid_has h,Bool.or_true]
  | .hi _ w _, h => w.kid_has h
  | .mk _ w _ _, h => w.kid_has h

/-- The trees in the list are the ones that the test `g` describes. -/
def KidsOk (g : Rdr) (l : List Tr) : Prop := ∀ X ∈ l, ∃ E, X.desc = some E ∧ g.tp X.rows = some E

theorem KidsOk.app {l l' : List Tr} (h : KidsOk g l) (h' : KidsOk g l') : KidsOk g (l ++ l') := fun X m =>
  (List.mem_append.mp m).elim (h X) (h' X)

/-- The step of a key. -/
def keyW (G : Got g) (hj : 4 < j) (e : keyG g j T = some k) : {s : Sp // s.key = some k ∧ T = s.step j ∧ KidsOk g s.kids} :=
  let ⟨s,hs,h⟩ := bindE e
  have t := ((stepOf_iff hj).mp hs).2
  match s, t, h with
  | none, t, h => ⟨.eps,by rw [Sp.key]; exact h,by rw [Sp.step]; exact t,fun _ m => absurd m List.not_mem_nil⟩
  | some (i,P,Q), t, h =>
    let ⟨u,hu,h⟩ := bindE (x:=(g.tp P).bind asExpr) (f:=fun u => ((g.tp Q).bind asExpr).map fun v => some (i,u,v)) h
    let ⟨v,hv,e⟩ := mapE h
    let ⟨E,hE,hu'⟩ := bindE hu
    let ⟨F,hF,hv'⟩ := bindE hv
    let ⟨p,rp,dp⟩ := G.tp _ _ hE
    let ⟨q,rq,dq⟩ := G.tp _ _ hF
    ⟨.ins i p q,by rw [Sp.key,dp,dq,Option.bind_some,hu',Option.bind_some,Option.bind_some,hv',← e]; rfl,
      by rw [Sp.step,rp,rq]; exact t,fun X m => by
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨E,dp,by rw [rp]; exact hE⟩
        · rw [List.mem_singleton.mp m]; exact ⟨F,dq,by rw [rq]; exact hF⟩⟩

/-! ## Closed words -/

/-- Products of small blocks, with the fuel. -/
inductive SmlD : Pat → NONote → Type
  | one {X : Pat} {f : NONote} (n : ℕ) (h : smallG n X = some f) (ne : f ≠ 0) : SmlD X f
  | mul {X Y : Pat} {f g : NONote} (n : ℕ) (h : smallG n X = some f) (ne : f ≠ 0) (t : SmlD Y g) : SmlD (product X Y) (f+g)
theorem SmlD.sml (s : SmlD X f) : Sml X f := by
  induction s with
  | one n h ne => exact .one h ne
  | mul n h ne _ ih => exact .mul h ne ih

def nzW {S : Pat → Option NONote} (hS : ∀ X f, S X = some f → {n // smallG n X = some f}) (e : nzS S X = some f) :
    {n // smallG n X = some f ∧ f ≠ 0} :=
  let ⟨f',h,e⟩ := bindE e
  if q : f' = 0 then absurd e (by rw [if_pos q]; simp) else
    have r : f' = f := by rw [if_neg q] at e; exact Option.some.inj e
    ⟨(hS _ _ h).1,by rw [← r]; exact (hS _ _ h).2,by rw [← r]; exact q⟩

def sxW {S : Pat → Option NONote} (hS : ∀ X f, S X = some f → {n // smallG n X = some f}) : (n : ℕ) → (X : Pat) → (f : NONote) →
    sxF S n X = some f → SmlD X f
  | 0, _, _, e => nomatch e
  | n+1, X, f, e => match orS e with
    | .inl e => .one (nzW hS e).1 (nzW hS e).2.1 (nzW hS e).2.2
    | .inr e =>
      let ⟨i,_,e⟩ := fsE _ e.2
      if q : BCut X i then
        have e2 : ((nzS S (X.take i)).bind fun f => (sxF S n (unlift i (X.drop i))).map fun g => f+g) = some f := by rw [if_pos q] at e; exact e
        let ⟨f1,h1,e⟩ := bindE e2
        let ⟨f2,h2,e⟩ := mapE e
        let ⟨m,h,ne⟩ := nzW hS h1
        let r := SmlD.mul m h ne (sxW hS n _ _ h2)
        cast (by rw [cut_prod q,e]) r
      else absurd e (by rw [if_neg q]; simp)

/-- The cuts of a word under rows to its start, with their places. -/
structure CapW (a e : Wd) (j : ℕ) where
  dep : ∀ p o t, a.dep p true = some t → {p' // e.dep p' o = some (if o = true then t else t+1) ∧ e.mkpos p' j = a.mkpos p j}
  new : ∀ p t, a.dep p true = some t → {p' // e.dS p' = some (t,0) ∧ e.mkpos p' j = a.mkpos p j}
  old : ∀ p t, a.dS p = some t → {p' // e.dS p' = some t ∧ e.mkpos p' j = a.mkpos p j}

/-- A closed word over `a`. -/
structure ClW (D : Desc) (a : Wd) (m : SKey) (d : Cnf) (X : Pat) (j : ℕ) where
  e : Wd
  cl : Closed D a e m d X j
  kd : e.kids = a.kids

def capsW {s : Sp} (hj : 4 < j) (sk : s.key = some k') {a : Wd} (ha : a.inc D k' = some c) (ne : c ≠ []) :
    (n : ℕ) → (r : ClW D a k' ((fun c => cnfMulPow c nOne)^[n+1] c) (capsP (n+1)) j) × CapW a r.e j
  | 0 => ⟨⟨.cap s a,closed_cap hj sk ha ne,rfl⟩,fun p o t h => ⟨.c::p,dep_cap o h,by rw [Wd.mkpos]⟩,
      fun p t h => ⟨.c::p,Wd.dS_cap.mpr (.inl ⟨h,rfl⟩),by rw [Wd.mkpos]⟩,
      fun p t h => ⟨.c::p,Wd.dS_cap.mpr (.inr h),by rw [Wd.mkpos]⟩⟩
  | n+1 =>
    let ⟨⟨e,h,kd⟩,q⟩ := capsW hj sk ha ne n
    ⟨⟨.cap s e,by
        rw [← capsP_mul,Function.iterate_succ_apply']
        exact h.trans hj (closed_cap hj sk (by rw [h.inc,absorbS_same (s.jumps sk).1]) (digit_ne (iter_digit ne n))),kd⟩,
      fun p o t h => let ⟨p',a',b'⟩ := q.dep p true t h
        ⟨.c::p',dep_cap o a',by rw [Wd.mkpos]; exact b'⟩,
      fun p t h => let ⟨p',a',b'⟩ := q.dep p true t h
        ⟨.c::p',Wd.dS_cap.mpr (.inl ⟨a',rfl⟩),by rw [Wd.mkpos]; exact b'⟩,
      fun p t h => let ⟨p',a',b'⟩ := q.old p t h
        ⟨.c::p',Wd.dS_cap.mpr (.inr a'),by rw [Wd.mkpos]; exact b'⟩⟩

def smlW {s : Sp} (sk : s.key = some k') (hj : 4 < j) : {X : Pat} → {f : NONote} → SmlD X f → (a : Wd) → (c : Cnf) → a.inc D k' = some c →
    c ≠ [] → ClW D a k' (cnfMulPow c f) X j
  | X, _, .one n hs f0, a, _, ha, ne => ⟨.ovr s a X n,closed_ovr sk ha ne hs f0,rfl⟩
  | _, _, .mul (X:=X) n hs f0 t, a, _, ha, ne =>
    have p := closed_ovr (j:=j) sk ha ne hs f0
    let ⟨e,q,kd⟩ := smlW sk hj t (.ovr s a X n) _ (by rw [p.inc,absorbS_same (s.jumps sk).1]) (digit_ne (mul_digit f0 ne))
    ⟨e,by rw [← mulPow_mulPow ne f0 t.sml.ne.2]; exact p.trans hj q,kd⟩

def clMW (hS : ∀ X f, g.sm X = some f → {n // smallG n X = some f}) {s : Sp} (hj : 4 < j) (sk : s.key = some k') {a : Wd}
    (ha : a.inc D k' = some c) (h : clM g.sm X c = some d) : (r : ClW D a k' d X j) × (X = capsP X.length → CapW a r.e j) :=
  if p : c.isEmpty = true ∨ X = [] then absurd h (by rw [clM,if_pos p]; simp) else
  have ne : c ≠ [] := fun e => p (.inl (by rw [e]; rfl))
  if q : X = capsP X.length then
    let ⟨⟨e,r,kd⟩,t⟩ := capsW hj sk ha ne (X.length-1)
    have l : X.length-1+1 = X.length := Nat.succ_pred_eq_of_pos (List.length_pos_iff.mpr fun e => p (.inr e))
    ⟨⟨e,by
      rw [clM,if_neg p,if_pos q] at h
      rw [l,← q] at r; rw [← Option.some.inj h]; exact r,kd⟩,fun _ => t⟩
  else
    have h2 : (sx g.sm X).map (cnfMulPow c) = some d := by rw [clM,if_neg p,if_neg q] at h; exact h
    let ⟨f,hf,e1⟩ := mapE h2
    let r := smlW sk hj (sxW hS _ _ _ hf) a c ha ne
    ⟨⟨r.e,by rw [← e1]; exact r.cl,r.kd⟩,fun q' => absurd q' q⟩

theorem kid_parts {s : Sp} (h : s.key = some k) : ∀ x ∈ Co.kx (some k), ∃ X ∈ s.kids, X.desc.bind asExpr = some x := by
  intro x m
  cases s with
  | eps => rw [Sp.key] at h; obtain rfl := Option.some.inj h; exact absurd m List.not_mem_nil
  | ins i p q =>
    rw [Sp.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨p,by simp [Sp.kids],hu⟩
    · rw [List.mem_singleton.mp m]; exact ⟨q,by simp [Sp.kids],hv⟩

def catE {n : ℕ} : (w : Wd) → n+1 ≤ w.wide → {p : Wd × Wd // w = .cat p.1 p.2}
  | .cat a b, _ => ⟨(a,b),rfl⟩
  | .one _, h => absurd h (by simp [Wd.wide])
  | .put _ _, h => absurd h (by simp [Wd.wide])
  | .sm _ _ _, h => absurd h (by simp [Wd.wide])
  | .cap _ _, h => absurd h (by simp [Wd.wide])
  | .inn _ _, h => absurd h (by simp [Wd.wide])
  | .ptr _ _ _, h => absurd h (by simp [Wd.wide])
  | .ovr _ _ _ _, h => absurd h (by simp [Wd.wide])
  | .nst _ _ _ _, h => absurd h (by simp [Wd.wide])
  | .hi _ _ _, h => absurd h (by simp [Wd.wide])
  | .mk _ _ _ _, h => absurd h (by simp [Wd.wide])

namespace Co

/-- **A word for the form `C`**, with its cuts and with its steps. -/
structure Wrd (g : Rdr) (D : Desc) (C : Co) (j : ℕ) (k : SKey) (c : Cnf) where
  e : Wd
  den : e.den j = C.den j
  inc : e.inc D k = some c
  kd : KidsOk g e.kids
  has : ∀ x ∈ prt (keyG g) (letG g) C j, ∃ X ∈ e.kids, X.desc.bind asExpr = some x
  fin : lastK (keyG g) C j = some k → e.fin k = true
  shut : shC (letG g) C j = true → e.shut = true
  dep : ∀ o x d, dpC o C j x = some d → {p // e.dep p o = some d ∧ e.mkpos p j = x}
  dS : ∀ x t, ds (keyG g) (letG g) D C j x = some t → {p // e.dS p = some t ∧ e.mkpos p j = x}
  tp : ∀ m, top (keyG g) C j = some m → {s : Sp // s.key = some m}
  la : ∀ m, lastK (keyG g) C j = some m → {s : Sp // s.key = some m}

/-- Nested closings, with the largest step. -/
structure NestW (g : Rdr) (D : Desc) (C : Co) (j x : ℕ) (k : SKey) (t : Cnf × ℕ) where
  w : Wd
  inc : w.inc D k = some t.1
  kd : KidsOk g w.kids
  has : ∀ x ∈ prt (keyG g) (letG g) C j, ∃ X ∈ w.kids, X.desc.bind asExpr = some x
  sh : if C.isCat = true then t.2+1 ≤ w.wide ∧ ∀ s, (hiT s t.2 w).den j = C.den j ∧ (hiT s t.2 w).mkpos (hiE t.2) j = x
    else ∃ m, t.2 = m+1 ∧ m+1 ≤ w.wide ∧ ∀ s, (hiW s m w).den j = C.den j ∧ (hiW s m w).mkpos (hiD m) j = x
  tp : ∀ m, top (keyG g) C j = some m → {s : Sp // s.key = some m}

/-- A closed word over a word for `a`. -/
def ovW {a : Co} (ha : a.asSt = none) (W : Wrd g D a j k' c) (ht : top (keyG g) a j = some k') (C : ClW D W.e k' d X j)
    (q : X = capsP X.length → CapW W.e C.e j) (h : absorbS D k k' d = some c') : Wrd g D (.ov a X) j k c' where
  e := C.e
  den := by rw [C.cl.den,W.den,den]
  inc := by rw [C.cl.inc,h]
  kd := by rw [C.kd]; exact W.kd
  has := fun x m => by
    rw [prt,if_pos ha,List.append_nil] at m
    rw [C.kd]; exact W.has x m
  fin := fun r => by
    rw [lastK,ht] at r
    obtain rfl := Option.some.inj r
    exact C.cl.fin
  shut := fun _ => C.cl.shut
  dep := fun o x d r => if z : X = capsP X.length then
      have r1 : ((dpC true a j x).map fun d => if o = true then d else d+1) = some d := by rw [dpC,if_pos z] at r; exact r
      let ⟨t,ht,e1⟩ := mapE r1
      let ⟨p,a1,b1⟩ := W.dep _ _ _ ht
      let ⟨p',a2,b2⟩ := (q z).dep p o t a1
      ⟨p',by rw [a2,e1],b2.trans b1⟩
    else absurd r (by rw [dpC,if_neg z]; simp)
  dS := fun x t r => if z : X = capsP X.length then
      match ht : dpC true a j x with
      | some t' =>
        have r1 : some (t',0) = some t := by rw [ds,if_pos z,ht] at r; exact r
        let ⟨p,a1,b1⟩ := W.dep _ _ _ ht
        let ⟨p',a2,b2⟩ := (q z).new p _ a1
        ⟨p',by rw [a2,r1],b2.trans b1⟩
      | none =>
        have r1 : ds (keyG g) (letG g) D a j x = some t := by rw [ds,if_pos z,ht] at r; exact r
        let ⟨p,a1,b1⟩ := W.dS _ _ r1
        let ⟨p',a2,b2⟩ := (q z).old p _ a1
        ⟨p',a2,b2.trans b1⟩
    else absurd r (by rw [ds,if_neg z]; simp)
  tp := fun m r => W.tp m r
  la := fun m r => W.tp m r

/-- The word of a step with a letter, from its rows. -/
def letCl {s : Sp} (sk : s.key = some k') (hk : keyG g j T = some k') (hl : (letG g).dig X = some d) (h : absorbS D k k' d = some c)
    (e : Wd) (hd : e.den j = T ++ relabel (j-3) (j-4+T.length) X) (hi : e.inc D k = absorbS D k k' d) (hf : e.fin k' = true)
    (hu : shC (letG g) (.ov (.st T) X) j = true → e.shut = true) (kd : KidsOk g e.kids) (hs : ∀ Y ∈ s.kids, Y ∈ e.kids)
    (hx : ∀ x ∈ dx (some d), ∃ X ∈ e.kids, X.desc.bind asExpr = some x) : Wrd g D (.ov (.st T) X) j k c where
  e := e
  den := by rw [hd,den,den]
  inc := by rw [hi,h]
  kd := kd
  has := fun x m => by
    rw [prt,prt,hk,if_neg (by simp [asSt]),hl] at m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨Y,y,z⟩ := kid_parts sk x m; exact ⟨Y,hs _ y,z⟩
    · exact hx x m
  fin := fun r => by rw [lastK,top,hk] at r; obtain rfl := Option.some.inj r; exact hf
  shut := hu
  dep := fun o x d r => absurd r (by simp [dpC])
  dS := fun x t r => absurd r (by simp [ds,dpC])
  tp := fun m r => ⟨s,by rw [top,top,hk] at r; rw [sk]; exact r⟩
  la := fun m r => ⟨s,by rw [lastK,top,hk] at r; rw [sk]; exact r⟩

/-- A step with a letter. -/
def letW (G : Got g) (hj : 4 < j) (hk : keyG g j T = some k') (hl : (letG g).dig X = some d) (h : absorbS D k k' d = some c) :
    Wrd g D (.ov (.st T) X) j k c :=
  let ⟨s,sk,ts,ks⟩ := keyW G hj hk
  have g1 := (s.jumps sk).1
  have hS := G.snd.1
  match orS (show (clM g.sm X [(none,0)]).orElse _ = some d from hl) with
  | .inl q =>
    let r := (clMW G.sm (D:=D) hj sk (a:=.one s) (by rw [Wd.inc,sk,Option.bind_some,absorbS_same g1]) q).1
    letCl sk hk hl h r.e (by rw [r.cl.den,Wd.den,ts]) (r.cl.inc k) r.cl.fin (fun _ => r.cl.shut) (by rw [r.kd]; exact ks)
      (fun Y y => by rw [r.kd]; exact y) fun x m => by rw [dx_digit (clM_digit hS q).2.2] at m; exact absurd m List.not_mem_nil
  | .inr ⟨_,q⟩ =>
    let ⟨i,_,q⟩ := fsE _ q
    let ⟨w,hw,q⟩ := bindE q
    let ⟨E,hE,ax⟩ := bindE hw
    let ⟨Y,rY,dY⟩ := G.tp _ _ hE
    have aY : Y.desc.bind asExpr = some w := by rw [dY]; exact ax
    have kY : KidsOk g (Wd.put s Y).kids := fun Z m => by
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨E,dY,by rw [rY]; exact hE⟩
      · exact ks Z m
    if p : i = X.length then
      have e1 : d = [(some w,0)] := by rw [if_pos p] at q; exact (Option.some.inj q).symm
      have e2 : Y.rows = X := by rw [rY,p,List.take_length]
      letCl sk hk hl h (.put s Y) (by rw [Wd.den,Product.placed,← ts,e2])
        (by rw [Wd.inc,sk,Option.bind_some,aY,Option.bind_some,e1]) (by rw [Wd.fin,key_fin sk,sameS_refl g1])
        (fun r => by rw [sh_digit rfl (by rw [hl,e1])] at r; cases r) kY (fun Z z => List.mem_cons_of_mem _ z)
        fun x m => ⟨Y,List.mem_cons_self,by rw [e1] at m; rw [List.mem_singleton.mp m]; exact aY⟩
    else if p' : BCut X i then
      have q1 : clM g.sm (unlift i (X.drop i)) [(some w,0)] = some d := by rw [if_neg p,if_pos p'] at q; exact q
      let r := (clMW G.sm (D:=D) hj sk (a:=.put s Y) (by rw [Wd.inc,sk,Option.bind_some,aY,Option.bind_some,absorbS_same g1]) q1).1
      letCl sk hk hl h r.e (by
          rw [r.cl.den,Wd.den,Product.placed,← cut_prod p',relabel_product (by omega) _ _ _ (by rw [ts]; exact s.pos j),
            List.append_assoc,List.length_append,relabel_length,ts,rY,cut_prod p']) (r.cl.inc k) r.cl.fin (fun _ => r.cl.shut) (by rw [r.kd]; exact kY)
        (fun Z z => by rw [r.kd]; exact List.mem_cons_of_mem _ z) fun x m => ⟨Y,by rw [r.kd]; exact List.mem_cons_self,by
          rw [dx_digit (clM_digit hS q1).2.2] at m; rw [List.mem_singleton.mp m]; exact aY⟩
    else absurd q (by rw [if_neg p,if_neg p']; simp)

theorem kid_cat {a b : Co} {l l' : List Tr} (h : ∀ x ∈ prt (keyG g) (letG g) a j, ∃ X ∈ l, X.desc.bind asExpr = some x)
    (h' : ∀ x ∈ prt (keyG g) (letG g) b (j+(a.den j).length), ∃ X ∈ l', X.desc.bind asExpr = some x) :
    ∀ x ∈ prt (keyG g) (letG g) (.cat a b) j, ∃ X ∈ l ++ l', X.desc.bind asExpr = some x := by
  intro x m
  rw [prt] at m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨X,y,z⟩ := h x m; exact ⟨X,List.mem_append_left _ y,z⟩
  · obtain ⟨X,y,z⟩ := h' x m; exact ⟨X,List.mem_append_right _ y,z⟩

/-- The largest step of two words. -/
def topCat {a b : Co} (A : ∀ m, top (keyG g) a j = some m → {s : Sp // s.key = some m})
    (B : ∀ m, top (keyG g) b (j+(a.den j).length) = some m → {s : Sp // s.key = some m}) (m : SKey)
    (h : top (keyG g) (.cat a b) j = some m) : {s : Sp // s.key = some m} :=
  have h1 : ((top (keyG g) a j).bind fun x => (top (keyG g) b (j+(a.den j).length)).map (maxK x)) = some m := by rw [top] at h; exact h
  let ⟨x,hx,h⟩ := bindE h1
  let ⟨y,hy,e⟩ := mapE h
  if q : skeyLt x y = true then ⟨(B y hy).1,by rw [(B y hy).2,← e,maxK,if_pos q]⟩
  else ⟨(A x hx).1,by rw [(A x hx).2,← e,maxK,if_neg q]⟩

/-- A marked cut. -/
def regW {a : Co} {v : ℕ} {t : ℕ × ℕ} {y : Cnf} (W : Wrd g D a j k' y) (hm : top (keyG g) a j = some k')
    (hy : am (keyG g) (letG g) D a j k' = some y) (ht : ds (keyG g) (letG g) D a j x = some t) (ne : y.isEmpty ≠ true)
    (hd : cnfMulPow y (rpN t.1 (t.2+v)) = d) (h : absorbS D k k' d = some c) : Wrd g D (.mk a x v) j k c :=
  let ⟨s,ms⟩ := W.tp k' hm
  let ⟨p,a1,b1⟩ := W.dS _ _ ht
  { e := .mk s W.e p v
    den := by rw [Wd.mk_den a1,W.den,b1,den]
    inc := by rw [Wd.inc,a1,Option.bind_some,ms,Option.bind_some,W.inc,Option.bind_some,if_neg ne,hd]; exact h
    kd := W.kd
    has := fun x m => W.has x m
    fin := fun r => by rw [lastK,hm] at r; obtain rfl := Option.some.inj r; rw [Wd.fin,key_fin ms,sameS_refl (s.jumps ms).1]
    shut := fun _ => rfl
    dep := fun o x d r => absurd r (by simp [dpC])
    dS := fun x' t' r => ⟨[.s],by
      rw [ds] at r
      split_ifs at r with q
      subst q
      rw [hm,Option.bind_some,hy,Option.bind_some,if_neg ne,ht] at r
      obtain rfl := Option.some.inj r
      exact ⟨by rw [Wd.dS,a1]; rfl,by rw [Wd.mkpos]; exact b1⟩⟩
    tp := fun m r => W.tp m r
    la := fun m r => W.tp m r }

mutual
/-- **The word of a computed amount.** -/
def amW (G : Got g) (ok : D.Ok) : (C : Co) → {j : ℕ} → {k : SKey} → {c : Cnf} → 4 < j → (∃ s : Sp, s.key = some k) →
    am (keyG g) (letG g) D C j k = some c → Wrd g D C j k c
  | .st T, j, k, c, hj, _, h => by
    rw [am] at h
    obtain ⟨m,hm,h1⟩ := bindE h
    obtain ⟨s,sk,ts,ks⟩ := keyW G hj hm
    exact { e := .one s
            den := by rw [Wd.den,den,ts]
            inc := by rw [Wd.inc,sk,Option.bind_some]; exact h1
            kd := ks
            has := fun x m => by rw [prt,hm] at m; exact kid_parts sk x m
            fin := fun r => by rw [lastK,top,hm] at r; obtain rfl := Option.some.inj r; rw [Wd.fin,key_fin sk,sameS_refl (s.jumps sk).1]
            shut := fun r => by cases r
            dep := fun o x d r => absurd r (by simp [dpC])
            dS := fun x t r => absurd r (by simp [ds])
            tp := fun m' r => ⟨s,by rw [top,hm] at r; rw [sk]; exact r⟩
            la := fun m' r => ⟨s,by rw [lastK,top,hm] at r; rw [sk]; exact r⟩ }
  | .cat a b, j, k, c, hj, sk, h => by
    rw [am] at h
    obtain ⟨x,hx,h⟩ := bindE h
    obtain ⟨y,hy,e1⟩ := mapE h
    have A := amW G ok a hj sk hx
    have B := amW G ok b (by omega) sk hy
    exact { e := .cat A.e B.e
            den := by rw [Wd.den,two,A.den,B.den,den]
            inc := by rw [Wd.inc,A.inc,Option.bind_some,B.inc,← e1]; rfl
            kd := A.kd.app B.kd
            has := kid_cat A.has B.has
            fin := fun r => by rw [Wd.fin]; exact B.fin r
            shut := fun r => by cases r
            dep := fun o x d r =>
              if p : x < j+(a.den j).length then
                let ⟨p,a1,b1⟩ := A.dep o x d (by rw [dpC,if_pos p] at r; exact r)
                ⟨.l::p,by rw [Wd.dep]; exact a1,by rw [Wd.mkpos]; exact b1⟩
              else if q : x = j+(a.den j).length then
                ⟨[],by rw [dpC,if_neg p,if_pos q] at r; rw [Wd.dep]; exact r,by rw [Wd.mkpos,A.den,q]⟩
              else
                let ⟨p,a1,b1⟩ := B.dep false x d (by rw [dpC,if_neg p,if_neg q] at r; exact r)
                ⟨.r::p,by rw [Wd.dep]; exact a1,by rw [Wd.mkpos,A.den]; exact b1⟩
            dS := fun x t r =>
              if p : x < j+(a.den j).length then
                let ⟨p,a1,b1⟩ := A.dS x t (by rw [ds,if_pos p] at r; exact r)
                ⟨.l::p,by rw [Wd.dS]; exact a1,by rw [Wd.mkpos]; exact b1⟩
              else absurd r (by rw [ds,if_neg p]; simp)
            tp := topCat A.tp B.tp
            la := fun m r => B.la m r }
  | .ov a X, j, k, c, hj, sk, h => by
    cases hT : a.asSt with
    | some T =>
      obtain rfl := asSt_some hT
      rw [am] at h
      dsimp only [asSt] at h
      obtain ⟨m,hm,h⟩ := bindE h
      obtain ⟨d,hd,h⟩ := bindE h
      exact letW G hj hm hd h
    | none =>
      rw [am,hT] at h
      dsimp only at h
      obtain ⟨m,hm,h⟩ := bindE h
      obtain ⟨x,hx,h⟩ := bindE h
      obtain ⟨d,hd,h⟩ := bindE h
      have A := amW G ok a hj (top_step G.snd a hj hm) hx
      have R := clMW G.sm (D:=D) hj (A.tp m hm).2 A.inc hd
      exact ovW hT A hm R.1 R.2 h
  | .mk a x v, j, k, c, hj, sk, h => by
    rw [am] at h
    obtain ⟨m,hm,h⟩ := bindE h
    obtain ⟨d,hd,h⟩ := bindE h
    have mk := top_step G.snd a hj hm
    rcases orS hd with q|⟨rg,q⟩
    · obtain ⟨t,ht,q⟩ := bindE q
      obtain ⟨y,hy,q⟩ := bindE q
      by_cases ne : y.isEmpty = true
      · exact absurd q (by rw [if_pos ne]; simp)
      · rw [if_neg ne] at q
        exact regW (amW G ok a hj mk hy) hm hy ht ne (Option.some.inj q) h
    · by_cases hv : v = 0 ∧ a.isCat = false
      swap
      · exact absurd q (by rw [if_neg hv]; simp)
      rw [if_pos hv] at q
      obtain ⟨⟨t1,t2⟩,ht,q⟩ := bindE q
      have N := flW G ok a hj mk ht
      obtain ⟨s,ms⟩ := N.tp m hm
      have fn : ∀ e : Wd, e.fin m = true → lastK (keyG g) (.mk a x v) j = some k → e.fin k = true := by
        intro e he r
        rw [lastK,hm] at r; obtain rfl := Option.some.inj r; exact he
      have dn : ∀ x' t', ds (keyG g) (letG g) D (.mk a x v) j x' = some t' → False := by
        intro x' t' r
        rw [ds] at r
        split_ifs at r with q
        subst q
        rw [hm,Option.bind_some] at r
        obtain ⟨y,hy,r1⟩ := Option.bind_eq_some_iff.mp r
        split at r1
        · cases r1
        next ne' =>
        obtain ⟨t',ht',_⟩ := Option.map_eq_some_iff.mp r1
        rw [ht',Option.bind_some,hy,Option.bind_some,if_neg ne'] at rg
        cases rg
      have g1 := (s.jumps ms).1
      have hc := hv.2
      have hw := N.inc
      have sh := N.sh
      rw [if_neg (by rw [hc]; decide)] at sh
      cases t2 with
      | zero => exact absurd q (by simp)
      | succ n =>
      dsimp only at q hw sh
      by_cases ne : t1.isEmpty = true
      · exact absurd q (by rw [if_pos ne]; simp)
      rw [if_neg ne] at q
      have eq := Option.some.inj q
      have sh1 : n+1 ≤ N.w.wide ∧ (hiW s n N.w).den j = a.den j ∧ (hiW s n N.w).mkpos (hiD n) j = x := by
        obtain ⟨n',en,lw,N'⟩ := sh
        obtain rfl : n = n' := by omega
        exact ⟨lw,N' s⟩
      cases n with
      | zero =>
        obtain ⟨⟨p,r⟩,ew⟩ := catE N.w sh1.1
        dsimp only at ew
        exact { e := .ptr s p r
                den := by
                  obtain ⟨_,N1,N2⟩ := sh1
                  rw [ew] at N1 N2
                  have r' := rep_ptr s p r j
                  have e1 : (Wd.ptr s p r).den j = (Wd.mk s (.cap s (.cat p r)) [.c] 0).den j := by
                    rw [r']; simp only [Wd.den,ptrStep,capStep,Calc.two,List.length_append,List.length_singleton,Nat.add_assoc]
                  rw [e1,Wd.mk_den (m:=(0,0)) (by simp [Wd.dS,Wd.dep]),den,hv.1]
                  change (hiW s 0 (.cat p r)).den j ++ rowsTo ((hiW s 0 (.cat p r)).mkpos (hiD 0) j) (j+((hiW s 0 (.cat p r)).den j).length) (0+1) = _
                  rw [N1,N2]
                inc := by
                  rw [ew,Wd.inc] at hw
                  obtain ⟨y,hy,hw⟩ := Option.bind_eq_some_iff.mp hw
                  obtain ⟨z,hz,hw⟩ := Option.map_eq_some_iff.mp hw
                  rw [Wd.inc,ms,Option.bind_some,hy,Option.bind_some,hz,Option.bind_some,hw,if_neg ne,← rpN_zero,eq]; exact h
                kd := by have := N.kd; rw [ew] at this; exact this
                has := fun x m => by have := N.has x m; rw [ew] at this; exact this
                fin := fn _ (by rw [Wd.fin,key_fin ms,sameS_refl g1])
                shut := fun _ => rfl
                dep := fun o x d r => absurd r (by simp [dpC])
                dS := fun x' t' r => (dn _ _ r).elim
                tp := fun m' r => N.tp m' r
                la := fun m' r => N.tp m' r }
      | succ n =>
        exact { e := .hi s N.w n
                den := by rw [Wd.den,if_pos sh1.1,← high_mk s N.w n j sh1.1,Wd.mk_den (hiW_dS s sh1.1),sh1.2.1,sh1.2.2,den,hv.1]
                inc := by
                  rw [Wd.inc,ms,Option.bind_some,hw,Option.bind_some,if_neg (not_or.mpr ⟨ne,not_not.mpr sh1.1⟩),← rpN_tow,eq]; exact h
                kd := N.kd
                has := fun x m => N.has x m
                fin := fn _ (by rw [Wd.fin,key_fin ms,sameS_refl g1])
                shut := fun _ => rfl
                dep := fun o x d r => absurd r (by simp [dpC])
                dS := fun x' t' r => (dn _ _ r).elim
                tp := fun m' r => N.tp m' r
                la := fun m' r => N.tp m' r }
def flW (G : Got g) (ok : D.Ok) : (C : Co) → {j x : ℕ} → {k : SKey} → {t : Cnf × ℕ} → 4 < j → (∃ s : Sp, s.key = some k) →
    fl (keyG g) (letG g) D C j x k = some t → NestW g D C j x k t
  | .st _, _, _, _, _, _, _, h => absurd h (by simp [fl])
  | .mk _ _ _, _, _, _, _, _, _, h => absurd h (by simp [fl])
  | .ov a X, j, x, k, t, hj, sk, h => by
    rw [fl] at h
    by_cases q : X = capsP 1 ∧ a.isCat = true
    swap
    · exact absurd h (by rw [if_neg q]; simp)
    rw [if_pos q] at h
    obtain ⟨t',ht,e1⟩ := mapE h
    have N := flW G ok a hj sk ht
    exact { w := N.w
            inc := by rw [← e1]; exact N.inc
            kd := N.kd
            has := fun x m => by
              have hT : ¬ a.asSt = none → False := fun h => by have hc := q.2; cases a <;> simp [isCat,asSt] at hc h
              rw [prt,if_pos (not_not.mp hT),List.append_nil] at m; exact N.has x m
            sh := by
              obtain ⟨rfl,hc⟩ := q
              have N' := N.sh
              rw [if_pos hc] at N'
              rw [if_neg (by simp [isCat]),← e1]
              refine ⟨t'.2,rfl,N'.1,fun s => ?_⟩
              obtain ⟨N1,N2⟩ := N'.2 s
              rw [hiW_T,hiD_E,Wd.den,capStep,Wd.mkpos,N1,N2,den]
              refine ⟨?_,rfl⟩
              rw [show capsP 1 = c34 from rfl,cap_c34 hj (by rw [← N1]; exact (hiT s t'.2 N.w).pos j)]
            tp := fun m r => N.tp m r }
  | .cat a b, j, x, k, t, hj, sk, h => by
    rw [fl] at h
    obtain ⟨c,hc,h⟩ := bindE h
    have A := amW G ok a hj sk hc
    by_cases q : x = j+(a.den j).length
    · rw [if_pos q] at h
      obtain ⟨d,hd,e1⟩ := mapE h
      have B := amW G ok b (by omega) sk hd
      exact { w := .cat A.e B.e
              inc := by rw [Wd.inc,A.inc,Option.bind_some,B.inc,← e1]; rfl
              kd := A.kd.app B.kd
              has := kid_cat A.has B.has
              sh := by
                rw [if_pos (show (Co.cat a b).isCat = true from rfl),← e1]
                exact ⟨by simp [Wd.wide],fun s => ⟨by rw [hiT,Wd.den,two,A.den,B.den,den]; simp,by rw [hiT,hiE,Wd.mkpos,A.den,q]; simp⟩⟩
              tp := topCat A.tp B.tp }
    · rw [if_neg q] at h
      obtain ⟨t',ht,e1⟩ := mapE h
      have N := flW G ok b (by omega) sk ht
      by_cases bc : b.isCat = true
      · have sh := N.sh
        rw [if_pos bc] at sh
        obtain ⟨⟨p,r⟩,ew⟩ := catE N.w sh.1
        dsimp only at ew
        exact { w := .cat (.cat A.e p) r
                inc := by
                  obtain ⟨s0,ks⟩ := sk
                  obtain ⟨g1,j1⟩ := s0.jumps ks
                  have hw := N.inc
                  rw [ew] at hw
                  have G := fun (e : Wd) (c : Cnf) (h : e.inc D k = some c) => (e.spec ok g1 j1 le_rfl D.rank_eps h).good
                  rw [Wd.inc] at hw
                  obtain ⟨y,hy,hw⟩ := Option.bind_eq_some_iff.mp hw
                  obtain ⟨z,hz,hw⟩ := Option.map_eq_some_iff.mp hw
                  rw [Wd.inc,Wd.inc,A.inc,Option.bind_some,hy,Option.map_some,Option.bind_some,hz,Option.map_some,
                    add_assoc' (G _ _ A.inc) (G _ _ hy) (G _ _ hz),hw,← e1]
                kd := by
                  have := A.kd.app N.kd
                  rw [ew,show (Wd.cat p r).kids = p.kids ++ r.kids from rfl,← List.append_assoc] at this; exact this
                has := fun x m => by
                  have := kid_cat A.has N.has x m
                  rw [ew,show (Wd.cat p r).kids = p.kids ++ r.kids from rfl,← List.append_assoc] at this; exact this
                sh := by
                  rw [ew] at sh
                  rw [if_pos (show (Co.cat a b).isCat = true from rfl),← e1]
                  refine ⟨by have := sh.1; rw [Wd.wide] at this ⊢; exact this,fun s => ?_⟩
                  obtain ⟨N1,N2⟩ := sh.2 s
                  dsimp only at N1 N2 ⊢
                  have de : ∀ r' : Wd, (Wd.cat (.cat A.e p) r').den j = A.e.den j ++ (Wd.cat p r').den (j+(A.e.den j).length) := fun r' => by
                    simp only [Wd.den,Calc.two,List.append_assoc,List.length_append,Nat.add_assoc]
                  cases ho : t'.2 with
                  | zero =>
                    rw [ho] at N1 N2
                    rw [hiT_zero] at N1 N2 ⊢
                    rw [de,A.den,N1,den]
                    refine ⟨rfl,?_⟩
                    rw [hiE,Wd.mkpos] at N2 ⊢
                    rw [Wd.den,two,A.den,List.length_append,← Nat.add_assoc]; exact N2
                  | succ m =>
                    rw [ho] at N1 N2
                    rw [hiT] at N1 N2 ⊢
                    rw [de,A.den,N1,den]
                    refine ⟨rfl,?_⟩
                    rw [hiE,Wd.mkpos] at N2 ⊢
                    rw [Wd.den,two,A.den,List.length_append,← Nat.add_assoc]; exact N2
                tp := topCat A.tp N.tp }
      · exact { w := .cat A.e N.w
                inc := by rw [Wd.inc,A.inc,Option.bind_some,N.inc,← e1]; rfl
                kd := A.kd.app N.kd
                has := kid_cat A.has N.has
                sh := by
                  have sh := N.sh
                  rw [if_neg bc] at sh
                  obtain ⟨m,hm,lw,N'⟩ := sh
                  rw [if_pos (show (Co.cat a b).isCat = true from rfl),← e1]
                  dsimp only
                  rw [hm]
                  refine ⟨by rw [Wd.wide]; omega,fun s => ?_⟩
                  obtain ⟨N1,N2⟩ := N' s
                  rw [hiT,Wd.den,two,A.den,N1,den,hiE,Wd.mkpos,A.den,N2]
                  exact ⟨rfl,rfl⟩
                tp := topCat A.tp N.tp }
end

end Co

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
