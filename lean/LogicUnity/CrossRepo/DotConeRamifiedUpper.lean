import LogicUnity.CrossRepo.DotConeOwnerCompositionPending
import LogicUnity.CrossRepo.DotConeCompactRankEndpoint
import LogicUnity.CrossRepo.BOFixedPoint
import Mathlib.SetTheory.Ordinal.Rank


/-! Finite expression codes for the scope-changing part of the pending
dialogue. Good is a positive arithmetical shape at each fixed scope:
the guard in an ask clause uses only earlier stages. -/
namespace LogicUnity.CrossRepo.DotConeRamifiedRead
open Relation
open DotConeOwnerComposition

inductive Ex where
  | z
  | s (a : Ex)
  | lim (f : Ex)
  | ask (j : ℕ) (f : Ex)
  | num (n : ℕ)
  | app (f a : Ex)
  | iter (n : ℕ) (f x : Ex)
  | rd (r : ℕ) (d c t : Ex)
  | rdStep (r : ℕ) (d t : Ex)
  | rdFan (r : ℕ) (d c t u v : Ex)
  | rdRelay (r : ℕ) (d c f u v : Ex)
  | pointLim (k : ℕ) (f : Ex)
  | pointAsk (k j : ℕ) (f : Ex)
  | pointApp (f a : Ex)
  | iterFan (f x : Ex)
  | fold (k : ℕ) (atZero x t : Ex)
  | foldStep (k : ℕ) (atZero t : Ex)
  | foldRelay (k : ℕ) (atZero x f : Ex)
  | bin (k : ℕ) (atZero : Ex)
  | nodeZero (k : ℕ)
  | reqZero (k j : ℕ) (alg : Ex)
  | reqRelay (alg x : Ex)
  | seed (a : Ex)
  | mu (a : Ex)
  | higher (a : Ex)
  | singleton (r : ℕ) (baseI baseF baseB pushedI : Ex)
  deriving DecidableEq

local infixl:70 " ● " => Ex.app

inductive Step : Ex → Ex → Prop
  | left {f f' a} : Step f f' → Step (f ● a) (f' ● a)
  | iterZero {f x} : Step (.iter 0 f x) x
  | iterSucc {n f x} : Step (.iter (n+1) f x) (f ● .iter n f x)
  | readCtl {r d c t t' u v} : Step t t' →
      Step (.rd r d c t ● u ● v) (.rd r d c t' ● u ● v)
  | readZero {r d c u v} : Step (.rd r d c .z ● u ● v) (d ● c ● u ● v)
  | readSucc {r d c t u v} : Step (.rd r d c (.s t) ● u ● v)
      (.lim (.rdFan r d c t u v))
  | readLim {r d c f u v} : Step (.rd r d c (.lim f) ● u ● v)
      (.lim (.rdRelay r d c f u v))
  | readOld {r d c j f u v} : j < r → Step (.rd r d c (.ask j f) ● u ● v)
      (.ask j (.rdRelay r d c f u v))
  | readNew {r d c f u v} : Step (.rd r d c (.ask r f) ● u ● v)
      (.rd r d c (f ● v) ● u ● v)
  | readStep {r d t c} : Step (.rdStep r d t ● c) (.rd r d c t)
  | fan {r d c t u v n} : Step (.rdFan r d c t u v ● .num n)
      (.iter (2^n) (.rdStep r d t) c ● u ● v)
  | relay {r d c f u v x} : Step (.rdRelay r d c f u v ● x)
      (.rd r d c (f ● x) ● u ● v)

  | pointLim0 {f} : Step (.pointLim 0 f) (.lim f)
  | pointLimS {k f a} : Step (.pointLim (k+1) f ● a) (.pointLim k (.pointApp f a))
  | pointAsk0 {j f} : Step (.pointAsk 0 j f) (.ask j f)
  | pointAskS {k j f a} : Step (.pointAsk (k+1) j f ● a) (.pointAsk k j (.pointApp f a))
  | pointApp {f a x} : Step (.pointApp f a ● x) (f ● x ● a)
  | iterFan {f x n} : Step (.iterFan f x ● .num n) (.iter (2^n) f x)
  | foldCt {k b x t t'} : Step t t' → Step (.fold k b x t) (.fold k b x t')
  | foldZero {k b x} : Step (.fold k b x .z) (b ● x)
  | foldSucc {k b x t} : Step (.fold k b x (.s t)) (.pointLim k (.iterFan (.foldStep k b t) x))
  | foldLim {k b x f} : Step (.fold k b x (.lim f)) (.pointLim k (.foldRelay k b x f))
  | foldAsk {k b x j f} : Step (.fold k b x (.ask j f)) (.pointAsk k j (.foldRelay k b x f))
  | foldStep {k b t x} : Step (.foldStep k b t ● x) (.fold k b x t)
  | foldRelay {k b x f a} : Step (.foldRelay k b x f ● a) (.fold k b x (f ● a))
  | bin {k b x t} : Step (.bin k b ● x ● t) (.fold k b x t)
  | nodeZero0 {x} : Step (.nodeZero 0 ● x) (.s x)
  | nodeZeroS {k x y} : Step (.nodeZero (k+1) ● x ● y) (.pointLim k (.iterFan x y))
  | reqZero {k j A x} : Step (.reqZero k j A ● x) (.pointAsk k j (.reqRelay A x))
  | reqRelay {A x a} : Step (.reqRelay A x ● a) (A ● x ● a)
  | seed {A v} : Step (.seed A ● v) (A ● v ● v)
  | mu {A u v} : Step (.mu A ● u ● v) (A ● u ● v ● v)
  | higher {A c u v} : Step (.higher A ● c ● u ● v) (A ● c ● v ● u ● v)
  | singleton {r a b c d v} : Step (.singleton r a b c d ● v)
      (.rd r (.higher c) (.mu b) (d ● .z ● v) ● .seed a ● v)

abbrev Red := ReflTransGen Step
abbrev Stable (P : Ex → Prop) := ∀ ⦃a b⦄, Red a b → P b → P a

theorem redLeft {f f' : Ex} (h : Red f f') (a : Ex) : Red (f ● a) (f' ● a) :=
  h.lift (fun w=>w ● a) fun _ _=>Step.left

theorem redCtl {t t' : Ex} (h : Red t t') (r : ℕ) (d c u v : Ex) :
    Red (.rd r d c t ● u ● v) (.rd r d c t' ● u ● v) :=
  h.lift (fun t=>.rd r d c t ● u ● v) fun _ _=>Step.readCtl

inductive Good (scope : ℕ) (lower : ℕ → Ex → Prop) : Ex → Prop
  | z {e} : Red e .z → Good scope lower e
  | s {e t} : Red e (.s t) → Good scope lower t → Good scope lower e
  | lim {e f} : Red e (.lim f) → (∀ n, Good scope lower (f ● .num n)) →
      Good scope lower e
  | ask {e j f} : Red e (.ask j f) → j < scope →
      (∀ x, lower j x → Good scope lower (f ● x)) → Good scope lower e

theorem Good.stable {r L} : Stable (Good r L) := by
  intro a b p h
  cases h with
  | z q => exact .z (p.trans q)
  | s q g => exact .s (p.trans q) g
  | lim q g => exact .lim (p.trans q) g
  | ask q j g => exact .ask (p.trans q) j g

def stage (r : ℕ) (e : Ex) : Prop :=
  Good r (fun j p => if _h : j < r then stage j p else False) e
termination_by r

theorem stage_iff (r : ℕ) (e : Ex) :
    stage r e ↔ Good r (fun j p => if j < r then stage j p else False) e := by
  rw [stage]; rfl

theorem stage_stable (r : ℕ) : Stable (stage r) :=
  by
  intro a b p h
  exact (stage_iff _ _).2 (Good.stable p ((stage_iff _ _).1 h))

theorem stage_z (r : ℕ) : stage r .z := (stage_iff _ _).2 (.z .refl)
theorem stage_s {r p} (h : stage r p) : stage r (.s p) :=
  (stage_iff _ _).2 (.s .refl ((stage_iff _ _).1 h))
theorem stage_lim {r f} (h : ∀ n, stage r (f ● .num n)) : stage r (.lim f) :=
  (stage_iff _ _).2 (.lim .refl fun n=>(stage_iff _ _).1 (h n))
theorem stage_ask {r j f} (w : j<r) (h : ∀ x, stage j x → stage r (f ● x)) :
    stage r (.ask j f) := (stage_iff _ _).2
  (.ask .refl w fun x g=>(stage_iff _ _).1 (h x (by simpa only [if_pos w] using g)))

theorem weaken_stage {r e} (h : stage r e) : stage (r+1) e := by
  have g := (stage_iff _ _).1 h
  clear h
  induction g with
  | z z => exact stage_stable _ z (stage_z _)
  | s s _ ih => exact stage_stable _ s (stage_s ih)
  | lim l _ ih => exact stage_stable _ l (stage_lim ih)
  | ask a lt _ ih =>
    exact stage_stable _ a (stage_ask (lt.trans (Nat.lt_succ_self _))
      fun v hv=>ih v (by simpa only [if_pos lt] using hv))

def Arrow (P Q : Ex → Prop) (f : Ex) : Prop := ∀ x, P x → Q (f ● x)
def End (P : Ex → Prop) (f : Ex) : Prop := Arrow P P f

theorem arrow_stable {P Q} (S : Stable Q) : Stable (Arrow P Q) :=
by
  intro a b h g x hx
  exact S (redLeft h x) (g x hx)

theorem iter_typed {P : Ex → Prop} (S : Stable P) {f : Ex}
    (hf : End P f) {x : Ex} (hx : P x) (n : ℕ) : P (.iter n f x) := by
  induction n with
  | zero => exact S (.single Step.iterZero) hx
  | succ n ih => exact S (.single Step.iterSucc) (hf _ ih)

abbrev Un (r : ℕ) := End (stage r)
abbrev Cn (r : ℕ) := End (Un r)
abbrev Zn (r : ℕ) := End (Cn r)

theorem un_stable (r : ℕ) : Stable (Un r) := arrow_stable (stage_stable r)
theorem cn_stable (r : ℕ) : Stable (Cn r) := arrow_stable (un_stable r)

theorem scoped_read_closed {r : ℕ} {t : Ex} (h : stage (r+1) t) :
    ∀ d c, Zn r d → Cn r c → Cn r (.rd r d c t) := by
  have g := (stage_iff _ _).1 h
  clear h
  induction g with
  | z ht =>
    intro d c D C u U v V
    exact stage_stable r ((redCtl ht r d c u v).tail Step.readZero) (D c C u U v V)
  | @s e t ht _ ih =>
    intro d c D C u U v V
    apply stage_stable r ((redCtl ht r d c u v).tail Step.readSucc)
    apply stage_lim
    intro n
    apply stage_stable r (.single Step.fan)
    have hmap : End (Cn r) (.rdStep r d t) := by
      intro b B
      exact cn_stable r (.single Step.readStep) (ih d b D B)
    exact iter_typed (cn_stable r) hmap C (2^n) u U v V
  | @lim e f ht _ ih =>
    intro d c D C u U v V
    apply stage_stable r ((redCtl ht r d c u v).tail Step.readLim)
    exact stage_lim fun n=>stage_stable r (.single Step.relay) (ih n d c D C u U v V)
  | @ask e j f ht J _ ih =>
    intro d c D C u U v V
    by_cases jlt : j < r
    · apply stage_stable r ((redCtl ht r d c u v).tail (Step.readOld jlt))
      exact stage_ask jlt fun x X=>stage_stable r (.single Step.relay)
        (ih x (by simpa only [if_pos J] using X) d c D C u U v V)
    · have eq : j=r := by omega
      subst j
      apply stage_stable r ((redCtl ht r d c u v).tail Step.readNew)
      exact ih v (by simpa only [if_pos J] using V) d c D C u U v V


def Grade (r : ℕ) : ℕ → Ex → Prop
  | 0 => stage r
  | k+1 => End (Grade r k)

theorem grade_stable (r k : ℕ) : Stable (Grade r k) := by
  induction k with
  | zero => exact stage_stable r
  | succ k ih => exact arrow_stable ih

theorem point_lim_typed {r k f} (t : ∀ n, Grade r k (f ● .num n)) :
    Grade r k (.pointLim k f) := by
  induction k generalizing f with
  | zero => exact stage_stable r (.single Step.pointLim0) (stage_lim t)
  | succ k ih =>
    intro x hx
    apply grade_stable r k (.single Step.pointLimS)
    exact ih fun n=>grade_stable r k (.single Step.pointApp) (t n x hx)

theorem point_ask_typed {r k j f} (lt : j<r) (t : ∀ x, stage j x → Grade r k (f ● x)) :
    Grade r k (.pointAsk k j f) := by
  induction k generalizing f with
  | zero => exact stage_stable r (.single Step.pointAsk0) (stage_ask lt t)
  | succ k ih =>
    intro x hx
    apply grade_stable r k (.single Step.pointAskS)
    exact ih fun v hv=>grade_stable r k (.single Step.pointApp) (t v hv x hx)

theorem foldCtl {k b x t t'} (h : Red t t') :
    Red (.fold k b x t) (.fold k b x t') :=
  h.lift (fun t=>Ex.fold k b x t) fun _ _=>Step.foldCt

theorem fold_typed {r k t} (T : stage r t) {b} (B : End (Grade r k) b) :
    ∀ x, Grade r k x → Grade r k (.fold k b x t) := by
  have g := (stage_iff _ _).1 T
  clear T
  induction g with
  | z e =>
    intro x X
    exact grade_stable r k ((foldCtl e).tail Step.foldZero) (B x X)
  | @s e t ht _ ih =>
    intro x X
    apply grade_stable r k ((foldCtl ht).tail Step.foldSucc)
    apply point_lim_typed
    intro n
    apply grade_stable r k (.single Step.iterFan)
    apply iter_typed (grade_stable r k) _ X (2^n)
    intro y Y
    exact grade_stable r k (.single Step.foldStep) (ih y Y)
  | lim e _ ih =>
    intro x X
    apply grade_stable r k ((foldCtl e).tail Step.foldLim)
    exact point_lim_typed fun n=>grade_stable r k (.single Step.foldRelay) (ih n x X)
  | @ask e j f ht lt _ ih =>
    intro x X
    apply grade_stable r k ((foldCtl ht).tail Step.foldAsk)
    exact point_ask_typed lt fun y Y=>grade_stable r k (.single Step.foldRelay)
      (ih y (by simpa only [if_pos lt] using Y) x X)

abbrev Algr (r k : ℕ) (a : Ex) : Prop := ∀ x, Grade r k x →
    ∀ t, stage r t → Grade r k (a ● x ● t)

theorem bin_typed {r k b} (B : End (Grade r k) b) : Algr r k (.bin k b) :=
  fun x X t T => grade_stable r k (.single Step.bin) (fold_typed T B x X)

theorem nodeZero_typed (r k : ℕ) : End (Grade r k) (.nodeZero k) := by
  cases k with
  | zero => exact fun x X=>stage_stable r (.single Step.nodeZero0) (stage_s X)
  | succ k =>
    intro x X y Y
    apply grade_stable r k (.single Step.nodeZeroS)
    exact point_lim_typed fun n=>grade_stable r k (.single Step.iterFan)
      (iter_typed (grade_stable r k) X Y (2^n))

theorem reqZero_typed {r k j A} (lt : j < r)
    (h : Algr r k A) (W : ∀ x, stage j x → stage r x) :
    End (Grade r k) (.reqZero k j A) := by
  intro x X
  apply grade_stable r k (.single Step.reqZero)
  exact point_ask_typed lt fun y Y=>grade_stable r k (.single Step.reqRelay) (h x X y (W y Y))

theorem weaken_stage_le {r t} (lt : r ≤ t) {e} (h : stage r e) : stage t e := by
  induction lt with
  | refl => exact h
  | step _ ih => exact weaken_stage ih

abbrev Forms := List (Option ℕ)
def Fits (n : ℕ) (o : Option ℕ) := ∀ i, o=some i → i<n
def TypedForms (g : Forms) := ∀ (j i : ℕ), g[j]? = some (some i) → i<j

def alg : ℕ → ℕ → Forms → Option ℕ → Ex
  | _, k, _, none => .bin k (.nodeZero k)
  | 0, k, _, some _ => .bin k (.nodeZero k)
  | i+1, k, g, some j => .bin k (.reqZero k j (alg i k g (g[j]?.getD none)))

theorem earlier_fits {g : Forms} (G : TypedForms g) (j : ℕ) :
    Fits j (g[j]?.getD none) := by
  intro t e
  cases eq : g[j]? with
  | none => simp [eq] at e
  | some x =>
    simp only [eq,Option.getD_some] at e
    exact G j t (eq.trans (congrArg some e))

theorem Fits.mono {n m : ℕ} {o : Option ℕ} (h : Fits n o) (e : n ≤ m) : Fits m o :=
  fun i t=>(h i t).trans_le e

theorem alg_typed (fuel k : ℕ) {g : Forms} (G : TypedForms g) {o : Option ℕ}
    (F : Fits fuel o) (S : Fits g.length o) : Algr g.length k (alg fuel k g o) := by
  induction fuel generalizing o with
  | zero =>
    cases o with
    | none => exact bin_typed (nodeZero_typed _ _)
    | some j => exact (Nat.not_lt_zero j (F j rfl)).elim
  | succ fuel ih =>
    cases o with
    | none => exact bin_typed (nodeZero_typed _ _)
    | some j =>
      have l := S j rfl
      have b := earlier_fits G j
      have a := ih (b.mono (Nat.le_of_lt_succ (F j rfl))) (b.mono l.le)
      exact bin_typed (reqZero_typed l a (fun _=>weaken_stage_le l.le))

def algAt (k : ℕ) (g : Forms) (o : Option ℕ) := alg g.length k g o

theorem algAt_typed (k : ℕ) {g : Forms} (G : TypedForms g) {o : Option ℕ}
    (S : Fits g.length o) : Algr g.length k (algAt k g o) := alg_typed _ k G S S

theorem typedForms_push {g : Forms} (G : TypedForms g) {o : Option ℕ}
    (S : Fits g.length o) : TypedForms (g++[o]) := by
  intro j i e
  by_cases l : j < g.length
  · exact G j i (by simpa only [List.getElem?_append_left l] using e)
  · rw [List.getElem?_append_right (by omega)] at e
    cases q : j-g.length with
    | zero =>
      simp only [q,List.getElem?_cons_zero,Option.some.injEq] at e
      exact (S i e).trans_le (by omega)
    | succ k => simp [q] at e

theorem fits_active (g : Forms) (o : Option ℕ) : Fits (g++[o]).length (some g.length) :=
  fun i e => by simp at e; subst i; simp

theorem seed_typed {r a} (A : Algr r 0 a) : Un r (.seed a) :=
  fun v V=>stage_stable r (.single Step.seed) (A v V v V)

theorem mu_typed {r a} (A : Algr r 1 a) : Cn r (.mu a) :=
  fun u U v V=>stage_stable r (.single Step.mu) (A u U v V v V)

theorem higher_typed {r a} (A : Algr r 2 a) : Zn r (.higher a) :=
  fun c C u U v V=>stage_stable r (.single Step.higher) (A c C v V u U v V)

def one (g : Forms) (o : Option ℕ) : Ex :=
  .singleton g.length (algAt 0 g o) (algAt 1 g o) (algAt 2 g o) (algAt 0 (g++[o]) o)

theorem one_typed {g : Forms} (G : TypedForms g) {o : Option ℕ}
    (S : Fits g.length o) : Un g.length (one g o) := by
  intro v V
  apply stage_stable _ (.single Step.singleton)
  have d := algAt_typed 0 (typedForms_push G S) (S.mono (by simp))
  have t := d .z (stage_z _) v (by simpa using weaken_stage (r:=g.length) V)
  have ht : stage (g.length+1) (algAt 0 (g++[o]) o ● .z ● v) := by simpa [Grade] using t
  exact scoped_read_closed (r:=g.length) ht _ _
    (higher_typed (algAt_typed 2 G S)) (mu_typed (algAt_typed 1 G S))
    _ (seed_typed (algAt_typed 0 G S)) v V

def pendingPos (n : ℕ) (g : Forms) (o : Option ℕ) : Ex :=
  match n with
  | 0 => one g o
  | n+1 => .rd g.length (.higher (algAt 2 g o)) (.mu (algAt 1 g o))
      (pendingPos n (g++[o]) (some g.length) ● .z) ● pendingPos n g o

theorem pendingPos_typed (n : ℕ) {g : Forms} (G : TypedForms g) {o : Option ℕ}
    (S : Fits g.length o) : Un g.length (pendingPos n g o) := by
  induction n generalizing g o with
  | zero => exact one_typed G S
  | succ n ih =>
    have t := ih (typedForms_push G S) (fits_active g o) .z (stage_z _)
    have ht : stage (g.length+1) (pendingPos n (g++[o]) (some g.length) ● .z) := by simpa using t
    exact scoped_read_closed (r:=g.length) ht _ _
      (higher_typed (algAt_typed 2 G S)) (mu_typed (algAt_typed 1 G S))
      _ (ih G S)

def pendingCode (n : ℕ) (g : Forms) (o : Option ℕ) : Ex :=
  match n with
  | 0 => .seed (algAt 0 g o)
  | n+1 => pendingPos n g o

/-- First-order typed codes at every width. This verifies the complete
stage-membership proof, not just a conditional on a reader bound. -/
theorem pendingCode_typed (n : ℕ) {g : Forms} (G : TypedForms g) {o : Option ℕ}
    (S : Fits g.length o) : Un g.length (pendingCode n g o) := by
  cases n with
  | zero => exact seed_typed (algAt_typed 0 G S)
  | succ n => exact pendingPos_typed n G S

def compactCode (n : ℕ) : Ex := pendingCode n [] none ● .z

theorem compact_good (n : ℕ) : stage 0 (compactCode n) :=
  pendingCode_typed n (g:=[]) (by intro j i e; simp at e) (o:=none)
    (by intro i e; cases e) _ (stage_z 0)

#print axioms weaken_stage
#print axioms scoped_read_closed
#print axioms pendingCode_typed
#print axioms compact_good
end LogicUnity.CrossRepo.DotConeRamifiedRead


namespace LogicUnity.CrossRepo.DotConeRamifiedRead
open Relation
local infixl:70 " ● " => Ex.app

/-- The sole head step of the finite-code runtime. Neither child of a
data constructor is evaluated to expose the constructor. -/
def headLayer (prev : Ex → Option Ex) : Ex → Option Ex
  | .iter 0 _ x => some x
  | .iter (n+1) f x => some (f ● .iter n f x)
  | .pointLim 0 f => some (.lim f)
  | .pointAsk 0 j f => some (.ask j f)
  | .fold k b x t =>
    match prev t with
    | some u => some (.fold k b x u)
    | none =>
      match t with
      | .z => some (b ● x)
      | .s a => some (.pointLim k (.iterFan (.foldStep k b a) x))
      | .lim f => some (.pointLim k (.foldRelay k b x f))
      | .ask j f => some (.pointAsk k j (.foldRelay k b x f))
      | _ => none
  | .app f a =>
    match prev f with
    | some g => some (g ● a)
    | none =>
      match f with
      | .app (.rd r d c t) u =>
        match prev t with
        | some t' => some (.rd r d c t' ● u ● a)
        | none =>
          match t with
          | .z => some (d ● c ● u ● a)
          | .s w => some (.lim (.rdFan r d c w u a))
          | .lim h => some (.lim (.rdRelay r d c h u a))
          | .ask j h =>
            if j=r then some (.rd r d c (h ● a) ● u ● a)
            else if j<r then some (.ask j (.rdRelay r d c h u a))
            else none
          | _ => none
      | .rdStep r d t => some (.rd r d a t)
      | .rdFan r d c t u v =>
        match a with
        | .num n => some (.iter (2^n) (.rdStep r d t) c ● u ● v)
        | _ => none
      | .rdRelay r d c h u v => some (.rd r d c (h ● a) ● u ● v)
      | .pointLim (k+1) h => some (.pointLim k (.pointApp h a))
      | .pointAsk (k+1) j h => some (.pointAsk k j (.pointApp h a))
      | .pointApp h b => some (h ● a ● b)
      | .iterFan h x =>
        match a with
        | .num n => some (.iter (2^n) h x)
        | _ => none
      | .foldStep k b t => some (.fold k b a t)
      | .foldRelay k b x h => some (.fold k b x (h ● a))
      | .app (.bin k b) x => some (.fold k b x a)
      | .nodeZero 0 => some (.s a)
      | .app (.nodeZero (k+1)) x => some (.pointLim k (.iterFan x a))
      | .reqZero k j A => some (.pointAsk k j (.reqRelay A a))
      | .reqRelay A x => some (A ● x ● a)
      | .seed A => some (A ● a ● a)
      | .app (.mu A) u => some (A ● u ● a ● a)
      | .app (.app (.higher A) c) u => some (A ● c ● a ● u ● a)
      | .singleton r I F B P => some (.rd r (.higher B) (.mu F) (P ● .z ● a) ● .seed I ● a)
      | _ => none
  | _ => none



def headRun : ℕ → Ex → Option Ex
  | 0 => fun _=>none
  | n+1 => headLayer (headRun n)

@[simp] theorem headRun_succ (n : ℕ) (e : Ex) :
    headRun (n+1) e = headLayer (headRun n) e := rfl

@[simp] theorem h_z (n : ℕ) : headRun n .z = none := by cases n <;> rfl
@[simp] theorem h_s (n : ℕ) (x : Ex) : headRun n (.s x) = none := by cases n <;> rfl
@[simp] theorem h_lim (n : ℕ) (x : Ex) : headRun n (.lim x) = none := by cases n <;> rfl
@[simp] theorem h_ask (n j : ℕ) (x : Ex) : headRun n (.ask j x) = none := by cases n <;> rfl
@[simp] theorem h_rd (n r : ℕ) (d c t : Ex) : headRun n (.rd r d c t) = none := by cases n <;> rfl
@[simp] theorem h_rdapp (n r : ℕ) (d c t u : Ex) : headRun n (.rd r d c t ● u) = none := by
  cases n <;> simp [headRun,headLayer]
@[simp] theorem h_rdStep (n r : ℕ) (d t : Ex) : headRun n (.rdStep r d t) = none := by cases n <;> rfl
@[simp] theorem h_rdFan (n r : ℕ) (d c t u v : Ex) : headRun n (.rdFan r d c t u v) = none := by cases n <;> rfl
@[simp] theorem h_rdRelay (n r : ℕ) (d c f u v : Ex) : headRun n (.rdRelay r d c f u v) = none := by cases n <;> rfl
@[simp] theorem h_pLim (n k : ℕ) (f : Ex) : headRun n (.pointLim (k+1) f) = none := by cases n <;> rfl
@[simp] theorem h_pAsk (n k j : ℕ) (f : Ex) : headRun n (.pointAsk (k+1) j f) = none := by cases n <;> rfl
@[simp] theorem h_pointApp (n : ℕ) (f a : Ex) : headRun n (.pointApp f a) = none := by cases n <;> rfl
@[simp] theorem h_iterFan (n : ℕ) (f a : Ex) : headRun n (.iterFan f a) = none := by cases n <;> rfl
@[simp] theorem h_foldStep (n k : ℕ) (b t : Ex) : headRun n (.foldStep k b t) = none := by cases n <;> rfl
@[simp] theorem h_foldRelay (n k : ℕ) (b x f : Ex) : headRun n (.foldRelay k b x f) = none := by cases n <;> rfl
@[simp] theorem h_bin (n k : ℕ) (b : Ex) : headRun n (.bin k b) = none := by cases n <;> rfl
@[simp] theorem h_binapp (n k : ℕ) (b x : Ex) : headRun n (.bin k b ● x) = none := by
  cases n <;> simp [headRun,headLayer]
@[simp] theorem h_nodeZ (n k : ℕ) : headRun n (.nodeZero k) = none := by cases n <;> rfl
@[simp] theorem h_nodeZS (n k : ℕ) (x : Ex) : headRun n (.nodeZero (k+1) ● x) = none := by
  cases n <;> simp [headRun,headLayer]
@[simp] theorem h_reqZ (n k j : ℕ) (a : Ex) : headRun n (.reqZero k j a) = none := by cases n <;> rfl
@[simp] theorem h_reqRelay (n : ℕ) (a x : Ex) : headRun n (.reqRelay a x) = none := by cases n <;> rfl
@[simp] theorem h_seed (n : ℕ) (a : Ex) : headRun n (.seed a) = none := by cases n <;> rfl
@[simp] theorem h_mu (n : ℕ) (a : Ex) : headRun n (.mu a) = none := by cases n <;> rfl
@[simp] theorem h_muapp (n : ℕ) (a x : Ex) : headRun n (.mu a ● x) = none := by
  cases n <;> simp [headRun,headLayer]
@[simp] theorem h_higher (n : ℕ) (a : Ex) : headRun n (.higher a) = none := by cases n <;> rfl
@[simp] theorem h_higher_app (n : ℕ) (a x : Ex) : headRun n (.higher a ● x) = none := by
  cases n <;> simp [headRun,headLayer]
@[simp] theorem h_higher_app2 (n : ℕ) (a x y : Ex) : headRun n (.higher a ● x ● y) = none := by
  cases n <;> simp [headRun,headLayer]
@[simp] theorem h_singleton (n r : ℕ) (a b c d : Ex) : headRun n (.singleton r a b c d) = none := by cases n <;> rfl

theorem next_of_step {p q} (h : Step p q) : ∀ n, sizeOf p < n → headRun n p = some q := by
  induction h with
  | @left f f' a h ih =>
    intro n N
    cases n with
    | zero => omega
    | succ n =>
      have l : sizeOf f < n := by simp at N; omega
      simp [headLayer,ih n l]
  | @readCtl r d c t t' u v h ih =>
    intro n N
    cases n with
    | zero => omega
    | succ n =>
      have l : sizeOf t < n := by simp at N; omega
      simp [headLayer,ih n l]
  | @foldCt k b x t t' h ih =>
    intro n N
    cases n with
    | zero => omega
    | succ n =>
      have l : sizeOf t < n := by simp at N; omega
      simp [headLayer,ih n l]
  | readOld lt =>
    intro n N
    cases n with
    | zero => omega
    | succ n => simp [headLayer,lt,ne_of_lt lt]
  | _ =>
    intro n N
    cases n with
    | zero => omega
    | succ n => simp [headLayer]

theorem step_unique {a b c} (h : Step a b) (k : Step a c) : b=c :=
  Option.some.inj ((next_of_step h _ (Nat.lt_succ_self _)).symm.trans
    (next_of_step k _ (Nat.lt_succ_self _)))

def Normal (e : Ex) : Prop := ∀ n, headRun n e = none

theorem normal_z : Normal .z := h_z
theorem normal_s (a : Ex) : Normal (.s a) := fun n=>h_s n a
theorem normal_lim (f : Ex) : Normal (.lim f) := fun n=>h_lim n f
theorem normal_ask (j : ℕ) (f : Ex) : Normal (.ask j f) := fun n=>h_ask n j f

theorem normal_no_step {a b} (H : Normal a) (S : Step a b) : False := by
  have e := H (sizeOf a+1)
  rw [next_of_step S _ (Nat.lt_succ_self _)] at e
  cases e

/-- A weak-head value is uniquely determined, even if the derivation is
recorded with inserted reflexive prefixes. -/
theorem red_normal_unique {a b c} (h : Red a b) (k : Red a c)
    (B : Normal b) (C : Normal c) : b=c := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    cases k.cases_head with
    | inl e => exact e
    | inr K =>
      obtain ⟨d,m,_⟩ := K
      exact (normal_no_step B m).elim
  | @head a d h ad ih =>
    cases k.cases_head with
    | inl e =>
      subst c
      exact (normal_no_step C h).elim
    | inr K =>
      obtain ⟨e,m,n⟩ := K
      have eq := step_unique h m
      subst e
      exact ih n

#print axioms next_of_step
#print axioms red_normal_unique
end LogicUnity.CrossRepo.DotConeRamifiedRead


namespace LogicUnity.CrossRepo.DotConeRamifiedRead
open DotConeOwnerComposition Relation O10Gain2

local notation "DT" => DotConeOwnerComposition.Tree

local infixl:70 " ● " => Ex.app

abbrev EnvRel (Γ : List Type) := ∀ i : Fin Γ.length, Ex → Γ.get i → Prop

def Real {Γ : List Type} (S : EnvRel Γ) (e : Ex) : DT Γ → Prop
  | .z => Red e .z
  | .s t => ∃ a, Red e (.s a) ∧ Real S a t
  | .lim f => ∃ a, Red e (.lim a) ∧ ∀ n, Real S (a ● .num n) (f n)
  | .ask j f => ∃ a, Red e (.ask j.val a) ∧ ∀ p x, S j p x → Real S (a ● p) (f x)
termination_by structural t => t

theorem real_stable {Γ} (S : EnvRel Γ) (t : DT Γ) : Stable (fun e=>Real S e t) := by
  intro a b red R
  cases t <;> simp only [Real] at *
  · exact red.trans R
  all_goals
    obtain ⟨v,h,k⟩ := R
    exact ⟨v,red.trans h,k⟩

theorem real_z {Γ} (S : EnvRel Γ) : Real S .z .z := .refl
theorem real_s {Γ} {S : EnvRel Γ} {e t} (h : Real S e t) : Real S (.s e) (.s t) := by
  rw [Real]; exact ⟨e,.refl,h⟩
theorem real_lim {Γ} {S : EnvRel Γ} {e f} (h : ∀ n,Real S (e ● .num n) (f n)) :
    Real S (.lim e) (.lim f) := by rw [Real]; exact ⟨e,.refl,h⟩
theorem real_ask {Γ} {S : EnvRel Γ} {e} (j : Fin Γ.length) {f : Γ.get j → DT Γ}
    (h : ∀ p x, S j p x → Real S (e ● p) (f x)) : Real S (.ask j.val e) (.ask j f) := by
  rw [Real]; exact ⟨e,.refl,h⟩

def EnvRel.push {Γ} (S : EnvRel Γ) : EnvRel (extend Γ) :=
  fun i e v =>
    if h : i.val < Γ.length then
      S ⟨i.val,h⟩ e (cast (castSlotOld i h) v)
    else Real S e (cast (castSlotNew i h) v)

@[simp] theorem env_old {Γ} (S : EnvRel Γ) (i : Fin Γ.length)
    (e : Ex) (v : (extend Γ).get (oldSlot i)) :
    S.push (oldSlot i) e v ↔ S i e (cast (oldSlot_get i) v) := by
  simp [EnvRel.push,oldSlot,i.isLt]

@[simp] theorem env_new {Γ} (S : EnvRel Γ) (e : Ex)
    (v : (extend Γ).get (newSlot Γ)) :
    S.push (newSlot Γ) e v ↔ Real S e (cast (newSlot_get Γ) v) := by
  simp [EnvRel.push,newSlot]

theorem real_weaken {Γ} {S : EnvRel Γ} {t e} (h : Real S e t) :
    Real S.push e (weaken t) := by
  induction t generalizing e with
  | z => exact h
  | s t ih =>
    obtain ⟨a,w,p⟩ : Real S e (.s t) := h
    exact real_stable _ _ w (real_s (ih p))
  | lim f ih =>
    obtain ⟨a,w,p⟩ : Real S e (.lim f) := h
    exact real_stable _ _ w (real_lim fun n=>ih n (p n))
  | ask j f ih =>
    obtain ⟨a,w,p⟩ : Real S e (.ask j f) := h
    change Real S.push e (.ask (oldSlot j) (fun v=>weaken (f (cast (oldSlot_get j) v))))
    exact real_stable _ _ w (real_ask (oldSlot j) fun x v X=>
      ih _ (p x (cast (oldSlot_get j) v) ((env_old S j x v).1 X)))

abbrev RealU {Γ} (S : EnvRel Γ) (a : Ex) (f : U Γ) : Prop :=
  ∀ e v, Real S e v → Real S (a ● e) (f v)
abbrev RealC {Γ} (S : EnvRel Γ) (a : Ex) (f : C Γ) : Prop :=
  ∀ e u, RealU S e u → RealU S (a ● e) (f u)
abbrev RealD {Γ} (S : EnvRel Γ) (a : Ex) (f : C Γ → C Γ) : Prop :=
  ∀ e c, RealC S e c → RealC S (a ● e) (f c)

theorem realC_stable {Γ} {S : EnvRel Γ} {f : C Γ} : Stable (fun e=>RealC S e f) := by
  intro a b h B u U U' v V V'
  exact real_stable _ _ (redLeft (redLeft h u) v) (B u U U' v V V')

theorem iter_real {A : Type} {P : Ex → A → Prop}
    (S : ∀ {a}, Stable (fun e=>P e a))
    {f : Ex} {F : A → A} (h : ∀ e a, P e a → P (f ● e) (F a))
    {e a} (start : P e a) (n : ℕ) : P (.iter n f e) (F^[n] a) := by
  induction n with
  | zero => exact S (.single Step.iterZero) start
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact S (.single Step.iterSucc) (h _ _ ih)

theorem reader_real {Γ} {S : EnvRel Γ} {e t} (T : Real S.push e t) :
    ∀ {d z c C}, RealD S d z → RealC S c C →
      RealC S (.rd Γ.length d c e) (readScoped z C t) := by
  induction t generalizing e with
  | z =>
    intro d z c C D F u U U' v V V'
    rw [readScoped]
    exact real_stable _ _ ((redCtl T _ d c u v).tail Step.readZero) (D c C F u U U' v V V')
  | s t ih =>
    obtain ⟨a,w,A⟩ : Real S.push e (.s t) := T
    intro d z c C D F u U U' v V V'
    rw [readScoped]
    apply real_stable _ _ ((redCtl w _ d c u v).tail Step.readSucc)
    apply real_lim
    intro n
    apply real_stable _ _ (.single Step.fan)
    have K : ∀ b B, RealC S b B → RealC S (.rdStep Γ.length d a ● b) (readScoped z B t) :=
      fun b B X=>realC_stable (.single Step.readStep) (ih A D X)
    exact iter_real (fun {_}=>realC_stable) K F (2^n) u U U' v V V'
  | lim f ih =>
    obtain ⟨a,w,A⟩ : Real S.push e (.lim f) := T
    intro d z c C D F u U U' v V V'
    rw [readScoped]
    apply real_stable _ _ ((redCtl w _ d c u v).tail Step.readLim)
    exact real_lim fun n=>real_stable _ _ (.single Step.relay)
      (ih n (A n) D F u U U' v V V')
  | ask j f ih =>
    obtain ⟨a,w,A⟩ : Real S.push e (.ask j f) := T
    intro d z c C D F u U U' v V V'
    rw [readScoped]
    by_cases J : j.val < Γ.length
    · obtain ⟨i,rfl⟩ : ∃ i : Fin Γ.length, j=oldSlot i := ⟨⟨j.val,J⟩,Fin.ext rfl⟩
      simp only [ownerEnv_oldSlot]
      apply real_stable _ _ ((redCtl w _ d c u v).tail (Step.readOld i.isLt))
      exact real_ask i fun x a' X=>real_stable _ _ (.single Step.relay)
        (ih _ (A x _ ((env_old S i x _).2 (by simpa only [cast_cast,cast_eq] using X))) D F u U U' v V V')
    · obtain rfl := eq_newSlot_of_not_old j J
      simp only [ownerEnv_newSlot]
      apply real_stable _ _ ((redCtl w _ d c u v).tail Step.readNew)
      exact ih _ (A v _ ((env_new S v _).2 (by simpa only [cast_cast,cast_eq] using V'))) D F u U U' v V V'


def MT (Γ : List Type) : ℕ → Type
  | 0 => DT Γ
  | k+1 => MT Γ k → MT Γ k

def RG {Γ} (S : EnvRel Γ) : (k : ℕ) → Ex → MT Γ k → Prop
  | 0 => Real S
  | k+1 => fun e f => ∀ b w, RG S k b w → RG S k (e ● b) (f w)

theorem rg_stable {Γ} (S : EnvRel Γ) (k : ℕ) (a : MT Γ k) :
    Stable (fun e=>RG S k e a) := by
  induction k with
  | zero => exact real_stable S a
  | succ k ih =>
    intro x y h p b w W
    exact ih (a w) (redLeft h b) (p b w W)

def mLim {Γ} : (k : ℕ) → (ℕ → MT Γ k) → MT Γ k
  | 0, f => .lim f
  | k+1, f => fun x=>mLim k (fun n=>f n x)
def mAsk {Γ} (j : Fin Γ.length) : (k : ℕ) → (Γ.get j → MT Γ k) → MT Γ k
  | 0, f => .ask j f
  | k+1, f => fun x=>mAsk j k (fun a=>f a x)

theorem point_lim_real {Γ} {S : EnvRel Γ} {k f t}
    (w : ∀ n, RG S k (f ● .num n) (t n)) : RG S k (.pointLim k f) (mLim k t) := by
  induction k generalizing f with
  | zero =>
    exact real_stable _ _ (.single Step.pointLim0) (real_lim w)
  | succ k ih =>
    intro x a A
    apply rg_stable S k _ (.single Step.pointLimS)
    exact ih fun n=>rg_stable S k _ (.single Step.pointApp) (w n x a A)

theorem point_ask_real {Γ} {S : EnvRel Γ} {k f} {j : Fin Γ.length} {t}
    (w : ∀ x a, S j x a → RG S k (f ● x) (t a)) :
    RG S k (.pointAsk k j.val f) (mAsk j k t) := by
  induction k generalizing f with
  | zero => exact real_stable _ _ (.single Step.pointAsk0) (real_ask j w)
  | succ k ih =>
    intro x a A
    apply rg_stable S k _ (.single Step.pointAskS)
    exact ih fun y b B=>rg_stable S k _ (.single Step.pointApp) (w y b B x a A)

def mFold {Γ} (k : ℕ) (base : MT Γ k → MT Γ k) (x : MT Γ k) : DT Γ → MT Γ k
  | .z => base x
  | .s t => mLim k (dy (fun a=>mFold k base a t) x)
  | .lim f => mLim k (fun n=>mFold k base x (f n))
  | .ask j f => mAsk j k (fun a=>mFold k base x (f a))
termination_by structural t => t

theorem fold_real {Γ} {S : EnvRel Γ} {e t} (T : Real S e t)
    {k} {b : Ex} {base : MT Γ k → MT Γ k}
    (B : RG S (k+1) b base) : ∀ x a, RG S k x a →
      RG S k (.fold k b x e) (mFold k base a t) := by
  induction t generalizing e with
  | z =>
    intro x a A
    rw [mFold]
    exact rg_stable S k _ ((foldCtl T).tail Step.foldZero) (B x a A)
  | s t ih =>
    obtain ⟨v,w,V⟩ : Real S e (.s t) := T
    intro x a A
    rw [mFold]
    apply rg_stable S k _ ((foldCtl w).tail Step.foldSucc)
    apply point_lim_real
    intro n
    apply rg_stable S k _ (.single Step.iterFan)
    apply iter_real (fun {a}=>rg_stable S k a) _ A (2^n)
    intro y c C
    exact rg_stable S k _ (.single Step.foldStep) (ih V y c C)
  | lim f ih =>
    obtain ⟨v,w,V⟩ : Real S e (.lim f) := T
    intro x a A
    rw [mFold]
    apply rg_stable S k _ ((foldCtl w).tail Step.foldLim)
    exact point_lim_real fun n=>rg_stable S k _ (.single Step.foldRelay) (ih n (V n) x a A)
  | ask j f ih =>
    obtain ⟨v,w,V⟩ : Real S e (.ask j f) := T
    intro x a A
    rw [mFold]
    apply rg_stable S k _ ((foldCtl w).tail Step.foldAsk)
    exact point_ask_real fun y c C=>rg_stable S k _ (.single Step.foldRelay) (ih c (V y c C) x a A)

def mNodeZero {Γ} : (k : ℕ) → (MT Γ k → MT Γ k)
  | 0 => .s
  | k+1 => fun x y=>mLim k (dy x y)

def AlgReal {Γ} (S : EnvRel Γ) (k : ℕ) (e : Ex)
    (f : MT Γ k → DT Γ → MT Γ k) : Prop :=
  ∀ x a, RG S k x a → ∀ y b, Real S y b → RG S k (e ● x ● y) (f a b)

theorem nodeZero_real {Γ} (S : EnvRel Γ) (k : ℕ) :
    RG S (k+1) (.nodeZero k) (mNodeZero k) := by
  cases k with
  | zero =>
    exact fun x a A=>real_stable _ _ (.single Step.nodeZero0) (real_s A)
  | succ k =>
    intro x a A y b B
    apply rg_stable S k _ (.single Step.nodeZeroS)
    exact point_lim_real fun n=>rg_stable S k _ (.single Step.iterFan)
      (iter_real (fun {w}=>rg_stable S k w) A B (2^n))

theorem bin_real {Γ} {S : EnvRel Γ} {k b base} (B : RG S (k+1) b base) :
    AlgReal S k (.bin k b) (mFold k base) :=
  fun x a A y t T=>rg_stable S k _ (.single Step.bin) (fold_real T B x a A)

theorem reqZero_real {Γ} {S : EnvRel Γ} {k A a} (j : Fin Γ.length)
    (arm : Γ.get j → DT Γ) (L : ∀ x w, S j x w → Real S x (arm w))
    (W : AlgReal S k A a) :
    RG S (k+1) (.reqZero k j.val A) (fun b=>mAsk j k (fun u=>a b (arm u))) := by
  intro x a X
  apply rg_stable S k _ (.single Step.reqZero)
  exact point_ask_real fun y b B=>rg_stable S k _ (.single Step.reqRelay)
    (W x a X y (arm b) (L y b B))

theorem mNode_I {Γ} (d t : DT Γ) : mFold 0 (mNodeZero 0) d t = nodeI d t := by
  induction t generalizing d
  case z => rfl
  all_goals rw [mFold,nodeI]; simp_all [mLim,mAsk,MT]

theorem mNode_F {Γ} (d : U Γ) (t : DT Γ) : mFold 1 (mNodeZero 1) d t = nodeF d t := by
  induction t generalizing d
  case z => rfl
  all_goals rw [mFold,nodeF]; simp_all [mLim,mAsk,MT]

theorem mNode_B {Γ} (d : C Γ) (t : DT Γ) : mFold 2 (mNodeZero 2) d t = nodeB d t := by
  induction t generalizing d
  case z => rfl
  all_goals rw [mFold,nodeB]; simp_all [mLim,mAsk,MT]

theorem mReq_I {Γ} (j : Fin Γ.length) (L : Γ.get j → DT Γ) (A : Algs Γ) (d t : DT Γ) :
    mFold 0 (fun b=>mAsk j 0 (fun y=>A.i b (L y))) d t =
      (reqAlgs j L A).i d t := by
  change _ = foldReqI _ _ _ _
  induction t generalizing d
  case z => rfl
  all_goals rw [mFold,foldReqI]; simp_all [mLim,mAsk,MT]

theorem mReq_F {Γ} (j : Fin Γ.length) (L : Γ.get j → DT Γ) (A : Algs Γ) (d : U Γ) (t : DT Γ) :
    mFold 1 (fun b=>mAsk j 1 (fun y=>A.f b (L y))) d t =
      (reqAlgs j L A).f d t := by
  change _ = foldReqF _ _ _ _
  induction t generalizing d
  case z => rfl
  all_goals rw [mFold,foldReqF]; simp_all [mLim,mAsk,MT]

theorem mReq_B {Γ} (j : Fin Γ.length) (L : Γ.get j → DT Γ) (A : Algs Γ) (d : C Γ) (t : DT Γ) :
    mFold 2 (fun b=>mAsk j 2 (fun y=>A.b b (L y))) d t =
      (reqAlgs j L A).b d t := by
  change _ = foldReqB _ _ _ _
  induction t generalizing d
  case z => rfl
  all_goals rw [mFold,foldReqB]; simp_all [mLim,mAsk,MT]

structure AlgsReal {Γ} (S : EnvRel Γ) (I F B : Ex) (A : Algs Γ) where
  i : AlgReal S 0 I A.i
  f : AlgReal S 1 F A.f
  b : AlgReal S 2 B A.b

theorem nodeAlgs_real {Γ} (S : EnvRel Γ) :
    AlgsReal S (.bin 0 (.nodeZero 0)) (.bin 1 (.nodeZero 1)) (.bin 2 (.nodeZero 2)) (nodeAlgs Γ) :=
  ⟨fun p a A q b B=>by simpa only [nodeAlgs,mNode_I] using bin_real (nodeZero_real S 0) p a A q b B,
   fun p a A q b B=>by simpa only [nodeAlgs,mNode_F] using bin_real (nodeZero_real S 1) p a A q b B,
   fun p a A q b B=>by simpa only [nodeAlgs,mNode_B] using bin_real (nodeZero_real S 2) p a A q b B⟩

theorem reqAlgs_real {Γ} {S : EnvRel Γ} {I F B A}
    (W : AlgsReal S I F B A) (j : Fin Γ.length)
    (L : Γ.get j → DT Γ) (H : ∀ x a, S j x a → Real S x (L a)) :
    AlgsReal S (.bin 0 (.reqZero 0 j.val I)) (.bin 1 (.reqZero 1 j.val F)) (.bin 2 (.reqZero 2 j.val B))
      (reqAlgs j L A) :=
  ⟨fun p a X q b Y=>by simpa only [mReq_I] using bin_real (reqZero_real j L H W.i) p a X q b Y,
   fun p a X q b Y=>by simpa only [mReq_F] using bin_real (reqZero_real j L H W.f) p a X q b Y,
   fun p a X q b Y=>by simpa only [mReq_B] using bin_real (reqZero_real j L H W.b) p a X q b Y⟩


open DotConeForest (Form)

def forms {Γ} (G : Config Γ) : Forms := List.ofFn G.form

@[simp] theorem forms_length {Γ} (G : Config Γ) : (forms G).length = Γ.length := by simp [forms]
@[simp] theorem forms_at {Γ} (G : Config Γ) (j : Fin Γ.length) :
    (forms G)[j.val]?.getD none = G.form j := by
  simp [forms,j.isLt]

theorem forms_push {Γ} (G : Config Γ) (o : Form) (P) :
    forms (G.push o P) = forms G ++ [o] := by
  apply List.ext_getElem
  · simp [extend]
  · intro i a b
    by_cases lt : i < Γ.length
    · rw [List.getElem_append_left (by simpa using lt)]
      change (forms (G.push o P))[i] = (forms G)[i]'(by simpa using lt)
      simp only [forms,List.getElem_ofFn]
      exact G.form_old o P ⟨i,lt⟩
    · have ei : i = Γ.length := by simp [extend] at a; omega
      subst i
      rw [List.getElem_append_right (by simp)]
      simp only [forms_length,Nat.sub_self,List.getElem_cons_zero]
      change (forms (G.push o P))[Γ.length] = o
      simp only [forms,List.getElem_ofFn]
      exact G.form_new o P

theorem forms_pushed {Γ} (G : Config Γ) (o : Form) :
    forms (pushed G o) = forms G ++ [o] := forms_push G o _

def LiftReal {Γ} {G : Config Γ} (S : EnvRel Γ) (R : Ready G) : Prop :=
  ∀ j a v, S j a v → Real S a (R.liftReply j v)

theorem lift_push {Γ} {G : Config Γ} {S : EnvRel Γ} {R : Ready G}
    (L : LiftReal S R) {o : Form} (H : Bounded Γ.length o) : LiftReal S.push (R.push o H) := by
  intro j e v V
  by_cases lt : j.val < Γ.length
  · obtain ⟨i,rfl⟩ : ∃ i : Fin Γ.length, j=oldSlot i := ⟨⟨j.val,lt⟩,Fin.ext rfl⟩
    simpa only [Ready.push,oldSlot,i.isLt,dif_pos,castSlotOld] using
      (real_weaken (L i e (cast (oldSlot_get i) v) ((env_old S i e v).1 V)))
  · obtain rfl := eq_newSlot_of_not_old j lt
    simpa only [Ready.push,newSlot,lt_irrefl,dif_neg,castSlotNew,dite_false] using
      (real_weaken ((env_new S e v).1 V))

theorem bounded_req {Γ} {G : Config Γ} (R : Ready G) (j : Fin Γ.length) :
    R.alg j = reqAlgs j (R.liftReply j)
      (boundedAlgs R (G.form j) ((R.wellTyped j).mono j.isLt.le)) := by
  rw [Ready.alg]
  unfold boundedAlgs
  split <;> split <;> simp_all

theorem alg_real (fuel : ℕ) {Γ} {S : EnvRel Γ} {G : Config Γ} {R : Ready G}
    (L : LiftReal S R) {o : Form} (F : Fits fuel o) (H : Bounded Γ.length o) :
    AlgsReal S (alg fuel 0 (forms G) o) (alg fuel 1 (forms G) o) (alg fuel 2 (forms G) o)
      (boundedAlgs R o H) := by
  induction fuel generalizing o with
  | zero =>
    cases o with
    | none => exact nodeAlgs_real S
    | some j => exact (Nat.not_lt_zero j (F j rfl)).elim
  | succ fuel ih =>
    cases o with
    | none => exact nodeAlgs_real S
    | some j =>
      let i : Fin Γ.length := ⟨j,H j rfl⟩
      have l : Fits fuel (G.form i) := by
        intro u w
        exact ((R.wellTyped i) u w).trans_le (Nat.le_of_lt_succ (F j rfl))
      have A := ih l ((R.wellTyped i).mono i.isLt.le)
      change AlgsReal S (.bin 0 (.reqZero 0 i.val (alg fuel 0 (forms G) ((forms G)[i.val]?.getD none))))
        (.bin 1 (.reqZero 1 i.val (alg fuel 1 (forms G) ((forms G)[i.val]?.getD none))))
        (.bin 2 (.reqZero 2 i.val (alg fuel 2 (forms G) ((forms G)[i.val]?.getD none))))
        (R.alg i)
      rw [forms_at,bounded_req]
      exact reqAlgs_real A i _ (L i)

theorem algAt_real {Γ} {S : EnvRel Γ} {G : Config Γ} {R : Ready G}
    (L : LiftReal S R) {o : Form} (H : Bounded Γ.length o) :
    AlgsReal S (algAt 0 (forms G) o) (algAt 1 (forms G) o) (algAt 2 (forms G) o)
      (boundedAlgs R o H) := by
  unfold algAt
  rw [forms_length]
  exact alg_real _ L H H

theorem seed_real {Γ} {S : EnvRel Γ} {G : Config Γ} {R : Ready G} {o : Form}
    (L : LiftReal S R) (H : Bounded Γ.length o) :
    RealU S (.seed (algAt 0 (forms G) o)) (seed R o H) :=
  fun e v V=>real_stable _ _ (.single Step.seed) ((algAt_real L H).i e v V e v V)

theorem mu_real {Γ} {S : EnvRel Γ} {G : Config Γ} {R : Ready G} {o : Form}
    (L : LiftReal S R) (H : Bounded Γ.length o) :
    RealC S (.mu (algAt 1 (forms G) o)) (mu R o H) :=
  fun e u U b v V=>real_stable _ _ (.single Step.mu) ((algAt_real L H).f e u U b v V b v V)

theorem higher_real {Γ} {S : EnvRel Γ} {G : Config Γ} {R : Ready G} {o : Form}
    (L : LiftReal S R) (H : Bounded Γ.length o) :
    RealD S (.higher (algAt 2 (forms G) o)) (zero R o H) :=
  fun e c C u b U v d D=>real_stable _ _ (.single Step.higher)
    ((algAt_real L H).b e c C v d D u b U v d D)

theorem one_real {Γ} {S : EnvRel Γ} {G : Config Γ} {R : Ready G} {o : Form}
    (L : LiftReal S R) (H : Bounded Γ.length o) :
    RealU S (one (forms G) o) (DotConeOwnerComposition.singleton R o H) := by
  intro e v V
  unfold one DotConeOwnerComposition.singleton
  rw [forms_length,←forms_pushed G o]
  apply real_stable _ _ (.single Step.singleton)
  have hv := real_weaken V
  have Z := real_z S.push
  have H' := H.mono (show Γ.length ≤ (extend Γ).length by simp [extend])
  have T := (algAt_real (lift_push L H) H').i .z .z Z e (weaken v) hv
  exact reader_real T (higher_real L H) (mu_real L H)
    _ _ (seed_real L H) _ _ V

theorem pendingPos_real (n : ℕ) {Γ} {S : EnvRel Γ} {G : Config Γ} {R : Ready G} {o : Form}
    (L : LiftReal S R) (H : Bounded Γ.length o) :
    RealU S (pendingPos n (forms G) o) (pendingPositive n R o H) := by
  induction n generalizing Γ o with
  | zero => exact one_real L H
  | succ n ih =>
    rw [pendingPos,pendingPositive,forms_length,←forms_pushed G o]
    have T := ih (lift_push L H) (active_bounded G o) .z .z (real_z S.push)
    exact reader_real T (higher_real L H) (mu_real L H)
      _ _ (ih L H)

theorem pendingCode_real (n : ℕ) {Γ} {S : EnvRel Γ} {G : Config Γ} {R : Ready G} {o : Form}
    (L : LiftReal S R) (H : Bounded Γ.length o) :
    RealU S (pendingCode n (forms G) o) (pendingExact n R o H) := by
  cases n with
  | zero => exact seed_real L H
  | succ n => exact pendingPos_real n L H

def emptyRel : EnvRel [] := fun j=>Fin.elim0 j

/-- This is the project's literal compact dialogue, not an alternative
valuation or a restriction on the probes of its closed limit nodes. -/
theorem compact_real (n : ℕ) :
    Real emptyRel (compactCode n) (DotConeCompactRank.compactTree n) := by
  have L : LiftReal emptyRel DotConeCompactRank.R0 := fun i=>Fin.elim0 i
  exact pendingCode_real n L (bounded_none 0) .z .z (real_z emptyRel)

#print axioms real_weaken
#print axioms reader_real
#print axioms pendingCode_real
#print axioms compact_real
end LogicUnity.CrossRepo.DotConeRamifiedRead


namespace LogicUnity.CrossRepo.DotConeRamifiedRead
open Ordinal Order
open DotConeOwnerComposition
open DotConeCompactRank (compactTree fundamentalTree)
local notation "htree" => DotConeCompactRank.height
open DotBuchholzReference (level index)

local notation "DT" => DotConeOwnerComposition.Tree
local infixl:70 " ● " => Ex.app

/-- A closed code is examined only at its data head, then at a successor
argument or a natural-number branch, never in a function expression. -/
inductive Child : Ex → Ex → Prop
  | single {e b} : Red e (.s b) → Child b e
  | fan {e f} (n : ℕ) : Red e (.lim f) → Child (f ● .num n) e

theorem child_of_z {a b} (h : Red a .z) (w : Child b a) : False := by
  cases w with
  | single q => cases red_normal_unique h q normal_z (normal_s _)
  | fan n q => cases red_normal_unique h q normal_z (normal_lim _)

theorem child_of_s {a b c} (h : Red a (.s b)) (w : Child c a) : c=b := by
  cases w with
  | single q => exact (Ex.s.inj (red_normal_unique h q (normal_s _) (normal_s _))).symm
  | fan n q => cases red_normal_unique h q (normal_s _) (normal_lim _)

theorem child_of_lim {a b f} (h : Red a (.lim f)) (w : Child b a) :
    ∃ n, b=f ● .num n := by
  cases w with
  | single q => cases red_normal_unique h q (normal_lim _) (normal_s _)
  | fan n q =>
    obtain rfl := Ex.lim.inj (red_normal_unique h q (normal_lim _) (normal_lim _))
    exact ⟨n,rfl⟩

theorem good_closed_acc {r R e} (h : Good r R e) (eq : r=0) : Acc Child e := by
  induction h with
  | z h => exact .intro _ fun _ w=>(child_of_z h w).elim
  | s h _ ih => exact .intro _ fun _ w=>(child_of_s h w).symm ▸ ih
  | lim h _ ih =>
    refine .intro _ ?_
    intro a w
    obtain ⟨n,rfl⟩ := child_of_lim h w
    exact ih n
  | ask h e _ _ => simp [eq] at e

theorem closed_acc {e} (h : stage 0 e) : Acc Child e :=
  good_closed_acc ((stage_iff _ _).1 h) rfl

theorem closed_height_le {e} {t : DT []} (H : Real emptyRel e t) (A : Acc Child e) :
    htree t ≤ A.rank := by
  induction t generalizing e with
  | z =>
    rw [DotConeCompactRank.height]; exact zero_le
  | s t ih =>
    obtain ⟨p,w,P⟩ : Real emptyRel e (.s t) := H
    rw [DotConeCompactRank.height]
    have q := Child.single w
    exact add_one_le_of_lt ((ih P (A.inv q)).trans_lt (A.rank_lt_of_rel q))
  | lim f ih =>
    obtain ⟨p,w,P⟩ : Real emptyRel e (.lim f) := H
    rw [DotConeCompactRank.height]
    exact Ordinal.iSup_le fun n=>let q := Child.fan (n+1) w
      (ih (n+1) (P (n+1)) (A.inv q)).trans (A.rank_lt_of_rel q).le
  | ask j _ _ => exact Fin.elim0 j

/-- The transfinite stage of the ordinary positive arithmetic operator
for G_0. Strict stage decrease is only required of immediate data
children, never of administrative head-reduction steps. -/
inductive StageAt : Ordinal.{0} → Ex → Prop
  | z {a e} : Red e .z → StageAt a e
  | s {a b e p} : Red e (.s p) → b<a → StageAt b p → StageAt a e
  | lim {a e f} (bs : ℕ → Ordinal.{0}) : Red e (.lim f) → (∀ n, bs n < a) →
      (∀ n, StageAt (bs n) (f ● .num n)) → StageAt a e

theorem StageAt.good {a e} (h : StageAt a e) : stage 0 e := by
  induction h with
  | z w => exact stage_stable _ w (stage_z _)
  | s w _ _ ih => exact stage_stable _ w (stage_s ih)
  | lim bs w _ _ ih =>
    exact stage_stable _ w (stage_lim ih)

theorem stage_at_rank {e} (h : stage 0 e) (A : Acc Child e) : StageAt A.rank e := by
  have g := (stage_iff _ _).1 h
  generalize eq : (0 : ℕ) = r at g
  clear h
  induction g with
  | z hz => exact .z hz
  | s hz _ ih =>
    have edge := Child.single hz
    exact .s hz (A.rank_lt_of_rel edge) (ih (A.inv edge))
  | lim hz _ ih =>
    exact .lim (fun n=>(A.inv (Child.fan n hz)).rank) hz
      (fun n=>A.rank_lt_of_rel (Child.fan n hz)) (fun n=>ih n (A.inv (Child.fan n hz)))
  | ask ha lt _ ih => exact (Nat.not_lt_zero _ (eq ▸ lt)).elim

theorem rank_le_stage_at {a e} (h : StageAt a e) (A : Acc Child e) : A.rank ≤ a := by
  induction h with
  | z h =>
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun w=>(child_of_z h w.property).elim
  | @s a b e p h l _ ih =>
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun w=>?_ 
    have eq : w.val=p := child_of_s h w.property
    have bound : (A.inv w.property).rank ≤ b := by
      have e' : w = ⟨p, Child.single h⟩ := Subtype.ext eq
      rw [e']
      exact ih _
    exact succ_le_of_lt (bound.trans_lt l)
  | @lim a e f bs h B _ ih =>
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun w=>?_
    obtain ⟨n,eq⟩ := child_of_lim h w.property
    have bound : (A.inv w.property).rank ≤ bs n := by
      let W := A.inv w.property
      have e' : w = ⟨f ● .num n, Child.fan n h⟩ := Subtype.ext eq
      rw [e']
      exact ih n _
    exact succ_le_of_lt (bound.trans_lt (B n))

noncomputable def entry (n : ℕ) : Ordinal.{0} := (closed_acc (compact_good n)).rank

theorem compact_entry (n : ℕ) : StageAt (entry n) (compactCode n) ∧
    ∀ a, StageAt a (compactCode n) → entry n ≤ a :=
  ⟨stage_at_rank (compact_good n) _,fun _ h=>rank_le_stage_at h _⟩

theorem compact_height_le_entry (n : ℕ) : htree (compactTree n) ≤ entry n :=
  closed_height_le (compact_real n) (closed_acc (compact_good n))

/-- The sole external input for this upper-calibration route is the
finite-ID entry bound for the *ordinary closed* stage operator. -/
theorem cone_up_of_entry_bound
    (proofBound : ∀ d : ℕ, ∃ j, entry d < index (level j)) :
    ∀ m, ∃ j, htree (fundamentalTree m) < index (level j) := by
  intro m
  obtain ⟨j,h⟩ := proofBound (2^(m+1))
  exact ⟨j,(compact_height_le_entry _).trans_lt h⟩


theorem bo_upper_of_entry_bound
    (proofBound : ∀ d : ℕ, ∃ j, entry d < index (level j)) :
    ∃ a ≤ DotBuchholzReference.O, LogicUnity.TrackA.Raw.HasRankRaw
      LogicUnity.Lanes.AstraA.Named.bo a := by
  refine ⟨DotConeCompactRank.mass DotConeCompactRank.Bheight,?_,DotConeCompactRank.exact_bo⟩
  rw [←BOFixedPoint.mass_O]
  apply DotConeCompactRank.mass_normal.monotone
  rw [DotConeCompactRank.Bheight]
  apply Ordinal.iSup_le
  intro m
  obtain ⟨j,h⟩ := cone_up_of_entry_bound proofBound m
  exact (h.trans (Ordinal.typein_lt_type DotBuchholzReference.CutLt _)).le

#print axioms closed_acc
#print axioms compact_entry
#print axioms compact_height_le_entry
#print axioms cone_up_of_entry_bound
#print axioms bo_upper_of_entry_bound
end LogicUnity.CrossRepo.DotConeRamifiedRead

