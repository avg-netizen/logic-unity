import LogicUnity.TrackA.UnitForest
import Mathlib.Computability.Primrec.List

namespace LogicUnity.CrossRepo.UnitForestNumericCalls
open LogicUnity.TrackA

abbrev Bundle := ℕ × ℕ × ℕ

def node (tag i k : ℕ) : ℕ := Nat.pair tag (Nat.pair i k) + 1
def tag (x : ℕ) : ℕ := (x-1).unpair.1
def init (x : ℕ) : ℕ := (x-1).unpair.2.unpair.1
def last (x : ℕ) : ℕ := (x-1).unpair.2.unpair.2

def encode : U → ℕ
  | .nil => 0
  | .child i k => node 1 (encode i) (encode k)
  | .unit i k => node 2 (encode i) (encode k)

@[simp] theorem node_ne_zero (t i k : ℕ) : node t i k ≠ 0 := by simp [node]
@[simp] theorem tag_node (t i k : ℕ) : tag (node t i k) = t := by simp [node,tag]
@[simp] theorem init_node (t i k : ℕ) : init (node t i k) = i := by simp [node,init]
@[simp] theorem last_node (t i k : ℕ) : last (node t i k) = k := by simp [node,last]

theorem init_lt {x : ℕ} (h : x ≠ 0) : init x < x := by
  unfold init
  have h₁ := Nat.unpair_left_le (x-1).unpair.2
  have h₂ := Nat.unpair_right_le (x-1)
  omega

theorem last_lt {x : ℕ} (h : x ≠ 0) : last x < x := by
  unfold last
  have h₁ := Nat.unpair_right_le (x-1).unpair.2
  have h₂ := Nat.unpair_right_le (x-1)
  omega

/-- Same end append as the two U repetition operations. -/
def repeatNode (t n i k : ℕ) : ℕ := (fun b => node t b k)^[n] i

theorem repeatChild (n : ℕ) (i k : U) :
    repeatNode 1 n (encode i) (encode k) = encode (U.rep n i k) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repeatNode,Function.iterate_succ_apply',U.rep,encode,←ih]

theorem repeatUnit (n : ℕ) (i k : U) :
    repeatNode 2 n (encode i) (encode k) = encode (U.repUnit n i k) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repeatNode,Function.iterate_succ_apply',U.repUnit,encode,←ih]

/-- Local arithmetic rule. The first component counts transients, the
second is the M child, the third is the E child at parameter m. -/
def localRule (m x : ℕ) (I K : Bundle) : Bundle :=
  let i := init x
  let k := last x
  let s := tag x
  if x = 0 then (0,0,0)
  else
    (if s = 1 then K.1 else if k = 0 then I.1+1 else K.1,
      if s = 1 then node 1 i K.2.1 else if k = 0 then node 1 i i else node 2 i K.2.1,
      if k = 0 then (if s = 1 then i else node 2 i 0)
      else if tag k = 1 then
        if last k = 0 then repeatNode s (2^m) i (init k)
        else node s i K.2.2
      else node s i K.2.2)

def run (m x : ℕ) : Bundle :=
  if _h : x = 0 then (0,0,0)
  else localRule m x (run m (init x)) (run m (last x))
termination_by x
decreasing_by
  · exact init_lt _h
  · exact last_lt _h

theorem run_zero (m : ℕ) : run m 0 = (0,0,0) := by rw [run]; simp

theorem run_node (m t i k : ℕ) :
    run m (node t i k) = localRule m (node t i k) (run m i) (run m k) := by
  rw [run]; simp

theorem repr_of_nil (u : U) : encode u = 0 ↔ u = .nil := by
  cases u <;> simp [encode]

theorem run_correct (m : ℕ) :
    ∀ u : U, run m (encode u) = (u.steps, encode u.M, encode (u.E m))
  | .nil => by simp [encode,U.steps,U.M,U.E,run_zero]
  | .child i k => by
    have hI := run_correct m i
    have hK := run_correct m k
    cases k with
    | nil => simp [encode,run_node,run_zero,localRule,U.steps,U.M,U.E]
    | child j k =>
      cases k <;>
        simp_all [encode,run_node,localRule,U.steps,U.M,U.E,repeatChild]
    | unit j l => simp_all [encode,run_node,localRule,U.steps,U.M,U.E]
  | .unit i l => by
    have hI := run_correct m i
    have hL := run_correct m l
    cases l with
    | nil => simp [encode,run_node,localRule,hI,U.steps,U.M,U.E]
    | child j k =>
      cases k <;>
        simp_all [encode,run_node,localRule,U.steps,U.M,U.E,repeatUnit]
    | unit j l => simp_all [encode,run_node,localRule,U.steps,U.M,U.E]

theorem node_primitive {A : Type*} [Primcodable A] {t i k : A → ℕ}
    (ht : Primrec t) (hi : Primrec i) (hk : Primrec k) :
    Primrec fun a => node (t a) (i a) (k a) :=
  Primrec.succ.comp (Primrec₂.natPair.comp ht (Primrec₂.natPair.comp hi hk))

theorem tag_primitive : Primrec tag :=
  Primrec.fst.comp (Primrec.unpair.comp Primrec.pred)

theorem init_primitive : Primrec init :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.pred)))

theorem last_primitive : Primrec last :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.pred)))

theorem pow2_primitive : Primrec (fun n : ℕ => (2:ℕ)^n) := by
  refine (Primrec.nat_iterate Primrec.id (Primrec.const (1:ℕ))
    ((Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂)).of_eq ?_
  intro n
  change (fun x : ℕ => 2*x)^[n] 1 = 2^n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ,Nat.mul_comm]

theorem repeat_primitive {A : Type*} [Primcodable A] {t n i k : A → ℕ}
    (ht : Primrec t) (hn : Primrec n) (hi : Primrec i) (hk : Primrec k) :
    Primrec fun a => repeatNode (t a) (n a) (i a) (k a) :=
  Primrec.nat_iterate hn hi
    ((node_primitive (ht.comp Primrec.fst) Primrec.snd (hk.comp Primrec.fst)).to₂)

theorem localRule_primitive {A : Type*} [Primcodable A]
    {m x : A → ℕ} {I K : A → Bundle}
    (hm : Primrec m) (hx : Primrec x) (hI : Primrec I) (hK : Primrec K) :
    Primrec fun z => localRule (m z) (x z) (I z) (K z) := by
  have hs := tag_primitive.comp hx
  have hi := init_primitive.comp hx
  have hk := last_primitive.comp hx
  have hs1 := Primrec.eq.comp hs (Primrec.const (1:ℕ))
  have hk0 := Primrec.eq.comp hk (Primrec.const (0:ℕ))
  have hk1 := Primrec.eq.comp (tag_primitive.comp hk) (Primrec.const (1:ℕ))
  have hl0 := Primrec.eq.comp (last_primitive.comp hk) (Primrec.const (0:ℕ))
  have hK1 := Primrec.fst.comp hK
  have hK2 := Primrec.fst.comp (Primrec.snd.comp hK)
  have hK3 := Primrec.snd.comp (Primrec.snd.comp hK)
  unfold localRule
  exact Primrec.ite (Primrec.eq.comp hx (Primrec.const (0:ℕ))) (Primrec.const (0,0,0))
    (Primrec.pair
      (Primrec.ite hs1 hK1 (Primrec.ite hk0 (Primrec.succ.comp (Primrec.fst.comp hI)) hK1))
      (Primrec.pair
        (Primrec.ite hs1 (node_primitive (Primrec.const 1) hi hK2)
          (Primrec.ite hk0 (node_primitive (Primrec.const 1) hi hi)
            (node_primitive (Primrec.const 2) hi hK2)))
        (Primrec.ite hk0 (Primrec.ite hs1 hi (node_primitive (Primrec.const 2) hi (Primrec.const 0)))
          (Primrec.ite hk1 (Primrec.ite hl0
            (repeat_primitive hs (pow2_primitive.comp hm) hi (init_primitive.comp hk))
            (node_primitive hs hi hK3)) (node_primitive hs hi hK3)))))

def tabStep (m : ℕ) (L : List Bundle) : Option Bundle :=
  some (localRule m L.length (L.getD (init L.length) (0,0,0))
    (L.getD (last L.length) (0,0,0)))

theorem tabStep_primitive : Primrec₂ tabStep := by
  apply Primrec₂.option_some_iff.2
  change Primrec (fun p : ℕ × List Bundle => localRule p.1 p.2.length
    (p.2.getD (init p.2.length) (0,0,0)) (p.2.getD (last p.2.length) (0,0,0)))
  apply localRule_primitive Primrec.fst (Primrec.list_length.comp Primrec.snd)
  · exact (Primrec.list_getD _).comp Primrec.snd (init_primitive.comp (Primrec.list_length.comp Primrec.snd))
  · exact (Primrec.list_getD _).comp Primrec.snd (last_primitive.comp (Primrec.list_length.comp Primrec.snd))

theorem run_primitive : Primrec₂ run := by
  apply Primrec.nat_strong_rec run tabStep_primitive
  intro m x
  by_cases h : x = 0
  · subst x
    simp [tabStep,localRule,run_zero]
  have hi := init_lt h
  have hk := last_lt h
  unfold tabStep
  rw [List.length_map,List.length_range]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range hi,List.getElem?_range hk,Option.map_some,Option.getD_some]
  conv_rhs => rw [run, dif_neg h]

/-- Literal call interface on unit forests: no call at nil, index 0
at a transient or successor, and E(index+1) at a limit. -/
def unitCall (u : U) (j : ℕ) : Option U :=
  if u.steps = 0 then
    match u with
    | .nil => none
    | .child i .nil => if j = 0 then some i else none
    | .child i (.child k l) => some (U.E (j+1) (.child i (.child k l)))
    | .child i (.unit k l) => some (U.E (j+1) (.child i (.unit k l)))
    | .unit i l => some (U.E (j+1) (.unit i l))
  else if j = 0 then some u.M else none

def call (x j : ℕ) : Option ℕ :=
  if (run 0 x).1 = 0 then
    if x = 0 then none
    else if tag x = 1 then
      if last x = 0 then (if j = 0 then some (init x) else none)
      else some (run (j+1) x).2.2
    else some (run (j+1) x).2.2
  else if j = 0 then some (run 0 x).2.1 else none

theorem call_primitive : Primrec₂ call := by
  have A : Primrec (fun p : ℕ × ℕ => run 0 p.1) :=
    run_primitive.comp (Primrec.const 0) Primrec.fst
  have B : Primrec (fun p : ℕ × ℕ => run (p.2+1) p.1) :=
    run_primitive.comp (Primrec.succ.comp Primrec.snd) Primrec.fst
  have hStep := Primrec.fst.comp A
  have hM := Primrec.fst.comp (Primrec.snd.comp A)
  have hE := Primrec.snd.comp (Primrec.snd.comp B)
  have hE' := Primrec.option_some_iff.2 hE
  have hi := init_primitive.comp (Primrec.fst (α:=ℕ) (β:=ℕ))
  have ht := tag_primitive.comp (Primrec.fst (α:=ℕ) (β:=ℕ))
  have hk := last_primitive.comp (Primrec.fst (α:=ℕ) (β:=ℕ))
  have pj := Primrec.eq.comp (Primrec.snd (α:=ℕ) (β:=ℕ)) (Primrec.const (0:ℕ))
  exact Primrec.ite (Primrec.eq.comp hStep (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const none)
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1))
        (Primrec.ite (Primrec.eq.comp hk (Primrec.const 0))
          (Primrec.ite pj (Primrec.option_some_iff.2 hi) (Primrec.const none)) hE') hE'))
    (Primrec.ite pj (Primrec.option_some_iff.2 hM) (Primrec.const none))

theorem call_correct (u : U) (j : ℕ) : call (encode u) j = (unitCall u j).map encode := by
  unfold call unitCall
  rw [run_correct,run_correct]
  dsimp
  split
  · cases u with
    | nil => simp [encode]
    | child i k => cases k <;> simp [encode]
    | unit i l => simp [encode]
  · split_ifs <;> rfl

theorem call_limit {u : U} (hu : u.Lim) (j : ℕ) :
    call (encode u) j = some (encode (u.E (j+1))) := by
  rw [call_correct]
  unfold unitCall
  rw [if_pos hu.steps_eq]
  cases u with
  | nil => exact hu.elim
  | child i k =>
    cases k with
    | nil => exact (hu.1 rfl).elim
    | child _ _ => rfl
    | unit _ _ => rfl
  | unit i l => rfl

theorem call_transient {u : U} (hu : u.steps ≠ 0) (j : ℕ) :
    call (encode u) j = if j = 0 then some (encode u.M) else none := by
  rw [call_correct]
  simp [unitCall,hu]

theorem call_successor (i : U) (j : ℕ) :
    call (encode (.child i .nil)) j = if j = 0 then some (encode i) else none := by
  rw [call_correct]
  simp [unitCall,U.steps]

theorem node_reconstruct {x : ℕ} (h : x ≠ 0) : node (tag x) (init x) (last x) = x := by
  unfold node tag init last
  rw [Nat.pair_unpair,Nat.pair_unpair,Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.pos_of_ne_zero h))]

theorem encode_injective : Function.Injective encode := by
  intro a
  induction a with
  | nil =>
    intro b h
    exact ((repr_of_nil b).1 h.symm).symm
  | child i k ihI ihK =>
    intro b h
    cases b with
    | nil => simp [encode] at h
    | unit j l => simpa [encode] using congrArg tag h
    | child j l =>
      have hi : encode i = encode j := by simpa [encode] using congrArg init h
      have hk : encode k = encode l := by simpa [encode] using congrArg last h
      rw [ihI hi,ihK hk]
  | unit i k ihI ihK =>
    intro b h
    cases b with
    | nil => simp [encode] at h
    | child j l => simpa [encode] using congrArg tag h
    | unit j l =>
      have hi : encode i = encode j := by simpa [encode] using congrArg init h
      have hk : encode k = encode l := by simpa [encode] using congrArg last h
      rw [ihI hi,ihK hk]

def validHead (x : ℕ) : Bool := decide (tag x = 1 ∨ tag x = 2)

def good (x : ℕ) : Bool :=
  if _h : x = 0 then true else validHead x && good (init x) && good (last x)
termination_by x
decreasing_by
  · exact init_lt _h
  · exact last_lt _h

theorem good_encode (u : U) : good (encode u) = true := by
  induction u with
  | nil => rw [encode,good]; simp
  | child i k ihI ihK =>
    rw [encode,good]
    simp [validHead,ihI,ihK]
  | unit i k ihI ihK =>
    rw [encode,good]
    simp [validHead,ihI,ihK]

theorem good_iff (x : ℕ) : good x = true ↔ ∃ u, encode u = x := by
  constructor
  · induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hg
      by_cases hx : x = 0
      · exact ⟨.nil,hx.symm⟩
      · rw [good,dif_neg hx] at hg
        have hA := Bool.and_eq_true_iff.1 hg
        have hB := Bool.and_eq_true_iff.1 hA.1
        obtain ⟨i,hi⟩ := ih _ (init_lt hx) hB.2
        obtain ⟨k,hk⟩ := ih _ (last_lt hx) hA.2
        have ht : tag x = 1 ∨ tag x = 2 := of_decide_eq_true hB.1
        rcases ht with h1|h2
        · exact ⟨.child i k,by rw [encode,hi,hk,←h1,node_reconstruct hx]⟩
        · exact ⟨.unit i k,by rw [encode,hi,hk,←h2,node_reconstruct hx]⟩
  · rintro ⟨u,rfl⟩
    exact good_encode u

def validTab (L : List Bool) : Option Bool :=
  some (if L.length = 0 then true else validHead L.length &&
    L.getD (init L.length) false && L.getD (last L.length) false)

theorem validHead_primitive : Primrec validHead :=
  ((Primrec.eq.comp tag_primitive (Primrec.const (1:ℕ))).or
    (Primrec.eq.comp tag_primitive (Primrec.const (2:ℕ)))).decide

theorem validTab_primitive : Primrec validTab :=
  Primrec.option_some_iff.2
    (Primrec.ite (Primrec.eq.comp Primrec.list_length (Primrec.const 0)) (Primrec.const true)
      (Primrec.and.comp
        (Primrec.and.comp (validHead_primitive.comp Primrec.list_length)
          ((Primrec.list_getD false).comp Primrec.id (init_primitive.comp Primrec.list_length)))
        ((Primrec.list_getD false).comp Primrec.id (last_primitive.comp Primrec.list_length))))

theorem good_primitive : Primrec good := by
  have pr : Primrec₂ (fun (_ : Unit) x => good x) := by
    apply Primrec.nat_strong_rec (fun (_ : Unit) x => good x) (validTab_primitive.comp₂ Primrec₂.right)
    intro _ x
    by_cases h : x = 0
    · subst x; rw [good]; simp [validTab]
    unfold validTab
    rw [List.length_map,List.length_range]
    simp only [h,if_false,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_range (init_lt h),List.getElem?_range (last_lt h),
      Option.map_some,Option.getD_some]
    conv_rhs => rw [good,dif_neg h]
  exact pr.comp (Primrec.const ()) Primrec.id

/-- Arithmetical graph, with the domain check built in.  State a raw
edge with its literal call parameter, not an unbounded existential. -/
def edgeCode (p j q : ℕ) : Bool :=
  good p && decide (call p j = some q)

theorem edgeCode_primitive :
    Primrec (fun x : ℕ × ℕ × ℕ => edgeCode x.1 x.2.1 x.2.2) := by
  unfold edgeCode
  exact Primrec.and.comp (good_primitive.comp Primrec.fst)
    ((Primrec.eq.comp (call_primitive.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.option_some_iff.2 (Primrec.snd.comp Primrec.snd))).decide)

theorem edgeCode_spec (p j q : ℕ) : edgeCode p j q = true ↔
    ∃ u v, encode u = p ∧ encode v = q ∧ unitCall u j = some v := by
  simp only [edgeCode,Bool.and_eq_true_iff,decide_eq_true_eq,good_iff]
  constructor
  · rintro ⟨⟨u,rfl⟩,h⟩
    rw [call_correct] at h
    obtain ⟨v,ev,hv⟩ := Option.map_eq_some_iff.mp h
    exact ⟨u,v,rfl,hv,ev⟩
  · rintro ⟨u,v,rfl,rfl,h⟩
    exact ⟨⟨u,rfl⟩,by rw [call_correct,h]; rfl⟩

end LogicUnity.CrossRepo.UnitForestNumericCalls

#print axioms LogicUnity.CrossRepo.UnitForestNumericCalls.run_correct
#print axioms LogicUnity.CrossRepo.UnitForestNumericCalls.run_primitive
#print axioms LogicUnity.CrossRepo.UnitForestNumericCalls.call_primitive
#print axioms LogicUnity.CrossRepo.UnitForestNumericCalls.call_correct
#print axioms LogicUnity.CrossRepo.UnitForestNumericCalls.call_limit
#print axioms LogicUnity.CrossRepo.UnitForestNumericCalls.encode_injective
#print axioms LogicUnity.CrossRepo.UnitForestNumericCalls.good_iff
#print axioms LogicUnity.CrossRepo.UnitForestNumericCalls.good_primitive
#print axioms LogicUnity.CrossRepo.UnitForestNumericCalls.edgeCode_primitive
#print axioms LogicUnity.CrossRepo.UnitForestNumericCalls.edgeCode_spec

