import LogicUnity.CrossRepo.UnitForestSyntacticReifier
import LogicUnity.CrossRepo.UnitForestArithmeticReversal

namespace LogicUnity.CrossRepo.UnitForestCompressedPrimitive

open LogicUnity.TrackA EffectiveSelfIndexedEpsilon EffectiveSelfIndexedEpsilonOrder
open UnitForestNumericCalls (node tag init last tag_node init_node last_node node_ne_zero
  init_lt last_lt node_primitive tag_primitive init_primitive last_primitive)
open UnitForestNumericNormalization (codeFold codeFold_zero codeFold_node codeFold_primitive)

def enc : Code → ℕ
  | .zero => 0
  | .eps i => node 1 (enc i) 0
  | .node e n r => node 2 (enc e) (node 3 n (enc r))

@[simp] theorem enc_zero : enc .zero=0 := rfl
@[simp] theorem enc_eps (i : Code) : enc (.eps i)=node 1 (enc i) 0 := rfl
@[simp] theorem enc_node (e : Code) (n : ℕ) (r : Code) : enc (.node e n r)=node 2 (enc e) (node 3 n (enc r)) := rfl

theorem enc_inj : Function.Injective enc := by
  intro a
  induction a with
  | zero =>
    intro b h
    cases b with
    | zero => rfl
    | eps b => exact (node_ne_zero _ _ _ h.symm).elim
    | node e n r => exact (node_ne_zero _ _ _ h.symm).elim
  | eps a ih =>
    intro b h
    cases b with
    | zero => simp at h
    | eps b =>
      have e := congrArg init h
      simp only [enc_eps,init_node] at e
      rw [ih e]
    | node e n r =>
      have t := congrArg tag h
      simp at t
  | node a k r ihA ihR =>
    intro b h
    cases b with
    | zero => simp at h
    | eps b =>
      have t := congrArg tag h
      simp at t
    | node e n s =>
      have x := congrArg init h
      have y := congrArg (init ∘ last) h
      have z := congrArg (last ∘ last) h
      simp only [enc_node,Function.comp_apply,init_node,last_node] at x y z
      rw [ihA x,y,ihR z]

theorem enc_ne {a : Code} : enc a ≠ 0 ↔ a ≠ .zero := by
  constructor
  · rintro h rfl; exact h rfl
  · intro h e; exact h (enc_inj (show enc a=enc .zero from e))

def headC (x : ℕ) : ℕ := if tag x = 2 then init x else x
def coeffC (x : ℕ) : ℕ := if tag x = 2 then init (last x) else 1
def tailC (x : ℕ) : ℕ := if tag x = 2 then last (last x) else 0

theorem headC_primitive : Primrec headC :=
  Primrec.ite (Primrec.eq.comp tag_primitive (Primrec.const 2)) init_primitive Primrec.id
theorem coeffC_primitive : Primrec coeffC :=
  Primrec.ite (Primrec.eq.comp tag_primitive (Primrec.const 2))
    (init_primitive.comp last_primitive) (Primrec.const 1)
theorem tailC_primitive : Primrec tailC :=
  Primrec.ite (Primrec.eq.comp tag_primitive (Primrec.const 2))
    (last_primitive.comp last_primitive) (Primrec.const 0)

@[simp] theorem headC_enc (c : Code) : headC (enc c)=enc c.head := by cases c <;> simp [headC,Code.head,show tag 0=0 from rfl]
@[simp] theorem coeffC_enc (c : Code) : coeffC (enc c)=c.coeff := by cases c <;> simp [coeffC,Code.coeff,show tag 0=0 from rfl]
@[simp] theorem tailC_enc (c : Code) : tailC (enc c)=enc c.tail := by cases c <;> simp [tailC,Code.tail,show tag 0=0 from rfl]

def cmpRule (get : ℕ → Bool) (x y : ℕ) : Bool :=
  if x=0 then decide (y≠0)
  else if y=0 then false
  else if tag x=1 then
    if tag y=1 then get (Nat.pair (init x) (init y))
    else get (Nat.pair x (init y)) ||
      decide (x=init y ∧ (1<coeffC y ∨ (1=coeffC y ∧ tailC y≠0)))
  else if tag y=1 then get (Nat.pair (init x) y)
  else get (Nat.pair (init x) (init y)) ||
    (decide (init x=init y) && (decide (coeffC x<coeffC y) ||
      (decide (coeffC x=coeffC y) && get (Nat.pair (tailC x) (tailC y)))))

def lessTable (z : ℕ) : Bool :=
  cmpRule (fun w => if _h : w<z then lessTable w else false) z.unpair.1 z.unpair.2
termination_by z

def lessC (x y : ℕ) : Bool := lessTable (Nat.pair x y)

theorem cmpRule_primitive :
    Primrec (fun p : List Bool × ℕ × ℕ => cmpRule (fun w=>p.1.getD w false) p.2.1 p.2.2) := by
  let x : List Bool × ℕ × ℕ → ℕ := fun p=>p.2.1
  let y : List Bool × ℕ × ℕ → ℕ := fun p=>p.2.2
  have px : Primrec x := Primrec.fst.comp Primrec.snd
  have py : Primrec y := Primrec.snd.comp Primrec.snd
  have ix := init_primitive.comp px
  have iy := init_primitive.comp py
  have cx := coeffC_primitive.comp px
  have cy := coeffC_primitive.comp py
  have tx := tailC_primitive.comp px
  have ty := tailC_primitive.comp py
  have get {f g : List Bool × ℕ × ℕ → ℕ} (pf : Primrec f) (pg : Primrec g) :
      Primrec (fun p : List Bool × ℕ × ℕ => p.1.getD (Nat.pair (f p) (g p)) false) :=
    (Primrec.list_getD false).comp Primrec.fst (Primrec₂.natPair.comp pf pg)
  unfold cmpRule
  exact Primrec.ite (Primrec.eq.comp px (Primrec.const 0))
    ((Primrec.eq.comp py (Primrec.const 0)).not).decide
    (Primrec.ite (Primrec.eq.comp py (Primrec.const 0)) (Primrec.const false)
      (Primrec.ite (Primrec.eq.comp (tag_primitive.comp px) (Primrec.const 1))
        (Primrec.ite (Primrec.eq.comp (tag_primitive.comp py) (Primrec.const 1))
          (get ix iy)
          (Primrec.or.comp (get px iy)
            (((Primrec.eq.comp px iy).and ((Primrec.nat_lt.comp (Primrec.const 1) cy).or
              ((Primrec.eq.comp (Primrec.const 1) cy).and
                (Primrec.eq.comp ty (Primrec.const 0)).not)))).decide))
        (Primrec.ite (Primrec.eq.comp (tag_primitive.comp py) (Primrec.const 1)) (get ix py)
          (Primrec.or.comp (get ix iy)
            (Primrec.and.comp (Primrec.eq.comp ix iy).decide
              (Primrec.or.comp (Primrec.nat_lt.comp cx cy).decide
                (Primrec.and.comp (Primrec.eq.comp cx cy).decide (get tx ty))))))))

theorem lessTable_primitive : Primrec lessTable := by
  let tab (_ : Unit) (L : List Bool) : Option Bool :=
    some (cmpRule (fun w=>L.getD w false) L.length.unpair.1 L.length.unpair.2)
  have up := Primrec.unpair.comp (Primrec.list_length (α:=Bool))
  have t : Primrec₂ tab := (Primrec₂.option_some_iff.2
    ((cmpRule_primitive.comp (Primrec.pair Primrec.id up)).comp₂ Primrec₂.right))
  have p : Primrec₂ (fun (_ : Unit) k=>lessTable k) := by
    apply Primrec.nat_strong_rec _ t
    intro _ x
    rw [lessTable]
    unfold tab
    rw [List.length_map,List.length_range]
    have e : (fun w => ((List.range x).map fun i => lessTable i).getD w false) =
        fun w=>if h:w<x then lessTable w else false := by
      funext w
      simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
      split <;> simp_all
    rw [e]
  exact p.comp (Primrec.const ()) Primrec.id

theorem lessC_primitive : Primrec₂ lessC := lessTable_primitive.comp Primrec₂.natPair

theorem lessC_rec (x y : ℕ) :
    lessC x y = cmpRule (fun w=>if w<Nat.pair x y then lessTable w else false) x y := by
  unfold lessC
  rw [lessTable,Nat.unpair_pair]
  rfl

theorem pair_both {a b c d : ℕ} (ab : a<b) (cd : c<d) : Nat.pair a c < Nat.pair b d :=
  (Nat.pair_lt_pair_left c ab).trans (Nat.pair_lt_pair_right b cd)

theorem ini_lt_eps (x : Code) : enc x < enc (.eps x) := by
  simpa only [enc_eps,init_node] using (init_lt (node_ne_zero 1 (enc x) 0))

theorem ini_lt_node (x : Code) (n : ℕ) (y : Code) : enc x < enc (.node x n y) := by
  simpa only [enc_node,init_node] using (init_lt (node_ne_zero 2 (enc x) (node 3 n (enc y))))

theorem tail_lt_node (x : Code) (n : ℕ) (y : Code) : enc y < enc (.node x n y) := by
  have a := last_lt (node_ne_zero 3 n (enc y))
  have b := last_lt (node_ne_zero 2 (enc x) (node 3 n (enc y)))
  simp only [last_node] at a b
  exact a.trans b

theorem lessC_exact (a b : Code) : lessC (enc a) (enc b) = less a b := by
  cases a with
  | zero => cases b <;> simp [lessC_rec,cmpRule,less]
  | eps i =>
    cases b with
    | zero => simp [lessC_rec,cmpRule,less]
    | eps j =>
      have lt := pair_both (ini_lt_eps i) (ini_lt_eps j)
      rw [lessC_rec,less]
      simp only [cmpRule,enc_eps,node_ne_zero,if_false,tag_node,if_true,init_node]
      split_ifs with h
      · exact lessC_exact i j
      · exact (h (by simpa only [enc_eps] using lt)).elim
    | node e n r =>
      have lt := Nat.pair_lt_pair_right (enc (.eps i)) (ini_lt_node e n r)
      rw [lessC_rec,less]
      simp only [cmpRule,enc_eps,enc_node,node_ne_zero,if_false,tag_node,if_true,init_node,
        coeffC,tailC,last_node,show (2:ℕ)≠1 by decide]
      have h := lessC_exact (.eps i) e
      change lessTable _ = _ at h
      rw [enc_eps] at h
      have vv : (enc r ≠ 0) = (r ≠ .zero) := propext enc_ne
      have ee : (node 1 (enc i) 0 = enc e) = (Code.eps i=e) := propext
        ⟨fun h=>enc_inj h,congrArg enc⟩
      simp only [if_pos (by simpa only [enc_eps,enc_node] using lt),h,vv,ee]
  | node e n r =>
    cases b with
    | zero => simp [lessC_rec,cmpRule,less]
    | eps i =>
      have lt := Nat.pair_lt_pair_left (enc (.eps i)) (ini_lt_node e n r)
      rw [lessC_rec,less]
      simp only [cmpRule,enc_eps,enc_node,node_ne_zero,if_false,tag_node,if_true,init_node,
        show (2:ℕ)≠1 by decide]
      exact (if_pos (by simpa only [enc_eps,enc_node] using lt)).trans (lessC_exact e (.eps i))
    | node f k s =>
      have h1 := pair_both (ini_lt_node e n r) (ini_lt_node f k s)
      have h2 := pair_both (tail_lt_node e n r) (tail_lt_node f k s)
      rw [lessC_rec,less]
      simp only [cmpRule,enc_node,node_ne_zero,if_false,tag_node,init_node,coeffC,tailC,last_node,
        show (2:ℕ)≠1 by decide,if_true]
      have re := lessC_exact e f
      have rr := lessC_exact r s
      change lessTable _ = _ at re rr
      have eq : (enc e=enc f) = (e=f) := propext ⟨fun h=>enc_inj h,congrArg enc⟩
      simp only [if_pos (by simpa only [enc_node] using h1),if_pos (by simpa only [enc_node] using h2),eq,re,rr]
termination_by sizeOf a + sizeOf b
decreasing_by all_goals simp_wf; all_goals omega

def pack (e n r : ℕ) : ℕ := node 2 e (node 3 n r)
def powC (x : ℕ) : ℕ := if tag x=1 then x else pack x 1 0
def makeC (e n r : ℕ) : ℕ := if tag e=1 ∧ n=1 ∧ r=0 then e else pack e n r

theorem pack_primitive {α : Type*} [Primcodable α] {e n r : α → ℕ}
    (he : Primrec e) (hn : Primrec n) (hr : Primrec r) : Primrec (fun x=>pack (e x) (n x) (r x)) :=
  node_primitive (Primrec.const 2) he (node_primitive (Primrec.const 3) hn hr)

theorem powC_primitive : Primrec powC :=
  Primrec.ite (Primrec.eq.comp tag_primitive (Primrec.const 1)) Primrec.id
    (pack_primitive Primrec.id (Primrec.const 1) (Primrec.const 0))

theorem makeC_primitive {α : Type*} [Primcodable α] {e n r : α → ℕ}
    (he : Primrec e) (hn : Primrec n) (hr : Primrec r) : Primrec (fun x=>makeC (e x) (n x) (r x)) :=
  Primrec.ite ((Primrec.eq.comp (tag_primitive.comp he) (Primrec.const 1)).and
    ((Primrec.eq.comp hn (Primrec.const 1)).and (Primrec.eq.comp hr (Primrec.const 0))))
    he (pack_primitive he hn hr)

@[simp] theorem powC_exact (e : Code) : powC (enc e) = enc (power e) := by
  cases e <;> simp [powC,pack,power,show tag 0=0 from rfl]

@[simp] theorem makeC_exact (e r : Code) (n : ℕ) : makeC (enc e) n (enc r) = enc (makeNode e n r) := by
  have zero : (enc r=0) = (r=.zero) := propext
    ⟨fun e=>enc_inj (show enc r=enc .zero from e),fun e=>e.symm ▸ rfl⟩
  cases e <;> simp [makeC,pack,makeNode,Code.isAtom,zero,show tag 0=0 from rfl]
  split <;> rfl

def plusStep (y : ℕ) (z : ℕ × ℕ × ℕ) : ℕ :=
  let x := z.1
  if tag x=3 then z.2.2
  else if x=0 then y
  else if y=0 then x
  else if lessC (headC x) (headC y) then y
  else if headC x=headC y then makeC (headC y) (coeffC x+coeffC y) (tailC y)
  else makeC (headC x) (coeffC x) z.2.2

def plusC (x y : ℕ) : ℕ := codeFold plusStep y x

theorem plusStep_primitive : Primrec₂ plusStep := by
  have x := Primrec.fst.comp (Primrec.snd (α:=ℕ) (β:=ℕ × ℕ × ℕ))
  have h := headC_primitive.comp x
  have k := headC_primitive.comp (Primrec.fst (α:=ℕ) (β:=ℕ × ℕ × ℕ))
  have c := coeffC_primitive.comp x
  have l := coeffC_primitive.comp (Primrec.fst (α:=ℕ) (β:=ℕ × ℕ × ℕ))
  have r := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd (α:=ℕ) (β:=ℕ × ℕ × ℕ)))
  exact (Primrec.ite (Primrec.eq.comp (tag_primitive.comp x) (Primrec.const 3)) r
    (Primrec.ite (Primrec.eq.comp x (Primrec.const 0)) Primrec.fst
      (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) x
        (Primrec.ite (Primrec.eq.comp (lessC_primitive.comp h k) (Primrec.const true)) Primrec.fst
          (Primrec.ite (Primrec.eq.comp h k)
            (makeC_primitive k (Primrec.nat_add.comp c l) (tailC_primitive.comp Primrec.fst))
            (makeC_primitive h c r)))))).to₂

theorem plusC_primitive : Primrec₂ plusC :=
  ((codeFold_primitive plusStep_primitive).comp Primrec.snd Primrec.fst).to₂

@[simp] theorem plusC_zero (y : ℕ) : plusC 0 y=y := by
  simp [plusC,codeFold_zero,plusStep,show tag 0=0 from rfl]

theorem plusC_payload (y n r : ℕ) : plusC (node 3 n r) y = plusC r y := by
  simp [plusC,codeFold_node,plusStep]

theorem plusC_node (y t i k : ℕ) :
    plusC (node t i k) y = plusStep y (node t i k,plusC i y,plusC k y) :=
  codeFold_node plusStep y t i k

theorem plusC_eq_nonzero {a b : Code} (ha : a≠.zero) (hb : b≠.zero) :
    plusC (enc a) (enc b) =
      if less a.head b.head then enc b else
      if a.head=b.head then enc (makeNode b.head (a.coeff+b.coeff) b.tail)
      else makeC (enc a.head) a.coeff (plusC (enc a.tail) (enc b)) := by
  have hn := enc_ne.2 ha
  have nn := enc_ne.2 hb
  have eq : (enc a.head = enc b.head) = (a.head=b.head) :=
    propext ⟨fun h=>enc_inj h,congrArg enc⟩
  have tag3 : tag (enc a)≠3 := by cases a <;> simp [show tag 0=0 from rfl]
  have fold : plusC (enc a) (enc b) = plusStep (enc b)
      (enc a,plusC (init (enc a)) (enc b),plusC (last (enc a)) (enc b)) := by
    cases a with
    | zero => exact (ha rfl).elim
    | eps i => simpa using plusC_node (enc b) 1 (enc i) 0
    | node e n r => simpa using plusC_node (enc b) 2 (enc e) (node 3 n (enc r))
  have T : plusC (last (enc a)) (enc b) = plusC (enc a.tail) (enc b) := by
    cases a with
    | zero => exact (ha rfl).elim
    | eps i => simp [Code.tail]
    | node e n r => simp [Code.tail,plusC_payload]
  rw [fold]
  simp only [plusStep,tag3,hn,nn,if_false,headC_enc,lessC_exact,coeffC_enc,tailC_enc,eq,makeC_exact,T]

theorem plusC_exact (a b : Code) : plusC (enc a) (enc b)=enc (plus a b) := by
  by_cases az : a=.zero
  · subst a; rw [enc_zero,plusC_zero,plus_zero_left]
  by_cases bz : b=.zero
  · subst b
    rw [plus_zero_right]
    cases a <;> simp [plusC,plusStep,codeFold_node,codeFold_zero,show tag 0=0 from rfl]
  rw [plusC_eq_nonzero az bz,plus_unfold az bz]
  split
  · rfl
  split
  · rfl
  · rw [plusC_exact a.tail b,makeC_exact]
termination_by a.weight
decreasing_by exact tail_weight_lt az

def validStep (_ : Unit) (z : ℕ × ℕ × ℕ) : ℕ :=
  let x := z.1
  if x=0 then 1
  else if tag x=3 then z.2.2
  else if tag x=1 then z.2.1
  else if z.2.1=1 ∧ z.2.2=1 ∧ 0<coeffC x ∧ lessC (tailC x) (powC (headC x))=true ∧
      ¬(tag (headC x)=1 ∧ coeffC x=1 ∧ tailC x=0) then 1 else 0

def validC (x : ℕ) : ℕ := codeFold validStep () x

theorem validStep_primitive : Primrec₂ validStep := by
  have x := Primrec.fst.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ))
  have h := headC_primitive.comp x
  have c := coeffC_primitive.comp x
  have t := tailC_primitive.comp x
  have l := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ)))
  have r := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ)))
  exact (Primrec.ite (Primrec.eq.comp x (Primrec.const 0)) (Primrec.const 1)
    (Primrec.ite (Primrec.eq.comp (tag_primitive.comp x) (Primrec.const 3)) r
      (Primrec.ite (Primrec.eq.comp (tag_primitive.comp x) (Primrec.const 1)) l
        (Primrec.ite ((Primrec.eq.comp l (Primrec.const 1)).and
          ((Primrec.eq.comp r (Primrec.const 1)).and ((Primrec.nat_lt.comp (Primrec.const 0) c).and
            ((Primrec.eq.comp (lessC_primitive.comp t (powC_primitive.comp h)) (Primrec.const true)).and
              ((Primrec.eq.comp (tag_primitive.comp h) (Primrec.const 1)).and
                ((Primrec.eq.comp c (Primrec.const 1)).and (Primrec.eq.comp t (Primrec.const 0)))).not))))
          (Primrec.const 1) (Primrec.const 0))))).to₂

theorem validC_primitive : Primrec validC := (codeFold_primitive validStep_primitive).comp (Primrec.const ()) Primrec.id

theorem valid_payload (n r : ℕ) : validC (node 3 n r) = validC r := by
  simp [validC,codeFold_node,validStep]

theorem validC_node (t i k : ℕ) :
    validC (node t i k) = validStep () (node t i k,validC i,validC k) :=
  codeFold_node validStep () t i k

theorem validC_exact (a : Code) : validC (enc a) = if valid a then 1 else 0 := by
  induction a with
  | zero => simp [validC,codeFold_zero,validStep,valid]
  | eps i ih =>
    rw [enc_eps,validC_node]
    simp [validStep,ih,valid]
  | node e n r ihE ihR =>
    have vn := validC_node 2 (enc e) (node 3 n (enc r))
    change validC (enc (.node e n r)) =
      validStep () (enc (.node e n r),validC (enc e),validC (node 3 n (enc r))) at vn
    have h : tag (enc (.node e n r)) = 2 := tag_node ..
    have no : enc (.node e n r) ≠ 0 := node_ne_zero 2 (enc e) (node 3 n (enc r))
    rw [vn]
    simp only [validStep,no,if_false,h,show (2:ℕ)≠3 by decide,show (2:ℕ)≠1 by decide,
      coeffC_enc,headC_enc,tailC_enc,Code.coeff,Code.head,Code.tail,valid_payload,ihE,ihR,
      powC_exact,lessC_exact]
    have aux : (tag (enc e)=1) = (e.isAtom=true) := by
      cases e <;> simp [Code.isAtom,show tag 0=0 from rfl]
    have zero : (enc r=0) = (r=.zero) := propext
      ⟨fun h=>enc_inj (show enc r=enc .zero from h),fun h=>h.symm ▸ rfl⟩
    cases ea : e.isAtom <;> by_cases hn : n=1 <;> by_cases hr : r=.zero <;>
      simp [aux,zero,valid,Bool.and_eq_true,decide_eq_true_eq,ea,hn,hr,and_assoc]

def oneC : ℕ := pack 0 1 0

@[simp] theorem oneC_enc : oneC=enc EffectiveSelfIndexedEpsilonOrder.oneCode := rfl

def nextStep (_ : Unit) (z : ℕ × ℕ × ℕ) : ℕ :=
  if z.1=0 then 0 else if tag z.1=1 then plusC (init z.1) oneC else z.2.1

def nextC (x : ℕ) : ℕ := codeFold nextStep () x

theorem nextStep_primitive : Primrec₂ nextStep := by
  have x := Primrec.fst.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ))
  have h := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ)))
  exact (Primrec.ite (Primrec.eq.comp x (Primrec.const 0)) (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp (tag_primitive.comp x) (Primrec.const 1))
      (plusC_primitive.comp (init_primitive.comp x) (Primrec.const oneC)) h)).to₂

theorem nextC_primitive : Primrec nextC := (codeFold_primitive nextStep_primitive).comp (Primrec.const ()) Primrec.id

theorem nextC_exact (a : Code) : nextC (enc a)=enc (nextEpsilonIndex a) := by
  induction a with
  | zero => simp [nextC,codeFold_zero,nextStep,nextEpsilonIndex]
  | eps i =>
    simp only [nextC,codeFold_node,nextStep,enc_eps,node_ne_zero,if_false,tag_node,if_true,init_node,
      oneC_enc,plusC_exact,nextEpsilonIndex]
  | node e n r ih _ =>
    simpa [nextC,codeFold_node,nextStep,nextEpsilonIndex] using ih

def prevC (x : ℕ) : ℕ := if tag x=2 ∧ init x=0 then pack 0 (coeffC x-1) 0 else x

theorem prevC_primitive : Primrec prevC :=
  Primrec.ite ((Primrec.eq.comp tag_primitive (Primrec.const 2)).and
    (Primrec.eq.comp init_primitive (Primrec.const 0)))
    (pack_primitive (Primrec.const 0) (Primrec.pred.comp coeffC_primitive) (Primrec.const 0)) Primrec.id

theorem prevC_exact (a : Code) : prevC (enc a)=enc (UnitForestNormalization.predecessorIndex a) := by
  cases a with
  | zero => simp [prevC,UnitForestNormalization.predecessorIndex,show tag 0=0 from rfl]
  | eps i => simp [prevC,UnitForestNormalization.predecessorIndex]
  | node e n r =>
    cases e <;> simp [prevC,UnitForestNormalization.predecessorIndex,pack,coeffC]

def jC (l a : ℕ) : ℕ :=
  if l=0 then plusC a (powC a)
  else if l=oneC then node 1 (nextC a) 0
  else node 1 (plusC (nextC a) (powC (prevC l))) 0

theorem jC_primitive : Primrec₂ jC :=
  (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
    (plusC_primitive.comp Primrec.snd (powC_primitive.comp Primrec.snd))
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const oneC))
      (node_primitive (Primrec.const 1) (nextC_primitive.comp Primrec.snd) (Primrec.const 0))
      (node_primitive (Primrec.const 1) (plusC_primitive.comp (nextC_primitive.comp Primrec.snd)
        (powC_primitive.comp (prevC_primitive.comp Primrec.fst))) (Primrec.const 0)))).to₂

theorem jC_exact (l a : Code) : jC (enc l) (enc a) = enc (UnitForestNormalization.evaluateJ l a) := by
  have hz : (enc l=0) = (l=.zero) := propext
    ⟨fun h=>enc_inj (show enc l=enc .zero from h),fun h=>h.symm ▸ rfl⟩
  have eq : (enc l=oneC) = (l=EffectiveSelfIndexedEpsilonOrder.oneCode) := propext
    ⟨fun h=>enc_inj h,congrArg enc⟩
  rw [UnitForestSyntacticDescent.j_unfold]
  simp only [jC,hz,eq]
  split
  · rw [powC_exact,plusC_exact]
  split
  · rw [nextC_exact,enc_eps]
  · rw [nextC_exact,prevC_exact,powC_exact,plusC_exact,enc_eps]

def normStep (_ : Unit) (z : ℕ × ℕ × ℕ) : ℕ :=
  if z.1=0 then 0
  else if tag z.1=1 then plusC z.2.1 (powC z.2.2) else jC z.2.2 z.2.1

def normC (x : ℕ) : ℕ := codeFold normStep () x

theorem normStep_primitive : Primrec₂ normStep := by
  have x := Primrec.fst.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ))
  have l := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ)))
  have r := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ)))
  exact (Primrec.ite (Primrec.eq.comp x (Primrec.const 0)) (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp (tag_primitive.comp x) (Primrec.const 1))
      (plusC_primitive.comp l (powC_primitive.comp r)) (jC_primitive.comp r l))).to₂

theorem normC_primitive : Primrec normC := (codeFold_primitive normStep_primitive).comp (Primrec.const ()) Primrec.id

open UnitForestNumericCalls (encode repeatNode repeat_primitive repeatChild repeatUnit)

theorem normC_node (t i k : ℕ) :
    normC (node t i k) = normStep () (node t i k,normC i,normC k) :=
  codeFold_node normStep () t i k

theorem normC_exact : ∀ u : U, normC (encode u)=enc (UnitForestNormalization.normalizeU u)
  | .nil => by simp [normC,codeFold_zero,normStep,encode,UnitForestNormalization.normalizeU]
  | .child i k => by
    simp only [encode,normC_node,normStep,node_ne_zero,if_false,tag_node,if_true,
      normC_exact i,normC_exact k,powC_exact,plusC_exact,UnitForestNormalization.normalizeU]
  | .unit i l => by
    simp only [encode,normC_node,normStep,node_ne_zero,if_false,tag_node,
      show (2:ℕ)≠1 by decide,normC_exact i,normC_exact l,jC_exact,UnitForestNormalization.normalizeU]

abbrev Instr := ℕ × ℕ × ℕ
abbrev Context := List Instr
abbrev Two := Context × Context

def applyCtx (L : Context) (b : ℕ) : ℕ :=
  L.foldl (fun p i=> repeatNode i.1 i.2.1 p i.2.2) b

theorem applyCtx_primitive : Primrec₂ applyCtx :=
  (Primrec.list_foldl Primrec.fst Primrec.snd
    ((repeat_primitive (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂)).to₂

def unitOne : ℕ := node 1 0 0
def unitStart : ℕ := node 2 0 unitOne

theorem unitOne_exact : unitOne = encode UnitForestReifier.oneU := rfl
theorem unitStart_exact : unitStart = encode UnitForestReifier.startEps := rfl

def twoStep (x : ℕ) (L R : Two) : Two :=
  if x=0 then ([],[])
  else if tag x=3 then R
  else if tag x=1 then
    let e := applyCtx L.2 unitStart
    ([(1,1,e)],[(2,1,node 1 unitOne e)])
  else ((1,coeffC x,applyCtx L.1 0)::R.1,(2,coeffC x,applyCtx L.1 unitOne)::R.2)

def two (x : ℕ) : Two :=
  if _h : x=0 then ([],[]) else twoStep x (two (init x)) (two (last x))
termination_by x
decreasing_by
  · exact init_lt _h
  · exact last_lt _h

theorem twoStep_primitive : Primrec (fun p : ℕ × Two × Two => twoStep p.1 p.2.1 p.2.2) := by
  have x : Primrec (fun p : ℕ × Two × Two => p.1) := Primrec.fst
  have s := Primrec.snd (α:=ℕ) (β:=Two × Two)
  have L := Primrec.fst.comp s
  have R := Primrec.snd.comp s
  have l1 := Primrec.fst.comp L
  have l2 := Primrec.snd.comp L
  have r1 := Primrec.fst.comp R
  have r2 := Primrec.snd.comp R
  have e := applyCtx_primitive.comp l2 (Primrec.const unitStart)
  have c := coeffC_primitive.comp x
  exact Primrec.ite (Primrec.eq.comp x (Primrec.const 0)) (Primrec.const ([],[]))
    (Primrec.ite (Primrec.eq.comp (tag_primitive.comp x) (Primrec.const 3)) R
      (Primrec.ite (Primrec.eq.comp (tag_primitive.comp x) (Primrec.const 1))
        (Primrec.pair
          (Primrec.list_cons.comp (Primrec.pair (Primrec.const 1) (Primrec.pair (Primrec.const 1) e))
            (Primrec.const []))
          (Primrec.list_cons.comp (Primrec.pair (Primrec.const 2)
            (Primrec.pair (Primrec.const 1) (node_primitive (Primrec.const 1) (Primrec.const unitOne) e)))
            (Primrec.const [])))
        (Primrec.pair
          (Primrec.list_cons.comp (Primrec.pair (Primrec.const 1)
            (Primrec.pair c (applyCtx_primitive.comp l1 (Primrec.const 0)))) r1)
          (Primrec.list_cons.comp (Primrec.pair (Primrec.const 2)
            (Primrec.pair c (applyCtx_primitive.comp l1 (Primrec.const unitOne)))) r2))))

theorem two_primitive : Primrec two := by
  let tab (L : List Two) : Option Two := some
    (twoStep L.length (L.getD (init L.length) ([],[])) (L.getD (last L.length) ([],[])))
  have ht : Primrec tab := Primrec.option_some_iff.2
    (twoStep_primitive.comp (Primrec.pair Primrec.list_length
      (Primrec.pair ((Primrec.list_getD _).comp Primrec.id (init_primitive.comp Primrec.list_length))
        ((Primrec.list_getD _).comp Primrec.id (last_primitive.comp Primrec.list_length)))))
  have h : Primrec₂ (fun (_ : Unit) x => two x) := by
    apply Primrec.nat_strong_rec _ (ht.comp₂ Primrec₂.right)
    intro _ x
    by_cases xz : x=0
    · subst x
      rw [two]
      simp [tab,twoStep]
    unfold tab
    rw [List.length_map,List.length_range]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (init_lt xz),
      List.getElem?_range (last_lt xz),Option.map_some,Option.getD_some]
    conv_rhs => rw [two,dif_neg xz]
  exact h.comp (Primrec.const ()) Primrec.id

theorem two_node (t i k : ℕ) : two (node t i k)=twoStep (node t i k) (two i) (two k) := by rw [two]; simp
theorem two_payload (n r : ℕ) : two (node 3 n r)=two r := by simp [two_node,twoStep]

theorem ctx_cons (i : Instr) (r : Context) (b : ℕ) :
    applyCtx (i::r) b = applyCtx r (repeatNode i.1 i.2.1 b i.2.2) := rfl
theorem ctx_nil (b : ℕ) : applyCtx [] b=b := rfl

theorem two_exact (a : Code) (b : U) :
    applyCtx (two (enc a)).1 (encode b) = encode (UnitForestReifier.appendCompactValue a b) ∧
      applyCtx (two (enc a)).2 (encode b) = encode (UnitForestReifier.appendCompactIndex a b) := by
  induction a generalizing b with
  | zero => rw [enc_zero,two]; simp [applyCtx,UnitForestReifier.appendCompactValue,UnitForestReifier.appendCompactIndex]
  | eps i ih =>
    have h := (ih UnitForestReifier.startEps).2
    have e : two (enc (.eps i)) = ([(1,1,encode (UnitForestReifier.appendCompactIndex i UnitForestReifier.startEps))],
      [(2,1,encode (.child UnitForestReifier.oneU (UnitForestReifier.appendCompactIndex i UnitForestReifier.startEps)))]) := by
      simp only [enc_eps,two_node,twoStep,node_ne_zero,if_false,tag_node,show (1:ℕ)≠3 by decide,
        if_true,unitStart_exact,h,unitOne_exact]
      rfl
    rw [e]
    constructor <;> rfl
  | node e n r ihE ihR =>
    have c0 := (ihE .nil).1
    have c1 := (ihE UnitForestReifier.oneU).1
    have en : two (enc (.node e n r)) =
        ((1,n,encode (UnitForestReifier.appendCompactValue e .nil))::(two (enc r)).1,
         (2,n,encode (UnitForestReifier.appendCompactValue e UnitForestReifier.oneU))::(two (enc r)).2) := by
      have h : coeffC (node 2 (enc e) (node 3 n (enc r))) = n := coeffC_enc (.node e n r)
      rw [enc_node,two_node]
      change applyCtx (two (enc e)).1 0 = _ at c0
      simp only [twoStep,node_ne_zero,if_false,tag_node,show (2:ℕ)≠3 by decide,
        show (2:ℕ)≠1 by decide,two_payload,h,unitOne_exact,c0,c1]
    rw [en]
    simp only [ctx_cons,repeatChild,repeatUnit,UnitForestReifier.appendCompactValue,
      UnitForestReifier.appendCompactIndex]
    exact ⟨(ihR _).1,(ihR _).2⟩

def reifC (x : ℕ) : ℕ := applyCtx (two x).1 0

theorem reifC_primitive : Primrec reifC :=
  applyCtx_primitive.comp (Primrec.fst.comp two_primitive) (Primrec.const 0)

theorem reifC_exact (a : Code) : reifC (enc a) = encode (UnitForestReifier.decodeCompact a) := (two_exact a .nil).1

theorem compressed_numeric_roundTrip {a : Code} (h : valid a=true) :
    normC (reifC (enc a)) = enc a := by
  rw [reifC_exact,normC_exact,UnitForestSyntacticReifier.compact_roundTrip h]

/-- Sort 1 is an ordinary code. Sort 2 is a coefficient/tail field,
not itself a notation. Malformed natural inputs are rejected. -/
def shapeStep (_ : Unit) (z : ℕ × ℕ × ℕ) : ℕ :=
  if z.1=0 then 1
  else if tag z.1=1 then if z.2.1=1 ∧ last z.1=0 then 1 else 0
  else if tag z.1=2 then if z.2.1=1 ∧ z.2.2=2 then 1 else 0
  else if tag z.1=3 then if z.2.2=1 then 2 else 0 else 0

def shapeC (x : ℕ) : ℕ := codeFold shapeStep () x

theorem shapeStep_primitive : Primrec₂ shapeStep := by
  have x := Primrec.fst.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ))
  have t := tag_primitive.comp x
  have l := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ)))
  have r := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ)))
  exact (Primrec.ite (Primrec.eq.comp x (Primrec.const 0)) (Primrec.const 1)
    (Primrec.ite (Primrec.eq.comp t (Primrec.const 1))
      (Primrec.ite ((Primrec.eq.comp l (Primrec.const 1)).and
        (Primrec.eq.comp (last_primitive.comp x) (Primrec.const 0))) (Primrec.const 1) (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp t (Primrec.const 2))
        (Primrec.ite ((Primrec.eq.comp l (Primrec.const 1)).and
          (Primrec.eq.comp r (Primrec.const 2))) (Primrec.const 1) (Primrec.const 0))
        (Primrec.ite (Primrec.eq.comp t (Primrec.const 3))
          (Primrec.ite (Primrec.eq.comp r (Primrec.const 1)) (Primrec.const 2) (Primrec.const 0))
          (Primrec.const 0))))).to₂

theorem shapeC_primitive : Primrec shapeC := (codeFold_primitive shapeStep_primitive).comp (Primrec.const ()) Primrec.id

theorem shapeC_node (t i k : ℕ) :
    shapeC (node t i k) = shapeStep () (node t i k,shapeC i,shapeC k) :=
  codeFold_node shapeStep () t i k

@[simp] theorem shapeC_zero : shapeC 0=1 := by simp [shapeC,codeFold_zero,shapeStep]

theorem shapeC_enc (a : Code) : shapeC (enc a)=1 := by
  induction a with
  | zero => exact shapeC_zero
  | eps i ih => simp [shapeC_node,shapeStep,ih]
  | node e n r ihE ihR => simp [shapeC_node,shapeStep,ihE,ihR]

theorem node_eta {x : ℕ} (h : x≠0) : node (tag x) (init x) (last x)=x := by
  unfold node tag init last
  rw [Nat.pair_unpair,Nat.pair_unpair]
  omega

theorem shape_sound (x : ℕ) :
    (shapeC x=1 → ∃ a, enc a=x) ∧ (shapeC x=2 → ∃ n r, node 3 n (enc r)=x) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases xz : x=0
    · subst x; simp [shapeC_zero]; exact ⟨.zero,rfl⟩
    have eta := node_eta xz
    have eq : shapeC x = shapeStep () (x,shapeC (init x),shapeC (last x)) := by
      conv_lhs => rw [←eta,shapeC_node,eta]
    have i := ih _ (init_lt xz)
    have k := ih _ (last_lt xz)
    rw [eq]
    simp only [shapeStep,xz,if_false]
    split
    next h =>
      split
      next b =>
        obtain ⟨a,ea⟩ := i.1 b.1
        refine ⟨fun _=>⟨.eps a,?_⟩,by omega⟩
        rwa [enc_eps,ea,←h,←b.2]
      next => omega
    next not1 =>
      split
      next h =>
        split
        next b =>
          obtain ⟨a,ea⟩ := i.1 b.1
          obtain ⟨n,r,er⟩ := k.2 b.2
          exact ⟨fun _=>⟨.node a n r,by rwa [enc_node,ea,er,←h]⟩,by omega⟩
        next => omega
      next not2 =>
        split
        next h =>
          split
          next b =>
            obtain ⟨r,er⟩ := k.1 b
            exact ⟨by omega,fun _=>⟨init x,r,by rwa [er,←h]⟩⟩
          next => omega
        next => omega

def admissibleC (x : ℕ) : Prop := shapeC x=1 ∧ validC x=1

instance (x : ℕ) : Decidable (admissibleC x) := by unfold admissibleC; infer_instance

theorem admissibleC_primitive : Primrec (fun x=>decide (admissibleC x)) :=
  ((Primrec.eq.comp shapeC_primitive (Primrec.const 1)).and
    (Primrec.eq.comp validC_primitive (Primrec.const 1))).decide

theorem admissibleC_exact (x : ℕ) : admissibleC x ↔ ∃ a, valid a=true ∧ enc a=x := by
  constructor
  · rintro ⟨hs,hv⟩
    obtain ⟨a,rfl⟩ := (shape_sound x).1 hs
    rw [validC_exact] at hv
    exact ⟨a,by split at hv <;> simp_all,rfl⟩
  · rintro ⟨a,h,rfl⟩
    exact ⟨shapeC_enc a,by rw [validC_exact,if_pos h]⟩

theorem arithmetic_edge {q p j : ℕ} (h : UnitForestNumericCalls.edgeCode p j q=true) :
    admissibleC (normC p) ∧ admissibleC (normC q) ∧
      (lessC (normC q) (normC p)=true ∨
        (normC q=normC p ∧ UnitForestArithmeticReversal.stepsC q < UnitForestArithmeticReversal.stepsC p)) := by
  obtain ⟨u,v,rfl,rfl,e⟩ := (UnitForestNumericCalls.edgeCode_spec p j q).1 h
  rw [normC_exact,normC_exact]
  refine ⟨(admissibleC_exact _).2 ⟨_,UnitForestSyntacticDescent.norm_valid u,rfl⟩,
    (admissibleC_exact _).2 ⟨_,UnitForestSyntacticDescent.norm_valid v,rfl⟩,?_⟩
  rcases UnitForestSyntacticDescent.literal_descent e with lt|⟨eq,ds⟩
  · rw [lessC_exact]; exact .inl lt
  · exact .inr ⟨congrArg enc eq,by simpa [UnitForestArithmeticReversal.stepsC,
      UnitForestNumericCalls.run_correct] using ds⟩

end LogicUnity.CrossRepo.UnitForestCompressedPrimitive
#print axioms LogicUnity.CrossRepo.UnitForestCompressedPrimitive.lessC_primitive
#print axioms LogicUnity.CrossRepo.UnitForestCompressedPrimitive.lessC_exact
#print axioms LogicUnity.CrossRepo.UnitForestCompressedPrimitive.admissibleC_primitive
#print axioms LogicUnity.CrossRepo.UnitForestCompressedPrimitive.admissibleC_exact
#print axioms LogicUnity.CrossRepo.UnitForestCompressedPrimitive.plusC_primitive
#print axioms LogicUnity.CrossRepo.UnitForestCompressedPrimitive.plusC_exact
#print axioms LogicUnity.CrossRepo.UnitForestCompressedPrimitive.jC_primitive
#print axioms LogicUnity.CrossRepo.UnitForestCompressedPrimitive.jC_exact
#print axioms LogicUnity.CrossRepo.UnitForestCompressedPrimitive.normC_primitive
#print axioms LogicUnity.CrossRepo.UnitForestCompressedPrimitive.normC_exact
#print axioms LogicUnity.CrossRepo.UnitForestCompressedPrimitive.reifC_primitive
#print axioms LogicUnity.CrossRepo.UnitForestCompressedPrimitive.reifC_exact
#print axioms LogicUnity.CrossRepo.UnitForestCompressedPrimitive.compressed_numeric_roundTrip
#print axioms LogicUnity.CrossRepo.UnitForestCompressedPrimitive.arithmetic_edge
