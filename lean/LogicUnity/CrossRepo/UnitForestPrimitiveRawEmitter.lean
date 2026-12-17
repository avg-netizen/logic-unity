import LogicUnity.CrossRepo.UnitForestUnconditionalZeroTrim
namespace LogicUnity.CrossRepo.UnitForestPrimitiveRawEmitter
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs Tag Word emptyRegs)
open DeepItems (Term Roots Cursor)
open RawBLPWellFormed RawCallOrder
open UnitForestUnconditionalZeroTrim (Core erase value key core_valid core_inF3 core_move core_limit
  core_move_exact core_limit_tag core_limit_exact key_lt_of_value core_move_key fuelCode_exact fuelCode
  fuelCode_primitive root_read_rows)
open UnitForestLiteralRawLift (item rootsWrap parentWrap emit PlacedU root_stable)
open UnitForestNumericCalls (encode node tag init last node_ne_zero tag_node init_node last_node
  init_lt last_lt tag_primitive init_primitive last_primitive node_primitive)
open UnitForestNumericNormalization (codeFold codeFold_node)

def tokens (x : ℕ) : List ℕ :=
  if _h : x=0 then [] else tokens (init x) ++ [tag x] ++ tokens (last x) ++ [0]
termination_by x
decreasing_by
  · exact init_lt _h
  · exact last_lt _h

theorem tokens_node (t i k : ℕ) :
    tokens (node t i k)=tokens i++[t]++tokens k++[0] := by rw [tokens]; simp

theorem tokens_primitive : Primrec tokens := by
  let tab (L : List (List ℕ)) : Option (List ℕ) :=
    some (if L.length=0 then [] else
      L.getD (init L.length) [] ++ [tag L.length] ++ L.getD (last L.length) [] ++ [0])
  have x : Primrec (fun L : List (List ℕ)=>L.length) := Primrec.list_length
  have ii := (Primrec.list_getD []).comp Primrec.id (init_primitive.comp x)
  have kk := (Primrec.list_getD []).comp Primrec.id (last_primitive.comp x)
  have tt := Primrec.list_cons.comp (tag_primitive.comp x) (Primrec.const ([] : List ℕ))
  have ht : Primrec tab := Primrec.option_some_iff.2
    (Primrec.ite (Primrec.eq.comp x (Primrec.const 0)) (Primrec.const [])
      (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp ii tt) kk)
        (Primrec.const [0])))
  have h : Primrec₂ (fun (_ : Unit) x=>tokens x) := by
    apply Primrec.nat_strong_rec _ (ht.comp₂ Primrec₂.right)
    intro _ x
    by_cases xz : x=0
    · subst x; rw [tokens]; simp [tab]
    unfold tab
    rw [List.length_map,List.length_range]
    simp only [if_neg xz,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (init_lt xz),
      List.getElem?_range (last_lt xz),Option.map_some,Option.getD_some]
    conv_rhs => rw [tokens,dif_neg xz]
  exact h.comp (Primrec.const ()) Primrec.id

abbrev Registers := ℕ × ℕ
abbrev State := List Registers × ℕ × Pat

def topo (s : State) : Registers := s.1.getD 0 (0,0)

def row (k p q j : ℕ) : Row × ℕ :=
  if k=1 then nodeRow p j else ([q,p,j,j+1],1)

def pushToken (s : State) (k : ℕ) : State :=
  if k=0 then (s.1.drop 1,s.2)
  else
    let e := topo s
    let j := s.2.1
    ((j,e.1)::s.1,j+1,s.2.2++[row k e.1 e.2 j])

def render (s : State) (xs : List ℕ) : State := xs.foldl pushToken s

theorem singleton_primitive {α β} [Primcodable α] [Primcodable β] {f : α → β} (hf : Primrec f) :
    Primrec (fun x=>[f x]) := Primrec.list_cons.comp hf (Primrec.const [])

theorem cons4_primitive {α} [Primcodable α] {a b c d : α → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) :
    Primrec (fun x=>[a x,b x,c x,d x]) :=
  Primrec.list_cons.comp ha (Primrec.list_cons.comp hb (Primrec.list_cons.comp hc (singleton_primitive hd)))

theorem row_primitive {α} [Primcodable α] {k p q j : α → ℕ}
    (hk : Primrec k) (hp : Primrec p) (hq : Primrec q) (hj : Primrec j) :
    Primrec (fun x=>row (k x) (p x) (q x) (j x)) := by
  have js := Primrec.succ.comp hj
  have h3 {a b c : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
      Primrec (fun x=>[a x,b x,c x]) :=
    Primrec.list_cons.comp ha (Primrec.list_cons.comp hb (singleton_primitive hc))
  have opening : Primrec (fun x : α => [0,1,2,j x,j x+1]) :=
    Primrec.list_append.comp (Primrec.const [0,1,2])
      (Primrec.list_cons.comp hj (singleton_primitive js))
  have other : Primrec (fun x : α => [0,1,2,p x,j x,j x+1]) :=
    Primrec.list_append.comp (Primrec.const [0,1,2]) (h3 hp hj js)
  exact Primrec.ite (Primrec.eq.comp hk (Primrec.const 1))
    (Primrec.ite (Primrec.eq.comp hp (Primrec.const 0))
      (Primrec.pair opening (Primrec.const 2)) (Primrec.pair other (Primrec.const 3)))
    (Primrec.pair (cons4_primitive hq hp hj js) (Primrec.const 1))

theorem pushToken_primitive : Primrec₂ pushToken := by
  have st := Primrec.fst (α:=State) (β:=ℕ)
  have k := Primrec.snd (α:=State) (β:=ℕ)
  have stk := Primrec.fst.comp st
  have en := (Primrec.list_getD (0,0)).comp stk (Primrec.const 0)
  have p := Primrec.fst.comp en
  have q := Primrec.snd.comp en
  have v := Primrec.snd.comp st
  have j := Primrec.fst.comp v
  have rows := Primrec.snd.comp v
  have rr := row_primitive k p q j
  exact (Primrec.ite (Primrec.eq.comp k (Primrec.const 0))
    (Primrec.pair (Primrec.list_drop.comp (Primrec.const 1) stk) v)
    (Primrec.pair (Primrec.list_cons.comp (Primrec.pair j p) stk)
      (Primrec.pair (Primrec.succ.comp j) (Primrec.list_append.comp rows (singleton_primitive rr))))).to₂

theorem render_primitive : Primrec₂ render := by
  have p : Primrec₂ (fun (_ : State × List ℕ) (p : State × ℕ)=>pushToken p.1 p.2) :=
    (pushToken_primitive.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_foldl Primrec.snd Primrec.fst p).to₂

theorem render_append (s : State) (xs ys : List ℕ) :
    render s (xs++ys)=render (render s xs) ys := by simp [render,List.foldl_append]

theorem render_exact {z} (t : Term z) (h : Core t=true) (e : Regs) (j : ℕ)
    (stack : List Registers) (out : Pat) :
    render ((e.p,e.q)::stack,j,out) (tokens (encode (erase t))) =
      ((e.p,e.q)::stack,j+t.word.size,out++t.word.emit e j) := by
  induction t generalizing e j stack out with
  | nil =>
    simp [erase,encode,show tokens 0=[] from by rw [tokens]; simp,render,Term.word,Word.empty]
  | node i k ihI ihK =>
    obtain ⟨hi,hk⟩ := Bool.and_eq_true_iff.mp h
    rw [erase,encode,tokens_node,render_append,render_append,render_append,ihI hi]
    change pushToken (render (pushToken ((e.p,e.q)::stack,j+i.word.size,out++i.word.emit e j) 1)
      (tokens (encode (erase k)))) 0 = _
    have step :
        pushToken ((e.p,e.q)::stack,j+i.word.size,out++i.word.emit e j) 1 =
          (((Tag.node.down e (j+i.word.size)).p,(Tag.node.down e (j+i.word.size)).q)::(e.p,e.q)::stack,
             j+i.word.size+1,(out++i.word.emit e j)++[Tag.node.row e (j+i.word.size)]) := rfl
    rw [step,ihK hk]
    simp [pushToken,Term.word,Word.join,Word.headed,List.append_assoc,Nat.add_assoc]
  | unit i l ihI ihL =>
    obtain ⟨hi,hl⟩ := Bool.and_eq_true_iff.mp h
    rw [erase,encode,tokens_node,render_append,render_append,render_append,ihI hi]
    change pushToken (render (pushToken ((e.p,e.q)::stack,j+i.word.size,out++i.word.emit e j) 2)
      (tokens (encode (erase l)))) 0 = _
    have step :
        pushToken ((e.p,e.q)::stack,j+i.word.size,out++i.word.emit e j) 2 =
          (((Tag.unit.down e (j+i.word.size)).p,(Tag.unit.down e (j+i.word.size)).q)::(e.p,e.q)::stack,
             j+i.word.size+1,(out++i.word.emit e j)++[Tag.unit.row e (j+i.word.size)]) := rfl
    rw [step,ihL hl]
    simp [pushToken,Term.word,Word.join,Word.headed,List.append_assoc,Nat.add_assoc]
  | mark l b _ _ => simp [Core] at h
  | copy b k _ _ => simp [Core] at h
  | omega => simp [Core] at h
  | om i _ => simp [Core] at h
  | kf => simp [Core] at h

def emitCore (x : ℕ) : Pat := (render ([(0,0)],3,base) (tokens x)).2.2

def wrapped (x : ℕ) : ℕ := node 1 0 (node 1 0 x)

def emitU (x : ℕ) : Pat := emitCore (wrapped x)

theorem emitCore_primitive : Primrec emitCore :=
  Primrec.snd.comp (Primrec.snd.comp (render_primitive.comp (Primrec.const _) tokens_primitive))

theorem wrapped_primitive : Primrec wrapped :=
  node_primitive (Primrec.const 1) (Primrec.const 0)
    (node_primitive (Primrec.const 1) (Primrec.const 0) Primrec.id)

theorem emitU_primitive : Primrec emitU := emitCore_primitive.comp wrapped_primitive

theorem emitCore_exact (t : Roots) (h : Core t=true) :
    emitCore (encode (erase t))=Cursor.root.read t := by
  rw [root_read_rows]
  exact congrArg (fun s : State => s.2.2) (render_exact t h emptyRegs 3 [] base)

theorem render_item_exact (u : U) (h : PlacedU true u) : erase (item u)=u := by
  -- The companion forest statement is supplied by a dependent structural induction below.
  exact (show ∀ v : U, (PlacedU true v → erase (item v)=v) ∧
      (PlacedU false v → erase (UnitForestLiteralRawLift.forest v)=v) from by
    intro v
    induction v with
    | nil => exact ⟨fun _=>rfl,fun _=>rfl⟩
    | child i k ihI ihK =>
      constructor
      · intro w; cases w with
        | child hi hk => exact congrArg₂ U.child (ihI.1 hi) (ihK.1 hk)
      · intro w; cases w with
        | child hi hk => exact congrArg₂ U.child (ihI.2 hi) (ihK.1 hk)
    | unit i l ihI ihL =>
      constructor
      · intro w; cases w with
        | unit hi hl => exact congrArg₂ U.unit (ihI.1 hi) (ihL.2 hl)
      · intro w; cases w) u |>.1 h

theorem emitU_exact (u : U) (h : PlacedU true u) : emitU (encode u)=emit u := by
  have E : encode (erase (rootsWrap (item u)))=wrapped (encode u) := by
    change node 1 0 (node 1 0 (encode (erase (item u)))) = _
    rw [render_item_exact u h]
    rfl
  rw [emitU,←E,emitCore_exact _ (UnitForestUnconditionalZeroTrim.wrap_core h)]
  rfl

theorem erase_move {z} {s : DeepItems.Items} {t u : Term z} (h : Term.Move s t u)
    (ct : Core t=true) : erase u = (erase t).M := by
  induction h with
  | node h ih => simp [erase,U.M,ih (Bool.and_eq_true_iff.mp ct).2]
  | @unit s i l l' h ih =>
    have cl := (Bool.and_eq_true_iff.mp ct).2
    have en := UnitForestUnconditionalZeroTrim.erase_ne l cl h.nonempty.1
    simp only [erase,ih cl]
    cases e : erase l <;> simp_all [U.M]
  | unit0 => rfl
  | mark h ih => simp [Core] at ct
  | mark0 => simp [Core] at ct
  | copy => simp [Core] at ct
  | deep h ih => simp [Core] at ct
  | om => simp [Core] at ct
  | kf => simp [Core] at ct

theorem erase_rep {z} (i : Term z) (c : Term z.under) : ∀ n,
    erase (Term.rep (fun j=>.node j c) n i) = U.rep n (erase i) (erase c)
  | 0 => rfl
  | n+1 => by rw [Term.rep_succ,erase,erase_rep,U.rep]

theorem erase_repUnit (i : DeepItems.Items) (l : DeepItems.Forest) : ∀ n,
    erase (Term.rep (fun j=>.unit j l) n i) = U.repUnit n (erase i) (erase l)
  | 0 => rfl
  | n+1 => by rw [Term.rep_succ,erase,erase_repUnit,U.repUnit]

theorem erase_limit {z} {t : Term z} {f} (h : Term.Lim t f)
    (ct : Core t=true) : (erase t).Lim ∧ ∀ m, erase (f m) = (erase t).E m := by
  induction h with
  | @node z i k f h ih =>
    obtain ⟨L,R⟩ := ih (Bool.and_eq_true_iff.mp ct).2
    have bn : erase k≠.nil := by rintro e; rw [e] at L; exact L.elim
    refine ⟨⟨bn,L.steps_eq⟩,?_⟩
    intro m
    simp only [erase,U.E_child_of_lim _ _ L,R m]
  | @unit i l f h ih =>
    obtain ⟨L,R⟩ := ih (Bool.and_eq_true_iff.mp ct).2
    have bn : erase l≠.nil := by rintro e; rw [e] at L; exact L.elim
    refine ⟨⟨bn,L.steps_eq⟩,?_⟩
    intro m
    simp only [erase,U.E_unit_of_lim _ _ L,R m]
  | nodeLeaf i k =>
    exact ⟨⟨by simp [erase],rfl⟩,fun m=>erase_rep i k _⟩
  | unitLeaf i l =>
    exact ⟨⟨by simp [erase],rfl⟩,fun m=>erase_repUnit i l _⟩
  | mark h ih => simp [Core] at ct
  | markLeaf l b => simp [Core] at ct
  | deep h ih => simp [Core] at ct
  | copyLeaf b k => simp [Core] at ct
  | omega => simp [Core] at ct

open UnitForestNumericCalls (call call_correct unitCall call_primitive repeatNode repeat_primitive repeatChild
  edgeCode_spec encode_injective good_encode)
open UnitForestUnconditionalZeroTrim (delay_exact)
open DeepItems (Placed)

theorem zero_simulate (t : Roots) (h : Core t=true) (tn : t≠.nil) :
    ∃ u : Roots, Core u=true ∧ key u<key t ∧ call (encode (erase t)) 0=some (encode (erase u)) ∧
      rawStep (Cursor.root.read t) 0=some (Cursor.root.read u) := by
  rcases Term.classify .nil t with e|⟨i,rfl⟩|⟨u,m⟩|⟨f,l⟩
  · exact (tn e).elim
  · have ci : Core i=true := by simpa [Core] using h
    refine ⟨i,ci,key_lt_of_value ci (by change value i<value i+3^value (.nil : Term .kids); simp [value]),?_,?_⟩
    · rw [call_correct]
      rfl
    · rw [Cursor.read_leaf]
      change rawStep ((base ++ Cursor.root.extra i.word) ++ [nodeRow 0 _]) 0=_
      rw [rawStep,case_node]
      simp only [List.dropLast_concat]
      rfl
  · obtain ⟨c,k⟩ := core_move_key m h
    obtain ⟨tag,R⟩ := core_move_exact m h Placed.root root_stable
    refine ⟨u,c,k,?_,by simp [rawStep,tag,R]⟩
    have d := m.decreases
    change u.delay 0+1=t.delay 0 at d
    rw [delay_exact t h 0] at d
    have nz : (erase t).steps≠0 := by omega
    rw [call_correct,erase_move m h]
    simp [unitCall,nz]
  · obtain ⟨c,k⟩ := core_limit l h
    obtain ⟨L,E⟩ := erase_limit l h
    have tag := core_limit_tag l h Cursor.root
    have R := core_limit_exact l h Placed.root root_stable 1
    refine ⟨f 1,c,key_lt_of_value c k,?_,by simp [rawStep,tag,R]⟩
    rw [call_correct,E 1]
    have eq := L.steps_eq
    cases e : erase t with
    | nil => rw [e] at L; exact L.elim
    | child i k =>
      have L' : (U.child i k).Lim := e ▸ L
      have kn : k≠.nil := L'.1
      cases k <;> simp_all [unitCall,U.steps]
    | unit i k =>
      have L' : (U.unit i k).Lim := e ▸ L
      have kn : k≠.nil := L'.1
      simp_all [unitCall]

abbrev EdgeLabel := ℕ × Pat

inductive Trace : Pat → List EdgeLabel → Pat → Prop
  | nil (p : Pat) : Trace p [] p
  | cons {p q r : Pat} {j : ℕ} {tail : List EdgeLabel} :
      rawStep p j=some q → Trace q tail r → Trace p ((j,q)::tail) r

theorem Trace.nil_eq {p q : Pat} (t : Trace p [] q) : p=q := by cases t; rfl

def trimTick (target : Pat) (s : ℕ × List EdgeLabel) : ℕ × List EdgeLabel :=
  if emitCore s.1=target then s
  else
    let p := (call s.1 0).getD s.1
    (p,s.2++[(0,emitCore p)])

def trimPacket (p : ℕ) (target : Pat) : List EdgeLabel :=
  ((trimTick target)^[fuelCode p] (p,[])).2

theorem trimTick_primitive : Primrec₂ trimTick := by
  have p := Primrec.fst.comp (Primrec.snd (α:=Pat) (β:=ℕ × List EdgeLabel))
  have rs := Primrec.snd.comp (Primrec.snd (α:=Pat) (β:=ℕ × List EdgeLabel))
  have u := Primrec.option_getD.comp (call_primitive.comp p (Primrec.const 0)) p
  have rr := emitCore_primitive.comp u
  exact (Primrec.ite (Primrec.eq.comp (emitCore_primitive.comp p) Primrec.fst) Primrec.snd
    (Primrec.pair u (Primrec.list_append.comp rs (singleton_primitive (Primrec.pair (Primrec.const 0) rr))))).to₂

theorem trimPacket_primitive : Primrec₂ trimPacket := by
  have step : Primrec₂ (fun (a : ℕ × Pat) (s : ℕ × List EdgeLabel)=>trimTick a.2 s) :=
    (trimTick_primitive.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have run : Primrec (fun a : ℕ × Pat => (trimTick a.2)^[fuelCode a.1] (a.1,[])) :=
    Primrec.nat_iterate (fuelCode_primitive.comp Primrec.fst)
      (Primrec.pair Primrec.fst (Primrec.const [])) step
  exact (Primrec.snd.comp run).to₂

theorem trim_loop (t : Roots) (h : Core t=true) {T : Pat} (pre : T <+: Cursor.root.read t)
    (lo : 2≤T.length) (fuel : ℕ) (hf : key t≤fuel) (old : List EdgeLabel) :
    ∃ out, ((trimTick T)^[fuel] (encode (erase t),old)).2=old++out ∧
      Trace (Cursor.root.read t) out T := by
  induction fuel generalizing t old with
  | zero =>
    have eq : T=Cursor.root.read t := by
      rcases eq_or_lt_of_le pre.length_le with e|e
      · exact pre.eq_of_length e
      · have tn : t≠.nil := by
          intro hb; subst t; rw [Cursor.read_nil] at e
          have d : Cursor.root.front.length=2 := rfl
          omega
        obtain ⟨u,_,d,_,_⟩ := zero_simulate t h tn
        omega
    refine ⟨[],by simp,?_⟩
    rw [eq]
    exact .nil _
  | succ f ih =>
    rcases eq_or_lt_of_le pre.length_le with eq|lt
    · have e := pre.eq_of_length eq
      have fix : trimTick T (encode (erase t),old) = (encode (erase t),old) := by
        simp [trimTick,emitCore_exact t h,←e]
      have rpt : ∀ n, (trimTick T)^[n] (encode (erase t),old) = (encode (erase t),old) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply',ih,fix]
      refine ⟨[],by rw [rpt,List.append_nil],?_⟩
      rw [e]
      exact .nil _
    have tn : t≠.nil := by
      intro e; subst t; rw [Cursor.read_nil] at lt
      have d : Cursor.root.front.length=2 := rfl
      omega
    obtain ⟨u,hu,d,sim,raw⟩ := zero_simulate t h tn
    have keep := RawStablePrefixAccess.stable_step_prefix (core_valid t h) (t.stable Placed.root root_stable)
      ⟨0,raw⟩
    have inside : T <+: (Cursor.root.read t).dropLast :=
      List.prefix_of_prefix_length_le pre (List.dropLast_prefix _) (by rw [List.length_dropLast]; omega)
    have neq : Cursor.root.read t≠T := fun e => lt.ne (congrArg List.length e.symm)
    have tick : trimTick T (encode (erase t),old)=
        (encode (erase u),old++[(0,Cursor.root.read u)]) := by
      simp [trimTick,emitCore_exact t h,neq,sim,emitCore_exact u hu]
    obtain ⟨ys,eq,trace⟩ := ih u hu (inside.trans keep) (by omega) (old++[(0,Cursor.root.read u)])
    refine ⟨(0,Cursor.root.read u)::ys,?_,.cons raw trace⟩
    rw [Function.iterate_succ_apply,tick,eq,List.append_assoc]
    rfl

theorem trimPacket_exact (t : Roots) (h : Core t=true) {T : Pat} (p : T <+: Cursor.root.read t)
    (len : 2≤T.length) : Trace (Cursor.root.read t) (trimPacket (encode (erase t)) T) T := by
  unfold trimPacket
  rw [fuelCode_exact t h]
  obtain ⟨out,eq,trace⟩ := trim_loop t h p len (key t) le_rfl []
  rw [eq]
  exact trace

def deletion (p : ℕ) : Bool := decide (tag p=1 ∧ last p=0)
def opening (q : ℕ) : ℕ := node 1 0 (repeatNode 1 2 0 q)

def packet (p q j : ℕ) : List EdgeLabel :=
  if deletion p then
    (0,emitCore (opening q)) :: trimPacket (opening q) (emitU q)
  else [(j,emitU q)]

theorem packet_nonempty (p q j : ℕ) : packet p q j≠[] := by
  unfold packet; split <;> simp

theorem packet_primitive {α} [Primcodable α] {p q j : α → ℕ}
    (hp : Primrec p) (hq : Primrec q) (hj : Primrec j) :
    Primrec (fun x=>packet (p x) (q x) (j x)) := by
  have op : Primrec (fun x=>opening (q x)) :=
    node_primitive (Primrec.const 1) (Primrec.const 0)
      (repeat_primitive (Primrec.const 1) (Primrec.const 2) (Primrec.const 0) hq)
  have eu := emitU_primitive.comp hq
  unfold packet deletion
  simpa only [decide_eq_true_eq] using
    (Primrec.ite
    ((Primrec.eq.comp (tag_primitive.comp hp) (Primrec.const 1)).and
      (Primrec.eq.comp (last_primitive.comp hp) (Primrec.const 0)))
    (Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) (emitCore_primitive.comp op))
      (trimPacket_primitive.comp op eu))
    (singleton_primitive (Primrec.pair hj eu)))

open UnitForestLiteralRawLift (wrap_E wrap_M delete_prefix)
open UnitForestUnconditionalZeroTrim (wrap_core)

theorem packet_delete {i : U} (h : PlacedU true i) :
    Trace (emit (.child i .nil)) (packet (encode (.child i .nil)) (encode i) 0) (emit i) := by
  let target (m : ℕ) : Roots :=
    .node .nil (Term.rep (fun (j : Term .kids) => .node j (item i)) (2^m) .nil)
  have L : Term.Lim (rootsWrap (item (.child i .nil))) target :=
    .node (.nodeLeaf (Term.nil : Term .kids) (item i))
  have core := wrap_core (.child h (.nil : PlacedU true _))
  have tag' := core_limit_tag L core Cursor.root
  have run := core_limit_exact L core Placed.root root_stable 1
  have first : rawStep (emit (.child i .nil)) 0=some (Cursor.root.read (target 1)) := by
    simp [rawStep,emit,tag',run]
  have good := (core_limit L core).1
  have E : opening (encode i)=encode (erase (target 1)) := by
    change node 1 0 (repeatNode 1 2 0 (encode i)) =
      node 1 0 (encode (erase (Term.rep (fun (j : Term .kids)=> .node j (item i)) (2^1) .nil)))
    rw [erase_rep,pow_one]
    change node 1 0 (repeatNode 1 2 0 (encode i)) = node 1 0 (encode (U.rep 2 .nil (@erase .items (item i))))
    rw [render_item_exact i h]
    exact congrArg (node 1 0) (repeatChild 2 .nil i)
  have eq : emitCore (opening (encode i))=Cursor.root.read (target 1) := by rw [E]; exact emitCore_exact _ good
  have outEq := emitU_exact i h
  have rest := trimPacket_exact (target 1) good (delete_prefix i) (UnitForestLiteralRawLift.emit_valid h).base_len
  have trail : Trace (Cursor.root.read (target 1)) (trimPacket (opening (encode i)) (emitU (encode i))) (emit i) := by
    rw [E,outEq]
    exact rest
  have trace := Trace.cons first trail
  simp only [packet,deletion,encode,tag_node,last_node,true_and,decide_true,if_true,eq]
  exact trace

theorem packet_call {u v : U} {j : ℕ} (h : PlacedU true u) (run : unitCall u j=some v) :
    Trace (emit u) (packet (encode u) (encode v) j) (emit v) := by
  have well := (UnitForestLiteralRawLift.lift_call h run).1
  have single (nd : deletion (encode u)=false) (e : rawStep (emit u) j=some (emit v)) :
      Trace (emit u) (packet (encode u) (encode v) j) (emit v) := by
    simp only [packet,nd,Bool.false_eq_true,if_false,emitU_exact v well]
    exact .cons e (.nil _)
  by_cases st : u.steps=0
  · have atLimit (lim : u.Lim) (nd : deletion (encode u)=false)
        (r : unitCall u j = some (u.E (j+1))) :
        Trace (emit u) (packet (encode u) (encode v) j) (emit v) := by
      have eq := Option.some.inj (r.symm.trans run)
      subst v
      have L := wrap_E (UnitForestLiteralRawLift.item_E _ h lim).2
      have tag' := core_limit_tag L (wrap_core h) Cursor.root
      have r := core_limit_exact L (wrap_core h) Placed.root root_stable (j+1)
      exact single nd (by simp [rawStep,tag',emit,r])
    cases u with
    | nil => simp [unitCall,U.steps] at run
    | child i k =>
      cases k with
      | nil =>
        obtain ⟨rfl,eq⟩ : j=0 ∧ i=v := by simpa [unitCall,U.steps] using run
        subst v
        cases h with | child hi _ => exact packet_delete hi
      | child a b =>
        exact atLimit ⟨by simp,st⟩ (by simp [deletion,encode]) (by simp [unitCall,st])
      | unit a b =>
        exact atLimit ⟨by simp,st⟩ (by simp [deletion,encode]) (by simp [unitCall,st])
    | unit i l =>
      have n : l≠.nil := by rintro rfl; simp [U.steps] at st
      exact atLimit ⟨n,(U.steps_unit_of_ne n).symm.trans st⟩ (by simp [deletion,encode]) (by simp [unitCall,st])
  · obtain ⟨rfl,eq⟩ : j=0 ∧ u.M=v := by simpa [unitCall,st] using run
    subst v
    have nd : deletion (encode u)=false := by
      cases u with
      | nil => exact (st rfl).elim
      | unit i l => simp [deletion,encode]
      | child i k =>
        cases k with
        | nil => exact (st rfl).elim
        | child a b => simp [deletion,encode]
        | unit a b => simp [deletion,encode]
    have M := wrap_M (UnitForestLiteralRawLift.item_M _ h st .nil).2
    obtain ⟨cl,rr⟩ := core_move_exact M (wrap_core h) Placed.root root_stable
    exact single nd (by simp [rawStep,emit,cl,rr])

open UnitForestOrdinalFreeReversal (Desc NoteLess pull pullLabel pull_labels)
open UnitForestLiteralRawLift (pull_placed)

theorem oracle_packet {a : ℕ → ℕ} (h : Desc NoteLess a) (i : ℕ) :
    Trace (emitU (pull a i)) (packet (pull a i) (pull a (i+1)) (pullLabel a i))
      (emitU (pull a (i+1))) := by
  obtain ⟨u,hu,eq⟩ := pull_placed h i
  obtain ⟨v,w,ev,ew,run⟩ := (edgeCode_spec ..).1 (pull_labels h i)
  have e := encode_injective (ev.trans eq.symm)
  subst v
  rw [←eq,←ew,emitU_exact u hu,emitU_exact w (UnitForestLiteralRawLift.lift_call hu run).1]
  exact packet_call hu run

abbrev Scheduled := ℕ × Pat × List EdgeLabel
abbrev Requests := ℕ × ℕ × ℕ

def takeHead (s : Scheduled) : EdgeLabel := s.2.2.getD 0 (0,s.2.1)

def advance (r : Requests) (s : Scheduled) : Scheduled :=
  let e := takeHead s
  let tail := s.2.2.drop 1
  if tail=[] then (s.1+1,e.2,packet r.1 r.2.1 r.2.2)
  else (s.1,e.2,tail)

theorem advance_primitive : Primrec₂ advance := by
  have S := Primrec.snd (α:=Requests) (β:=Scheduled)
  have i := Primrec.fst.comp S
  have p := Primrec.fst.comp (Primrec.snd.comp S)
  have l := Primrec.snd.comp (Primrec.snd.comp S)
  have d := Primrec.list_drop.comp (Primrec.const 1) l
  -- The default tape is irrelevant on every verified nonempty packet.
  have eh : Primrec (fun s : Requests × Scheduled => (takeHead s.2).2) := by
    unfold takeHead
    have gen : Primrec₂ (fun (l : List EdgeLabel) (p : Pat) => (l.getD 0 (0,p)).2) := by
      have fh := (Primrec.list_getElem? (α:=EdgeLabel)).comp
        (Primrec.fst (α:=List EdgeLabel) (β:=Pat)) (Primrec.const 0)
      exact (Primrec.snd.comp (Primrec.option_getD.comp fh
        (Primrec.pair (Primrec.const 0) Primrec.snd))).to₂
    exact gen.comp l p
  have rq := Primrec.fst (α:=Requests) (β:=Scheduled)
  have F := packet_primitive (Primrec.fst.comp rq) (Primrec.fst.comp (Primrec.snd.comp rq))
    (Primrec.snd.comp (Primrec.snd.comp rq))
  exact (Primrec.ite (Primrec.eq.comp d (Primrec.const []))
    (Primrec.pair (Primrec.succ.comp i) (Primrec.pair eh F))
    (Primrec.pair i (Primrec.pair eh d))).to₂

def planned (a : ℕ → ℕ) (i : ℕ) : Requests :=
  (pull a i,pull a (i+1),pullLabel a i)

def schedule (a : ℕ → ℕ) : ℕ → Scheduled
  | 0 => (0,emitU (pull a 0),packet (pull a 0) (pull a 1) (pullLabel a 0))
  | n+1 => let s := schedule a n; advance (planned a (s.1+1)) s

def rawAt (a : ℕ → ℕ) (n : ℕ) : Pat := (schedule a n).2.1
def rawLabel (a : ℕ → ℕ) (n : ℕ) : ℕ := (takeHead (schedule a n)).1

def SoundState (a : ℕ → ℕ) (s : Scheduled) : Prop :=
  Trace s.2.1 s.2.2 (emitU (pull a (s.1+1))) ∧ s.2.2≠[]

theorem trace_cons_inv {p q r : Pat} {j : ℕ} {tail : List EdgeLabel}
    (h : Trace p ((j,q)::tail) r) : rawStep p j=some q ∧ Trace q tail r := by
  cases h with
  | cons go rest => exact ⟨go,rest⟩

theorem advance_correct {a : ℕ → ℕ} (h : Desc NoteLess a) (s : Scheduled)
    (hs : SoundState a s) :
    let t := advance (planned a (s.1+1)) s
    rawStep s.2.1 (takeHead s).1=some t.2.1 ∧ SoundState a t := by
  obtain ⟨i,p,l⟩ := s
  obtain ⟨tr,ne⟩ := hs
  cases l with
  | nil => exact (ne rfl).elim
  | cons head tail =>
    obtain ⟨j,q⟩ := head
    have tr' : Trace p ((j,q)::tail) (emitU (pull a (i+1))) := tr
    obtain ⟨step,rest⟩ := trace_cons_inv tr'
    cases tail with
    | nil =>
      have eq := rest.nil_eq
      change rawStep p j=some q ∧ _
      refine ⟨step,?_⟩
      simp only [advance,takeHead,List.drop_succ_cons,List.drop_zero,
        List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some,SoundState,planned]
      exact ⟨eq.symm ▸ oracle_packet h (i+1),packet_nonempty _ _ _⟩
    | cons one more =>
      change rawStep p j=some q ∧ _
      refine ⟨step,?_⟩
      simp only [advance,takeHead,List.drop_succ_cons,List.drop_zero,List.cons_ne_nil,if_false,
        List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some,SoundState]
      exact ⟨rest,List.cons_ne_nil _ _⟩

theorem sound_schedule {a : ℕ → ℕ} (h : Desc NoteLess a) :
    ∀ n, SoundState a (schedule a n) := by
  intro n
  induction n with
  | zero => exact ⟨oracle_packet h 0,packet_nonempty _ _ _⟩
  | succ n ih => exact (advance_correct h (schedule a n) ih).2

theorem scheduled_edge {a : ℕ → ℕ} (h : Desc NoteLess a) (n : ℕ) :
    rawStep (rawAt a n) (rawLabel a n)=some (rawAt a (n+1)) :=
  (advance_correct h (schedule a n) (sound_schedule h n)).1

theorem raw_valid_initial {a : ℕ → ℕ} (h : Desc NoteLess a) : Valid (rawAt a 0) := by
  obtain ⟨u,hu,eq⟩ := pull_placed h 0
  change Valid (emitU (pull a 0))
  rw [←eq,emitU_exact u hu]
  exact UnitForestLiteralRawLift.emit_valid hu

theorem raw_oracle_reduction {a : ℕ → ℕ} (h : Desc NoteLess a) :
    Valid (rawAt a 0) ∧ ∀ n, rawStep (rawAt a n) (rawLabel a n)=some (rawAt a (n+1)) :=
  ⟨raw_valid_initial h,scheduled_edge h⟩

end LogicUnity.CrossRepo.UnitForestPrimitiveRawEmitter
#print axioms LogicUnity.CrossRepo.UnitForestPrimitiveRawEmitter.tokens_primitive
#print axioms LogicUnity.CrossRepo.UnitForestPrimitiveRawEmitter.emitU_primitive
#print axioms LogicUnity.CrossRepo.UnitForestPrimitiveRawEmitter.emitU_exact
#print axioms LogicUnity.CrossRepo.UnitForestPrimitiveRawEmitter.trimPacket_primitive
#print axioms LogicUnity.CrossRepo.UnitForestPrimitiveRawEmitter.packet_primitive
#print axioms LogicUnity.CrossRepo.UnitForestPrimitiveRawEmitter.packet_call
#print axioms LogicUnity.CrossRepo.UnitForestPrimitiveRawEmitter.advance_primitive
#print axioms LogicUnity.CrossRepo.UnitForestPrimitiveRawEmitter.raw_oracle_reduction
