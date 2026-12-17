import LogicUnity.CrossRepo.UnitForestLiteralRawLift

namespace LogicUnity.CrossRepo.UnitForestUnconditionalZeroTrim

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Tag)
open DeepItems (Term Items Roots Forest Cursor Placed Owner)
open RawBLPWellFormed RawCallOrder RawStableFrontier RawStablePrefixAccess RawTransientClosure
open Relation

def Core : Term z → Bool
  | .nil => true
  | .node i k => Core i && Core k
  | .unit i l => Core i && Core l
  | _ => false

def grow (a : ℕ) : ℕ := a+3^a

def jump (l a : ℕ) : ℕ := grow^[3^l] a

def value : Term z → ℕ
  | .nil => 0
  | .node i k => value i + 3^value k
  | .unit i l => jump (value l) (value i)
  | _ => 0

theorem grow_rises (a : ℕ) : a < grow a := Nat.lt_add_of_pos_right (by positivity)

theorem iterate_add_lower (a n : ℕ) : a+n ≤ grow^[n] a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := grow_rises (grow^[n] a)
    omega

theorem iterate_mono (a : ℕ) {i j : ℕ} (h : i≤j) : grow^[i] a ≤ grow^[j] a := by
  induction h with
  | refl => exact le_rfl
  | step h ih => rw [Function.iterate_succ_apply']; exact ih.trans (grow_rises _).le

theorem iterate_strict (a : ℕ) {i j : ℕ} (h : i<j) : grow^[i] a < grow^[j] a := by
  have h' := iterate_mono a (show i+1≤j by omega)
  rw [Function.iterate_succ_apply'] at h'
  exact (grow_rises _).trans_le h'

theorem jump_strict {l k a : ℕ} (h : l<k) : jump l a < jump k a :=
  iterate_strict a (Nat.pow_lt_pow_right (by decide) h)

theorem three_big (n : ℕ) : n+1≤3^n := by
  have h := Nat.lt_two_pow_self (n:=n)
  exact h.trans_le (Nat.pow_le_pow_left (by decide) _)

theorem unit_big (l a : ℕ) : a+l+1≤jump l a := by
  have h := iterate_add_lower a (3^l)
  have k := three_big l
  unfold jump
  omega

theorem core_delay_le {z} (t : Term z) (h : Core t=true) (owner : ℕ) :
    t.delay owner ≤ value t := by
  induction t generalizing owner with
  | nil => rfl
  | node i k _ ih =>
    have hk := (Bool.and_eq_true_iff.mp h).2
    change k.delay 0 ≤ value i+3^value k
    have hh := ih hk 0
    have vb := three_big (value k)
    omega
  | unit i l hi hl =>
    have ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    by_cases en : l=.nil
    · subst l
      have hx := hi a 0
      have hy := unit_big 0 (value i)
      change i.delay 0+1≤jump 0 (value i)
      omega
    · rw [Term.delay_unit en]
      have hx := hl b (i.delay 0)
      have hy := unit_big (value l) (value i)
      change l.delay (i.delay 0) ≤ jump (value l) (value i)
      omega
  | mark l b _ _ => simp [Core] at h
  | copy b k _ _ => simp [Core] at h
  | omega => simp [Core] at h
  | om i _ => simp [Core] at h
  | kf => simp [Core] at h

theorem core_move {z} {s : Items} {t u : Term z} (h : Term.Move s t u) (ct : Core t=true) :
    Core u=true ∧ value u=value t := by
  induction h with
  | @node s z i k k' h ih =>
    obtain ⟨ci,ck⟩ := Bool.and_eq_true_iff.mp ct
    obtain ⟨g,e⟩ := ih ck
    exact ⟨by simp [Core,ci,g],by simp [value,e]⟩
  | @unit s i l l' h ih =>
    obtain ⟨ci,ck⟩ := Bool.and_eq_true_iff.mp ct
    obtain ⟨g,e⟩ := ih ck
    exact ⟨by simp [Core,ci,g],by simp [value,e]⟩
  | @unit0 s i =>
    have ci : Core i=true := by simpa [Core] using ct
    refine ⟨Bool.and_eq_true_iff.mpr ⟨ci,ci⟩,?_⟩
    change value i + 3^value i = jump 0 (value i)
    rfl
  | mark _ _ => simp [Core] at ct
  | mark0 => simp [Core] at ct
  | copy => simp [Core] at ct
  | deep _ _ => simp [Core] at ct
  | om => simp [Core] at ct
  | kf => simp [Core] at ct

theorem rep_node_value {z} (i : Term z) (k : Term z.under) (n : ℕ) :
    value (Term.rep (fun j=> .node j k) n i) = value i+(3^value k)*n := by
  induction n with
  | zero => simp [Term.rep_zero]
  | succ n ih => rw [Term.rep_succ]; change value (Term.rep (fun j=>.node j k) n i)+_ = _
                 rw [ih,Nat.mul_succ,Nat.add_assoc]

theorem rep_unit_value (i : Items) (l : Forest) (n : ℕ) :
    value (Term.rep (fun j=>.unit j l) n i) = grow^[3^(value l)*n] (value i) := by
  induction n with
  | zero => simp [Term.rep_zero]
  | succ n ih =>
    rw [Term.rep_succ]
    change jump (value l) (value (Term.rep (fun j=>.unit j l) n i)) = _
    rw [ih,jump,Nat.mul_succ,Nat.add_comm (3^(value l)*n) (3^value l),Function.iterate_add_apply]

theorem rep_node_core {z} (i : Term z) (k : Term z.under) (ci : Core i=true) (ck : Core k=true) :
    ∀ n, Core (Term.rep (fun j=>.node j k) n i)=true
  | 0 => ci
  | n+1 => by rw [Term.rep_succ]; simp [Core,ck,rep_node_core i k ci ck n]

theorem rep_unit_core (i : Items) (l : Forest) (ci : Core i=true) (cl : Core l=true) :
    ∀ n, Core (Term.rep (fun j=>.unit j l) n i)=true
  | 0 => ci
  | n+1 => by rw [Term.rep_succ]; simp [Core,cl,rep_unit_core i l ci cl n]

theorem core_limit {z} {t : Term z} {f} (h : Term.Lim t f) (ct : Core t=true) :
    Core (f 1)=true ∧ value (f 1)<value t := by
  induction h with
  | @node z i k f h ih =>
    obtain ⟨ci,ck⟩ := Bool.and_eq_true_iff.mp ct
    obtain ⟨g,e⟩ := ih ck
    have hi := Nat.pow_lt_pow_right (show 1<(3:ℕ) by decide) e
    exact ⟨by simp [Core,ci,g],Nat.add_lt_add_left hi _⟩
  | @unit i l f h ih =>
    obtain ⟨ci,cl⟩ := Bool.and_eq_true_iff.mp ct
    obtain ⟨g,e⟩ := ih cl
    exact ⟨by simp [Core,ci,g],jump_strict e⟩
  | nodeLeaf i k =>
    obtain ⟨ci,ck⟩ : Core i=true ∧ Core k=true := by simpa [Core] using ct
    have hp : 0 < (3:ℕ)^value k := by positivity
    refine ⟨rep_node_core i k ci ck _,?_⟩
    rw [rep_node_value,pow_one]
    change value i+3^value k*2 < value i+3^(value k+1)
    rw [pow_succ]
    omega
  | unitLeaf i l =>
    obtain ⟨ci,cl⟩ : Core i=true ∧ Core l=true := by simpa [Core] using ct
    refine ⟨rep_unit_core i l ci cl _,?_⟩
    rw [rep_unit_value,pow_one]
    change grow^[3^value l*2] (value i) < grow^[3^(value l+1)] (value i)
    apply iterate_strict
    rw [pow_succ]
    have hp : 0 < (3:ℕ)^value l := by positivity
    omega
  | mark _ _ => simp [Core] at ct
  | markLeaf _ _ => simp [Core] at ct
  | deep _ _ => simp [Core] at ct
  | copyLeaf _ _ => simp [Core] at ct
  | omega => simp [Core] at ct

def key (t : Term z) : ℕ := value t*value t+value t+t.delay 0

theorem key_lt_of_value {z} {t u : Term z} (cu : Core u=true) (h : value u<value t) :
    key u<key t := by
  have d := core_delay_le u cu 0
  have hh := Nat.mul_self_lt_mul_self (show value u+1≤value t by omega)
  unfold key
  nlinarith

theorem core_move_key {z} {t u : Term z} (h : Term.Move .nil t u) (ct : Core t=true) :
    Core u=true ∧ key u<key t := by
  obtain ⟨cu,e⟩ := core_move h ct
  have ds := h.decreases
  change u.delay 0+1=t.delay 0 at ds
  unfold key
  rw [e]
  exact ⟨cu,by omega⟩

theorem core_inF3 {z} (t : Term z) (h : Core t=true) : DeepTermCompare3.InF3 t=true := by
  induction t with
  | nil => rfl
  | node i k ii ik =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨ii a,ik b⟩
  | unit i l ii il =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨ii a,il b⟩
  | mark l b _ _ => simp [Core] at h
  | copy b k _ _ => simp [Core] at h
  | omega => simp [Core] at h
  | om i _ => simp [Core] at h
  | kf => simp [Core] at h

theorem root_read_rows (t : Roots) : Cursor.root.read t=t.rows := rfl

theorem core_valid (t : Roots) (h : Core t=true) : Valid (Cursor.root.read t) := by
  rw [root_read_rows]
  exact HardyVisibilityGamma0.valid_rows_inF3 (core_inF3 t h)

open DeepItems (stable_enter_node stable_enter_unit CopyStep material)

theorem unit_zero_exact (o : Owner) (i : Items) :
    CopyStep (o.cursor.read (.unit i .nil)) (o.cursor.read (.node i i)) := by
  rw [Cursor.read_unit,Cursor.read_nil,Cursor.enter_front,Cursor.read_material]
  exact (Owner.Request.unit (o := o) (i := i)).raw [] (by rw [List.append_nil]; exact o.read_source i)

theorem core_move_exact {z} {s : Items} {t u : Term z} (h : Term.Move s t u)
    (ct : Core t=true) {c : Cursor} (hpl : Placed z s c) (hs : Stable c.front) :
    Raw.case (c.read t)=.M ∧ M (c.read t)=some (c.read u) := by
  induction h generalizing c with
  | @node s z i k k' h ih =>
    have k := (Bool.and_eq_true_iff.mp ct).2
    simp only [Cursor.read_node]
    exact ih k (hpl.node i) (stable_enter_node (i.stable hpl hs))
  | @unit s i l l' h ih =>
    have l := (Bool.and_eq_true_iff.mp ct).2
    simp only [Cursor.read_unit]
    exact ih l (hpl.unit i) (stable_enter_unit (i.stable hpl hs))
  | @unit0 s i =>
    obtain ⟨o,rfl⟩ := hpl.owner rfl
    obtain ⟨tag,out⟩ := unit_zero_exact o i
    exact ⟨tag,M_of_triv out (fun r hr su=>by
      simpa using (Term.node i i).stable hpl hs [] r hr su)⟩
  | mark h ih => simp [Core] at ct
  | mark0 => simp [Core] at ct
  | copy => simp [Core] at ct
  | deep h ih => simp [Core] at ct
  | om => simp [Core] at ct
  | kf => simp [Core] at ct

theorem core_limit_tag {z} {t : Term z} {f} (h : Term.Lim t f) (ct : Core t=true)
    (c : Cursor) : Raw.case (c.read t)=.limit := by
  induction h generalizing c with
  | node h ih => rw [Cursor.read_node]; exact ih (Bool.and_eq_true_iff.mp ct).2 _
  | unit h ih => rw [Cursor.read_unit]; exact ih (Bool.and_eq_true_iff.mp ct).2 _
  | nodeLeaf i k =>
    rw [Cursor.read_node,Cursor.read_leaf]
    let d := c.enter .node i.word
    change Raw.case ((base ++ d.extra k.word) ++ [nodeRow d.e.p (d.addr k.word)])=_
    rw [case_node]
    have nz : d.e.p≠0 := by
      change c.addr i.word ≠ 0
      have z := c.start_ge.trans (c.addr_ge i.word)
      omega
    rw [if_neg nz]
  | unitLeaf i l =>
    rw [Cursor.read_unit,Cursor.read_leaf]
    let d := c.enter .unit i.word
    change Raw.case ((base ++ d.extra l.word) ++ [nodeRow d.e.p (d.addr l.word)])=_
    rw [case_node]
    have nz : d.e.p≠0 := by
      change c.addr i.word ≠ 0
      have z := c.start_ge.trans (c.addr_ge i.word)
      omega
    rw [if_neg nz]
  | mark h ih => simp [Core] at ct
  | markLeaf l b => simp [Core] at ct
  | deep h ih => simp [Core] at ct
  | copyLeaf b k => simp [Core] at ct
  | omega => simp [Core] at ct

theorem core_limit_exact {z} {t : Term z} {f} (h : Term.Lim t f) (ct : Core t=true)
    {c : Cursor} {s : Items} (hp : Placed z s c) (hs : Stable c.front) :
    ∀ m, E (c.read t) m=some (c.read (f m)) := by
  obtain ⟨n,Q,run,_,step⟩ := h.raw c hp hs
  cases n with
  | zero =>
    have eq := Option.some.inj run
    subst Q
    exact step
  | succ n =>
    have htag := core_limit_tag h ct c
    simp [moves,htag] at run

theorem core_zero_step (t : Roots) (ct : Core t=true) (hn : t≠.nil) :
    ∃ u : Roots, Core u=true ∧ rawStep (Cursor.root.read t) 0=some (Cursor.root.read u) ∧ key u<key t := by
  rcases Term.classify .nil t with eq|⟨i,rfl⟩|⟨u,move⟩|⟨f,lim⟩
  · exact (hn eq).elim
  · have ci : Core i=true := by simpa [Core] using ct
    refine ⟨i,ci,?_,key_lt_of_value ci (by change value i<value i+3^value (.nil : Term .kids); simp [value])⟩
    rw [Cursor.read_leaf]
    change rawStep ((base ++ Cursor.root.extra i.word) ++ [nodeRow 0 _]) 0 = _
    have htag := case_node (Cursor.root.extra i.word) 0 (Cursor.root.addr i.word)
    rw [rawStep,htag]
    simp only [List.dropLast_concat]
    rfl
  · obtain ⟨g,k⟩ := core_move_key move ct
    obtain ⟨tag,run⟩ := core_move_exact move ct Placed.root UnitForestLiteralRawLift.root_stable
    exact ⟨u,g,by simp [rawStep,tag,run],k⟩
  · obtain ⟨g,k⟩ := core_limit lim ct
    have tag := core_limit_tag lim ct Cursor.root
    have run := core_limit_exact lim ct Placed.root UnitForestLiteralRawLift.root_stable 1
    exact ⟨f 1,g,by simp [rawStep,tag,run],key_lt_of_value g k⟩

open RawZeroPrefixRecovery (ZeroPath)

theorem trim_core (t : Roots) (h : Core t=true) {R : Pat} (pre : R <+: Cursor.root.read t)
    (len : 2≤R.length) :
    ∃ n≤key t, ZeroPath n (Cursor.root.read t) R := by
  induction rank : key t using Nat.strong_induction_on generalizing t with
  | h k ih =>
    rcases eq_or_lt_of_le pre.length_le with eq|lt
    · have e := pre.eq_of_length eq
      subst R
      exact ⟨0,Nat.zero_le _,.nil _⟩
    have tn : t≠.nil := by
      intro e
      subst t
      rw [Cursor.read_nil] at lt
      have z : Cursor.root.front.length=2 := rfl
      omega
    obtain ⟨u,hu,run,down⟩ := core_zero_step t h tn
    have st := t.stable Placed.root UnitForestLiteralRawLift.root_stable
    have keep := stable_step_prefix (core_valid t h) st ⟨0,run⟩
    have inside : R <+: (Cursor.root.read t).dropLast :=
      List.prefix_of_prefix_length_le pre (List.dropLast_prefix _) (by rw [List.length_dropLast]; omega)
    obtain ⟨m,fit,path⟩ := ih (key u) (rank ▸ down) u hu (inside.trans keep) rfl
    exact ⟨m+1,by omega,.cons pre run path⟩

open UnitForestLiteralRawLift (PlacedU item forest parentWrap rootsWrap emit wrap_M wrap_E item_M item_E compact_placed
  delete_prefix pull_placed root_stable)
open UnitForestNumericCalls (unitCall encode encode_injective edgeCode_spec)

mutual
theorem item_core (u : U) (h : PlacedU true u) : Core (item u)=true := by
  cases h with
  | nil => rfl
  | @child _ i k hi hk =>
    change (Core (item i) && Core (item k))=true
    rw [item_core i hi,item_core k hk]; rfl
  | @unit i l hi hl =>
    change (Core (item i) && Core (forest l))=true
    rw [item_core i hi,forest_core l hl]; rfl

theorem forest_core (u : U) (h : PlacedU false u) : Core (forest u)=true := by
  cases h with
  | nil => rfl
  | @child _ i k hi hk =>
    change (Core (forest i) && Core (item k))=true
    rw [forest_core i hi,item_core k hk]; rfl
end

theorem wrap_core {u : U} (h : PlacedU true u) : Core (rootsWrap (item u))=true := by
  change (true && (true && Core (item u)))=true
  rw [item_core u h]; rfl

theorem delete_zero {i : U} (h : PlacedU true i) : ∃ n, 0<n ∧ ZeroPath n (emit (.child i .nil)) (emit i) := by
  let target (m : ℕ) : Roots :=
    .node .nil (Term.rep (fun (j : Term .kids) => .node j (item i)) (2^m) .nil)
  have L : Term.Lim (rootsWrap (item (.child i .nil))) target :=
    .node (.nodeLeaf (Term.nil : Term .kids) (item i))
  have core := wrap_core (.child h (.nil : PlacedU true _))
  have tag := core_limit_tag L core Cursor.root
  have run := core_limit_exact L core Placed.root root_stable 1
  have first : rawStep (emit (.child i .nil)) 0=some (Cursor.root.read (target 1)) := by
    simp [rawStep,emit,tag,run]
  have pre := delete_prefix i
  have pre0 : emit i <+: emit (.child i .nil) := by
    let d := Cursor.root.enter .node (Term.nil : Roots).word
    let c := d.enter .node (Term.nil : Term .kids).word
    have read (t : Items) : Cursor.root.read (rootsWrap t)=c.read t :=
      (Cursor.read_node Cursor.root (Term.nil : Roots) (parentWrap t)).trans
        (Cursor.read_node d (Term.nil : Term .kids) t)
    change Cursor.root.read (rootsWrap (item i)) <+:
      Cursor.root.read (rootsWrap (Term.node (item i) (Term.nil : Items)))
    rw [read,read]
    exact UnitForestLiteralRawLift.read_node_prefix c _ _
  have good := (core_limit L core).1
  obtain ⟨n,_,trim⟩ := trim_core (target 1) good pre (UnitForestLiteralRawLift.emit_valid h).base_len
  exact ⟨n+1,by omega,.cons pre0 first trim⟩

theorem positive_zero_path {n : ℕ} {p r : Pat} (h : ZeroPath n p r) (hn : 0<n) :
    TransGen (StepR rawStep) r p := by
  cases h with
  | nil _ => omega
  | cons _ step tail =>
    have d : ReflTransGen (StepR rawStep) _ _ := tail.reaches
    rcases reflTransGen_iff_eq_or_transGen.mp d with e|path
    · rw [e] at step
      exact .single ⟨0,step⟩
    · exact path.tail ⟨0,step⟩

theorem literal_lift {u v : U} {j : ℕ} (h : PlacedU true u) (run : unitCall u j=some v) :
    PlacedU true v ∧ TransGen (StepR rawStep) (emit v) (emit u) := by
  by_cases st : u.steps=0
  · have atLimit (lim : u.Lim) (r : unitCall u j = some (u.E (j+1))) :
        PlacedU true v ∧ TransGen (StepR rawStep) (emit v) (emit u) := by
      have eq := Option.some.inj (r.symm.trans run)
      rw [←eq]
      obtain ⟨g,E⟩ := item_E u h lim
      have S := wrap_E E
      have tag := core_limit_tag S (wrap_core h) Cursor.root
      have run := core_limit_exact S (wrap_core h) Placed.root root_stable (j+1)
      exact ⟨g _, .single ⟨j,by simp [rawStep,emit,tag,run]⟩⟩
    cases u with
    | nil => simp [unitCall,U.steps] at run
    | child i k =>
      cases k with
      | nil =>
        obtain ⟨_,eq⟩ : j=0 ∧ i=v := by simpa [unitCall,U.steps] using run
        subst v
        cases h with
        | child hi _ =>
          obtain ⟨n,hn,p⟩ := delete_zero hi
          exact ⟨hi,positive_zero_path p hn⟩
      | child e r => exact atLimit ⟨by simp,st⟩ (by simp [unitCall,st])
      | unit e r => exact atLimit ⟨by simp,st⟩ (by simp [unitCall,st])
    | unit i l =>
      have n : l≠.nil := by rintro rfl; simp [U.steps] at st
      exact atLimit ⟨n,(U.steps_unit_of_ne n).symm.trans st⟩ (by simp [unitCall,st])
  · obtain ⟨_,eq⟩ : j=0 ∧ u.M=v := by simpa [unitCall,st] using run
    subst v
    obtain ⟨g,M⟩ := item_M u h st .nil
    obtain ⟨tag,run⟩ := core_move_exact (wrap_M M) (wrap_core h) Placed.root root_stable
    exact ⟨g,.single ⟨0,by simp [rawStep,emit,tag,run]⟩⟩

open UnitForestOrdinalFreeReversal (Desc NoteLess pull pull_labels)

theorem notation_raw_segments {a : ℕ → ℕ} (h : Desc NoteLess a) :
    ∃ w : ℕ → Pat, (∀ n, Valid (w n) ∧ Stable (w n)) ∧
      ∀ n, TransGen (StepR rawStep) (w (n+1)) (w n) := by
  choose u hu eq using pull_placed h
  refine ⟨fun n=>emit (u n),fun n=>⟨UnitForestLiteralRawLift.emit_valid (hu n),
      UnitForestLiteralRawLift.emit_stable _⟩,?_⟩
  intro n
  obtain ⟨v,w,ev,ew,run⟩ := (edgeCode_spec ..).1 (pull_labels h n)
  have e := encode_injective (ev.trans (eq n).symm)
  have f := encode_injective (ew.trans (eq (n+1)).symm)
  subst v w
  exact (literal_lift (hu n) run).2

theorem notation_to_infinite_raw {a : ℕ → ℕ} (h : Desc NoteLess a) :
    ∃ w : ℕ → Pat, Valid (w 0) ∧ ∀ n, StepR rawStep (w (n+1)) (w n) := by
  obtain ⟨w,good,steps⟩ := notation_raw_segments h
  have bad : ¬Acc (StepR rawStep) (w 0) := by
    intro t
    exact (not_acc_iff_exists_descending_chain.mpr ⟨w,rfl,steps⟩) t.transGen
  obtain ⟨p,eq,paths⟩ := not_acc_iff_exists_descending_chain.mp bad
  exact ⟨p,eq.symm ▸ (good 0).1,paths⟩

theorem trim_program_follows {n : ℕ} {p r : Pat} (h : ZeroPath n p r) :
    ∀ fuel, n≤fuel → RawZeroPrefixRecovery.trim r.length fuel p=some r := by
  induction h with
  | nil p =>
    intro fuel _
    cases fuel <;> simp [RawZeroPrefixRecovery.trim]
  | @cons n p q r pre go _ ih =>
    intro fuel bound
    cases fuel with
    | zero => omega
    | succ fuel =>
      by_cases eq : p.length=r.length
      · obtain rfl := pre.eq_of_length eq.symm
        simp [RawZeroPrefixRecovery.trim]
      · simp [RawZeroPrefixRecovery.trim,eq,go,ih fuel (by omega)]

theorem trim_core_exec (t : Roots) (h : Core t=true) {R : Pat}
    (pre : R <+: Cursor.root.read t) (len : 2≤R.length) :
    RawZeroPrefixRecovery.trim R.length (key t) (Cursor.root.read t)=some R := by
  obtain ⟨n,bound,certificate⟩ := trim_core t h pre len
  exact trim_program_follows certificate (key t) bound

def erase : Term z → U
  | .nil => .nil
  | .node i k => .child (erase i) (erase k)
  | .unit i l => .unit (erase i) (erase l)
  | _ => .nil

open UnitForestNumericNormalization (codeFold codeFold_zero codeFold_node codeFold_primitive)
open UnitForestNumericCalls (node tag init last tag_node init_node last_node node_ne_zero tag_primitive)

theorem pow3_primitive : Primrec (fun a : ℕ => 3^a) := by
  have pow : ∀ n : ℕ, (fun a : ℕ => a*3)^[n] 1 = 3^n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ]
  simp only [←pow]
  exact Primrec.nat_iterate Primrec.id (Primrec.const 1)
    ((Primrec.nat_mul.comp Primrec.id (Primrec.const 3)).comp₂ Primrec₂.right)

theorem grow_primitive : Primrec grow := Primrec.nat_add.comp Primrec.id pow3_primitive

theorem jump_primitive : Primrec₂ jump :=
  (Primrec.nat_iterate (pow3_primitive.comp Primrec.fst) Primrec.snd
    (grow_primitive.comp₂ Primrec₂.right)).to₂

def valStep (_ : Unit) (x : ℕ × ℕ × ℕ) : ℕ :=
  if x.1=0 then 0 else if tag x.1=1 then x.2.1 + 3^x.2.2 else jump x.2.2 x.2.1
def valCode (x : ℕ) : ℕ := codeFold valStep () x

theorem valStep_primitive : Primrec₂ valStep := by
  have p := Primrec.fst.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ))
  have l := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ)))
  have r := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ)))
  exact (Primrec.ite (Primrec.eq.comp p (Primrec.const 0)) (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp (tag_primitive.comp p) (Primrec.const 1))
      (Primrec.nat_add.comp l (pow3_primitive.comp r)) (jump_primitive.comp r l))).to₂

theorem valCode_primitive : Primrec valCode :=
  (codeFold_primitive valStep_primitive).comp (Primrec.const ()) Primrec.id

theorem valCode_node (t i k : ℕ) :
    valCode (node t i k)=valStep () (node t i k,valCode i,valCode k) :=
  codeFold_node valStep () t i k

theorem valCode_exact {z} (t : Term z) (h : Core t=true) :
    valCode (encode (erase t))=value t := by
  induction t with
  | nil => simp [erase,encode,valCode,codeFold_zero,valStep,value]
  | node i k ii ik =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    simp only [erase,encode,valCode_node,valStep,node_ne_zero,if_false,tag_node,if_true,ii a,ik b,value]
  | unit i l ii il =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    simp only [erase,encode,valCode_node,valStep,node_ne_zero,if_false,tag_node,show (2:ℕ)≠1 by decide,ii a,il b,value]
  | mark l b _ _ => simp [Core] at h
  | copy b k _ _ => simp [Core] at h
  | omega => simp [Core] at h
  | om i _ => simp [Core] at h
  | kf => simp [Core] at h

theorem erase_ne {z} (t : Term z) (h : Core t=true) (n : t≠.nil) : erase t≠.nil := by
  cases t <;> simp_all [Core,erase]

theorem delay_exact {z} (t : Term z) (h : Core t=true) (owner : ℕ) :
    t.delay owner = (erase t).steps := by
  induction t generalizing owner with
  | nil => rfl
  | node i k _ ik =>
    have b := (Bool.and_eq_true_iff.mp h).2
    exact ik b 0
  | unit i l ii il =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : l=.nil
    · subst l
      change i.delay 0+1=(erase i).steps+1
      rw [ii a 0]
    · rw [Term.delay_unit e,il b (i.delay 0)]
      exact (U.steps_unit_of_ne (erase_ne l b e)).symm
  | mark l b _ _ => simp [Core] at h
  | copy b k _ _ => simp [Core] at h
  | omega => simp [Core] at h
  | om i _ => simp [Core] at h
  | kf => simp [Core] at h

def fuelCode (p : ℕ) : ℕ :=
  valCode p*valCode p+valCode p+UnitForestArithmeticReversal.stepsC p

theorem fuelCode_primitive : Primrec fuelCode := by
  have s : Primrec UnitForestArithmeticReversal.stepsC :=
    Primrec.fst.comp (UnitForestNumericCalls.run_primitive.comp (Primrec.const 0) Primrec.id)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp valCode_primitive valCode_primitive) valCode_primitive) s

theorem fuelCode_exact {z} (t : Term z) (h : Core t=true) : fuelCode (encode (erase t))=key t := by
  unfold fuelCode key
  rw [valCode_exact t h,delay_exact t h 0,UnitForestArithmeticReversal.stepsC,
    UnitForestNumericCalls.run_correct]

end LogicUnity.CrossRepo.UnitForestUnconditionalZeroTrim
#print axioms LogicUnity.CrossRepo.UnitForestUnconditionalZeroTrim.core_zero_step
#print axioms LogicUnity.CrossRepo.UnitForestUnconditionalZeroTrim.trim_core_exec
#print axioms LogicUnity.CrossRepo.UnitForestUnconditionalZeroTrim.fuelCode_primitive
#print axioms LogicUnity.CrossRepo.UnitForestUnconditionalZeroTrim.fuelCode_exact
#print axioms LogicUnity.CrossRepo.UnitForestUnconditionalZeroTrim.literal_lift
#print axioms LogicUnity.CrossRepo.UnitForestUnconditionalZeroTrim.notation_raw_segments
#print axioms LogicUnity.CrossRepo.UnitForestUnconditionalZeroTrim.notation_to_infinite_raw
