import LogicUnity.CrossRepo.RoadTranslateSame
/-!
# Translations: which systems can be read from their sequences

T is a system with exactly one element for each of its ranks. S *follows* T if at each limit of S with a rank the sequence is, place by place, the sequence of T at the limit of the same rank.

* **`read_iff`**: every system that follows T can be translated into T by a program if and only if there is a program h such that each limit y of T is determined by its first h(y) entries among all limits of T.

So this is the exact substitute for the Bachmann property, for systems that follow T (with the Bachmann property and strict sequences, h = 2 will do). The sequence is read as a stream; the proof of "only if" is the one of Kreisel, Lacombe and Shoenfield for effective operations.
-/
namespace LogicUnity.CrossRepo.RoadTranslateRead
open Ordinal LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.CrossRepo.RoadCrossRoot.CallsOnly
open LogicUnity.CrossRepo.RoadNamesInfo LogicUnity.CrossRepo.RoadTranslate LogicUnity.CrossRepo.RoadTranslateSame
open Nat.Partrec (Code)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {α β : Type} [Primcodable α] [Primcodable β]

/-- S has the sequences of T. -/
def Follows (S : Calls α) (T : Calls β) : Prop := ∀ x r, S.kind x = .limit → S.Rank x r → ∃ y, T.kind y = .limit ∧ T.Rank y r ∧ ∀ m a, S.Rank (S.next x m) a ↔ T.Rank (T.next y m) a
/-- S can be translated into T. -/
def Translatable (S : Calls α) (T : Calls β) : Prop := ∃ f : α →. β, Partrec f ∧ ∀ x r, S.Rank x r → ∃ y ∈ f x, T.Rank y r

variable (T : Calls β)

/-- The first n entries of y and z are the same. -/
def agree (y z : β) (n : ℕ) : Bool := Nat.rec true (fun i b => b && decide (Encodable.encode (T.next z i) = Encodable.encode (T.next y i))) n
variable {T}
theorem agree_iff (y z : β) (n : ℕ) : agree T y z n = true ↔ ∀ i < n, T.next z i = T.next y i := by
  induction n with
  | zero => simp [agree]
  | succ n ih =>
    have e : agree T y z (n+1) = (agree T y z n && decide (Encodable.encode (T.next z n) = Encodable.encode (T.next y n))) := rfl
    rw [e,Bool.and_eq_true,ih,decide_eq_true_eq,Encodable.encode_inj]
    constructor
    · rintro ⟨h,k⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
      · exact h i l
      · exact k
    · exact fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩
theorem agree_comp : Computable fun q : (β × β) × ℕ => agree T q.1.1 q.1.2 q.2 := by
  refine Computable.nat_rec (f := fun q : (β × β) × ℕ => q.2) (g := fun _ => true) (h := fun q (w : ℕ × Bool) => w.2 && decide (Encodable.encode (T.next q.1.2 w.1) = Encodable.encode (T.next q.1.1 w.1))) .snd (.const _) ?_
  have i : Computable fun u : ((β × β) × ℕ) × (ℕ × Bool) => u.2.1 := Computable.fst.comp .snd
  have y : Computable fun u : ((β × β) × ℕ) × (ℕ × Bool) => u.1.1 := Computable.fst.comp .fst
  exact Primrec.and.to_comp.comp (Computable.snd.comp .snd) (Primrec.eq.decide.to_comp.comp (Computable.encode.comp (T.next_comp.comp (Computable.snd.comp y) i)) (Computable.encode.comp (T.next_comp.comp (Computable.fst.comp y) i)))

/-! ## From h to translations -/

/-- What program c says about y. -/
def ask (w : Code × α) : Part β := (w.1.eval (Encodable.encode w.2)).bind fun n => (Encodable.decode (α := β) n : Part β)
theorem ask_comp : Partrec (ask : Code × α →. β) :=
  (Code.eval_part.comp .fst (Computable.encode.comp .snd)).bind (Computable.ofOption (Computable.decode.comp .snd)).to₂

theorem translate_of_read {S : Calls α} (one : ∀ y z a, T.Rank y a → T.Rank z a → y = z)
    {o : β} (ho : T.Rank o 0) {s : β → β} (cs : Computable s) (hs : ∀ y a, T.Rank y a → T.Rank (s y) (a+1))
    {h : β → ℕ} (ch : Computable h) (hh : ∀ y z, T.kind y = .limit → T.kind z = .limit → (∀ i < h y, T.next z i = T.next y i) → z = y)
    (fol : Follows S T) : Translatable S T := by
  -- compare the entries of x, as named by the program, with those of y
  let chk : (Code × α) × β →. Bool := fun q => Nat.rec (Part.some true) (fun i IH => IH.bind fun b => (ask (q.1.1,S.next q.1.2 i) : Part β).map fun j => b && decide (Encodable.encode j = Encodable.encode (T.next q.2 i))) (h q.2)
  have cchk : Partrec chk := by
    refine Partrec.nat_rec (f := fun q : (Code × α) × β => h q.2) (g := fun _ => Part.some true) (h := fun q (w : ℕ × Bool) => (ask (q.1.1,S.next q.1.2 w.1) : Part β).map fun j => w.2 && decide (Encodable.encode j = Encodable.encode (T.next q.2 w.1))) (ch.comp .snd) (Computable.const true).partrec ?_
    have u : Computable fun u : ((Code × α) × β) × (ℕ × Bool) => u.1.1 := Computable.fst.comp .fst
    refine Partrec.map (f := fun u : ((Code × α) × β) × (ℕ × Bool) => (ask (u.1.1.1,S.next u.1.1.2 u.2.1) : Part β)) (ask_comp.comp ((Computable.fst.comp u).pair (S.next_comp.comp (Computable.snd.comp u) (Computable.fst.comp .snd)))) ?_
    exact (Primrec.and.to_comp.comp (Computable.snd.comp (Computable.snd.comp .fst)) (Primrec.eq.decide.to_comp.comp (Computable.encode.comp .snd)
      (Computable.encode.comp (T.next_comp.comp (Computable.snd.comp (Computable.fst.comp .fst)) (Computable.fst.comp (Computable.snd.comp .fst)))))).to₂
  let tst : (Code × α) × ℕ →. Bool := fun q => ((Encodable.decode (α := β) q.2).elim (Part.some false) fun y => cond (decide (T.kind y = .limit)) (chk (q.1,y)) (Part.some false))
  have ctst : Partrec tst := by
    have := Partrec.optionCasesOn_right (o := fun q : (Code × α) × ℕ => Encodable.decode (α := β) q.2) (f := fun _ => false) (g := fun q y => cond (decide (T.kind y = .limit)) (chk (q.1,y)) (Part.some false))
      (Computable.decode.comp .snd) (.const false) (Partrec.cond ((Primrec.eq.comp Primrec.id (Primrec.const Case.limit)).decide.to_comp.comp (T.kind_comp.comp .snd)) (cchk.comp ((Computable.fst.comp .fst).pair .snd)) (Computable.const false).partrec)
    refine this.of_eq fun q => ?_
    simp only [tst]; cases Encodable.decode (α := β) q.2 <;> rfl
  let body : Code × α →. β := fun w =>
    cond (decide (S.kind w.2 = .zero)) (Part.some o) (cond (decide (S.kind w.2 = .limit))
      ((Nat.rfind fun n => tst (w,n)).bind fun n => (Encodable.decode (α := β) n : Part β))
      ((ask (w.1,S.next w.2 0) : Part β).map fun i => cond (decide (S.kind w.2 = .successor)) (s i) i))
  have dec (c : Case) : Computable fun w : Code × α => decide (S.kind w.2 = c) :=
    (Primrec.eq.comp Primrec.id (Primrec.const c)).decide.to_comp.comp (S.kind_comp.comp .snd)
  have cb : Partrec body := by
    refine Partrec.cond (dec _) (Computable.const o).partrec (Partrec.cond (dec _) ?_ ?_)
    · exact (Partrec.rfind ctst.to₂).bind (Computable.ofOption (Computable.decode.comp .snd)).to₂
    · exact (ask_comp.comp (Computable.fst.pair (S.next_comp.comp .snd (.const 0)))).map (Computable.cond ((dec _).comp .fst) (cs.comp .snd) .snd).to₂
  have cG : Partrec₂ fun (c : Code) (n : ℕ) => ((Encodable.decode (α := α) n : Part α).bind fun x => (body (c,x)).map Encodable.encode : Part ℕ) := by
    refine Partrec.bind (Computable.ofOption (Computable.decode.comp .snd)) ?_
    exact (cb.comp ((Computable.fst.comp .fst).pair .snd)).map (Computable.encode.comp .snd).to₂
  obtain ⟨c,hc⟩ := Code.fixed_point₂ cG
  have e (x : α) : (ask (c,x) : Part β) = body (c,x) := by
    show (c.eval (Encodable.encode x)).bind _ = _
    rw [hc]
    simp only [Encodable.encodek,Part.coe_some,Part.bind_some]
    refine Part.ext fun i => ?_
    simp only [Part.mem_bind_iff,Part.mem_map_iff]
    constructor
    · rintro ⟨n,⟨j,m,rfl⟩,h⟩
      simp only [Encodable.encodek,Part.coe_some,Part.mem_some_iff] at h
      exact h ▸ m
    · intro m; exact ⟨_,⟨i,m,rfl⟩,by simp⟩
  refine ⟨fun x => ask (c,x),ask_comp.comp ((Computable.const c).pair .id),fun x r hx => ?_⟩
  show ∃ y ∈ (ask (c,x) : Part β), T.Rank y r
  induction hx with
  | zero k => exact ⟨o,by rw [e]; simp [body,k],ho⟩
  | del k _ ih => obtain ⟨i,m,n⟩ := ih; exact ⟨i,by rw [e]; simpa [body,k] using m,n⟩
  | trans k _ ih => obtain ⟨i,m,n⟩ := ih; exact ⟨i,by rw [e]; simpa [body,k] using m,n⟩
  | succ k _ ih => obtain ⟨i,m,n⟩ := ih; exact ⟨s i,by rw [e]; simp only [body,k]; simpa using ⟨i,m,rfl⟩,hs _ _ n⟩
  | @lim x f k hf ih =>
    obtain ⟨y,ly,hy,same⟩ := fol x _ k (.lim f k hf)
    have nm (m : ℕ) : T.next y m ∈ (ask (c,S.next x m) : Part β) := by
      obtain ⟨i,q,n⟩ := ih m
      rw [one _ _ _ ((same m _).mp (hf m)) n]; exact q
    have hchk (z : β) : agree T y z (h z) ∈ chk ((c,x),z) := by
      simp only [chk]
      generalize h z = n
      induction n with
      | zero => exact Part.mem_some _
      | succ n ih =>
        refine Part.mem_bind ih ((Part.mem_map_iff _).mpr ⟨_,nm n,?_⟩)
        show _ = (agree T y z n && decide _)
        congr 1
        exact decide_eq_decide.mpr eq_comm
    have tot' (n : ℕ) : ∃ b, b ∈ tst ((c,x),n) ∧ (b = true → ∃ z, Encodable.decode n = some z ∧ z = y) := by
      simp only [tst]
      cases hd : Encodable.decode (α := β) n with
      | none => exact ⟨false,Part.mem_some _,by simp⟩
      | some z =>
        simp only [Option.elim]
        by_cases l : T.kind z = .limit
        · refine ⟨agree T y z (h z),by simpa [l] using hchk z,fun q => ⟨z,rfl,?_⟩⟩
          exact (hh z y l ly fun i hi => ((agree_iff y z _).mp q i hi).symm).symm
        · exact ⟨false,by simp [l],by simp⟩
    have hit : true ∈ tst ((c,x),Encodable.encode y) := by
      simp only [tst,Encodable.encodek,Option.elim,ly,decide_true,cond_true]
      have := hchk y
      rwa [(agree_iff y y _).mpr fun _ _ => rfl] at this
    have d : (Nat.rfind fun n => tst ((c,x),n)).Dom := Nat.rfind_dom.mpr ⟨_,hit,fun _ => by obtain ⟨b,q,_⟩ := tot' _; exact Part.dom_iff_mem.mpr ⟨b,q⟩⟩
    obtain ⟨n,mn⟩ := Part.dom_iff_mem.mp d
    obtain ⟨b,q,w⟩ := tot' n
    obtain rfl := Part.mem_unique q (Nat.rfind_spec mn)
    obtain ⟨z,hz,rfl⟩ := w rfl
    refine ⟨z,?_,hy⟩
    rw [e]; simp only [body,k]
    simpa using ⟨n,Nat.mem_rfind.mp mn,hz⟩

/-! ## From translations to h -/

variable (T)
abbrev Q (β : Type) := ℕ × β × ℕ × ℕ × ℕ
/-- z is a limit other than y with the same first s entries. -/
def good (y z : β) (s : ℕ) : Bool := decide (T.kind z = .limit) && (!decide (Encodable.encode z = Encodable.encode y) && agree T y z s)
/-- One step of the search for such a z, to go on with its entry m. -/
def look (y : β) (s m t : ℕ) : Q β := (Encodable.decode (α := β) t).elim (2,y,s,m,t+1) fun z => cond (good T y z s) (0,T.next z m,0,0,0) (2,y,s,m,t+1)
/-- (0,y,_) is the element y of T. (1,y,e,_,_) has the entries of y until program e ends, after s steps. From there on the entries are those of the first limit z ≠ y with the same first s entries, if there is one; it is searched for by steps that do not change the rank. -/
def kS (x : Q β) : Case := if x.1 = 0 then T.kind x.2.1 else if x.1 = 1 then (if T.kind x.2.1 = .limit then .limit else .zero) else .del
def nS (x : Q β) (m : ℕ) : Q β := if x.1 = 0 then (0,T.next x.2.1 m,0,0,0) else if x.1 = 1 then (if ended x.2.2.1 m = true then (2,x.2.1,run x.2.2.1 m,m,0) else (0,T.next x.2.1 m,0,0,0)) else look T x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

theorem good_comp : Computable fun q : (β × β) × ℕ => good T q.1.1 q.1.2 q.2 := by
  have y : Computable fun q : (β × β) × ℕ => q.1.1 := Computable.fst.comp .fst
  have z : Computable fun q : (β × β) × ℕ => q.1.2 := Computable.snd.comp .fst
  exact Primrec.and.to_comp.comp ((Primrec.eq.comp Primrec.id (Primrec.const Case.limit)).decide.to_comp.comp (T.kind_comp.comp z))
    (Primrec.and.to_comp.comp (Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp (Computable.encode.comp z) (Computable.encode.comp y))) agree_comp)
theorem look_comp : Computable fun x : Q β => look T x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have y : Computable fun x : Q β => x.2.1 := Computable.fst.comp .snd
  have s : Computable fun x : Q β => x.2.2.1 := Computable.fst.comp (Computable.snd.comp .snd)
  have m : Computable fun x : Q β => x.2.2.2.1 := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp .snd))
  have t : Computable fun x : Q β => x.2.2.2.2 := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp .snd))
  have nxt : Computable fun x : Q β => ((2,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2+1) : Q β) := (Computable.const 2).pair (y.pair (s.pair (m.pair (Computable.succ.comp t))))
  have hit : Computable fun q : Q β × β => ((0,T.next q.2 q.1.2.2.2.1,0,0,0) : Q β) := (Computable.const 0).pair ((T.next_comp.comp .snd (m.comp .fst)).pair (.const (0,0,0)))
  have := Computable.option_casesOn (o := fun x : Q β => Encodable.decode (α := β) x.2.2.2.2) (f := fun x : Q β => ((2,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2+1) : Q β))
    (g := fun x z => cond (good T x.2.1 z x.2.2.1) (0,T.next z x.2.2.2.1,0,0,0) (2,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2+1)) (Computable.decode.comp t) nxt
    (Computable.cond ((good_comp T).comp (((y.comp .fst).pair .snd).pair (s.comp .fst))) hit (nxt.comp .fst)).to₂
  refine this.of_eq fun x => ?_
  simp only [look]; cases Encodable.decode (α := β) x.2.2.2.2 <;> rfl

def SS : Calls (Q β) where
  kind := kS T
  next := nS T
  kind_comp := by
    have y : Computable fun x : Q β => T.kind x.2.1 := T.kind_comp.comp (Computable.fst.comp .snd)
    have z (i : ℕ) : Computable fun x : Q β => decide (x.1 = i) := (Primrec.eq.comp Primrec.fst (Primrec.const i)).decide.to_comp
    have l : Computable fun x : Q β => decide (T.kind x.2.1 = .limit) := (Primrec.eq.comp Primrec.id (Primrec.const Case.limit)).decide.to_comp.comp y
    refine (Computable.cond (z 0) y (Computable.cond (z 1) (Computable.cond l (.const Case.limit) (.const Case.zero)) (.const Case.del))).of_eq fun x => ?_
    simp only [kS,Bool.cond_eq_ite,decide_eq_true_eq]
  next_comp := by
    have z (i : ℕ) : Computable fun q : Q β × ℕ => decide (q.1.1 = i) := (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const i)).decide.to_comp
    have y : Computable fun q : Q β × ℕ => q.1.2.1 := Computable.fst.comp (Computable.snd.comp .fst)
    have e : Computable fun q : Q β × ℕ => q.1.2.2.1 := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp .fst))
    have a : Computable fun q : Q β × ℕ => ((0,T.next q.1.2.1 q.2,0,0,0) : Q β) := (Computable.const 0).pair ((T.next_comp.comp y .snd).pair (.const (0,0,0)))
    have b : Computable fun q : Q β × ℕ => ((2,q.1.2.1,run q.1.2.2.1 q.2,q.2,0) : Q β) := (Computable.const 2).pair (y.pair ((run_prim.to_comp.comp e .snd).pair (Computable.snd.pair (.const 0))))
    refine (Computable.cond (z 0) a (Computable.cond (z 1) (Computable.cond (ended_prim.to_comp.comp (e.pair .snd)) b a) ((look_comp T).comp .fst))).of_eq fun q => ?_
    simp only [nS,Bool.cond_eq_ite,decide_eq_true_eq]
variable {T}

theorem SS_low {y : β} {r : O} (h : T.Rank y r) : ∀ u, (SS T).Rank (0,y,u) r := by
  induction h with
  | zero k => exact fun u => .zero (by simpa [SS,kS] using k)
  | del k _ ih => exact fun u => .del (by simpa [SS,kS] using k) (by simpa [SS,nS] using ih _)
  | trans k _ ih => exact fun u => .trans (by simpa [SS,kS] using k) (by simpa [SS,nS] using ih _)
  | succ k _ ih => exact fun u => .succ (by simpa [SS,kS] using k) (by simpa [SS,nS] using ih _)
  | lim f k _ ih => exact fun u => .lim f (by simpa [SS,kS] using k) fun m => by simpa [SS,nS] using ih m _

/-- Code t is that of a good z. -/
def Hit (T : Calls β) (y : β) (s t : ℕ) : Prop := ∃ z, Encodable.decode t = some z ∧ good T y z s = true
theorem look_hit {y z : β} {s t : ℕ} (d : Encodable.decode t = some z) (g : good T y z s = true) (m : ℕ) : look T y s m t = (0,T.next z m,0,0,0) := by simp [look,d,g]
theorem look_miss {y : β} {s t : ℕ} (h : ¬ Hit T y s t) (m : ℕ) : look T y s m t = (2,y,s,m,t+1) := by
  unfold look
  cases d : Encodable.decode (α := β) t with
  | none => rfl
  | some z => have : good T y z s = false := Bool.eq_false_iff.mpr fun g => h ⟨z,d,g⟩
              simp [this]
/-- The search finds the first good z. -/
theorem search_rank {y z : β} {s t m : ℕ} {a : O} (d : Encodable.decode t = some z) (g : good T y z s = true) (l : ∀ t' < t, ¬ Hit T y s t') (h : T.Rank (T.next z m) a) : (SS T).Rank (2,y,s,m,0) a := by
  have go : ∀ j ≤ t, (SS T).Rank (2,y,s,m,t-j) a := by
    intro j
    induction j with
    | zero => intro _; exact .del (by simp [SS,kS]) (by simpa [SS,nS,look_hit d g m] using SS_low h _)
    | succ j ih =>
      intro hj
      refine .del (by simp [SS,kS]) ?_
      have := look_miss (l (t-(j+1)) (by omega)) m
      simp only [SS,nS] at ih ⊢
      simp only [show (2:ℕ) ≠ 0 by omega,show (2:ℕ) ≠ 1 by omega,if_false,this]
      rw [show t-(j+1)+1 = t-j by omega]
      exact ih (by omega)
  simpa using go t le_rfl
/-- If there is none, the search has no rank. -/
theorem search_none {y : β} {s m : ℕ} (n : ∀ t, ¬ Hit T y s t) {x : Q β} {a : O} (h : (SS T).Rank x a) : ∀ t, x ≠ (2,y,s,m,t) := by
  induction h with
  | zero k => rintro t rfl; simp [SS,kS] at k
  | trans k _ _ => rintro t rfl; simp [SS,kS] at k
  | succ k _ _ => rintro t rfl; simp [SS,kS] at k
  | lim f k _ _ => rintro t rfl; simp [SS,kS] at k
  | del k _ ih => rintro t rfl; exact ih (t+1) (by simp [SS,nS,look_miss (n t) m])

/-- The limit with the parameters y, e: it has the sequence of y, or that of the first good z. -/
theorem SS_cases (tot : ∀ y, ∃ a, T.Rank y a) {y : β} (ly : T.kind y = .limit) (e : ℕ) (u : ℕ × ℕ) :
    (¬ H e → ∀ m a, (SS T).Rank ((SS T).next (1,y,e,u) m) a ↔ T.Rank (T.next y m) a) ∧
    ∀ s, ended e s = true → (∀ i < s, ¬ ended e i = true) → (∀ z, good T y z s = true → ∃ z', good T y z' s = true ∧ ∀ m a, (SS T).Rank ((SS T).next (1,y,e,u) m) a ↔ T.Rank (T.next z' m) a) ∧
      ((∀ z, ¬ good T y z s = true) → ∀ r, ¬ (SS T).Rank (1,y,e,u) r) := by
  classical
  have iff_of {x : Q β} {z : β} (h : ∀ a, T.Rank z a → (SS T).Rank x a) (a : O) : (SS T).Rank x a ↔ T.Rank z a := by
    obtain ⟨b,hb⟩ := tot z
    exact ⟨fun k => (h b hb).unique k ▸ hb,h a⟩
  have before {m : ℕ} (h : ¬ ended e m = true) : (SS T).next (1,y,e,u) m = (0,T.next y m,0,0,0) := by simp [SS,nS,h]
  have after {s : ℕ} (hs : ended e s = true) (l : ∀ i < s, ¬ ended e i = true) {m : ℕ} (h : s ≤ m) : (SS T).next (1,y,e,u) m = (2,y,s,m,0) := by
    simp [SS,nS,ended_mono h hs,run_end hs l m,h]
  refine ⟨fun h m => iff_of fun a k => ?_,fun s hs l => ⟨fun z g => ?_,fun n r h => ?_⟩⟩
  · rw [before fun q => h ⟨m,q⟩]; exact SS_low k _
  · have ex : ∃ t, Hit T y s t := ⟨Encodable.encode z,z,Encodable.encodek z,g⟩
    obtain ⟨z',d,g'⟩ := Nat.find_spec ex
    refine ⟨z',g',fun m => iff_of fun a k => ?_⟩
    by_cases hm : s ≤ m
    · rw [after hs l hm]; exact search_rank d g' (fun t' h => Nat.find_min ex h) k
    · rw [before (l m (by omega))]
      simp only [good,Bool.and_eq_true] at g'
      rw [← (agree_iff y z' s).mp g'.2.2 m (by omega)]
      exact SS_low k _
  · cases h with
    | lim f _ h =>
      have := h s
      rw [after hs l le_rfl] at this
      exact search_none (fun t ⟨z,_,g⟩ => n z g) this 0 rfl
    | zero c => simp [SS,kS,ly] at c
    | del c _ => simp [SS,kS,ly] at c
    | succ c _ => simp [SS,kS,ly] at c
    | trans c _ => simp [SS,kS,ly] at c

theorem rank_of_seq {x : α} {y : β} {S : Calls α} (kx : S.kind x = .limit) (ky : T.kind y = .limit) (tot : ∀ y, ∃ a, T.Rank y a)
    (same : ∀ m a, S.Rank (S.next x m) a ↔ T.Rank (T.next y m) a) : ∃ r, S.Rank x r ∧ T.Rank y r := by
  choose f hf using fun m => tot (T.next y m)
  exact ⟨_,.lim f kx fun m => (same m _).mpr (hf m),.lim f ky hf⟩

theorem SS_follows (tot : ∀ y, ∃ a, T.Rank y a) : Follows (SS T) T := by
  classical
  rintro ⟨i,y,e,u⟩ r k h
  match i with
  | 0 =>
    have ky : T.kind y = .limit := by simpa [SS,kS] using k
    obtain ⟨a,ha⟩ := tot y
    refine ⟨y,ky,(h.unique (SS_low ha _)) ▸ ha,fun m a => ?_⟩
    obtain ⟨b,hb⟩ := tot (T.next y m)
    have q : (SS T).next (0,y,e,u) m = (0,T.next y m,0,0,0) := by simp [SS,nS]
    rw [q]
    exact ⟨fun k => (SS_low hb _).unique k ▸ hb,fun k => SS_low k _⟩
  | 1 =>
    have ky : T.kind y = .limit := by by_contra q; simp [SS,kS,q] at k
    have fin {z : β} (kz : T.kind z = .limit) (same : ∀ m a, (SS T).Rank ((SS T).next (1,y,e,u) m) a ↔ T.Rank (T.next z m) a) : ∃ y', T.kind y' = .limit ∧ T.Rank y' r ∧ ∀ m a, (SS T).Rank ((SS T).next (1,y,e,u) m) a ↔ T.Rank (T.next y' m) a := by
      obtain ⟨r',a,b⟩ := rank_of_seq k kz tot same
      exact ⟨z,kz,h.unique a ▸ b,same⟩
    have c := SS_cases tot ky e u
    by_cases he : H e
    · have c := c.2 (Nat.find he) (Nat.find_spec he) fun i l => Nat.find_min he l
      by_cases g : ∃ z, good T y z (Nat.find he) = true
      · obtain ⟨z,g⟩ := g
        obtain ⟨z',g',same⟩ := c.1 z g
        simp only [good,Bool.and_eq_true,decide_eq_true_eq] at g'
        exact fin g'.1 same
      · exact absurd h (c.2 (fun z q => g ⟨z,q⟩) r)
    · exact fin ky (c.1 he)
  | i+2 => simp [SS,kS] at k

theorem read_of_translate (tot : ∀ y, ∃ a, T.Rank y a) (one : ∀ y z a, T.Rank y a → T.Rank z a → y = z) (tr : Translatable (SS T) T) :
    ∃ h : β → ℕ, Computable h ∧ ∀ y z, T.kind y = .limit → T.kind z = .limit → (∀ i < h y, T.next z i = T.next y i) → z = y := by
  classical
  obtain ⟨f,cf,hf⟩ := tr
  -- pairs (e,s): program e ends first after s steps, and still the translation of the limit with parameters y, e is y
  let X (y : β) (e : ℕ) : Q β := (1,y,e,0,0)
  have cX : Computable fun q : β × ℕ => X q.1 q.2 := (Computable.const 1).pair (Computable.fst.pair (Computable.snd.pair (.const (0,0))))
  let R : β × ℕ → Prop := fun q => q.1 ∈ f (X q.1 q.2)
  have cR : REPred R := by
    have d : Computable fun q : (β × ℕ) × β => decide (Encodable.encode q.2 = Encodable.encode q.1.1) :=
      (Primrec.eq.comp (Primrec.encode.comp .snd) (Primrec.encode.comp (Primrec.fst.comp .fst))).decide.to_comp
    have c : Partrec fun q : β × ℕ => (f (X q.1 q.2)).bind fun j => cond (decide (Encodable.encode j = Encodable.encode q.1)) (Part.some ()) Part.none :=
      (cf.comp cX).bind (Partrec.cond d (Computable.const ()).partrec Partrec.none).to₂
    refine c.of_eq fun q => Part.ext fun u => ?_
    simp only [Part.mem_bind_iff,Part.mem_assert_iff,Part.mem_some_iff]
    constructor
    · rintro ⟨j,m,k⟩
      by_cases e : Encodable.encode j = Encodable.encode q.1
      · have h := Encodable.encode_injective e
        rw [h] at m; exact ⟨m,trivial⟩
      · simp [e] at k
    · rintro ⟨m,_⟩; exact ⟨q.1,m,by simp⟩
  let C : β × (ℕ × ℕ) → Prop := fun q => T.kind q.1 ≠ .limit ∨ (R (q.1,q.2.1) ∧ ended q.2.1 q.2.2 = true)
  have cC : REPred C := by
    have b : REPred fun q : β × (ℕ × ℕ) => R (q.1,q.2.1) := cR.comp (Computable.fst.pair (Computable.fst.comp .snd))
    have c : REPred fun q : β × (ℕ × ℕ) => ended q.2.1 q.2.2 = true :=
      (ComputablePred.computable_iff.mpr ⟨_,ended_prim.to_comp.comp .snd,by funext q; rfl⟩ : ComputablePred _).to_re
    have k : Computable fun q : β × (ℕ × ℕ) => decide (T.kind q.1 = .limit) := (Primrec.eq.comp Primrec.id (Primrec.const Case.limit)).decide.to_comp.comp (T.kind_comp.comp .fst)
    have bc : Partrec fun q : β × (ℕ × ℕ) => (Part.assert (R (q.1,q.2.1)) fun _ => Part.some ()).bind fun _ => Part.assert (ended q.2.1 q.2.2 = true) fun _ => Part.some () :=
      Partrec.bind b (Partrec.comp c Computable.fst).to₂
    refine (Partrec.cond k bc (Computable.const ()).partrec).of_eq fun q => Part.ext fun v => ?_
    by_cases e : T.kind q.1 = .limit <;> simp [C,e]
  obtain ⟨g,cg,hg⟩ := search cC
  have ex (y : β) : ∃ q, C (y,q) := by
    by_cases ky : T.kind y = .limit
    swap
    · exact ⟨(0,0),.inl ky⟩
    by_contra no
    -- then R (y,e) says that program e does not end
    have key (e : ℕ) : R (y,e) ↔ ¬ H e := by
      constructor
      · rintro h ⟨s,hs⟩; exact no ⟨(e,s),.inr ⟨h,hs⟩⟩
      · intro h
        obtain ⟨r,a,b⟩ := rank_of_seq (S := SS T) (x := X y e) (by simp [SS,kS,X,ky]) ky tot ((SS_cases tot ky e (0,0)).1 h)
        obtain ⟨z,m,hz⟩ := hf _ r a
        exact one _ _ _ hz b ▸ m
    refine ComputablePred.halting_problem_not_re 0 ?_
    have : REPred fun c : Code => R (y,Encodable.encode c) := cR.comp ((Computable.const y).pair .encode)
    refine this.of_eq fun c => ?_
    rw [key,H,ended_iff,Denumerable.ofNat_encode]
  choose w hw using fun y => Part.dom_iff_mem.mp ((hg y).2 (ex y))
  have cw : Computable w := Partrec.of_eq_tot cg hw
  refine ⟨fun y => run (w y).1 (w y).2,run_prim.to_comp.comp (Computable.fst.comp cw) (Computable.snd.comp cw),fun y z ky kz ag => ?_⟩
  rcases (hg y).1 _ (hw y) with h | ⟨h,hs⟩
  · exact absurd ky h
  by_contra ne
  have he : H (w y).1 := ⟨_,hs⟩
  have c := (SS_cases tot ky (w y).1 (0,0)).2 (Nat.find he) (Nat.find_spec he) fun i l => Nat.find_min he l
  have len : run (w y).1 (w y).2 = Nat.find he := by
    rw [run_end (Nat.find_spec he) fun i l => Nat.find_min he l]
    exact min_eq_right (Nat.find_min' he hs)
  have gz : good T y z (Nat.find he) = true := by
    simp only [good,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,Encodable.encode_inj]
    exact ⟨kz,ne,(agree_iff y z _).mpr (len ▸ ag)⟩
  obtain ⟨z',g',same⟩ := c.1 z gz
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,Encodable.encode_inj] at g'
  obtain ⟨r,a,b⟩ := rank_of_seq (S := SS T) (x := X y (w y).1) (by simp [SS,kS,X,ky]) g'.1 tot same
  obtain ⟨v,m,hv⟩ := hf _ r a
  have e1 : v = z' := one _ _ _ hv b
  exact g'.2.1 (e1 ▸ Part.mem_unique m h)

/-- **Which systems can be read from their sequences.** -/
theorem read_iff (tot : ∀ y, ∃ a, T.Rank y a) (one : ∀ y z a, T.Rank y a → T.Rank z a → y = z)
    {o : β} (ho : T.Rank o 0) {s : β → β} (cs : Computable s) (hs : ∀ y a, T.Rank y a → T.Rank (s y) (a+1)) :
    (∀ (α : Type) [Primcodable α] (S : Calls α), Follows S T → Translatable S T) ↔
    ∃ h : β → ℕ, Computable h ∧ ∀ y z, T.kind y = .limit → T.kind z = .limit → (∀ i < h y, T.next z i = T.next y i) → z = y :=
  ⟨fun k => read_of_translate tot one (k _ (SS T) (SS_follows tot)),fun ⟨_,ch,hh⟩ _ _ _ fol => translate_of_read one ho cs hs ch hh fol⟩

end LogicUnity.CrossRepo.RoadTranslateRead

#print axioms LogicUnity.CrossRepo.RoadTranslateRead.read_iff
