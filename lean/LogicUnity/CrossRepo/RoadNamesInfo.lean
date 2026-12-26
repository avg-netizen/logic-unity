import LogicUnity.CrossRepo.RoadCrossRootCallsOnly
import Mathlib.Order.WellQuasiOrder
/-!
# Names from presentations: what information gives a program for names

General systems of calls (`Calls`); nothing here is about tapes.

* **`names_iff_certs`**: a program for names exists exactly if there is a computably enumerable, sound relation "rank of x = i" that settles each single element. Uniformity costs nothing.
* **`names_of_parts`**: it suffices to have, by programs, for each limit x the last exponent e of the rank and a place n with rank x = rank (entry n) + ω^e.
  - `exponent_not_enough`: with the exponent alone (always 1) there may be no program.
  - `place_not_enough`: with the place alone (always 0) there may be no program.
* **`names_of_wqo`**: if the rank is monotone for some decidable well-quasi-order and the ranks are below ω·k, a program exists. (Existence only: finite bases are chosen.)
* `names_of_compare`: so with a program that compares ranks there is, for each k, a program for the ranks below ω·k.
* **`compare_not_enough`**: a fixed system, ranks below ω², in which a program compares any two ranks, the sequences are strict and have the Bachmann property, and no program finds the ranks. So the bound ω·k with fixed k cannot be replaced by ω².
-/
namespace LogicUnity.CrossRepo.RoadNamesInfo
open Ordinal LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.CrossRepo.RoadCrossRoot.CallsOnly
open Nat.Partrec (Code)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {α ι : Type} [Primcodable α] [Primcodable ι]

/-! ## Certificates -/

/-- A computably enumerable relation can be searched: one program finds for each x some i with C (x,i), if there is one. -/
theorem search {C : α × ι → Prop} (h : REPred C) : ∃ f : α →. ι, Partrec f ∧ ∀ x, (∀ i ∈ f x, C (x,i)) ∧ ((∃ i, C (x,i)) → (f x).Dom) := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp h
  have run (p : α × ι) : (∃ s, (Code.evaln s c (Encodable.encode p)).isSome = true) ↔ C p := by
    have e : (c.eval (Encodable.encode p)).Dom ↔ C p := by rw [hc]; simp [Part.assert]
    rw [← e]
    constructor
    · rintro ⟨s,k⟩
      obtain ⟨v,k⟩ := Option.isSome_iff_exists.mp k
      exact Part.dom_iff_mem.mpr ⟨v,Code.evaln_sound k⟩
    · intro k
      obtain ⟨v,k⟩ := Part.dom_iff_mem.mp k
      obtain ⟨s,k⟩ := Code.evaln_complete.mp k
      exact ⟨s,Option.isSome_iff_exists.mpr ⟨v,k⟩⟩
  let t : α × ℕ → Option ι := fun p => (Encodable.decode (α := ℕ × ι) p.2).bind fun q => if (Code.evaln q.1 c (Encodable.encode (p.1,q.2))).isSome = true then some q.2 else none
  have ct : Computable t := by
    have ev : Primrec fun p : (α × ℕ) × (ℕ × ι) => Code.evaln p.2.1 c (Encodable.encode (p.1.1,p.2.2)) :=
      Code.primrec_evaln.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp .snd) (Primrec.const c)) (Primrec.encode.comp (Primrec.pair (Primrec.fst.comp .fst) (Primrec.snd.comp .snd))))
    have d : PrimrecPred fun p : (α × ℕ) × (ℕ × ι) => (Code.evaln p.2.1 c (Encodable.encode (p.1.1,p.2.2))).isSome = true :=
      Primrec.eq.comp (Primrec.option_isSome.comp ev) (Primrec.const true)
    exact (Primrec.option_bind (Primrec.decode.comp .snd) (Primrec.ite d (Primrec.option_some.comp (Primrec.snd.comp .snd)) (Primrec.const none)).to₂).to_comp
  have ht {x n i} (k : t (x,n) = some i) : C (x,i) := by
    obtain ⟨q,_,k⟩ := Option.bind_eq_some_iff.mp k
    split_ifs at k with l
    · obtain rfl := Option.some.inj k; exact (run _).mp ⟨_,l⟩
  refine ⟨fun x => Nat.rfindOpt fun n => t (x,n),Partrec.rfindOpt ct.to₂,fun x => ⟨fun i m => ?_,?_⟩⟩
  · obtain ⟨n,k⟩ := Nat.rfindOpt_spec m; exact ht k
  · rintro ⟨i,k⟩
    obtain ⟨s,k⟩ := (run _).mpr k
    refine Nat.rfindOpt_dom.mpr ⟨Encodable.encode (s,i),i,?_⟩
    simp only [t,Encodable.encodek,Option.bind_some]
    exact if_pos k

/-- **Certificates are programs.** `R x r`: x has rank r; N names ordinals. -/
theorem names_iff_certs {R : α → O → Prop} {N : ι → O → Prop} :
    (∃ f : α →. ι, Partrec f ∧ ∀ x r, R x r → ∃ i ∈ f x, N i r) ↔
    ∃ C : α × ι → Prop, REPred C ∧ (∀ x r i, R x r → C (x,i) → N i r) ∧ ∀ x r, R x r → ∃ i, C (x,i) := by
  constructor
  · rintro ⟨f,cf,h⟩
    -- the graph of the program
    refine ⟨fun p => p.2 ∈ f p.1,?_,fun x r i k m => ?_,fun x r k => ?_⟩
    · have d : Computable fun q : (α × ι) × ι => decide (Encodable.encode q.2 = Encodable.encode q.1.2) :=
        (Primrec.eq.comp (Primrec.encode.comp .snd) (Primrec.encode.comp (Primrec.snd.comp .fst))).decide.to_comp
      have c : Partrec fun p : α × ι => (f p.1).bind fun j => cond (decide (Encodable.encode j = Encodable.encode p.2)) (Part.some ()) Part.none :=
        (cf.comp .fst).bind (Partrec.cond d (Computable.const ()).partrec Partrec.none).to₂
      refine c.of_eq fun p => Part.ext fun u => ?_
      simp only [Part.mem_bind_iff,Part.mem_assert_iff,Part.mem_some_iff]
      constructor
      · rintro ⟨j,m,k⟩
        by_cases e : Encodable.encode j = Encodable.encode p.2
        · exact ⟨Encodable.encode_injective e ▸ m,trivial⟩
        · simp [e] at k
      · rintro ⟨m,_⟩; exact ⟨p.2,m,by simp⟩
    · obtain ⟨j,m',n⟩ := h x r k; obtain rfl : i = j := Part.mem_unique m m'; exact n
    · obtain ⟨j,m,_⟩ := h x r k; exact ⟨j,m⟩
  · rintro ⟨C,hC,sound,all⟩
    obtain ⟨f,cf,h⟩ := search hC
    refine ⟨f,cf,fun x r k => ?_⟩
    obtain ⟨i,m⟩ := Part.dom_iff_mem.mp ((h x).2 (all x r k))
    exact ⟨i,m,sound x r i k ((h x).1 i m)⟩

/-! ## Two data for the step at a limit -/

variable {S : Calls α} {N : ι → O → Prop} {K : α → Prop} {B : O}

/-- **The last exponent and a place suffice.** -/
theorem names_of_parts (cK : S.Closed K) {at' : α → ℕ} (ca : Computable at') {E : α →. ι} (cE : Partrec E) {o : ι} (ho : N o 0) {s : ι → ι} (cs : Computable s) (hs : ∀ i a, N i a → N (s i) (a+1))
    {pl : ι × ι → ι} (cp : Computable pl) (hp : ∀ i j a b, N i a → N j b → N (pl (i,j)) (a+ω^b))
    (st : ∀ x r a, K x → S.kind x = .limit → S.Rank x r → r < B → S.Rank (S.next x (at' x)) a → ∃ j ∈ E x, ∃ e, N j e ∧ r = a+ω^e) :
    ∃ f : α →. ι, Partrec f ∧ ∀ x r, K x → S.Rank x r → r < B → ∃ i ∈ f x, N i r := by
  refine names_of_step cK ca (F := fun q => (E q.1).map fun j => pl (q.2,j)) ((cE.comp .fst).map (cp.comp (Computable.pair (Computable.snd.comp .fst) .snd)).to₂) ho cs hs ?_
  intro x r a i kx c h l d n
  obtain ⟨j,m,e,ne,rfl⟩ := st x r a kx c h l d
  exact ⟨_,Part.mem_map _ m,hp _ _ _ _ n ne⟩

/-- In `halt` each limit has a rank γ + ω: the last exponent is always 1. -/
theorem halt_exponent (x : ℕ × ℕ) (r : O) (c : halt.kind x = .limit) (h : halt.Rank x r) : ∃ g, r = g+ω^(1:O) := by
  obtain ⟨i,n⟩ := x
  match i with
  | 0 => cases n <;> simp [halt,kindH] at c
  | 1 =>
    cases n with
    | succ n => simp [halt,kindH] at c
    | zero => exact ⟨0,by simpa using h.unique (rank_omega 0)⟩
  | e+2 =>
    have q := h.unique (rank_code e n)
    by_cases k : ∃ m, ended e m = true
    · exact ⟨ω,by rw [q,sup_ended k,opow_one]⟩
    · exact ⟨0,by rw [q,sup_run k,opow_one,zero_add]⟩
/-- **The exponent alone is not enough.** -/
theorem exponent_not_enough {g : ι →. Bool} (hg : Partrec g) (h1 : ∀ i, N i ω → false ∈ g i) (h2 : ∀ i, N i (ω+ω) → true ∈ g i) :
    (∀ x r, halt.kind x = .limit → halt.Rank x r → ∃ g, r = g+ω^(1:O)) ∧ ¬ ∃ f : ℕ × ℕ →. ι, Partrec f ∧ ∀ p r, halt.Rank p r → ∃ i ∈ f p, N i r :=
  ⟨halt_exponent,no_program N hg h1 h2⟩

/-- "Program f q has ended within g q steps" can be computed. -/
theorem ended_of {β : Type} [Primcodable β] {f g : β → ℕ} (hf : Primrec f) (hg : Primrec g) : Computable fun q => ended (f q) (g q) := ended_comp.comp (hf.to_comp.pair hg.to_comp)

/-- (0,k,n) has rank ω·k+n. The entries of (e+1,_) are m as long as program e runs, and ω·m after it has ended. -/
def kindP (p : ℕ × ℕ × ℕ) : Case := if p.1 = 0 ∧ 0 < p.2.2 then .successor else if p.1 = 0 ∧ p.2.1 = 0 then .zero else .limit
def nextP (p : ℕ × ℕ × ℕ) (m : ℕ) : ℕ × ℕ × ℕ :=
  if p.1 = 0 ∧ 0 < p.2.2 then (0,p.2.1,p.2.2-1) else if p.1 = 0 then (0,p.2.1-1,m) else if ended (p.1-1) m = true then (0,m,0) else (0,0,m)
theorem kindP_comp : Computable kindP := by
  have z : PrimrecPred fun p : ℕ × ℕ × ℕ => p.1 = 0 := Primrec.eq.comp Primrec.fst (Primrec.const 0)
  have a : PrimrecPred fun p : ℕ × ℕ × ℕ => 0 < p.2.2 := Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp .snd)
  have b : PrimrecPred fun p : ℕ × ℕ × ℕ => p.2.1 = 0 := Primrec.eq.comp (Primrec.fst.comp .snd) (Primrec.const 0)
  exact (Primrec.ite (z.and a) (Primrec.const _) (Primrec.ite (z.and b) (Primrec.const _) (Primrec.const _))).to_comp
theorem nextP_comp : Computable₂ nextP := by
  have z : PrimrecPred fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.1 = 0 := Primrec.eq.comp (Primrec.fst.comp .fst) (Primrec.const 0)
  have a : PrimrecPred fun q : (ℕ × ℕ × ℕ) × ℕ => 0 < q.1.2.2 := Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp (Primrec.snd.comp .fst))
  have e : Computable fun q : (ℕ × ℕ × ℕ) × ℕ => ended (q.1.1-1) q.2 := ended_of (Primrec.nat_sub.comp (Primrec.fst.comp .fst) (.const 1)) .snd
  have u : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp .fst)
  have v : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.2.2 := Primrec.snd.comp (Primrec.snd.comp .fst)
  have b1 : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => ((0,q.1.2.1,q.1.2.2-1) : ℕ × ℕ × ℕ) := .pair (.const 0) (.pair u (Primrec.nat_sub.comp v (.const 1)))
  have b2 : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => ((0,q.1.2.1-1,q.2) : ℕ × ℕ × ℕ) := .pair (.const 0) (.pair (Primrec.nat_sub.comp u (.const 1)) .snd)
  have b3 : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => ((0,q.2,0) : ℕ × ℕ × ℕ) := .pair (.const 0) (.pair .snd (.const 0))
  have b4 : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => ((0,0,q.2) : ℕ × ℕ × ℕ) := .pair (.const 0) (.pair (.const 0) .snd)
  refine (Computable.cond (z.and a).decide.to_comp b1.to_comp (Computable.cond z.decide.to_comp b2.to_comp (Computable.cond e b3.to_comp b4.to_comp))).of_eq fun q => ?_
  simp only [nextP,Bool.cond_eq_ite,decide_eq_true_eq]
def late : Calls (ℕ × ℕ × ℕ) := ⟨kindP,nextP,kindP_comp,nextP_comp⟩

theorem sup_block (a : O) : ⨆ m : ℕ, (a+m) = a+ω := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => add_le_add le_rfl (natCast_lt_omega0 m).le
  · refine (Ordinal.isNormal_add_right a).le_iff_forall_le isSuccLimit_omega0 |>.mpr fun c hc => ?_
    obtain ⟨n,rfl⟩ := lt_omega0.mp hc
    exact Ordinal.le_iSup (fun m : ℕ => a+m) n
theorem sup_mul : ⨆ m : ℕ, (ω*(m:O)) = ω*ω := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => mul_le_mul_right (natCast_lt_omega0 m).le _
  · refine (Ordinal.isNormal_mul_right omega0_pos).le_iff_forall_le isSuccLimit_omega0 |>.mpr fun c hc => ?_
    obtain ⟨n,rfl⟩ := lt_omega0.mp hc
    exact Ordinal.le_iSup (fun m : ℕ => ω*(m:O)) n

theorem late_grid (k : ℕ) : ∀ n : ℕ, late.Rank (0,k,n) (ω*k+n) := by
  have up (k : ℕ) (h : late.Rank (0,k,0) (ω*k)) (n : ℕ) : late.Rank (0,k,n) (ω*k+n) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact .succ (by simp [late,kindP]) (by simpa [late,nextP] using ih)
  induction k with
  | zero => exact up 0 (by simpa using Calls.Rank.zero (S := late) (x := (0,0,0)) (by simp [late,kindP]))
  | succ k ih =>
    refine up _ ?_
    rw [Nat.cast_succ,mul_add_one,← sup_block]
    exact .lim _ (by simp [late,kindP]) fun m => by simpa [late,nextP] using ih m
theorem late_run {e : ℕ} (h : ¬ ∃ m, ended e m = true) (y : ℕ × ℕ) : late.Rank (e+1,y) ω := by
  rw [← sup_nat]
  refine .lim _ (by simp [late,kindP]) fun m => ?_
  have : ended e m = false := by simpa using fun k => h ⟨m,k⟩
  simpa [late,nextP,this] using late_grid 0 m
theorem late_end {e : ℕ} (h : ∃ m, ended e m = true) (y : ℕ × ℕ) : late.Rank (e+1,y) (ω*ω) := by
  obtain ⟨k,h⟩ := h
  have r : late.Rank (e+1,y) (⨆ m : ℕ, if ended e m = true then ω*(m:O) else m) := by
    refine .lim _ (by simp [late,kindP]) fun m => ?_
    by_cases q : ended e m = true
    · simpa [late,nextP,q] using late_grid m 0
    · simpa [late,nextP,q] using late_grid 0 m
  convert r using 1
  apply le_antisymm
  · rw [← sup_mul]
    refine Ordinal.iSup_le fun m => le_trans ?_ (Ordinal.le_iSup _ (max m k))
    rw [if_pos (ended_mono (le_max_right m k) h)]
    exact mul_le_mul_right (by exact_mod_cast le_max_left m k) _
  · refine Ordinal.iSup_le fun m => ?_
    split_ifs
    · exact mul_le_mul_right (natCast_lt_omega0 m).le _
    · exact (natCast_lt_omega0 m).le.trans (Ordinal.le_mul_left ω omega0_pos)

/-- In `late` the place 0 is always right. -/
theorem late_place (x : ℕ × ℕ × ℕ) (r a : O) (c : late.kind x = .limit) (h : late.Rank x r) (h0 : late.Rank (late.next x 0) a) : ∃ e : O, r = a+ω^e := by
  obtain ⟨i,y⟩ := x
  match i with
  | e+1 =>
    have z : a = 0 := by
      have q : late.next (e+1,y) 0 = (0,0,0) := by simp [late,nextP]
      rw [q] at h0; simpa using h0.unique (late_grid 0 0)
    by_cases k : ∃ m, ended e m = true
    · exact ⟨2,by rw [z,h.unique (late_end k y),zero_add,← Nat.cast_ofNat,opow_natCast,pow_two]⟩
    · exact ⟨1,by rw [z,h.unique (late_run k y),zero_add,opow_one]⟩
  | 0 =>
    obtain ⟨k,n⟩ := y
    match n, k with
    | n+1, k => simp [late,kindP] at c
    | 0, 0 => simp [late,kindP] at c
    | 0, k+1 =>
      have q : late.next (0,k+1,0) 0 = (0,k,0) := by simp [late,nextP]
      rw [q] at h0
      exact ⟨1,by rw [h.unique (late_grid (k+1) 0),h0.unique (late_grid k 0)]; simp [mul_add_one]⟩

/-- One element for each program, two possible ranks that a program tells apart: then no program for names. -/
theorem no_names_of {T : Calls α} {x : ℕ → α} (cx : Computable x) {a b : O} (hr : ∀ e, (¬ ∃ m, ended e m = true) → T.Rank (x e) a) (he : ∀ e, (∃ m, ended e m = true) → T.Rank (x e) b)
    {g : ι →. Bool} (hg : Partrec g) (h1 : ∀ i, N i a → false ∈ g i) (h2 : ∀ i, N i b → true ∈ g i) : ¬ ∃ f : α →. ι, Partrec f ∧ ∀ p r, T.Rank p r → ∃ i ∈ f p, N i r := by
  classical
  rintro ⟨f,cf,hf⟩
  have c : Partrec fun e : Code => (f (x (Encodable.encode e))).bind g := (cf.comp (cx.comp Computable.encode)).bind (hg.comp Computable.snd).to₂
  refine ComputablePred.halting_problem 0 ⟨fun e => Classical.dec _,Partrec.of_eq_tot c fun e => ?_⟩
  have out : (∃ m, ended (Encodable.encode e) m = true) ↔ (e.eval 0).Dom := by rw [ended_iff,Denumerable.ofNat_encode]
  by_cases h : (e.eval 0).Dom
  · obtain ⟨i,m,n⟩ := hf _ _ (he _ (out.mpr h))
    rw [decide_eq_true h]; exact Part.mem_bind m (h2 i n)
  · obtain ⟨i,m,n⟩ := hf _ _ (hr _ (fun k => h (out.mp k)))
    rw [decide_eq_false h]; exact Part.mem_bind m (h1 i n)

/-- **The place alone is not enough.** -/
theorem place_not_enough {g : ι →. Bool} (hg : Partrec g) (h1 : ∀ i, N i ω → false ∈ g i) (h2 : ∀ i, N i (ω*ω) → true ∈ g i) :
    (∀ x r a, late.kind x = .limit → late.Rank x r → late.Rank (late.next x 0) a → ∃ e : O, r = a+ω^e) ∧ ¬ ∃ f : ℕ × ℕ × ℕ →. ι, Partrec f ∧ ∀ p r, late.Rank p r → ∃ i ∈ f p, N i r :=
  ⟨late_place,no_names_of (x := fun e => (e+1,0,0)) (Computable.pair .succ (.const _)) (fun _ h => late_run h _) (fun _ h => late_end h _) hg h1 h2⟩

/-! ## Monotone for a well-quasi-order -/

/-- An upward closed set of a decidable well-quasi-order is decidable. -/
theorem upper_dec {r : α → α → Prop} (w : WellQuasiOrdered r) (dr : ComputablePred fun p : α × α => r p.1 p.2) {U : α → Prop} (up : ∀ x y, r x y → U x → U y) : ComputablePred U := by
  classical
  obtain ⟨t,tU,ht⟩ : ∃ t : Finset α, (∀ x ∈ t, U x) ∧ ∀ y, U y → ∃ x ∈ t, r x y := by
    by_contra no
    push Not at no
    obtain ⟨f,_,h⟩ := exists_seq_of_forall_finset_exists U (fun x y => ¬ r x y) fun s hs => (no s hs)
    obtain ⟨m,n,l,k⟩ := w f
    exact h m n l k
  have dec : ∀ l : List α, ComputablePred fun y => ∃ x ∈ l, r x y := by
    intro l
    induction l with
    | nil => exact ⟨fun _ => .isFalse (by simp),(Computable.const false).of_eq fun y => by simp⟩
    | cons a l ih =>
      obtain ⟨_,c⟩ := ih
      obtain ⟨_,d⟩ := dr
      refine ⟨fun _ => Classical.dec _,(Primrec.or.to_comp.comp (d.comp (Computable.pair (.const a) .id)) c).of_eq fun y => ?_⟩
      rw [Bool.eq_iff_iff]; simp
  refine (dec t.toList).of_eq fun y => ⟨?_,fun h => ?_⟩
  · rintro ⟨x,m,k⟩; exact up x y k (tU x (by simpa using m))
  · obtain ⟨x,m,k⟩ := ht y h; exact ⟨x,by simpa using m,k⟩

/-- **Monotone systems below ω·k have a program.** -/
theorem names_of_wqo {r : α → α → Prop} (w : WellQuasiOrdered r) (dr : ComputablePred fun p : α × α => r p.1 p.2)
    (tot : ∀ x, ∃ a, S.Rank x a) (mono : ∀ x y a b, r x y → S.Rank x a → S.Rank y b → a ≤ b)
    (lim : ∀ x a, S.kind x = .limit → S.Rank x a → Order.IsSuccLimit a) (k : ℕ)
    {v : ℕ → ι} (cv : Computable v) (hv : ∀ q, N (v q) (ω*q)) {s : ι → ι} (cs : Computable s) (hs : ∀ i a, N i a → N (s i) (a+1)) :
    ∃ f : α →. ι, Partrec f ∧ ∀ x a, S.Rank x a → a < ω*k → ∃ i ∈ f x, N i a := by
  classical
  -- the coefficient of ω, by k finite bases
  have co : ∀ k : ℕ, ∃ q : α → ℕ, Computable q ∧ ∀ x a, S.Rank x a → a < ω*k → ω*(q x) ≤ a ∧ a < ω*(q x+1 : ℕ) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => 0,.const 0,fun x a _ l => by simp at l⟩
    | succ k ih =>
      obtain ⟨q,cq,hq⟩ := ih
      obtain ⟨D,c⟩ := upper_dec w dr (U := fun x => ∀ a, S.Rank x a → ω*k ≤ a) fun x y xy h b hb => by
        obtain ⟨a,ha⟩ := tot x
        exact (h a ha).trans (mono x y a b xy ha hb)
      refine ⟨_,Computable.cond c (.const k) cq,fun x a h l => ?_⟩
      by_cases u : ω*k ≤ a
      · have : ∀ b, S.Rank x b → ω*k ≤ b := fun b hb => h.unique hb ▸ u
        simp only [@decide_eq_true _ (D x) this,cond_true]; exact ⟨u,l⟩
      · have : ¬ ∀ b, S.Rank x b → ω*k ≤ b := fun j => u (j a h)
        simp only [@decide_eq_false _ (D x) this,cond_false]; exact hq x a h (not_le.mp u)
  obtain ⟨q,cq,hq⟩ := co k
  have main := names_of_step (S := S) (K := fun _ => True) S.closed_all (B := ω*k) (at' := fun _ => 0) (.const 0) (F := fun p => Part.some (v (q p.1)))
    (cv.comp (cq.comp .fst)).partrec (N := N) (o := v 0) (by simpa using hv 0) cs hs fun x a _ i _ c h l _ _ => ⟨_,Part.mem_some _,?_⟩
  · obtain ⟨f,cf,h⟩ := main
    exact ⟨f,cf,fun x a => h x a trivial⟩
  · obtain ⟨u,z⟩ := hq x a h l
    have e : a = ω*(q x) := by
      refine le_antisymm (not_lt.mp fun j => ?_) u
      obtain ⟨d,rfl⟩ := exists_add_of_le u
      rw [Nat.cast_succ,mul_add_one] at z
      obtain ⟨n,rfl⟩ := lt_omega0.mp (lt_of_add_lt_add_left z)
      have k := lim x _ c h
      cases n with
      | zero => simp at j
      | succ n => rw [Nat.cast_succ,← add_assoc] at k; exact absurd k (Order.not_isSuccLimit_succ _)
    exact e ▸ hv _

/-! ## Comparison is not enough -/

/-- (e,0,i) is the element i of the first block of segment e. If program e ends, a second block follows; its elements are the (e,1,i) with i from the step of the end on.
Before that step (e,1,i) is a copy of (e,0,i). The entries of (e+1,0,0) are the (e,1,m). The second block starts with a limit. -/
def kindC (p : ℕ × ℕ × ℕ) : Case :=
  if p.2.1 = 0 then (if 0 < p.2.2 then .successor else if p.1 = 0 then .zero else .limit)
  else if ended p.1 p.2.2 = true then (if 0 < p.2.2 ∧ ended p.1 (p.2.2-1) = true then .successor else .limit) else .del
def nextC (p : ℕ × ℕ × ℕ) (m : ℕ) : ℕ × ℕ × ℕ :=
  if p.2.1 = 0 then (if 0 < p.2.2 then (p.1,0,p.2.2-1) else (p.1-1,1,m))
  else if ended p.1 p.2.2 = true then (if 0 < p.2.2 ∧ ended p.1 (p.2.2-1) = true then (p.1,1,p.2.2-1) else (p.1,0,p.2.2+m)) else (p.1,0,p.2.2)
theorem kindC_comp : Computable kindC := by
  have z : PrimrecPred fun p : ℕ × ℕ × ℕ => p.1 = 0 := Primrec.eq.comp Primrec.fst (Primrec.const 0)
  have a : PrimrecPred fun p : ℕ × ℕ × ℕ => 0 < p.2.2 := Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp .snd)
  have b : PrimrecPred fun p : ℕ × ℕ × ℕ => p.2.1 = 0 := Primrec.eq.comp (Primrec.fst.comp .snd) (Primrec.const 0)
  have e : Computable fun p : ℕ × ℕ × ℕ => ended p.1 p.2.2 := ended_of .fst (Primrec.snd.comp .snd)
  have e' : Computable fun p : ℕ × ℕ × ℕ => decide (0 < p.2.2) && ended p.1 (p.2.2-1) :=
    Primrec.and.to_comp.comp a.decide.to_comp (ended_of .fst (Primrec.nat_sub.comp (Primrec.snd.comp .snd) (.const 1)))
  refine (Computable.cond b.decide.to_comp (Primrec.ite a (Primrec.const Case.successor) (Primrec.ite z (Primrec.const Case.zero) (Primrec.const Case.limit))).to_comp
    (Computable.cond e (Computable.cond e' (.const Case.successor) (.const Case.limit)) (.const Case.del))).of_eq fun q => ?_
  simp only [kindC,Bool.cond_eq_ite,decide_eq_true_eq,Bool.and_eq_true]
theorem nextC_comp : Computable₂ nextC := by
  have i : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.1 := Primrec.fst.comp .fst
  have n : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.2.2 := Primrec.snd.comp (Primrec.snd.comp .fst)
  have n' : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.2.2-1 := Primrec.nat_sub.comp n (Primrec.const 1)
  have a : PrimrecPred fun q : (ℕ × ℕ × ℕ) × ℕ => 0 < q.1.2.2 := Primrec.nat_lt.comp (Primrec.const 0) n
  have b : PrimrecPred fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.2.1 = 0 := Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp .fst)) (Primrec.const 0)
  have e : Computable fun q : (ℕ × ℕ × ℕ) × ℕ => ended q.1.1 q.1.2.2 := ended_of i n
  have e' : Computable fun q : (ℕ × ℕ × ℕ) × ℕ => decide (0 < q.1.2.2) && ended q.1.1 (q.1.2.2-1) :=
    Primrec.and.to_comp.comp a.decide.to_comp (ended_of i n')
  have b1 : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => ((q.1.1,0,q.1.2.2-1) : ℕ × ℕ × ℕ) := .pair i (.pair (.const 0) n')
  have b2 : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => ((q.1.1-1,1,q.2) : ℕ × ℕ × ℕ) := .pair (Primrec.nat_sub.comp i (.const 1)) (.pair (.const 1) .snd)
  have b3 : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => ((q.1.1,1,q.1.2.2-1) : ℕ × ℕ × ℕ) := .pair i (.pair (.const 1) n')
  have b4 : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => ((q.1.1,0,q.1.2.2+q.2) : ℕ × ℕ × ℕ) := .pair i (.pair (.const 0) (Primrec.nat_add.comp n .snd))
  have b5 : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => ((q.1.1,0,q.1.2.2) : ℕ × ℕ × ℕ) := .pair i (.pair (.const 0) n)
  refine (Computable.cond b.decide.to_comp (Primrec.ite a b1 b2).to_comp (Computable.cond e (Computable.cond e' b3.to_comp b4.to_comp) b5.to_comp)).of_eq fun q => ?_
  simp only [nextC,Bool.cond_eq_ite,decide_eq_true_eq,Bool.and_eq_true]
def line : Calls (ℕ × ℕ × ℕ) := ⟨kindC,nextC,kindC_comp,nextC_comp⟩

open Classical in
/-- The coefficient of ω at the start of segment e. -/
noncomputable def co : ℕ → ℕ
  | 0 => 0
  | e+1 => co e + if ∃ m, ended e m = true then 2 else 1
theorem line_first {e : ℕ} (h : line.Rank (e,0,0) (ω*co e)) (n : ℕ) : line.Rank (e,0,n) (ω*co e+n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact .succ (by simp [line,kindC]) (by simpa [line,nextC] using ih)
/-- The rank of (e,1,i), with s the step at which program e ends. -/
theorem line_second {e s : ℕ} (h : line.Rank (e,0,0) (ω*co e)) (hs : ended e s = true) (mi : ∀ m < s, ended e m = false) (n : ℕ) : ∀ b, line.Rank (e,b+1,s+n) (ω*(co e+1 : ℕ)+n) := by
  induction n with
  | zero =>
    intro b
    have k : line.kind (e,b+1,s) = .limit := by
      by_cases z : 0 < s
      · simp [line,kindC,hs,mi (s-1) (by omega)]
      · simp [line,kindC,hs,z]
    have w : ω*((co e : ℕ):O)+ω = ⨆ m : ℕ, (ω*((co e : ℕ):O)+(s+m : ℕ)) := by
      have := sup_block (ω*((co e : ℕ):O)+s)
      rw [add_assoc,natCast_add_omega0] at this
      rw [← this]; exact congrArg _ (funext fun m => by rw [Nat.cast_add,add_assoc])
    rw [Nat.cast_succ,mul_add_one,w,Nat.cast_zero,add_zero,add_zero]
    refine .lim _ k fun m => ?_
    have q : line.next (e,b+1,s) m = (e,0,s+m) := by
      by_cases z : 0 < s
      · simp [line,nextC,hs,mi (s-1) (by omega)]
      · simp [line,nextC,hs,z]
    rw [q]; exact line_first h (s+m)
  | succ n ih =>
    intro j
    have a : ended e (s+(n+1)) = true := ended_mono (by omega) hs
    have b : ended e (s+n) = true := ended_mono (by omega) hs
    rw [Nat.cast_succ n,← add_assoc _ (n:O) 1]
    refine .succ (by simp [line,kindC,a,b]) ?_
    have q : line.next (e,j+1,s+(n+1)) 0 = (e,1,s+n) := by simp [line,nextC,a,b]
    rw [q]; exact ih 0
theorem line_copy {e i : ℕ} {a : O} (h : line.Rank (e,0,i) a) (n : ended e i = false) (b : ℕ) : line.Rank (e,b+1,i) a :=
  .del (by simp [line,kindC,n]) (by simpa [line,nextC,n] using h)
theorem line_start (e : ℕ) : line.Rank (e,0,0) (ω*co e) := by
  classical
  induction e with
  | zero => simpa [co] using Calls.Rank.zero (S := line) (x := (0,0,0)) (by simp [line,kindC])
  | succ e ih =>
    have k : line.kind (e+1,0,0) = .limit := by simp [line,kindC]
    have q (m : ℕ) : line.next (e+1,0,0) m = (e,1,m) := by simp [line,nextC]
    by_cases h : ∃ m, ended e m = true
    · have hs := Nat.find_spec h
      have mi : ∀ m < Nat.find h, ended e m = false := fun m l => by simpa using Nat.find_min h l
      have r : line.Rank (e+1,0,0) (⨆ m : ℕ, if m < Nat.find h then ω*co e+m else ω*(co e+1 : ℕ)+(m-Nat.find h : ℕ)) := by
        refine .lim _ k fun m => ?_
        rw [q]
        split_ifs with l
        · exact line_copy (line_first ih m) (mi m l) 0
        · have := line_second ih hs mi (m-Nat.find h) 0
          rwa [show Nat.find h+(m-Nat.find h) = m by omega] at this
      convert r using 1
      have w : (co (e+1) : O) = (co e+1 : ℕ)+1 := by simp only [co,if_pos h]; push_cast; rw [add_assoc,one_add_one_eq_two]
      rw [w,mul_add_one]
      apply le_antisymm
      · rw [← sup_block]
        refine Ordinal.iSup_le fun m => le_trans ?_ (Ordinal.le_iSup _ (Nat.find h+m))
        rw [if_neg (by omega),show Nat.find h+m-Nat.find h = m by omega]
      · refine Ordinal.iSup_le fun m => ?_
        split_ifs
        · refine (add_le_add le_rfl (natCast_lt_omega0 m).le).trans ?_
          rw [Nat.cast_succ,mul_add_one]; exact le_self_add
        · exact add_le_add le_rfl (natCast_lt_omega0 _).le
    · have w : (co (e+1) : O) = co e+1 := by simp only [co,if_neg h]; push_cast; rfl
      rw [w,mul_add_one,← sup_block]
      refine .lim _ k fun m => ?_
      rw [q]; exact line_copy (line_first ih m) (by simpa using fun j => h ⟨m,j⟩) 0

/-- The place in the segment: block (0 or 1) and number. -/
def spot (p : ℕ × ℕ × ℕ) : ℕ := if p.2.1 ≠ 0 ∧ ended p.1 p.2.2 = true then 1 else 0
/-- The order: first the segment, then the block, then the number. -/
def lt (p q : ℕ × ℕ × ℕ) : Bool := decide (p.1 < q.1) || (decide (p.1 = q.1) && (decide (spot p < spot q) || (decide (spot p = spot q) && decide (p.2.2 < q.2.2))))
theorem spot_comp : Computable spot := by
  have b : PrimrecPred fun p : ℕ × ℕ × ℕ => p.2.1 ≠ 0 := (Primrec.eq.comp (Primrec.fst.comp .snd) (Primrec.const 0)).not
  have e : Computable fun p : ℕ × ℕ × ℕ => ended p.1 p.2.2 := ended_of .fst (Primrec.snd.comp .snd)
  refine (Computable.cond (Primrec.and.to_comp.comp b.decide.to_comp e) (.const 1) (.const 0)).of_eq fun q => ?_
  simp only [spot,Bool.cond_eq_ite,Bool.and_eq_true,decide_eq_true_eq]
theorem lt_comp : Computable₂ lt := by
  have L : Computable₂ fun a b : ℕ => decide (a < b) := Primrec.nat_lt.decide.to_comp
  have E : Computable₂ fun a b : ℕ => decide (a = b) := (Primrec.eq (α := ℕ)).decide.to_comp
  have s1 : Computable fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => spot q.1 := spot_comp.comp .fst
  have s2 : Computable fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => spot q.2 := spot_comp.comp .snd
  have i1 : Computable fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.1.1 := Computable.fst.comp .fst
  have i2 : Computable fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.2.1 := Computable.fst.comp .snd
  have n1 : Computable fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.1.2.2 := Computable.snd.comp (Computable.snd.comp .fst)
  have n2 : Computable fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.2.2.2 := Computable.snd.comp (Computable.snd.comp .snd)
  exact Primrec.or.to_comp.comp (L.comp i1 i2) (Primrec.and.to_comp.comp (E.comp i1 i2) (Primrec.or.to_comp.comp (L.comp s1 s2) (Primrec.and.to_comp.comp (E.comp s1 s2) (L.comp n1 n2))))

/-- The rank of each element: the block decides the coefficient. -/
theorem line_val (p : ℕ × ℕ × ℕ) : ∃ n : ℕ, line.Rank p (ω*(co p.1+spot p : ℕ)+n) ∧ co p.1+spot p < co (p.1+1) ∧
    ((spot p = 0 ∧ n = p.2.2) ∨ (spot p = 1 ∧ ∃ s, ended p.1 s = true ∧ (∀ m < s, ended p.1 m = false) ∧ s ≤ p.2.2 ∧ n = p.2.2-s)) := by
  classical
  obtain ⟨e,b,i⟩ := p
  have low : co e < co (e+1) := by simp only [co]; split_ifs <;> omega
  cases b with
  | zero => exact ⟨i,by simpa [spot] using line_first (line_start e) i,by simpa [spot] using low,.inl ⟨by simp [spot],rfl⟩⟩
  | succ b =>
    by_cases h : ended e i = true
    · have hx : ∃ m, ended e m = true := ⟨i,h⟩
      have mi : ∀ m < Nat.find hx, ended e m = false := fun m l => by simpa using Nat.find_min hx l
      have le : Nat.find hx ≤ i := Nat.find_min' hx h
      have sp : spot (e,b+1,i) = 1 := by simp [spot,h]
      have r := line_second (line_start e) (Nat.find_spec hx) mi (i-Nat.find hx) b
      rw [show Nat.find hx+(i-Nat.find hx) = i by omega] at r
      refine ⟨i-Nat.find hx,by rw [sp]; exact r,?_,.inr ⟨sp,_,Nat.find_spec hx,mi,le,rfl⟩⟩
      rw [sp]; simp only [co,if_pos hx]; omega
    · have h' : ended e i = false := by simpa using h
      have sp : spot (e,b+1,i) = 0 := by simp [spot,h']
      exact ⟨i,by rw [sp]; exact line_copy (line_first (line_start e) i) h' b,by rw [sp]; exact low,.inl ⟨sp,rfl⟩⟩
theorem co_mono : Monotone co := monotone_nat_of_le_succ fun e => by classical simp only [co]; split_ifs <;> omega
/-- Two ranks below ω². -/
theorem val_lt (c n d m : ℕ) : (ω*(c:O)+n < ω*(d:O)+m) ↔ c < d ∨ c = d ∧ n < m := by
  have go {c n d m : ℕ} (h : c < d) : ω*(c:O)+n < ω*(d:O)+m := by
    calc ω*(c:O)+n < ω*(c:O)+ω := add_lt_add_right (natCast_lt_omega0 n) _
      _ = ω*((c+1 : ℕ):O) := by rw [Nat.cast_succ,mul_add_one]
      _ ≤ ω*(d:O) := mul_le_mul_right (by exact_mod_cast h) _
      _ ≤ _ := le_self_add
  constructor
  · intro h
    rcases lt_trichotomy c d with l | rfl | l
    · exact .inl l
    · exact .inr ⟨rfl,by exact_mod_cast lt_of_add_lt_add_left h⟩
    · exact absurd h (go l).not_gt
  · rintro (h | ⟨rfl,h⟩)
    · exact go h
    · exact add_lt_add_right (by exact_mod_cast h) _
/-- **`lt` compares the ranks.** -/
theorem line_compare (p q : ℕ × ℕ × ℕ) (a b : O) (hp : line.Rank p a) (hq : line.Rank q b) : lt p q = true ↔ a < b := by
  obtain ⟨n,r,u,v⟩ := line_val p
  obtain ⟨m,r',u',v'⟩ := line_val q
  rw [hp.unique r,hq.unique r',val_lt]
  simp only [lt,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rcases lt_trichotomy p.1 q.1 with l | l | l
  · have := co_mono (show p.1+1 ≤ q.1 from l)
    exact ⟨fun _ => .inl (by omega),fun _ => .inl l⟩
  · rw [l] at v u ⊢
    simp only [lt_irrefl,false_or,true_and]
    rcases v with ⟨s,rfl⟩ | ⟨s,x,x1,x2,x3,rfl⟩ <;> rcases v' with ⟨s',rfl⟩ | ⟨s',y,y1,y2,y3,rfl⟩ <;> rw [s,s']
    · omega
    · omega
    · omega
    · obtain rfl : x = y := by
        rcases lt_trichotomy x y with k | k | k
        · rw [y2 _ k] at x1; cases x1
        · exact k
        · rw [x2 _ k] at y1; cases y1
      omega
  · have := co_mono (show q.1+1 ≤ p.1 from l)
    constructor
    · rintro (k | ⟨k,_⟩) <;> omega
    · rintro (k | ⟨k,_⟩) <;> omega

/-- The limits of `line`: the start of a segment, or the start of a second block. -/
theorem line_limit {x : ℕ × ℕ × ℕ} (h : line.kind x = .limit) : (∃ e, x = (e+1,0,0) ∧ ∀ m, line.next x m = (e,1,m)) ∨
    ∃ e b s, x = (e,b+1,s) ∧ ended e s = true ∧ (∀ m < s, ended e m = false) ∧ ∀ m, line.next x m = (e,0,s+m) := by
  obtain ⟨e,b,i⟩ := x
  match b with
  | 0 =>
    match i, e with
    | i+1, e => simp [line,kindC] at h
    | 0, 0 => simp [line,kindC] at h
    | 0, e+1 => exact .inl ⟨e,rfl,fun m => by simp [line,nextC]⟩
  | b+1 =>
    by_cases a : ended e i = true
    · by_cases c : 0 < i ∧ ended e (i-1) = true
      · simp [line,kindC,a,c] at h
      · refine .inr ⟨e,b,i,rfl,a,fun m l => ?_,fun m => by simp only [line,nextC]; rw [if_neg (by omega),if_pos a,if_neg c]⟩
        by_contra k
        exact c ⟨by omega,ended_mono (Nat.le_sub_one_of_lt l) (by simpa using k)⟩
    · simp [line,kindC,a] at h
/-- The sequences increase strictly. -/
theorem line_strict : line.Strict := by
  intro x f h r
  refine strictMono_nat_of_lt_succ fun m => (line_compare _ _ _ _ (r m) (r (m+1))).mp ?_
  rcases line_limit h with ⟨e,rfl,n⟩ | ⟨e,b,s,rfl,_,_,n⟩ <;> rw [n,n]
  · by_cases a : ended e m = true
    · simp [lt,spot,a,ended_mono (Nat.le_succ m) a]
    · by_cases b : ended e (m+1) = true <;> simp [lt,spot,a,b]
  · simp [lt,spot]
/-- **The Bachmann property**: a limit y between an entry of x and x has its whole sequence from that entry on. -/
theorem line_bachmann {x y : ℕ × ℕ × ℕ} {m : ℕ} (hx : line.kind x = .limit) (hy : line.kind y = .limit) (h1 : lt (line.next x m) y = true) (h2 : lt y x = true) : lt (line.next y 0) (line.next x m) = false := by
  rcases line_limit hx with ⟨e,rfl,n⟩ | ⟨e,b,s,rfl,as,ms,n⟩ <;> rcases line_limit hy with ⟨e',rfl,n'⟩ | ⟨e',b',s',rfl,as',ms',n'⟩ <;> rw [n] at h1 ⊢ <;> rw [n']
  · simp [lt,spot] at h1 h2; omega
  · simp [lt,spot,as'] at h1 h2
    obtain rfl : e = e' := by omega
    by_cases a : ended e m = true
    · simp [a] at h1; rw [ms' m h1] at a; cases a
    · have : ¬ s' < m := fun l => a (ended_mono l.le as')
      simp [lt,spot,a]; omega
  · simp [lt,spot] at h1 h2; omega
  · simp [lt,spot,as,as'] at h1 h2
    obtain rfl : e = e' := by omega
    have : s' < s := by omega
    rw [ms s' this] at as'; cases as'

/-- **Comparing is not enough**: in `line` the ranks are below ω², a program compares any two of them, the sequences are strict and have the Bachmann property, and no program finds the ranks. `g` reads the coefficient from a name. -/
theorem compare_not_enough {N : ι → O → Prop} {g : ι →. ℕ} (hg : Partrec g) (h : ∀ i q, N i (ω*(q:ℕ)) → q ∈ g i) :
    Computable₂ lt ∧ (∀ p q a b, line.Rank p a → line.Rank q b → (lt p q = true ↔ a < b)) ∧ (∀ p, ∃ c n : ℕ, line.Rank p (ω*c+n)) ∧ line.Strict ∧
    (∀ x y m, line.kind x = .limit → line.kind y = .limit → lt (line.next x m) y = true → lt y x = true → lt (line.next y 0) (line.next x m) = false) ∧
    ¬ ∃ f : ℕ × ℕ × ℕ →. ι, Partrec f ∧ ∀ p r, line.Rank p r → ∃ i ∈ f p, N i r := by
  classical
  refine ⟨lt_comp,line_compare,fun p => ?_,line_strict,fun _ _ _ => line_bachmann,?_⟩
  · obtain ⟨n,r,_⟩ := line_val p; exact ⟨_,n,r⟩
  rintro ⟨f,cf,hf⟩
  let k : ℕ →. ℕ := fun e => (f (e,0,0)).bind g
  have ck : Partrec k := (cf.comp (Primrec.pair .id (Primrec.const (0,0))).to_comp).bind (hg.comp Computable.snd).to₂
  have hk (e : ℕ) : co e ∈ k e := by
    obtain ⟨i,m,n⟩ := hf _ _ (line_start e)
    exact Part.mem_bind m (h i _ n)
  have cc : Computable co := Partrec.of_eq_tot ck hk
  have c : Computable fun e : Code => decide (co (Encodable.encode e+1) = co (Encodable.encode e)+2) :=
    (Primrec.eq (α := ℕ)).decide.to_comp.comp (cc.comp (Computable.succ.comp .encode)) ((Primrec.nat_add.comp .id (Primrec.const 2)).to_comp.comp (cc.comp .encode))
  refine ComputablePred.halting_problem 0 ⟨fun e => Classical.dec _,c.of_eq fun e => ?_⟩
  have out : (∃ m, ended (Encodable.encode e) m = true) ↔ (e.eval 0).Dom := by rw [ended_iff,Denumerable.ofNat_encode]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]; refine Iff.trans ?_ out
  show co (Encodable.encode e+1) = _ ↔ ∃ m, ended (Encodable.encode e) m = true
  simp only [co]; split_ifs with z <;> simp [z]

/-- **With a program for comparison there is one for the ranks below ω·k**, for each k (existence only). -/
theorem names_of_compare {N : ι → O → Prop} {l : α → α → Bool} (cl : Computable₂ l) (tot : ∀ x, ∃ a, S.Rank x a) (hl : ∀ p q a b, S.Rank p a → S.Rank q b → (l p q = true ↔ a < b))
    (lim : ∀ x a, S.kind x = .limit → S.Rank x a → Order.IsSuccLimit a) (k : ℕ)
    {v : ℕ → ι} (cv : Computable v) (hv : ∀ q, N (v q) (ω*q)) {s : ι → ι} (cs : Computable s) (hs : ∀ i a, N i a → N (s i) (a+1)) :
    ∃ f : α →. ι, Partrec f ∧ ∀ x a, S.Rank x a → a < ω*k → ∃ i ∈ f x, N i a := by
  classical
  choose ρ hρ using tot
  have e (x y : α) : l y x = false ↔ ρ x ≤ ρ y := by rw [← not_lt,← hl y x _ _ (hρ y) (hρ x)]; simp
  refine names_of_wqo (r := fun x y => l y x = false) (fun f => ?_) ⟨fun _ => inferInstance,?_⟩ (fun x => ⟨_,hρ x⟩) (fun x y a b h ha hb => ?_) lim k cv hv cs hs
  · obtain ⟨m,n,q,w⟩ := wellQuasiOrdered_le (α := O) (ρ ∘ f)
    exact ⟨m,n,q,(e _ _).mpr w⟩
  · exact (Primrec.not.to_comp.comp (cl.comp .snd .fst)).of_eq fun p => by cases h : l p.2 p.1 <;> simp [h]
  · rw [ha.unique (hρ x),hb.unique (hρ y)]; exact (e x y).mp h

#print axioms names_iff_certs
#print axioms names_of_parts
#print axioms exponent_not_enough
#print axioms place_not_enough
#print axioms names_of_wqo
#print axioms compare_not_enough
#print axioms names_of_compare
end LogicUnity.CrossRepo.RoadNamesInfo
