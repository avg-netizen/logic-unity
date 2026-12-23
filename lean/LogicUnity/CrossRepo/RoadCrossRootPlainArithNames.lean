import LogicUnity.CrossRepo.RoadCrossRootPlainArith
import LogicUnity.CrossRepo.RoadCrossRootPlainMoreProof
import LogicUnity.CrossRepo.RoadCrossRootMainCompWide
import LogicUnity.CrossRepo.RoadCrossRootOpsNormLt

/-! # Names: decision, comparison, canonical names, arithmetic

`total_search`: a search that always ends on a decidable set is a computable function. `namesDecided`, `namesCompared`, `namesCanonical`, `arithKnown`, `heightClosed`. -/
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 400000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith

open PlainMain hiding isName_iff
open PlainMore
open LogicUnity.TrackA
open LogicUnity.TrackA.Raw (Pat HasRankRaw hasRankRaw_unique)
open LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam (settle_some)
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
open PointerCover.Stack
open BOPath.Above.Product (epsStep epsilon_jump)
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {x y z : O} {i j k : CutAddr} {u v : CNam}

/-- A search that ends on every input in a decidable set, as a computable function: the first answer. -/
theorem first_search {α σ : Type} [Primcodable α] [Primcodable σ] {p : α → ℕ → Option σ} (h : Computable fun q : α × ℕ => p q.1 q.2) {b : α → Bool} (hb : Computable b)
    {d : α → σ} (hd : Computable d) (yes : ∀ a, b a = true → ∃ n, (p a n).isSome = true) :
    ∃ f : α → σ, Computable f ∧ ∀ a, b a = true → ∃ n, p a n = some (f a) ∧ ∀ m < n, (p a m).isSome = false := by
  have ex : ∀ a, ∃ o : Option σ, (b a = true → ∃ n, p a n = o ∧ o.isSome = true ∧ ∀ m < n, (p a m).isSome = false) ∧ (b a = false → o = none) := fun a => by
    cases e : b a with
    | false => exact ⟨none,fun h => (Bool.false_ne_true h).elim,fun _ => rfl⟩
    | true => exact ⟨p a (Nat.find (yes a e)),fun _ => ⟨_,rfl,Nat.find_spec (yes a e),fun m l => Bool.eq_false_iff.mpr (Nat.find_min (yes a e) l)⟩,fun h => (Bool.false_ne_true h.symm).elim⟩
  choose g hg using ex
  have cg : Computable g := search_comp h hb (fun a e => (hg a).1 e) fun a e => (hg a).2 e
  refine ⟨fun a => (g a).getD (d a),Computable.option_getD cg hd,fun a e => ?_⟩
  obtain ⟨n,q,s,l⟩ := (hg a).1 e
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp s
  refine ⟨n,?_,l⟩
  change p a n = some ((g a).getD (d a))
  rw [q,ht]; rfl
theorem total_search {α σ : Type} [Primcodable α] [Primcodable σ] {p : α → ℕ → Option σ} (h : Computable fun q : α × ℕ => p q.1 q.2) {b : α → Bool} (hb : Computable b)
    {d : α → σ} (hd : Computable d) (yes : ∀ a, b a = true → ∃ n, (p a n).isSome = true) : ∃ f : α → σ, Computable f ∧ ∀ a, b a = true → ∃ n, p a n = some (f a) :=
  (first_search h hb hd yes).imp fun _ h => ⟨h.1,fun a e => (h.2 a e).imp fun _ h => h.1⟩

theorem isN (d : denotesE epsStep i x) : isName i = true := isName_iff.mpr ⟨x,d⟩
theorem name_low (i : Name) (h : IsName i x) : x < H := (namesAll x).mp ⟨i,h⟩
theorem name_ord (l : x < H) : ∃ u : CNam, u.ord = x := name_of l
theorem ord_low (u : CNam) : u.ord < H := by rw [H_eq]; exact u.ord_lt

/-! ## Decision, comparison, canonical names -/

theorem namesDecided : NamesDecided := by
  refine ⟨fun i => isName (toAddr i),?_,fun i => ?_⟩
  · have h : Computable fun i : CutAddr => isName i := by comp
    exact h.comp toAddr_computable
  · rw [isName_iff]; exact exists_congr fun x => (PlainMain.isName_iff i).symm

/-- The comparison as a number. -/
def ord3 (q : CutAddr × CutAddr) : ℕ := if ltE epsStep q.1 q.2 = true then 0 else if ltE epsStep q.2 q.1 = true then 2 else 1
theorem ord3_computable : Computable ord3 := by
  have h : Computable fun q : CutAddr × CutAddr => if ltE epsStep q.1 q.2 = true then 0 else if ltE epsStep q.2 q.1 = true then 2 else 1 := by comp
  exact h
theorem ord3_spec (d : denotesE epsStep i x) (e : denotesE epsStep j y) : ord3 (i,j) = 0 ∧ x < y ∨ ord3 (i,j) = 1 ∧ x = y ∨ ord3 (i,j) = 2 ∧ y < x := by
  have a := comparisonE epsilon_jump d e
  have b := comparisonE epsilon_jump e d
  unfold ord3
  rcases lt_trichotomy x y with l|l|l
  · exact .inl ⟨if_pos (a.mpr l),l⟩
  · subst l
    exact .inr (.inl ⟨by rw [if_neg fun h => lt_irrefl _ (a.mp h),if_neg fun h => lt_irrefl _ (b.mp h)],rfl⟩)
  · exact .inr (.inr ⟨by rw [if_neg fun h => l.not_gt (a.mp h),if_pos (b.mpr l)],l⟩)
attribute [irreducible] ord3
theorem namesCompared : NamesCompared :=
  ⟨fun q => ord3 (toAddr q.1,toAddr q.2),ord3_computable.comp ((toAddr_computable.comp .fst).pair (toAddr_computable.comp .snd)),
    fun i j _ _ hi hj => ord3_spec ((PlainMain.isName_iff i).mp hi) ((PlainMain.isName_iff j).mp hj)⟩

/-- The canonical name, and the input itself if it is no name. -/
def can1 (i : CutAddr) : CutAddr := (canO i).getD i
theorem can1_computable : Computable can1 := by
  have h : Computable fun i : CutAddr => (canO i).getD i := by comp
  exact h
theorem can1_eq (d : denotesE epsStep i x) : can1 i = canN i (isN d) := by
  unfold can1 canO
  rw [dif_pos (isN d)]; rfl
attribute [irreducible] can1
theorem namesCanonical : NamesCanonical := by
  refine ⟨fun i => ofAddr (can1 (toAddr i)),ofAddr_computable.comp (can1_computable.comp toAddr_computable),fun i x d => ?_,fun i j x d e => ?_⟩
  · have d := (PlainMain.isName_iff i).mp d
    rw [isName_of,can1_eq d]; exact canN_spec _ d
  · have d := (PlainMain.isName_iff i).mp d
    have e := (PlainMain.isName_iff j).mp e
    change ofAddr (can1 (toAddr i)) = ofAddr (can1 (toAddr j))
    rw [can1_eq d,can1_eq e,canN_eq (isN d) (isN e) d e]

/-! ## Arithmetic -/

/-- Programs on the names of the library. -/
theorem of_addr {op : O → O → O} (h : ∃ f : CutAddr × CutAddr → CutAddr, Computable f ∧ ∀ i j x y, denotesE epsStep i x → denotesE epsStep j y → denotesE epsStep (f (i,j)) (op x y)) :
    Computes op := by
  obtain ⟨f,c,h⟩ := h
  exact ⟨fun q => ofAddr (f (toAddr q.1,toAddr q.2)),ofAddr_computable.comp (c.comp ((toAddr_computable.comp .fst).pair (toAddr_computable.comp .snd))),
    fun i j x y a b => (isName_of _).mpr (h _ _ _ _ ((PlainMain.isName_iff i).mp a) ((PlainMain.isName_iff j).mp b))⟩
theorem of_addr1 {α : Type} [Primcodable α] {R : α → O → O → Prop} (h : ∃ f : CutAddr × α → CutAddr, Computable f ∧ ∀ i a x, denotesE epsStep i x → ∃ y, R a x y ∧ denotesE epsStep (f (i,a)) y) :
    ∃ f : Name × α → Name, Computable f ∧ ∀ i a x, IsName i x → ∃ y, R a x y ∧ IsName (f (i,a)) y := by
  obtain ⟨f,c,h⟩ := h
  refine ⟨fun q => ofAddr (f (toAddr q.1,q.2)),ofAddr_computable.comp (c.comp ((toAddr_computable.comp .fst).pair .snd)),fun i a x d => ?_⟩
  obtain ⟨y,r,e⟩ := h _ a x ((PlainMain.isName_iff i).mp d)
  exact ⟨y,r,(isName_of _).mpr e⟩
theorem of_one {op : O → O} {D : O → Prop} (h : ∃ f : CutAddr → CutAddr, Computable f ∧ ∀ i x, denotesE epsStep i x → D x → denotesE epsStep (f i) (op x)) :
    ∃ f : Name → Name, Computable f ∧ ∀ i x, IsName i x → D x → IsName (f i) (op x) := by
  obtain ⟨f,c,h⟩ := h
  exact ⟨fun i => ofAddr (f (toAddr i)),ofAddr_computable.comp (c.comp toAddr_computable),fun i x a d => (isName_of _).mpr (h _ _ ((PlainMain.isName_iff i).mp a) d)⟩

/-- The sum, as a computable function on the names of the library. -/
theorem sum_program : ∃ f : CutAddr × CutAddr → CutAddr, Computable f ∧ ∀ i j x y, denotesE epsStep i x → denotesE epsStep j y → denotesE epsStep (f (i,j)) (x+y) := by
  have h : Computable fun q : (CutAddr × CutAddr) × ℕ => addR epsStep q.2 q.1.1 q.1.2 := by comp
  have b : Computable fun q : CutAddr × CutAddr => isName q.1 && isName q.2 := by comp
  have t : ∀ {q : CutAddr × CutAddr}, (isName q.1 && isName q.2) = true → ∃ x y, denotesE epsStep q.1 x ∧ denotesE epsStep q.2 y := fun e => by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨x,d⟩ := isName_iff.mp a
    obtain ⟨y,e⟩ := isName_iff.mp b
    exact ⟨x,y,d,e⟩
  obtain ⟨f,c,s⟩ := total_search (p:=fun (q : CutAddr × CutAddr) n => addR epsStep n q.1 q.2) h b Computable.fst fun q e => by
    obtain ⟨x,y,d,e⟩ := t e
    exact settle_some (addR_settles epsilon_jump d e).choose_spec.1
  refine ⟨f,c,fun i j x y d e => ?_⟩
  obtain ⟨n,h⟩ := s (i,j) (by simp [isN d,isN e])
  exact addR_sound epsilon_jump d e h

theorem omega_program : ∃ f : CutAddr → CutAddr, Computable f ∧ ∀ i x, denotesE epsStep i x → True → denotesE epsStep (f i) (x*ω) := by
  have h : Computable fun q : CutAddr × ℕ => timesOmegaR epsStep q.2 q.1 := by comp
  have b : Computable fun q : CutAddr => isName q := by comp
  obtain ⟨f,c,s⟩ := total_search (p:=fun (q : CutAddr) n => timesOmegaR epsStep n q) h b Computable.id fun q e => by
    obtain ⟨x,d⟩ := isName_iff.mp e
    exact settle_some (timesOmegaR_settles epsilon_jump d).choose_spec.1
  refine ⟨f,c,fun i x d _ => ?_⟩
  obtain ⟨n,h⟩ := s i (isN d)
  exact timesOmegaR_sound epsilon_jump d h

theorem zero_name : ∃ o : CutAddr, denotesE epsStep o 0 := ⟨(0:CNam).1,by have h := (0:CNam).ord_spec; rwa [CNam.ord_zero] at h⟩

theorem multiple_program : ∃ f : CutAddr × ℕ → CutAddr, Computable f ∧ ∀ (i : CutAddr) (n : ℕ) (x : O), denotesE epsStep i x → ∃ y : O, y = x*(n:O) ∧ denotesE epsStep (f (i,n)) y := by
  obtain ⟨f,c,h⟩ := sum_program
  obtain ⟨o,ho⟩ := zero_name
  obtain ⟨g,cg,g0,gs⟩ : ∃ g : CutAddr × ℕ → CutAddr, Computable g ∧ (∀ i, g (i,0) = o) ∧ ∀ i n, g (i,n+1) = f (g (i,n),i) := by
    have s : Computable₂ fun (q : CutAddr × ℕ) (r : ℕ × CutAddr) => f (r.2,q.1) := c.comp ((Computable.snd.comp .snd).pair (Computable.fst.comp .fst))
    exact ⟨_,Computable.nat_rec (f:=fun q : CutAddr × ℕ => q.2) (g:=fun _ => o) (h:=fun q r => f (r.2,q.1)) Computable.snd (Computable.const o) s,fun _ => rfl,fun _ _ => rfl⟩
  refine ⟨g,cg,fun i n x d => ⟨_,rfl,?_⟩⟩
  induction n with
  | zero => rw [g0,Nat.cast_zero,mul_zero]; exact ho
  | succ n ih => rw [gs,Nat.cast_succ,mul_add_one]; exact h _ _ _ _ ih d

/-- The comparison as a test, sealed. -/
def lt2 (q : CutAddr × CutAddr) : Bool := ltE epsStep q.1 q.2
theorem lt2_computable : Computable lt2 := by
  have h : Computable fun q : CutAddr × CutAddr => ltE epsStep q.1 q.2 := by comp
  exact h
theorem lt2_iff (d : denotesE epsStep i x) (e : denotesE epsStep j y) : lt2 (i,j) = true ↔ x < y := comparisonE epsilon_jump d e
/-- The test for a name, sealed. -/
def nm (i : CutAddr) : Bool := isName i
theorem nm_computable : Computable nm := by
  have h : Computable fun i : CutAddr => isName i := by comp
  exact h
theorem nm_iff : nm i = true ↔ ∃ x, denotesE epsStep i x := isName_iff
attribute [irreducible] lt2 nm

theorem difference_program : ∃ f : CutAddr × CutAddr → CutAddr, Computable f ∧ ∀ i j x y, denotesE epsStep i x → denotesE epsStep j y → denotesE epsStep (f (i,j)) (x-y) := by
  obtain ⟨f,c,h⟩ := sum_program
  obtain ⟨o,ho⟩ := zero_name
  -- k passes for (i,j) if it is a name and the sum of j and k is equal to i
  obtain ⟨t,ht,te⟩ : ∃ t : (CutAddr × CutAddr) × CutAddr → Bool, Computable t ∧ ∀ i j k, t ((i,j),k) = (nm k && (!lt2 (f (j,k),i) && !lt2 (i,f (j,k)))) := by
    have cf : Computable fun r : (CutAddr × CutAddr) × CutAddr => f (r.1.2,r.2) := c.comp ((Computable.snd.comp .fst).pair .snd)
    have ci : Computable fun r : (CutAddr × CutAddr) × CutAddr => r.1.1 := Computable.fst.comp .fst
    have a := Primrec.not.to_comp.comp (lt2_computable.comp (cf.pair ci))
    have b := Primrec.not.to_comp.comp (lt2_computable.comp (ci.pair cf))
    exact ⟨_,Primrec.and.to_comp.comp (nm_computable.comp .snd) (Primrec.and.to_comp.comp a b),fun _ _ _ => rfl⟩
  have key : ∀ {i j k x y z}, denotesE epsStep i x → denotesE epsStep j y → denotesE epsStep k z → (t ((i,j),k) = true ↔ y+z = x) := fun {i j k x y z} a b e => by
    have s := h _ _ _ _ b e
    have p := lt2_iff s a
    have q := lt2_iff a s
    rw [te,nm_iff.mpr ⟨z,e⟩]
    simp only [Bool.true_and,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,p,q,not_lt]
    exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩
  have hp : Computable fun q : (CutAddr × CutAddr) × ℕ => (Encodable.decode (α:=CutAddr) q.2).bind fun k => cond (t (q.1,k)) (some k) none := by
    have w : Computable fun r : ((CutAddr × CutAddr) × ℕ) × CutAddr => cond (t (r.1.1,r.2)) (some r.2) none :=
      Computable.cond (ht.comp ((Computable.fst.comp .fst).pair .snd)) (Computable.option_some.comp .snd) (Computable.const none)
    exact Computable.option_bind (Computable.decode.comp .snd) w.to₂
  have hb : Computable fun q : CutAddr × CutAddr => nm q.1 && (nm q.2 && !lt2 q) :=
    Primrec.and.to_comp.comp (nm_computable.comp .fst) (Primrec.and.to_comp.comp (nm_computable.comp .snd) (Primrec.not.to_comp.comp lt2_computable))
  obtain ⟨g,hg,s⟩ := total_search (p:=fun (q : CutAddr × CutAddr) n => (Encodable.decode (α:=CutAddr) n).bind fun k => cond (t (q,k)) (some k) none) hp hb (Computable.const o) fun ⟨i,j⟩ e => by
    simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true] at e
    obtain ⟨a,b,l⟩ := e
    obtain ⟨x,a⟩ := nm_iff.mp a
    obtain ⟨y,b⟩ := nm_iff.mp b
    rw [lt2_iff a b,not_lt] at l
    have lx := (Compose.named_iff epsilon_jump).mp ⟨i,a⟩
    obtain ⟨k,d⟩ := (Compose.named_iff epsilon_jump).mpr ((Ordinal.sub_le_self x y).trans_lt lx)
    refine ⟨Encodable.encode k,?_⟩
    rw [Encodable.encodek,Option.bind_some,(key a b d).mpr (Ordinal.add_sub_cancel_of_le l)]; rfl
  refine ⟨fun q => cond (lt2 q) o (g q),Computable.cond lt2_computable (Computable.const o) hg,fun i j x y a b => ?_⟩
  change denotesE epsStep (cond (lt2 (i,j)) o (g (i,j))) _
  by_cases l : x < y
  · rw [(lt2_iff a b).mpr l,cond_true,Ordinal.sub_eq_zero_iff_le.mpr l.le]; exact ho
  · have l' : lt2 (i,j) = false := Bool.eq_false_iff.mpr fun e => l ((lt2_iff a b).mp e)
    rw [l',cond_false]
    obtain ⟨n,e⟩ := s (i,j) (by simp only [nm_iff.mpr ⟨x,a⟩,nm_iff.mpr ⟨y,b⟩,l']; rfl)
    obtain ⟨k,_,e⟩ := Option.bind_eq_some_iff.mp e
    cases w : t ((i,j),k) with
    | false => rw [w] at e; cases e
    | true =>
      rw [w] at e
      have hk : k = g (i,j) := Option.some.inj e
      rw [← hk]
      obtain ⟨z,d⟩ := nm_iff.mp (Bool.and_eq_true_iff.mp ((te i j k).symm.trans w)).1
      rw [← (key a b d).mp w,Ordinal.add_sub_cancel]; exact d

/-- The first digit block of any name. -/
theorem lead_ok (d : denotesE epsStep i x) : (∃ n, (CNam.headR n i).isSome = true) ∧ ∀ n j, CNam.headR n i = some j → denotesE epsStep j (CNam.topO x) := by
  have g := epsilon_jump
  have l := below_root g d (Nat.lt_succ_self _)
  constructor
  · obtain ⟨N,⟨ds,w⟩,h⟩ := digitsOf_halts g d l
    have f := digitsOf_sound g d l (h N le_rfl)
    have S : Walk.Settles (fun f => digitsOf epsStep (i.1+1) f i) (ds,w) := ⟨N,h⟩
    suffices ∃ j, Walk.Settles (fun f => CNam.headR f i) j from settle_some this.choose_spec
    cases ds with
    | nil => exact ⟨i,S.bind (.pure i)⟩
    | cons p ds =>
      have v := CNam.top_digit f.fits (f.pos p List.mem_cons_self)
      have re : LogicUnity.CrossRepo.RawLiteralReach.Reaches (family epsStep (i.1+1)) (stem++p.1) :=
        (stem_root epsStep _).trans ((CNam.digit_place f.fits).forget.reaches (ceiling_block (support g _)))
      obtain ⟨j,s,_⟩ := endpointE_settles g re v.rank
      exact ⟨j,S.bind s⟩
  · intro N j h
    obtain ⟨⟨ds,w⟩,e,q⟩ := Option.bind_eq_some_iff.mp h
    have f := digitsOf_sound g d l e
    cases ds with
    | nil =>
      obtain rfl := Option.some.inj q
      have z : x = 0 := CNam.digit_none f.fits
      rw [CNam.topO,if_pos z,← z]; exact d
    | cons p ds => exact endpointE_rank g q (CNam.top_digit f.fits (f.pos p List.mem_cons_self)).rank

theorem lead_program : ∃ f : CutAddr → CutAddr, Computable f ∧ ∀ i x, denotesE epsStep i x → x ≠ 0 → denotesE epsStep (f i) (ω^Ordinal.log ω x) := by
  have h : Computable fun q : CutAddr × ℕ => CNam.headR q.2 q.1 := by unfold CNam.headR; comp
  obtain ⟨f,c,s⟩ := total_search (p:=fun (q : CutAddr) n => CNam.headR n q) h nm_computable Computable.id fun q e => by
    obtain ⟨x,d⟩ := nm_iff.mp e
    exact (lead_ok d).1
  refine ⟨f,c,fun i x d ne => ?_⟩
  obtain ⟨n,h⟩ := s i (nm_iff.mpr ⟨x,d⟩)
  have := (lead_ok d).2 n _ h
  rwa [CNam.topO,if_neg ne] at this

/-! ## The settled tape of a name: rules 1, 3 and 4 -/

/-- The number of the rule, 1 to 5, from the case of the library. -/
def caseNo (P : Pat) : ℕ := if Raw.case P = .zero then 1 else if Raw.case P = .successor then 3 else if Raw.case P = .limit then 4 else 0
/-- The rule at the end of a name with k calls of index 0 added. -/
def tailRule (q : CutAddr × ℕ) : ℕ := ((cwalk (family epsStep q.1.1) (q.1.2++List.replicate q.2 (.call 0))).map caseNo).getD 0
/-- A name with calls added. -/
def addCalls (q : CutAddr × ℕ × ℕ) : CutAddr := (q.1.1,q.1.2++List.replicate q.2.1 (.call q.2.2))
theorem addCalls_computable : Computable addCalls := by
  have h : Computable fun q : CutAddr × ℕ × ℕ => ((q.1.1,q.1.2++List.replicate q.2.1 (.call q.2.2)) : CutAddr) := by comp
  exact h
theorem tailRule_computable : Computable tailRule := by
  have h : Computable fun P : Pat => caseNo P := by unfold caseNo; comp
  have k : Computable fun q : CutAddr => cwalk (family epsStep q.1) q.2 := by comp
  have a : Computable fun q : CutAddr × ℕ => addCalls (q.1,q.2,0) := addCalls_computable.comp (Computable.fst.pair (Computable.snd.pair (Computable.const 0)))
  exact Computable.option_getD (Computable.option_map (k.comp a) (h.comp .snd).to₂) (Computable.const 0)

/-- **Calls of rules 2 and 5 lead to a tape under rule 1, 3 or 4**, of the same rank. -/
theorem settles_at {P : Pat} (r : HasRankRaw P x) : ∃ k Q, cwalk P (List.replicate k (.call 0)) = some Q ∧ caseNo Q ≠ 0 := by
  induction r with
  | @zero p c => exact ⟨0,p,rfl,by simp [caseNo,c]⟩
  | @del p a c _ ih =>
    obtain ⟨k,Q,e,h⟩ := ih
    exact ⟨k+1,Q,by rw [List.replicate_succ,cwalk,show cstep p (.call 0) = some p.dropLast by simp [cstep,rawStep,c]]; exact e,h⟩
  | @succ p a c _ _ => exact ⟨0,p,rfl,by simp [caseNo,c]⟩
  | @lim p f q c _ _ _ => exact ⟨0,p,rfl,by simp [caseNo,c]⟩
  | @trans p q a c m _ ih =>
    obtain ⟨k,Q,e,h⟩ := ih
    exact ⟨k+1,Q,by rw [List.replicate_succ,cwalk,show cstep p (.call 0) = some q by simp [cstep,rawStep,c,m]]; exact e,h⟩
/-- The rank does not change on the way. -/
theorem settled_rank {P Q : Pat} (r : HasRankRaw P x) : ∀ {k : ℕ}, cwalk P (List.replicate k (.call 0)) = some Q → (∀ m < k, ∀ R, cwalk P (List.replicate m (.call 0)) = some R → caseNo R = 0) →
    HasRankRaw Q x := by
  induction r with
  | @zero p c => intro k e l; cases k with
    | zero => obtain rfl := Option.some.inj e; exact .zero c
    | succ k => exact absurd (l 0 (Nat.succ_pos k) p rfl) (by simp [caseNo,c])
  | @succ p a c r _ => intro k e l; cases k with
    | zero => obtain rfl := Option.some.inj e; exact .succ c r
    | succ k => exact absurd (l 0 (Nat.succ_pos k) p rfl) (by simp [caseNo,c])
  | @lim p f q c m s _ => intro k e l; cases k with
    | zero => obtain rfl := Option.some.inj e; exact .lim f q c m s
    | succ k => exact absurd (l 0 (Nat.succ_pos k) p rfl) (by simp [caseNo,c])
  | @del p a c r ih => intro k e l; cases k with
    | zero => obtain rfl := Option.some.inj e; exact .del c r
    | succ k =>
      have st : cstep p (.call 0) = some p.dropLast := by simp [cstep,rawStep,c]
      have w : ∀ m, cwalk p (List.replicate (m+1) (.call 0)) = cwalk p.dropLast (List.replicate m (.call 0)) := fun m => by rw [List.replicate_succ,cwalk,st]; rfl
      rw [w] at e
      exact ih e fun m h R q => l (m+1) (Nat.succ_lt_succ h) R (by rw [w]; exact q)
  | @trans p q a c m r ih => intro k e l; cases k with
    | zero => obtain rfl := Option.some.inj e; exact .trans c m r
    | succ k =>
      have st : cstep p (.call 0) = some q := by simp [cstep,rawStep,c,m]
      have w : ∀ m, cwalk p (List.replicate (m+1) (.call 0)) = cwalk q (List.replicate m (.call 0)) := fun m => by rw [List.replicate_succ,cwalk,st]; rfl
      rw [w] at e
      exact ih e fun m h R q => l (m+1) (Nat.succ_lt_succ h) R (by rw [w]; exact q)

/-- A name whose tape Q has rank x and is under rule 1, 3 or 4. -/
structure Settled (i : CutAddr) (x : O) (n : ℕ) (Q : Pat) : Prop where
  walk : cwalk (family epsStep i.1) i.2 = some Q
  rank : HasRankRaw Q x
  rule : caseNo Q = n
  pos : n ≠ 0

/-- **The program that settles a name**, and the rule at its end. -/
theorem settle_program : ∃ f : CutAddr → CutAddr × ℕ, Computable f ∧ ∀ i x, denotesE epsStep i x → ∃ Q, Settled (f i).1 x (f i).2 Q := by
  have cg : Computable fun q : CutAddr × ℕ => (addCalls (q.1,q.2,0),tailRule q) := (addCalls_computable.comp (Computable.fst.pair (Computable.snd.pair (Computable.const 0)))).pair tailRule_computable
  -- the search returns the first k with a rule different from 0
  have ht : Computable fun q : CutAddr × ℕ => cond (tailRule q == 0) none (some (addCalls (q.1,q.2,0),tailRule q)) :=
    Computable.cond ((Primrec.beq (α:=ℕ)).to_comp.comp tailRule_computable (Computable.const 0)) (Computable.const none) (Computable.option_some.comp cg)
  have at_rep : ∀ {i : CutAddr} {P : Pat}, cwalk (family epsStep i.1) i.2 = some P → ∀ m, cwalk (family epsStep i.1) (i.2++List.replicate m (.call 0)) = cwalk P (List.replicate m (.call 0)) :=
    fun {i P} w m => by rw [cwalk_append,w]; rfl
  have step : ∀ i, nm i = true → ∃ n, (cond (tailRule (i,n) == 0) none (some (addCalls (i,n,0),tailRule (i,n)))).isSome = true := fun i e => by
    obtain ⟨x,P,w,r⟩ := nm_iff.mp e
    obtain ⟨k,Q,e,h⟩ := settles_at r
    refine ⟨k,?_⟩
    have : tailRule (i,k) = caseNo Q := by unfold tailRule; rw [at_rep w,e]; rfl
    rw [this,beq_eq_false_iff_ne.mpr h]; rfl
  obtain ⟨f,cf,s⟩ := first_search (p:=fun (i : CutAddr) n => cond (tailRule (i,n) == 0) none (some (addCalls (i,n,0),tailRule (i,n)))) ht nm_computable (Computable.id.pair (Computable.const 0)) step
  refine ⟨f,cf,fun i x d => ?_⟩
  obtain ⟨n,e,l⟩ := s i (nm_iff.mpr ⟨x,d⟩)
  obtain ⟨P,w,r⟩ := d
  have tr : ∀ m R, cwalk P (List.replicate m (.call 0)) = some R → tailRule (i,m) = caseNo R := fun m R q => by unfold tailRule; rw [at_rep w,q]; rfl
  cases t : tailRule (i,n) == 0 with
  | true => rw [t] at e; cases e
  | false =>
    rw [t] at e
    have e : f i = (addCalls (i,n,0),tailRule (i,n)) := (Option.some.inj e).symm
    have ne : tailRule (i,n) ≠ 0 := beq_eq_false_iff_ne.mp t
    cases q : cwalk P (List.replicate n (.call 0)) with
    | none => exact absurd (by unfold tailRule; rw [at_rep w,q]; rfl) ne
    | some Q =>
      refine ⟨Q,?_⟩
      rw [e]
      refine ⟨(at_rep w n).trans q,settled_rank r q fun m h R c => ?_,(tr n Q q).symm,ne⟩
      by_contra z
      have := l m h
      rw [tr m R c,beq_eq_false_iff_ne.mpr z] at this
      cases this

theorem Settled.cases {n : ℕ} {Q : Pat} (h : Settled i x n Q) : n = 1 ∧ Raw.case Q = .zero ∨ n = 3 ∧ Raw.case Q = .successor ∨ n = 4 ∧ Raw.case Q = .limit := by
  obtain ⟨_,_,r,p⟩ := h
  unfold caseNo at r
  split at r
  · next c => exact .inl ⟨r.symm,c⟩
  split at r
  · next c => exact .inr (.inl ⟨r.symm,c⟩)
  split at r
  · next c => exact .inr (.inr ⟨r.symm,c⟩)
  exact absurd r.symm p

/-- The three rules and the kind of the rank. -/
theorem zero_rule {Q : Pat} (r : HasRankRaw Q x) (c : Raw.case Q = .zero) : x = 0 := by
  cases r with
  | zero _ => rfl
  | del h _ | succ h _ | trans h _ _ | lim _ _ h _ _ => rw [c] at h; cases h
theorem succ_rule {Q : Pat} (r : HasRankRaw Q x) (c : Raw.case Q = .successor) : ∃ z, x = z+1 ∧ HasRankRaw Q.dropLast z := by
  cases r with
  | succ _ h => exact ⟨_,rfl,h⟩
  | zero h | del h _ | trans h _ _ | lim _ _ h _ _ => rw [c] at h; cases h
theorem limit_rule {Q : Pat} (w : ∃ m, LogicUnity.CrossRepo.RawLiteralReach.Reaches (family epsStep m) Q) (r : HasRankRaw Q x) (c : Raw.case Q = .limit) : Order.IsSuccLimit x := by
  obtain ⟨m,w⟩ := w
  exact limit_rank ((rootAt epsilon_jump m).1.reached w) c r

theorem kind_program : ∃ f : CutAddr → ℕ, Computable f ∧ ∀ i x, denotesE epsStep i x → (f i = 0 ∧ x = 0 ∨ f i = 1 ∧ (∃ z, x = z+1) ∨ f i = 2 ∧ Order.IsSuccLimit x) := by
  obtain ⟨f,cf,h⟩ := settle_program
  have k : Computable fun n : ℕ => if n = 1 then 0 else if n = 3 then 1 else 2 := by comp
  refine ⟨_,k.comp (Computable.snd.comp cf),fun i x d => ?_⟩
  obtain ⟨Q,s⟩ := h i x d
  have w := cwalk_reach (rootAt epsilon_jump _).1 s.walk
  rcases s.cases with ⟨e,c⟩|⟨e,c⟩|⟨e,c⟩
  · exact .inl ⟨by simp [e],zero_rule s.rank c⟩
  · exact .inr (.inl ⟨by simp [e],by obtain ⟨z,h,_⟩ := succ_rule s.rank c; exact ⟨z,h⟩⟩)
  · exact .inr (.inr ⟨by simp [e],limit_rule ⟨_,w⟩ s.rank c⟩)

theorem arithKnown : ArithKnown := by
  refine ⟨of_addr sum_program,?_,?_,of_addr difference_program,of_one lead_program,?_⟩
  · obtain ⟨f,c,h⟩ := of_addr1 (R:=fun (n : ℕ) x y => y = x*(n:O)) multiple_program
    exact ⟨f,c,fun i n x d => by obtain ⟨y,rfl,e⟩ := h i n x d; exact e⟩
  · obtain ⟨f,c,h⟩ := of_one omega_program
    exact ⟨f,c,fun i x d => h i x d trivial⟩
  · obtain ⟨f,c,h⟩ := kind_program
    exact ⟨fun i => f (toAddr i),c.comp toAddr_computable,fun i x d => h _ _ ((PlainMain.isName_iff i).mp d)⟩

theorem heightClosed : HeightClosed := fun x hx y hy => by
  rw [H_eq] at *
  exact ⟨height_add hx hy,height_mul hx hy,height_opow hx hy⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith
