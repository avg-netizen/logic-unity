import LogicUnity.CrossRepo.RoadCrossRootPlainRunNames
import LogicUnity.CrossRepo.RoadCrossRootPlainRunProof
import LogicUnity.CrossRepo.RoadCrossRootOpsQuot
import LogicUnity.CrossRepo.RoadCrossRootBasesPlay

/-! # Parts, the natural sum and the operations from the left: proofs

`parts_iff`: the plain list of parts is `CNam.parts`. `nat_iff`: the plain natural sum is `CNam.nsum`. The programs work on the addresses of the library: `partsF`, `mrg`, `sumL`. -/
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 400000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainCount

open PlainMain hiding isName_iff
open PlainMore PlainArith
open LogicUnity.TrackA
open LogicUnity.TrackA.Raw (Pat HasRankRaw hasRankRaw_unique)
open LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
open PointerCover.Stack
open BOPath.Above.Product (epsStep epsilon_jump)
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}
variable {x y z : O} {i j k : CutAddr} {u v w p : CNam} {l m : List O} {us vs : List CNam}

/-! ## The plain notions and the library -/

theorem sum_ord : ∀ us : List CNam, (us.map CNam.ord).sum = us.sum.ord
  | [] => by rw [List.map_nil,List.sum_nil,List.sum_nil,ord_zero]
  | u::us => by rw [List.map_cons,List.sum_cons,List.sum_cons,ord_add,sum_ord us]
theorem mem_le_sum : ∀ {l : List O} {p : O}, p ∈ l → p ≤ l.sum
  | a::l, p, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact le_self_add
    · exact (mem_le_sum h).trans le_add_self
/-- **The plain parts are the parts of the library.** -/
theorem parts_iff : Parts l u.ord ↔ l = u.parts.map CNam.ord := by
  constructor
  · rintro ⟨a,b,c⟩
    have low : ∀ q ∈ l, q < H := fun q h => ((mem_le_sum h).trans c.le).trans_lt (ord_low u)
    obtain ⟨us,rfl⟩ : ∃ us : List CNam, us.map CNam.ord = l := by
      clear a b c
      induction l with
      | nil => exact ⟨[],rfl⟩
      | cons q l ih =>
        obtain ⟨us,rfl⟩ := ih fun r h => low r (List.mem_cons_of_mem _ h)
        obtain ⟨v,rfl⟩ := name_ord (low q List.mem_cons_self)
        exact ⟨v::us,rfl⟩
    have is : IsParts us := ⟨(List.pairwise_map.mp a).imp fun h => le_ord.mpr h,fun q h => indec_pow.mpr (b _ (List.mem_map_of_mem h))⟩
    rw [parts_unique.mp ⟨is,ord_inj ((sum_ord us).symm.trans c)⟩]
  · rintro rfl
    refine ⟨List.pairwise_map.mpr ((parts_is u).1.imp fun h => le_ord.mp h),fun q h => ?_,by rw [sum_ord,parts_sum]⟩
    obtain ⟨p,h',rfl⟩ := List.mem_map.mp h
    exact indec_pow.mp ((parts_is u).2 p h')
theorem parts_of (u : CNam) : Parts (u.parts.map CNam.ord) u.ord := parts_iff.mpr rfl
theorem ord_injective : Function.Injective CNam.ord := fun _ _ h => ord_inj h
/-- The plain natural sum, for names. -/
theorem nat_iff : NatSum u.ord v.ord w.ord ↔ w = nsum u v := by
  constructor
  · rintro ⟨l,m,n,a,b,c,h⟩
    rw [parts_iff.mp a,parts_iff.mp b,parts_iff.mp c,← List.map_append,List.map_perm_map_iff ord_injective] at h
    exact cnt_ext fun p => by rw [cnt_nsum,multP,h.count_eq,List.count_append]; rfl
  · rintro rfl
    refine ⟨_,_,_,parts_of u,parts_of v,parts_of _,?_⟩
    rw [← List.map_append,parts_nsum]; exact (merge_perm _ _).map _
theorem sum_low : ∀ {l : List O}, (∀ p ∈ l, p < H) → l.sum < H
  | [], _ => by rw [List.sum_nil,← ord_zero]; exact ord_low 0
  | a::l, h => by
    obtain ⟨u,hu⟩ := name_ord (h a List.mem_cons_self)
    obtain ⟨v,hv⟩ := name_ord (sum_low fun p m => h p (List.mem_cons_of_mem _ m))
    rw [List.sum_cons,← hu,← hv,← ord_add]; exact ord_low _
/-- The natural sum of names, for any third ordinal. -/
theorem nat_eq (h : NatSum u.ord v.ord z) : z = (nsum u v).ord := by
  have low : z < H := by
    obtain ⟨l,m,n,a,b,c,h⟩ := h
    rw [← c.2.2]
    refine sum_low fun p e => ?_
    rcases List.mem_append.mp (h.mem_iff.mp e) with e|e
    · exact ((mem_le_sum e).trans a.2.2.le).trans_lt (ord_low u)
    · exact ((mem_le_sum e).trans b.2.2.le).trans_lt (ord_low v)
  obtain ⟨w,rfl⟩ := name_ord low
  rw [nat_iff.mp h]

/-! ## The programs -/

noncomputable def sumF : CutAddr × CutAddr → CutAddr := sum_program.choose
theorem sumF_ok (a : denotesE epsStep i x) (b : denotesE epsStep j y) : denotesE epsStep (sumF (i,j)) (x+y) := sum_program.choose_spec.2 _ _ _ _ a b
noncomputable def subF : CutAddr × CutAddr → CutAddr := difference_program.choose
theorem subF_ok (a : denotesE epsStep i x) (b : denotesE epsStep j y) : denotesE epsStep (subF (i,j)) (x-y) := difference_program.choose_spec.2 _ _ _ _ a b
noncomputable def leadF : CutAddr → CutAddr := lead_program.choose
theorem leadF_ok (a : denotesE epsStep i x) (h : x ≠ 0) : denotesE epsStep (leadF i) (ω^Ordinal.log ω x) := lead_program.choose_spec.2 _ _ a h
noncomputable def omF : CutAddr → CutAddr := omega_program.choose
theorem omF_ok (a : denotesE epsStep i x) : denotesE epsStep (omF i) (x*ω) := omega_program.choose_spec.2 _ _ a trivial
noncomputable def mulF : CutAddr × ℕ → CutAddr := multiple_program.choose
theorem mulF_ok (n : ℕ) (a : denotesE epsStep i x) : denotesE epsStep (mulF (i,n)) (x*(n:O)) := by
  obtain ⟨y,e,h⟩ := multiple_program.choose_spec.2 i n x a; rwa [e] at h
@[rcomp] theorem c_sumF : Computable sumF := sum_program.choose_spec.1
@[rcomp] theorem c_subF : Computable subF := difference_program.choose_spec.1
@[rcomp] theorem c_leadF : Computable leadF := lead_program.choose_spec.1
@[rcomp] theorem c_omF : Computable omF := omega_program.choose_spec.1
@[rcomp] theorem c_mulF : Computable mulF := multiple_program.choose_spec.1
@[rcomp] theorem c_lt2 : Computable lt2 := lt2_computable
@[rcomp] theorem c_nm : Computable nm := nm_computable
attribute [irreducible] sumF subF leadF omF mulF

theorem lt2_nm (a : denotesE epsStep i u.ord) (b : denotesE epsStep j v.ord) : lt2 (i,j) = true ↔ u < v := (lt2_iff a b).trans lt_ord.symm
def zA : CutAddr := (0:CNam).1
def oneA : CutAddr := (1:CNam).1
def omA : CutAddr := omW.1
theorem zA_ok : denotesE epsStep zA (0:CNam).ord := (0:CNam).ord_spec
theorem oneA_ok : denotesE epsStep oneA (1:CNam).ord := (1:CNam).ord_spec
theorem omA_ok : denotesE epsStep omA omW.ord := omW.ord_spec
@[rcomp] theorem c_zA : Computable fun _ : Unit => zA := Computable.const _
@[rcomp] theorem c_oneA : Computable fun _ : Unit => oneA := Computable.const _
@[rcomp] theorem c_omA : Computable fun _ : Unit => omA := Computable.const _
attribute [irreducible] zA oneA omA

noncomputable def sumL : List CutAddr → CutAddr
  | [] => zA
  | i::l => sumF (i,sumL l)
noncomputable def mrg : List CutAddr → List CutAddr → List CutAddr
  | [], m => m
  | i::l, [] => i::l
  | i::l, j::m => if lt2 (i,j) = true then j::mrg (i::l) m else i::mrg l (j::m)
termination_by l m => l.length+m.length
/-- The parts, with n steps. -/
noncomputable def partsN : ℕ → CutAddr → List CutAddr
  | 0, _ => []
  | n+1, i => if lt2 (zA,i) = true then leadF i::partsN n (subF (i,leadF i)) else []
/-- Whether n steps are enough. -/
noncomputable def doneN : ℕ → CutAddr → Bool
  | 0, i => !lt2 (zA,i)
  | n+1, i => if lt2 (zA,i) = true then doneN n (subF (i,leadF i)) else true
@[rcomp] theorem c_sumL : Computable fun p : List CutAddr => sumL p := by comp_rec fun p => p.length
@[rcomp] theorem c_mrg : Computable fun p : List CutAddr × List CutAddr => mrg p.1 p.2 := by comp_rec fun p => p.1.length+p.2.length
@[rcomp] theorem c_partsN : Computable fun p : ℕ × CutAddr => partsN p.1 p.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_doneN : Computable fun p : ℕ × CutAddr => doneN p.1 p.2 := by comp_rec fun p => p.1

/-- `i` is an address of the name `u`. -/
def Ad (i : CutAddr) (u : CNam) : Prop := denotesE epsStep i u.ord
theorem sumL_ok : ∀ {l : List CutAddr} {us : List CNam}, List.Forall₂ Ad l us → Ad (sumL l) us.sum
  | _, _, .nil => zA_ok
  | _, _, .cons a h => by rw [sumL,List.sum_cons,Ad,ord_add]; exact sumF_ok a (sumL_ok h)
theorem mrg_ok : ∀ {l m : List CutAddr} {us vs : List CNam}, List.Forall₂ Ad l us → List.Forall₂ Ad m vs →
    List.Forall₂ Ad (mrg l m) (us.merge vs fun x y => decide (y ≤ x))
  | _, _, _, _, .nil, k => by rw [mrg,List.nil_merge]; exact k
  | _, _, _, _, .cons a h, .nil => by rw [mrg,List.merge_right]; exact .cons a h
  | _, _, _, _, .cons (a:=i) (b:=u) (l₁:=l) (l₂:=us) a h, .cons (a:=j) (b:=v) (l₁:=m) (l₂:=vs) b k => by
    rw [mrg]
    by_cases c : u < v
    · rw [if_pos ((lt2_nm a b).mpr c),List.cons_merge_cons_neg _ _ _ (by simpa using c)]
      exact .cons b (mrg_ok (.cons a h) k)
    · rw [if_neg (fun e => c ((lt2_nm a b).mp e)),List.cons_merge_cons_pos _ _ _ (by simpa using c)]
      exact .cons a (mrg_ok h (.cons b k))
termination_by l m => l.length+m.length
theorem zA_iff (a : Ad i u) : lt2 (zA,i) = true ↔ u ≠ 0 := by
  rw [lt2_nm zA_ok a]; exact ⟨fun h => h.ne',fun h => lt_of_le_of_ne (zero_le' _) h.symm⟩
theorem partsN_ok : ∀ (n : ℕ) {i : CutAddr} {u : CNam}, Ad i u → doneN n i = true → List.Forall₂ Ad (partsN n i) u.parts
  | 0, i, u, a, h => by
    have : u = 0 := by by_contra c; rw [doneN,(zA_iff a).mpr c] at h; cases h
    rw [partsN,this,parts_zero]; exact .nil
  | n+1, i, u, a, h => by
    by_cases c : u = 0
    · rw [partsN,if_neg (fun e => (zA_iff a).mp e c),c,parts_zero]; exact .nil
    · have hl : Ad (leadF i) u.leadP := by have := leadF_ok a (ord_ne.mp c); rwa [← ord_head c] at this
      rw [doneN,if_pos ((zA_iff a).mpr c)] at h
      rw [partsN,if_pos ((zA_iff a).mpr c),parts_cons c]
      exact .cons hl (partsN_ok n (by rw [Ad,ord_sub]; exact subF_ok a hl) h)
theorem done_ex (u : CNam) : ∀ {i : CutAddr}, Ad i u → ∃ n, doneN n i = true := by
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro i a
    by_cases c : u = 0
    · exact ⟨0,by rw [doneN,Bool.eq_false_iff.mpr fun e => (zA_iff a).mp e c]; rfl⟩
    · have hl : Ad (leadF i) u.leadP := by have := leadF_ok a (ord_ne.mp c); rwa [← ord_head c] at this
      obtain ⟨n,h⟩ := ih _ (rest_lt c) (i:=subF (i,leadF i)) (by rw [Ad,ord_sub]; exact subF_ok a hl)
      exact ⟨n+1,by rw [doneN,if_pos ((zA_iff a).mpr c)]; exact h⟩
theorem nm_ad (h : nm i = true) : ∃ u, Ad i u := by
  obtain ⟨x,d⟩ := nm_iff.mp h
  obtain ⟨u,rfl⟩ := name_ord (name_low (ofAddr i) ((isName_of i).mpr d))
  exact ⟨u,d⟩
theorem ad_nm (h : Ad i u) : nm i = true := nm_iff.mpr ⟨_,h⟩
theorem parts_program : ∃ f : CutAddr → List CutAddr, Computable f ∧ ∀ i u, Ad i u → List.Forall₂ Ad (f i) u.parts := by
  have h : Computable fun q : CutAddr × ℕ => cond (doneN q.2 q.1) (some (partsN q.2 q.1)) none :=
    Computable.cond (c_doneN.comp (Computable.snd.pair .fst)) (Computable.option_some.comp (c_partsN.comp (Computable.snd.pair .fst))) (Computable.const none)
  obtain ⟨f,c,s⟩ := total_search (p:=fun (i : CutAddr) n => cond (doneN n i) (some (partsN n i)) none) h nm_computable (Computable.const []) fun i e => by
    obtain ⟨u,a⟩ := nm_ad e
    obtain ⟨n,h⟩ := done_ex u a
    exact ⟨n,by rw [h]; rfl⟩
  refine ⟨f,c,fun i u a => ?_⟩
  obtain ⟨n,h⟩ := s i (ad_nm a)
  cases e : doneN n i with
  | false => rw [e] at h; cases h
  | true => rw [e] at h; rw [← Option.some.inj h]; exact partsN_ok n a e
noncomputable def partsF : CutAddr → List CutAddr := parts_program.choose
theorem partsF_ok (a : Ad i u) : List.Forall₂ Ad (partsF i) u.parts := parts_program.choose_spec.2 _ _ a
@[rcomp] theorem c_partsF : Computable partsF := parts_program.choose_spec.1
attribute [irreducible] partsF

theorem of_ad (i : Name) (h : IsName i x) : ∃ u : CNam, u.ord = x ∧ Ad (toAddr i) u := by
  obtain ⟨u,rfl⟩ := name_ord (name_low i h)
  exact ⟨u,rfl,(PlainMain.isName_iff i).mp h⟩
theorem ad_name (h : Ad i u) : IsName (ofAddr i) u.ord := (isName_of i).mpr h

@[rcomp] theorem c_ofAddr : Computable fun p : CutAddr => ofAddr p := ofAddr_computable
def nameL : List CutAddr → List Name
  | [] => []
  | i::l => ofAddr i::nameL l
theorem c_nameL : Computable fun p : List CutAddr => nameL p := by comp_rec fun p => p.length
theorem nameL_map : ∀ l, nameL l = l.map ofAddr
  | [] => rfl
  | i::l => by rw [nameL,nameL_map l]; rfl

theorem partsKnown : PartsKnown := by
  refine ⟨fun x l => ?_,fun i => nameL (partsF (toAddr i)),?_,fun i x h => ?_⟩
  · obtain ⟨u,rfl⟩ := name_ord l
    exact ⟨_,parts_of u,fun _ h => parts_iff.mp h⟩
  · exact c_nameL.comp (c_partsF.comp toAddr_computable)
  · obtain ⟨u,rfl,a⟩ := of_ad i h
    refine ⟨_,parts_of u,?_⟩
    change List.Forall₂ IsName (nameL _) _
    rw [nameL_map,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
    exact (partsF_ok a).imp fun _ _ h => ad_name h
theorem natSumKnown : NatSumKnown := by
  refine ⟨fun x hx y hy => ?_,fun q => ofAddr (sumL (mrg (partsF (toAddr q.1)) (partsF (toAddr q.2)))),?_,fun i j x y hi hj => ?_⟩
  · obtain ⟨u,rfl⟩ := name_ord hx
    obtain ⟨v,rfl⟩ := name_ord hy
    exact ⟨⟨_,nat_iff.mpr rfl,fun z h => nat_eq h⟩,fun z h => by rw [nat_eq h]; exact ord_low _⟩
  · exact ofAddr_computable.comp (c_sumL.comp (c_mrg.comp ((c_partsF.comp (toAddr_computable.comp .fst)).pair (c_partsF.comp (toAddr_computable.comp .snd)))))
  · obtain ⟨u,rfl,a⟩ := of_ad i hi
    obtain ⟨v,rfl,b⟩ := of_ad j hj
    exact ⟨_,nat_iff.mpr rfl,ad_name (sumL_ok (mrg_ok (partsF_ok a) (partsF_ok b)))⟩

/-! ## From the left -/

noncomputable def upWF (i : CutAddr) : CutAddr := if lt2 (i,omA) = true then omF i else i
noncomputable def upNF (n : ℕ) (i : CutAddr) : CutAddr := if n = 0 then zA else if lt2 (oneA,i) = true then i else mulF (i,n)
noncomputable def upWL : List CutAddr → List CutAddr
  | [] => []
  | i::l => upWF i::upWL l
noncomputable def upNL (n : ℕ) : List CutAddr → List CutAddr
  | [] => []
  | i::l => upNF n i::upNL n l
@[rcomp] theorem c_upWF : Computable fun p : CutAddr => upWF p := by unfold upWF; comp
@[rcomp] theorem c_upNF : Computable fun p : ℕ × CutAddr => upNF p.1 p.2 := by unfold upNF; comp
@[rcomp] theorem c_upWL : Computable fun p : List CutAddr => upWL p := by comp_rec fun p => p.length
@[rcomp] theorem c_upNL : Computable fun p : ℕ × List CutAddr => upNL p.1 p.2 := by comp_rec fun p => p.2.length
theorem upWF_ok (a : Ad i u) : Ad (upWF i) u.upW := by
  unfold upWF upW
  by_cases c : u < omW
  · rw [if_pos ((lt2_nm a omA_ok).mpr c),if_pos c,Ad,ord_mulW]; exact omF_ok a
  · rw [if_neg (fun e => c ((lt2_nm a omA_ok).mp e)),if_neg c]; exact a
theorem one_le (h : u ≠ 0) : (1:CNam) ≤ u := by have := next_le (lt_of_le_of_ne (zero_le' u) h.symm); rwa [zero_add] at this
theorem upNF_ok (n : ℕ) (h : u ≠ 0) (a : Ad i u) : Ad (upNF n i) (u.upN n) := by
  unfold upNF upN
  by_cases z : n = 0
  · rw [if_pos z,if_pos z]; exact zA_ok
  rw [if_neg z,if_neg z]
  by_cases c : u = 1
  · rw [if_neg (fun e => ((lt2_nm oneA_ok a).mp e).ne c.symm),if_pos c]
    have := mulF_ok n a
    rwa [← ord_nsmul,c] at this
  · rw [if_pos ((lt2_nm oneA_ok a).mpr (lt_of_le_of_ne (one_le h) (Ne.symm c))),if_neg c]; exact a
noncomputable def wF (i : CutAddr) : CutAddr := sumL (upWL (partsF i))
noncomputable def nF (n : ℕ) (i : CutAddr) : CutAddr := sumL (upNL n (partsF i))
theorem c_wF : Computable wF := c_sumL.comp (c_upWL.comp c_partsF)
theorem c_nF : Computable fun p : ℕ × CutAddr => nF p.1 p.2 := c_sumL.comp (c_upNL.comp (Computable.fst.pair (c_partsF.comp .snd)))
theorem wF_ok (a : Ad i u) : Ad (wF i) u.wmul := by
  refine sumL_ok ?_
  have := partsF_ok a
  generalize partsF i = l at this
  generalize u.parts = us at this
  induction this with
  | nil => exact .nil
  | cons a _ ih => exact .cons (upWF_ok a) ih
theorem nF_ok (n : ℕ) (a : Ad i u) : Ad (nF n i) (lmulN n u) := by
  refine sumL_ok ?_
  have h := partsF_ok a
  have ne : ∀ p ∈ u.parts, p ≠ 0 := fun p m => ((parts_is u).2 p m).1
  generalize partsF i = l at h
  generalize u.parts = us at h ne
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (upNF_ok n (ne _ List.mem_cons_self) a) (ih fun p m => ne p (List.mem_cons_of_mem _ m))

/-- Two addresses are names of the same ordinal. -/
def eq2 (i j : CutAddr) : Bool := !lt2 (i,j) && !lt2 (j,i)
@[rcomp] theorem c_eq2 : Computable fun p : CutAddr × CutAddr => eq2 p.1 p.2 := by unfold eq2; comp
theorem eq2_iff (a : Ad i u) (b : Ad j v) : eq2 i j = true ↔ u = v := by
  have p := lt2_nm a b
  have q := lt2_nm b a
  simp only [eq2,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,p,q,not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩
/-- A search for quotient and remainder: `g` is the multiplication from the left. -/
theorem quotient_search {α : Type} [Primcodable α] {g : α → CutAddr → CutAddr} (cg : Computable fun p : α × CutAddr => g p.1 p.2) {G : α → CNam → CNam}
    (ok : ∀ a i u, Ad i u → Ad (g a i) (G a u)) {b : α → ℕ → Bool} (cb : Computable fun p : α × ℕ => b p.1 p.2) {e : α → Bool} (ce : Computable e)
    (ex : ∀ a, e a = true → ∀ u : CNam, ∃ q r, u = G a q+r • (1:CNam) ∧ b a r = true) :
    ∃ f : α × CutAddr → CutAddr × ℕ, Computable f ∧ ∀ a i u, e a = true → Ad i u → ∃ q, Ad (f (a,i)).1 q ∧ u = G a q+(f (a,i)).2 • (1:CNam) ∧ b a (f (a,i)).2 = true := by
  have ca : Computable fun p : (α × CutAddr) × (CutAddr × ℕ) => p.1.1 := Computable.fst.comp .fst
  have ck : Computable fun p : (α × CutAddr) × (CutAddr × ℕ) => p.2.1 := Computable.fst.comp .snd
  have cr : Computable fun p : (α × CutAddr) × (CutAddr × ℕ) => p.2.2 := Computable.snd.comp .snd
  obtain ⟨t,ct,te⟩ : ∃ t : (α × CutAddr) × (CutAddr × ℕ) → Bool, Computable t ∧ ∀ a i k r, t ((a,i),(k,r)) = (nm k && (b a r && eq2 i (sumF (g a k,mulF (oneA,r))))) := ⟨_,Primrec.and.to_comp.comp (nm_computable.comp ck) (Primrec.and.to_comp.comp (cb.comp (ca.pair cr))
    (c_eq2.comp ((Computable.snd.comp .fst).pair (c_sumF.comp ((cg.comp (ca.pair ck)).pair (c_mulF.comp ((Computable.const oneA).pair cr))))))),fun _ _ _ _ => rfl⟩
  have key : ∀ {a i u k q r}, Ad i u → Ad k q → (t ((a,i),(k,r)) = true ↔ b a r = true ∧ u = G a q+r • (1:CNam)) := fun {a i u k q r} hi hk => by
    have s : Ad (sumF (g a k,mulF (oneA,r))) (G a q+r • (1:CNam)) := by rw [Ad,ord_add,ord_nsmul]; exact sumF_ok (ok a k q hk) (mulF_ok r oneA_ok)
    rw [te,ad_nm hk,Bool.true_and,Bool.and_eq_true,eq2_iff hi s]
  have hp : Computable fun p : (α × CutAddr) × ℕ => (Encodable.decode (α:=CutAddr × ℕ) p.2).bind fun k => cond (t (p.1,k)) (some k) none :=
    Computable.option_bind (Computable.decode.comp .snd) (Computable.cond (ct.comp ((Computable.fst.comp .fst).pair .snd)) (Computable.option_some.comp .snd) (Computable.const none)).to₂
  have hb : Computable fun p : α × CutAddr => e p.1 && nm p.2 := Primrec.and.to_comp.comp (ce.comp .fst) (nm_computable.comp .snd)
  obtain ⟨f,cf,s⟩ := total_search (p:=fun (p : α × CutAddr) n => (Encodable.decode (α:=CutAddr × ℕ) n).bind fun k => cond (t (p,k)) (some k) none) hp hb (Computable.snd.pair (Computable.const 0)) fun ⟨a,i⟩ h => by
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨u,hu⟩ := nm_ad h2
    obtain ⟨q,r,h3,h4⟩ := ex a h1 u
    refine ⟨Encodable.encode (q.1,r),?_⟩
    rw [Encodable.encodek,Option.bind_some,(key hu q.ord_spec).mpr ⟨h4,h3⟩]; rfl
  refine ⟨f,cf,fun a i u ha hu => ?_⟩
  obtain ⟨n,h⟩ := s (a,i) (by simp [ha,ad_nm hu])
  obtain ⟨k,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases w : t ((a,i),k) with
  | false => rw [w] at h; cases h
  | true =>
    rw [w] at h
    rw [← Option.some.inj h]
    obtain ⟨q,hq⟩ := nm_ad (Bool.and_eq_true_iff.mp ((te a i k.1 k.2).symm.trans w)).1
    obtain ⟨h1,h2⟩ := (key (k:=k.1) (r:=k.2) hu hq).mp w
    exact ⟨q,hq,h2,h1⟩

attribute [irreducible] eq2 wF nF
theorem leftKnown : LeftKnown := by
  refine ⟨⟨fun i => ofAddr (wF (toAddr i)),ofAddr_computable.comp (c_wF.comp toAddr_computable),fun i x h => ?_⟩,
    ⟨fun q => ofAddr (nF q.2 (toAddr q.1)),ofAddr_computable.comp (c_nF.comp (Computable.snd.pair (toAddr_computable.comp .fst))),fun i n x h => ?_⟩,?_,?_⟩
  · obtain ⟨u,rfl,a⟩ := of_ad i h
    rw [← ord_wmul]; exact ad_name (wF_ok a)
  · obtain ⟨u,rfl,a⟩ := of_ad i h
    rw [← ord_lmulN]; exact ad_name (nF_ok n a)
  · obtain ⟨f,c,s⟩ := quotient_search (α:=Unit) (g:=fun _ => wF) (c_wF.comp .snd) (G:=fun _ => wmul) (fun _ _ _ a => wF_ok a) (b:=fun _ _ => true) (Computable.const true)
      (e:=fun _ => true) (Computable.const true) fun _ _ u => ⟨u.divW,u.modW,(divW_add u).symm,rfl⟩
    have cf : Computable fun i : Name => f ((),toAddr i) := c.comp ((Computable.const ()).pair toAddr_computable)
    refine ⟨fun i => (ofAddr (f ((),toAddr i)).1,(f ((),toAddr i)).2),(ofAddr_computable.comp (Computable.fst.comp cf)).pair (Computable.snd.comp cf),fun i x h => ?_⟩
    obtain ⟨u,rfl,a⟩ := of_ad i h
    obtain ⟨q,h1,h2,_⟩ := s () _ u rfl a
    refine ⟨q.ord,ad_name h1,?_⟩
    have := congrArg CNam.ord h2
    rwa [ord_add,ord_wmul,ord_nat] at this
  · obtain ⟨f,c,s⟩ := quotient_search (α:=ℕ) (g:=fun n => nF n) c_nF (G:=fun n => lmulN n) (fun n _ _ a => nF_ok n a) (b:=fun n r => decide (r < n))
      ((Primrec.nat_lt.decide.comp Primrec.snd Primrec.fst).to_comp) (e:=fun n => decide (0 < n)) ((Primrec.nat_lt.decide.comp (Primrec.const 0) Primrec.id).to_comp) fun n h u => by
        have h : n ≠ 0 := (of_decide_eq_true h).ne'
        exact ⟨divN n u,modN n u,(divN_add h u).symm,decide_eq_true (modN_lt h u)⟩
    have cf : Computable fun q : Name × ℕ => f (q.2,toAddr q.1) := c.comp (Computable.snd.pair (toAddr_computable.comp .fst))
    refine ⟨fun q => (ofAddr (f (q.2,toAddr q.1)).1,(f (q.2,toAddr q.1)).2),(ofAddr_computable.comp (Computable.fst.comp cf)).pair (Computable.snd.comp cf),fun i n x h pos => ?_⟩
    obtain ⟨u,rfl,a⟩ := of_ad i h
    obtain ⟨q,h1,h2,h3⟩ := s n _ u (decide_eq_true pos) a
    refine ⟨q.ord,ad_name h1,?_,of_decide_eq_true h3⟩
    have := congrArg CNam.ord h2
    rwa [ord_add,ord_lmulN,ord_nat] at this

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainCount
