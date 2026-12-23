import LogicUnity.CrossRepo.RoadCrossRootPlainRunJoint
import LogicUnity.CrossRepo.RoadCrossRootPlainRunNamesProof
import LogicUnity.CrossRepo.RoadCrossRootPlainArithProof
import LogicUnity.CrossRepo.RoadCrossRootOpsPlace

/-! # The joint class as a whole: proofs

`ordZ_eq`: the class is `OrdZ` of the library. `rankZ_iff`: its ranks are `RankIn`. `terms_parts`: the exponents of a normal term are those of the parts. `jointResults` proves all statements of
`RoadCrossRootPlainRunJoint`. -/
set_option maxRecDepth 4000
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainJoint

open PlainMain PlainArith PlainCount
open PlainMore hiding cand
open LogicUnity.CrossRepo.RoadCrossRoot.Main (ordZ_search_ends ordZ_search_yes ordZ_search_no)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor_domain noteFor_sound)
open LogicUnity.TrackA
open LogicUnity.TrackA.Raw (Pat HasRankRaw hasRankRaw_unique)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide (back back_spec termW termW_spec)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
open Alexander313.Carlson (coreBound)
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}
private abbrev Zl := Calc.Gen.OrdZ
variable {P Q R : Tape} {x y : O}

theorem ordZ_eq : PlainJoint.OrdZ = Zl := by unfold PlainJoint.OrdZ; rw [recBlock_eq]; exact funext fun _ => propext joint_iff
theorem z_iff : PlainJoint.OrdZ P ↔ Zl P := by rw [ordZ_eq]
theorem z_rank (p : Zl P) : PlainRank P x ↔ HasRankRaw P x := PlainMain.rank_iff p.valid
theorem rankZ_iff : RankZ x ↔ RankIn x := exists_congr fun P => by rw [z_iff]; exact and_congr_right fun p => z_rank p
theorem rankRec_iff : RankRec x ↔ ∃ D : Gen.Desc, D.Ok ∧ Att D ∧ D.rank = x := by
  rw [← class_ranks]
  exact exists_congr fun P => by rw [← recTape_iff]; exact and_congr_right fun h => rec_rank h
theorem occurs_iff : Occurs x ↔ Dig x := by
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨d,n,h,rfl⟩
    obtain ⟨D,a,b,rfl⟩ := rankRec_iff.mp h
    exact ⟨D,a,b,n,rfl⟩
  · rintro ⟨D,a,b,n,rfl⟩
    exact ⟨_,n,rankRec_iff.mpr ⟨D,a,b,rfl⟩,rfl⟩

/-! ## The parts and the exponents -/

theorem rank_pow (D : Ix) : (ω:O)^(vl (.ep D .z)) = vl (.ep D .z) := by rw [vl_atom]; exact D.d.rank_eps
theorem vl_pw (e r : Te Ix) : vl (.pw e r) = ω^vl e+vl r := rfl
theorem part_small {l : List O} {a z : O} (h : Parts l z) (b : z < ω^(a+1)) : ∀ q ∈ l, q ≤ ω^a := fun q m => by
  obtain ⟨f,rfl⟩ := h.2.1 q m
  have := ((mem_le_sum m).trans h.2.2.le).trans_lt b
  exact (opow_le_opow_iff_right one_lt_omega0).mpr (Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp this))
theorem parts_cons {l : List O} {a z : O} (h : Parts l z) (b : z < ω^(a+1)) : Parts (ω^a::l) (ω^a+z) :=
  ⟨List.pairwise_cons.mpr ⟨part_small h b,h.1⟩,fun p m => by
    rcases List.mem_cons.mp m with rfl|m
    exacts [⟨a,rfl⟩,h.2.1 p m],by rw [List.sum_cons,h.2.2]⟩
/-- **The powers of a normal term are the parts of its value.** -/
theorem terms_parts : ∀ {t : Te Ix}, Nz t → Parts ((exps t).map fun e => ω^vl e) (vl t)
  | .z, _ => ⟨List.Pairwise.nil,fun _ h => (List.not_mem_nil h).elim,rfl⟩
  | .pw e r, h => by rw [exps,List.map_cons,vl_pw]; exact parts_cons (terms_parts h.2.1) h.2.2.1
  | .ep D r, h => by
    have b : vl r < ω^(vl (.ep D .z)+1) := by rw [vl_atom,← D.rank_eq]; exact h.2
    have := parts_cons (terms_parts h.1) b
    rw [exps,List.map_cons]
    convert this using 1
    rw [rank_pow,vl_atom,vl_ep]
theorem unique_parts {l m : List O} (hx : x < H) (a : Parts l x) (b : Parts m x) : l = m := (partsKnown.1 x hx).unique a b
theorem rank_low (h : RankIn x) : x < H := by
  obtain ⟨P,p,r⟩ := h
  exact (ranksAll x).1.mp ⟨P,ordK_eq ▸ p.toK,(z_rank p).mpr r⟩
theorem pow_inj {a b : O} (h : (ω:O)^a = ω^b) : a = b := (opow_right_inj one_lt_omega0).mp h
/-- A condition on the exponents of the term is one on the parts. -/
theorem exps_parts {t : Te Ix} (n : Nz t) (l : vl t < H) (F : O → Prop) : (∀ e ∈ exps t, F (vl e)) ↔ ∃ m, Parts m (vl t) ∧ ∀ p ∈ m, ∃ e : O, p = ω^e ∧ F e := by
  constructor
  · intro h
    refine ⟨_,terms_parts n,fun p m => ?_⟩
    obtain ⟨e,m',rfl⟩ := List.mem_map.mp m
    exact ⟨_,rfl,h e m'⟩
  · rintro ⟨m,a,h⟩ e he
    rw [unique_parts l a (terms_parts n)] at h
    obtain ⟨f,k,g⟩ := h _ (List.mem_map_of_mem he)
    rwa [pow_inj k]
theorem sum_in {x y : O} (h : RankIn x) (k : RankIn y) : RankIn (x+y) := by
  obtain ⟨P,p,hx⟩ := h
  obtain ⟨Q,q,hy⟩ := k
  exact ⟨_,plusZ_in p q,(plusZ_rank p q hx hy).2⟩

theorem core_low : powerLimit < (coreBound : O) := by
  have h : ε_ (coreBound : O) = coreBound := Calc.expr_fixed .seed
  rw [← h]; exact BOPath.Above.Product.epsilon_jump.normal.strictMono limit_core
theorem jointRanks : JointRanks := by
  have big : powerLimit ≤ C := by rw [C_eq]; exact core_low.le
  have c : RankIn C := by
    rw [C_eq]; exact ⟨_,.base factor_tree,BOPath.Above.Product.factor_block.rank⟩
  refine ⟨fun x => ?_,rankZ_iff.mpr c,fun h => square_out c big (rankZ_iff.mp h)⟩
  rw [rankZ_iff]
  constructor
  · intro h
    have l := rank_low h
    obtain ⟨t,n,i,rfl⟩ := rankIn_term.mp h
    exact (exps_parts n l Occurs).mp fun e m => occurs_iff.mpr (inz_exps.mp i e m)
  · rintro ⟨l,⟨a,b,rfl⟩,h⟩
    clear a b
    induction l with
    | nil => rw [List.sum_nil]; exact rankIn_low (epsilon_pos _)
    | cons p l ih =>
      obtain ⟨e,rfl,o⟩ := h p List.mem_cons_self
      rw [List.sum_cons]
      exact sum_in (rankIn_dig (occurs_iff.mp o)) (ih fun q m => h q (List.mem_cons_of_mem _ m))

theorem jointArith : JointArith := by
  refine ⟨fun x y h k => rankZ_iff.mpr (sum_in (rankZ_iff.mp h) (rankZ_iff.mp k)),fun x y h k => ?_,fun x y h k => rankZ_iff.mpr (pow_rank_low h k),fun x y h l => ?_⟩
  · have ly := rank_low (rankZ_iff.mp k)
    obtain ⟨P,p,hx⟩ := rankZ_iff.mp h
    obtain ⟨Q,q,hy⟩ := rankZ_iff.mp k
    rw [rankZ_iff,mul_rank_iff p q hx hy]
    obtain ⟨n,_,r⟩ := termZ_spec p
    obtain ⟨n',_,r'⟩ := termZ_spec q
    obtain rfl := hasRankRaw_unique hx r
    obtain rfl := hasRankRaw_unique hy r'
    by_cases z : vl (termZ P p) = 0
    · exact iff_of_true (.inl (z ▸ epsilon_pos _)) (.inl (z ▸ epsilon_pos _))
    obtain ⟨_,a,b⟩ := Te.lead_spec n (pos_iff_ne_zero.mpr z)
    have e : Ordinal.log ω (vl (termZ P p)) = vl (Te.lead (termZ P p)) := (log_eq_iff one_lt_omega0 z _).mpr ⟨a,b⟩
    rw [e]
    exact or_congr Iff.rfl (exps_parts n' ly fun e => e < ω ∨ vl (Te.lead (termZ P p))+e = e)
  · rw [rankZ_iff,pow_rank_big (rankZ_iff.mp h) l,rankRec_iff]
    refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_,?_⟩)
    · rintro ⟨D,a,b,rfl,c⟩; exact ⟨⟨D,a,b,rfl⟩,c⟩
    · rintro ⟨⟨D,a,b,rfl⟩,c⟩; exact ⟨D,a,b,rfl,c⟩

/-! ## The place of the class, the test -/

theorem z_to_p (p : PlainJoint.OrdZ P) : PlainMain.OrdP P := ordP_eq ▸ (z_iff.mp p).toP
theorem z_to_k (p : PlainJoint.OrdZ P) : PlainMain.OrdK P := ordK_eq ▸ (z_iff.mp p).toK
theorem z_to_w (p : Zl P) : Wide.OrdW P := Wide.ordP_ordW p.toP
theorem two_in : Zl two := start_in
theorem jointPlace : JointPlace := by
  obtain ⟨_,_,_,_,_,⟨A,a,a'⟩,⟨B,b,b'⟩,_⟩ := classMap
  refine ⟨fun P h => ?_,fun P h => ⟨z_to_p h,z_to_k h⟩,⟨two,z_iff.mpr two_in,?_⟩,⟨A,a,fun h => a' (z_to_k h)⟩,⟨B,b,fun h => b' (classMap.1 B (z_to_p h))⟩⟩
  · obtain ⟨U,h,rfl⟩ := h
    exact .recursive h
  · rintro ⟨U,_,e⟩
    have := congrArg List.length e
    simp [stem,two] at this
theorem jointPieces : JointPieces := by
  constructor
  · intro P v h
    have c := (without5_iff v).mp h
    obtain ⟨n,e⟩ := Option.isSome_iff_exists.mp ((noteFor_domain P).mpr ⟨valid_iff.mp v,c⟩)
    exact ⟨n.repr,note_lt n,(PlainMain.rank_iff (valid_iff.mp v)).mpr (noteFor_sound e).2.2⟩
  · intro U x h
    have a := assembled_iff.mp h
    have p : Zl (stem ++ U) := z_iff.mp (.assembled h)
    refine ⟨valid_iff.mpr p.valid,(z_rank p).mpr ?_,a.bound⟩
    rw [stem_eq]; exact a.block.rank

/-- The search for the class, as a computable function. -/
def yesZ (q : ℕ × Tape) : Option Bool := (askF q.1 q.2).map Option.isSome
theorem yesZ_computable : Computable yesZ := Computable.option_map (c_Calc_Gen_askF) (Primrec.option_isSome.to_comp.comp .snd).to₂
theorem jointTested : JointTested := by
  unfold JointTested
  rw [ordZ_eq]
  obtain ⟨_,_,_,⟨A,a,a'⟩,_⟩ := jointPlace
  refine tested_of ⟨fun P => Nat.rfindOpt fun k => yesZ (k,P),Partrec.rfindOpt (yesZ_computable.comp (Computable.snd.pair .fst)).to₂,fun P v r => ?_,fun P b h => ?_⟩
    ⟨two,two_in,Wide.OrdW.toA (z_to_w two_in)⟩ ⟨A,Wide.OrdC.toA (ordP_eq ▸ a : Gen.OrdP A).toC,fun h => a' (z_iff.mpr h)⟩
  · obtain ⟨N,h⟩ := ordZ_search_ends v r
    obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp (h N le_rfl)
    exact Nat.rfindOpt_dom.mpr ⟨N,t.isSome,by simp [yesZ,e]⟩
  · obtain ⟨k,h⟩ := Nat.rfindOpt_spec h
    obtain ⟨t,e,rfl⟩ := Option.map_eq_some_iff.mp h
    cases t with
    | none => exact iff_of_false (by simp) (ordZ_search_no e)
    | some t => exact iff_of_true rfl (ordZ_search_yes e).1

/-! ## Canonical tapes and the operations -/

theorem yesZ_ex (p : Zl P) : ∃ k, yesZ (k,P) = some true := by
  obtain ⟨N,h⟩ := ordZ_search_ends p.valid ⟨_,(termZ_spec p).2.2⟩
  obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp (h N le_rfl)
  cases t with
  | none => exact absurd p (ordZ_search_no e)
  | some t => exact ⟨N,by simp [yesZ,e]⟩
theorem yesZ_in {k : ℕ} (h : yesZ (k,P) = some true) : Zl P := by
  obtain ⟨t,e,s⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨t,rfl⟩ := Option.isSome_iff_exists.mp s
  exact (ordZ_search_yes e).1
/-- P itself, if it is in the class. -/
def keepZ (P : Tape) : Part Tape := Nat.rfindOpt fun k => if yesZ (k,P) = some true then some P else none
theorem ifZ_computable {α : Type} [Primcodable α] {f : α → ℕ × Tape} (hf : Computable f) {g : α → Option Tape} (hg : Computable g) :
    Computable fun a => if yesZ (f a) = some true then g a else none := by
  have t : Computable fun a => decide (yesZ (f a) = some true) := (Primrec.eq.decide.comp Primrec.id (Primrec.const (some true))).to_comp.comp (yesZ_computable.comp hf)
  exact (Computable.cond t hg (Computable.const none)).of_eq fun a => by by_cases h : yesZ (f a) = some true <;> simp [h]
theorem keepZ_partrec : Partrec keepZ := Partrec.rfindOpt (ifZ_computable (α:=Tape × ℕ) (Computable.snd.pair .fst) (Computable.option_some.comp .fst)).to₂
theorem keepZ_iff : R ∈ keepZ P ↔ Zl P ∧ R = P := by
  have go : ∀ {R}, R ∈ keepZ P → Zl P ∧ R = P := fun h => by
    obtain ⟨k,e⟩ := Nat.rfindOpt_spec h
    split at e
    · next h => exact ⟨yesZ_in h,(Option.some.inj e).symm⟩
    · cases e
  refine ⟨go,fun ⟨p,e⟩ => ?_⟩
  obtain ⟨k,h⟩ := yesZ_ex p
  have d : (keepZ P).Dom := Nat.rfindOpt_dom.mpr ⟨k,P,by show (if _ then _ else _) = _; rw [if_pos h]⟩
  obtain ⟨S,hS⟩ := Part.dom_iff_mem.mp d
  rw [e]; rwa [(go hS).2] at hS
/-- A tape of the class with the term t. -/
def candZ (q : Wide.Tm × ℕ) : Option Tape := (Encodable.decode (α:=ℕ × ℕ) q.2).bind fun r => (cand (q.1,r.1)).bind fun P => if yesZ (r.2,P) = some true then some P else none
theorem candZ_computable : Computable candZ := by
  have a : Computable fun p : ((Wide.Tm × ℕ) × (ℕ × ℕ)) × Tape => if yesZ (p.1.2.2,p.2) = some true then some p.2 else none :=
    ifZ_computable ((Computable.snd.comp (Computable.snd.comp .fst)).pair .snd) (Computable.option_some.comp .snd)
  have b : Computable fun p : (Wide.Tm × ℕ) × (ℕ × ℕ) => cand (p.1.1,p.2.1) := cand_computable.comp ((Computable.fst.comp .fst).pair (Computable.fst.comp .snd))
  exact Computable.option_bind (Computable.decode.comp .snd) (Computable.option_bind b a.to₂).to₂
def tapeOfZ (t : Wide.Tm) : Part Tape := Nat.rfindOpt fun n => candZ (t,n)
theorem tapeOfZ_partrec : Partrec tapeOfZ := Partrec.rfindOpt (f:=fun t n => candZ (t,n)) candZ_computable
theorem cand_spec {t : Wide.Tm} {n : ℕ} (e : cand (t,n) = some P) : ∃ p : Wide.OrdW P, t = back (termW P p) := by
  obtain ⟨⟨R,k⟩,_,e⟩ := Option.bind_eq_some_iff.mp e
  dsimp only at e
  split at e
  · next v => obtain rfl := Option.some.inj e; exact valG_iff v
  · cases e
theorem cand_ex (p : Wide.OrdW P) : ∃ n, cand (back (termW P p),n) = some P := by
  obtain ⟨n,h⟩ := valG_some p
  exact ⟨Encodable.encode (P,n),by unfold cand; rw [Encodable.encodek,Option.bind_some]; exact if_pos h⟩
theorem tapeOfZ_spec {t : Wide.Tm} (h : R ∈ tapeOfZ t) : Zl R ∧ ∃ p : Wide.OrdW R, t = back (termW R p) := by
  obtain ⟨n,e⟩ := Nat.rfindOpt_spec h
  obtain ⟨⟨a,b⟩,_,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨S,c,e⟩ := Option.bind_eq_some_iff.mp e
  dsimp only at e
  split at e
  · next v => obtain rfl := Option.some.inj e; exact ⟨yesZ_in v,cand_spec c⟩
  · cases e
theorem tapeOfZ_dom (z : Zl R) (p : Wide.OrdW R) : (tapeOfZ (back (termW R p))).Dom := by
  obtain ⟨n,h⟩ := cand_ex p
  obtain ⟨k,e⟩ := yesZ_ex z
  exact Nat.rfindOpt_dom.mpr ⟨Encodable.encode (n,k),R,by unfold candZ; rw [Encodable.encodek,Option.bind_some,h,Option.bind_some]; exact if_pos e⟩
attribute [irreducible] keepZ tapeOfZ

/-- The term of the rank. -/
theorem back_rank (p : Wide.OrdW P) : HasRankRaw P (back (termW P p)).val := by rw [(back_spec (termW_spec p).nf).2]; exact (termW_spec p).rank
theorem back_iff (p : Wide.OrdW P) (q : Wide.OrdW Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) : back (termW P p) = back (termW Q q) ↔ x = y := by
  rw [hasRankRaw_unique hx (back_rank p),hasRankRaw_unique hy (back_rank q)]
  exact ⟨fun h => by rw [h],fun h => Wide.Tm.inj _ _ (back_spec (termW_spec p).nf).1 (back_spec (termW_spec q).nf).1 h⟩

theorem jointCanon : JointCanon := by
  refine ⟨fun P => (keepZ P).bind fun P => (tmOf P).bind tapeOfZ,?_,?_⟩
  · have a : Partrec fun P : Tape => (tmOf P).bind tapeOfZ := tmOf_partrec.bind (tapeOfZ_partrec.comp Computable.snd).to₂
    exact keepZ_partrec.bind (a.comp Computable.snd).to₂
  have spec : ∀ {P R}, R ∈ ((keepZ P).bind fun P => (tmOf P).bind tapeOfZ) → Zl P ∧ Zl R ∧ ∃ (p : Wide.OrdW P) (r : Wide.OrdW R), back (termW P p) = back (termW R r) ∧ R ∈ tapeOfZ (back (termW P p)) := by
    intro P R h
    obtain ⟨P',a,h1⟩ := Part.mem_bind_iff.mp h
    obtain ⟨z,e⟩ := keepZ_iff.mp a
    rw [e] at h1
    obtain ⟨t,b,h2⟩ := Part.mem_bind_iff.mp h1
    obtain ⟨p,e⟩ := tmOf_spec b
    rw [e] at h2
    obtain ⟨zr,r,e⟩ := tapeOfZ_spec h2
    exact ⟨z,zr,p,r,e,h2⟩
  refine ⟨fun P => ⟨fun h => ?_,fun h => ?_⟩,fun P R h => ?_,fun P Q R hR S hS => ?_⟩
  · obtain ⟨R,h⟩ := Part.dom_iff_mem.mp h
    exact z_iff.mpr (spec h).1
  · have z := z_iff.mp h
    obtain ⟨t,ht⟩ := Part.dom_iff_mem.mp (tmOf_dom (z_to_w z))
    obtain ⟨p,rfl⟩ := tmOf_spec ht
    obtain ⟨R,hR⟩ := Part.dom_iff_mem.mp (tapeOfZ_dom z p)
    exact Part.dom_iff_mem.mpr ⟨R,Part.mem_bind (keepZ_iff.mpr ⟨z,rfl⟩) (Part.mem_bind ht hR)⟩
  · obtain ⟨z,zr,p,r,e,_⟩ := spec h
    exact ⟨z_iff.mpr zr,_,(z_rank z).mpr (back_rank p),(z_rank zr).mpr (e ▸ back_rank r)⟩
  · obtain ⟨z,zr,p,r,e,m⟩ := spec hR
    obtain ⟨z',zs,q,s,e',m'⟩ := spec hS
    constructor
    · rintro rfl
      exact ⟨_,(z_rank z).mpr (back_rank p),(z_rank z').mpr (by rw [e.trans e'.symm]; exact back_rank q)⟩
    · rintro ⟨x,hx,hy⟩
      rw [(back_iff p q ((z_rank z).mp hx) ((z_rank z').mp hy)).mpr rfl] at m
      exact Part.mem_unique m m'

/-- The operation on terms, between tapes of the class. -/
def runZ (f : Wide.Tm → Wide.Tm → Wide.Tm) (q : Tape × Tape) : Part Tape :=
  (keepZ q.1).bind fun P => (keepZ q.2).bind fun Q => (tmOf P).bind fun a => (tmOf Q).bind fun b => tapeOfZ (f a b)
theorem run2 {f : Wide.Tm → Wide.Tm → Wide.Tm} (hf : Computable fun p : Wide.Tm × Wide.Tm => f p.1 p.2) :
    Partrec fun r : (Tape × Tape) × Wide.Tm => (tmOf r.1.2).bind fun b => tapeOfZ (f r.2 b) := by
  have u1 : Computable fun r : ((Tape × Tape) × Wide.Tm) × Wide.Tm => r.1.2 := Computable.comp (f:=fun p : (Tape × Tape) × Wide.Tm => p.2) (g:=fun r : ((Tape × Tape) × Wide.Tm) × Wide.Tm => r.1) Computable.snd Computable.fst
  have u : Computable fun r : ((Tape × Tape) × Wide.Tm) × Wide.Tm => ((r.1.2,r.2) : Wide.Tm × Wide.Tm) := u1.pair Computable.snd
  have w : Computable fun r : ((Tape × Tape) × Wide.Tm) × Wide.Tm => f r.1.2 r.2 := Computable.comp (f:=fun p : Wide.Tm × Wide.Tm => f p.1 p.2) (g:=fun r : ((Tape × Tape) × Wide.Tm) × Wide.Tm => ((r.1.2,r.2) : Wide.Tm × Wide.Tm)) hf u
  have a : Partrec fun r : ((Tape × Tape) × Wide.Tm) × Wide.Tm => tapeOfZ (f r.1.2 r.2) := Partrec.comp (f:=tapeOfZ) (g:=fun r : ((Tape × Tape) × Wide.Tm) × Wide.Tm => f r.1.2 r.2) tapeOfZ_partrec w
  have c : Computable fun r : (Tape × Tape) × Wide.Tm => r.1.2 := Computable.comp (f:=fun p : Tape × Tape => p.2) (g:=fun r : (Tape × Tape) × Wide.Tm => r.1) Computable.snd Computable.fst
  have b : Partrec fun r : (Tape × Tape) × Wide.Tm => tmOf r.1.2 := Partrec.comp (f:=tmOf) (g:=fun r : (Tape × Tape) × Wide.Tm => r.1.2) tmOf_partrec c
  exact b.bind a.to₂
def run3 (f : Wide.Tm → Wide.Tm → Wide.Tm) (r : Tape × Tape) : Part Tape := (tmOf r.1).bind fun a => (tmOf r.2).bind fun b => tapeOfZ (f a b)
theorem run3_partrec {f : Wide.Tm → Wide.Tm → Wide.Tm} (hf : Computable fun p : Wide.Tm × Wide.Tm => f p.1 p.2) : Partrec (run3 f) := by
  have b : Partrec fun r : Tape × Tape => tmOf r.1 := tmOf_partrec.comp .fst
  exact b.bind (run2 hf).to₂
theorem run4 {g : Tape × Tape → Part Tape} (hg : Partrec g) : Partrec fun q : Tape × Tape => (keepZ q.1).bind fun P => (keepZ q.2).bind fun Q => g (P,Q) := by
  have v : Computable fun r : ((Tape × Tape) × Tape) × Tape => ((r.1.2,r.2) : Tape × Tape) := (Computable.snd.comp .fst).pair .snd
  have a : Partrec fun r : ((Tape × Tape) × Tape) × Tape => g (r.1.2,r.2) := Partrec.comp (f:=g) hg v
  have c : Computable fun r : (Tape × Tape) × Tape => r.1.2 := Computable.snd.comp .fst
  have b : Partrec fun r : (Tape × Tape) × Tape => keepZ r.1.2 := Partrec.comp (f:=keepZ) (g:=fun r : (Tape × Tape) × Tape => r.1.2) keepZ_partrec c
  have d : Partrec fun r : (Tape × Tape) × Tape => (keepZ r.1.2).bind fun Q => g (r.2,Q) := b.bind a.to₂
  have b0 : Partrec fun r : Tape × Tape => keepZ r.1 := keepZ_partrec.comp .fst
  exact b0.bind d.to₂
theorem runZ_partrec {f : Wide.Tm → Wide.Tm → Wide.Tm} (hf : Computable fun p : Wide.Tm × Wide.Tm => f p.1 p.2) : Partrec (runZ f) := run4 (run3_partrec hf)
theorem runZ_iff {f : Wide.Tm → Wide.Tm → Wide.Tm} : R ∈ runZ f (P,Q) ↔ Zl P ∧ Zl Q ∧ ∃ a ∈ tmOf P, ∃ b ∈ tmOf Q, R ∈ tapeOfZ (f a b) := by
  constructor
  · intro h
    obtain ⟨P',a,h1⟩ := Part.mem_bind_iff.mp h
    obtain ⟨z,e⟩ := keepZ_iff.mp a
    rw [e] at h1
    obtain ⟨Q',a',h2⟩ := Part.mem_bind_iff.mp h1
    obtain ⟨z',e'⟩ := keepZ_iff.mp a'
    rw [e'] at h2
    obtain ⟨a,ha,h3⟩ := Part.mem_bind_iff.mp h2
    obtain ⟨b,hb,h4⟩ := Part.mem_bind_iff.mp h3
    exact ⟨z,z',a,ha,b,hb,h4⟩
  · rintro ⟨z,z',a,ha,b,hb,h⟩
    exact Part.mem_bind (keepZ_iff.mpr ⟨z,rfl⟩) (Part.mem_bind (keepZ_iff.mpr ⟨z',rfl⟩) (Part.mem_bind ha (Part.mem_bind hb h)))
attribute [irreducible] runZ

theorem inside {op : O → O → O} {f : Wide.Tm → Wide.Tm → Wide.Tm} (hf : Computable fun p : Wide.Tm × Wide.Tm => f p.1 p.2)
    (spec : ∀ {a b : Wide.Tm}, a.Nf → b.Nf → (f a b).Nf ∧ (f a b).val = op a.val b.val) : InsideZ op := by
  have out : ∀ {P Q R}, R ∈ runZ f (P,Q) → Zl P ∧ Zl Q ∧ Zl R ∧ ∃ (p : Wide.OrdW P) (q : Wide.OrdW Q) (r : Wide.OrdW R), f (back (termW P p)) (back (termW Q q)) = back (termW R r) := by
    intro P Q R h
    obtain ⟨z,z',a,ha,b,hb,h⟩ := runZ_iff.mp h
    obtain ⟨p,rfl⟩ := tmOf_spec ha
    obtain ⟨q,rfl⟩ := tmOf_spec hb
    obtain ⟨zr,r,e⟩ := tapeOfZ_spec h
    exact ⟨z,z',zr,p,q,r,e⟩
  have val : ∀ {P Q} (p : Wide.OrdW P) (q : Wide.OrdW Q), (f (back (termW P p)) (back (termW Q q))).Nf ∧
      (f (back (termW P p)) (back (termW Q q))).val = op (back (termW P p)).val (back (termW Q q)).val := fun p q =>
    spec (back_spec (termW_spec p).nf).1 (back_spec (termW_spec q).nf).1
  refine ⟨runZ f,runZ_partrec hf,fun P Q x y hP hQ hx hy => ?_,fun P Q R h => ?_⟩
  · have z := z_iff.mp hP
    have z' := z_iff.mp hQ
    have hx := (z_rank z).mp hx
    have hy := (z_rank z').mp hy
    constructor
    · intro h
      obtain ⟨R,h⟩ := Part.dom_iff_mem.mp h
      obtain ⟨_,_,zr,p,q,r,e⟩ := out h
      refine ⟨R,z_iff.mpr zr,(z_rank zr).mpr ?_⟩
      rw [hasRankRaw_unique hx (back_rank p),hasRankRaw_unique hy (back_rank q),← (val p q).2,e]; exact back_rank r
    · rintro ⟨R,hR,h⟩
      have zr := z_iff.mp hR
      have h := (z_rank zr).mp h
      obtain ⟨a,ha⟩ := Part.dom_iff_mem.mp (tmOf_dom (z_to_w z))
      obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp (tmOf_dom (z_to_w z'))
      obtain ⟨p,rfl⟩ := tmOf_spec ha
      obtain ⟨q,rfl⟩ := tmOf_spec hb
      have r := z_to_w zr
      have e : f (back (termW P p)) (back (termW Q q)) = back (termW R r) := Wide.Tm.inj _ _ (val p q).1 (back_spec (termW_spec r).nf).1 (by
        rw [(val p q).2,← hasRankRaw_unique hx (back_rank p),← hasRankRaw_unique hy (back_rank q)]; exact hasRankRaw_unique h (back_rank r))
      obtain ⟨S,hS⟩ := Part.dom_iff_mem.mp (tapeOfZ_dom zr r)
      exact Part.dom_iff_mem.mpr ⟨S,runZ_iff.mpr ⟨z,z',_,ha,_,hb,by rw [e]; exact hS⟩⟩
  · obtain ⟨z,z',zr,p,q,r,e⟩ := out h
    refine ⟨z_iff.mpr z,z_iff.mpr z',z_iff.mpr zr,_,_,(z_rank z).mpr (back_rank p),(z_rank z').mpr (back_rank q),(z_rank zr).mpr ?_⟩
    rw [← (val p q).2,e]; exact back_rank r
theorem jointPrograms : JointPrograms := ⟨inside Comp.c_Calc_Gen_Wide_add Wide.add_spec,inside c_mulT mulT_spec,inside c_opowT opowT_spec⟩

/-- **All statements of `RoadCrossRootPlainRunJoint`.** -/
theorem jointResults : JointResults := ⟨⟨jointPlace,jointPieces⟩,⟨jointRanks,jointTested,jointCanon⟩,jointPrograms,jointArith⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainJoint
