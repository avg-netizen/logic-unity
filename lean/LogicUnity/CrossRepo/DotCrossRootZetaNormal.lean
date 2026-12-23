import LogicUnity.CrossRepo.DotCrossRootZetaNames
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootZetaNormal
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose
open DotCrossRootIterEpsLibrary DotCrossRootIterEpsCompile
open DotCrossRootZetaNames DotCrossRootZetaPower
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- Finite terms in hereditary Cantor normal form with epsilon atoms
whose indices are themselves expressed in the very same grammar. -/
inductive Term where
  | zero
  | pow (exponent rest : Term)
  | eps (index rest : Term)
deriving DecidableEq, Repr
open Term

noncomputable def val : Term→O
  | Term.zero => 0
  | Term.pow e r => ω^val e+val r
  | Term.eps f r => ε_ (val f)+val r

theorem val_lt : ∀ t,val t<zeta
  | Term.zero => by rw [val]; exact (epsilon_pos 0).trans (a_lt_zeta 1)
  | Term.pow e r => zeta_add (zeta_pow (val_lt e)) (val_lt r)
  | Term.eps f r => zeta_add (zeta_eps (val_lt f)) (val_lt r)

/-- Normality includes the exclusion of the duplicate fixed-point
representation ω^ε = ε. Repeated head factors are written as a right
associated chain, not as a separate numeric coefficient field. -/
def Nf : Term→Prop
  | Term.zero => True
  | Term.pow e r => Nf e ∧ Nf r ∧ (ω:O)^val e≠val e ∧ val r<(ω:O)^val e*ω
  | Term.eps f r => Nf f ∧ Nf r ∧ val r<ε_ (val f)*ω

def emit : Term→GN
  | Term.zero => zeroG
  | Term.pow e r => addG (omegaG (emit e)) (emit r)
  | Term.eps f r => addG (epsG (emit f)) (emit r)

theorem emit_rank : ∀ t,rank (emit t)=val t
  | Term.zero => zeroG_rank
  | Term.pow e r => by rw [emit,val,addG_rank,omegaG_rank,emit_rank e,emit_rank r]
  | Term.eps f r => by rw [emit,val,addG_rank,epsG_rank,emit_rank f,emit_rank r]

/-- Canonical leading digit on an actual name, plus deletion of one
copy of it. The proof records the strict descent of the deletion. -/
structure Split (i : GN) where
  head : GN
  rest : GN
  principal : ∃ e : O,rank head=ω^e
  sum : rank head+rank rest=rank i
  tail_lt : rank rest<rank i
  head_le : rank head≤rank i
  room : rank rest<rank head*ω

theorem peel_rank {c y : O} {k : ℕ} (kpos : 0<k) :
    c+c*((k-1:ℕ):O)+y=c*(k:O)+y := by
  calc
    _ = c*(1+((k-1:ℕ):O))+y := by rw [mul_add,mul_one]
    _ = _ := by congr 2;exact_mod_cast (show 1+(k-1)=k by omega)

theorem peel_lt {c y : O} {k : ℕ} (kpos : 0<k) (l : y<c) :
    c*((k-1:ℕ):O)+y<c*(k:O)+y := by
  calc
    _ < c*((k-1:ℕ):O)+c := add_lt_add_right l _
    _ = c*(k:O) := by rw [←mul_add_one];congr 1;exact_mod_cast (show k-1+1=k by omega)
    _ ≤ _ := le_self_add

theorem peel_room {c y : O} {k : ℕ} (kpos : 0<k) (l : y<c) :
    c*((k-1:ℕ):O)+y<c*ω := by
  have p : 0<c := zero_le.trans_lt l
  calc
    _ < c*((k-1:ℕ):O)+c := add_lt_add_right l _
    _ = c*(k:O) := by rw [←mul_add_one];congr 1;exact_mod_cast (show k-1+1=k by omega)
    _ < c*ω := mul_lt_mul_of_pos_left (natCast_lt_omega0 _) p

def splitDigits (i : GN) (X : Pat) (k : ℕ) (ds : Digits)
    (eq : digitsG i=(X,k)::ds) : Split i :=
  have h : ∃ c y, Block X c ∧ InPlace (ceilingRows epsStep (i.1.1+1)) (initial X) ∧
      Fits X ds y ∧ rank i=c*(k:O)+y := by
    have d := (digitsG_spec i).1
    rw [eq] at d
    exact fits_cons_inv d
  have kp : 0<k := by
    have p := (digitsG_spec i).2
    rw [eq] at p
    exact p (X,k) List.mem_cons_self
  let a := endpointG X (by
    obtain ⟨c,y,b,p,t,e⟩ := h
    have q : c≤rank i := e.symm ▸ head_le kp
    have z := q.trans_lt (rank_spec i).2
    exact ⟨c,b,(digit_reach (ceiling_block (support epsilon_jump (i.1.1+1)))
      (.pre (List.prefix_append ..) (.refl _)) (.refl _) b p z).forget,z⟩)
  have al : rank a≤rank i := by
    obtain ⟨c,y,b,p,t,e⟩ := h
    rw [endpointG_rank _ _ b,e]
    exact head_le kp
  let r := subG a i al
  have sum : rank a+rank r=rank i := by rw [subG_rank];exact Ordinal.add_sub_cancel_of_le al
  have tailProperties : rank r<rank i ∧ rank r<rank a*ω := by
    obtain ⟨c,y,b,p,t,e⟩ := h
    have ae : rank a=c := endpointG_rank _ _ b
    have re : rank r=c*((k-1:ℕ):O)+y := by
      apply add_left_cancel (a:=c)
      rw [←ae,sum,e,ae,←add_assoc,peel_rank kp]
    rw [re,e,ae]
    exact ⟨peel_lt kp (t.lt b),peel_room kp (t.lt b)⟩
  { head := a, rest := r
    principal := by
      obtain ⟨c,y,b,p,t,e⟩ := h
      rw [endpointG_rank _ _ b]
      exact (RankLinked.ofBlock b).power
    sum := sum, tail_lt := tailProperties.1, head_le := al, room := tailProperties.2 }

def splitName (i : GN) (h : 0<rank i) : Split i :=
  match eq : digitsG i with
  | [] => False.elim (by
      have d := (digitsG_spec i).1
      rw [eq] at d
      have e : rank i=0 := by
        have inv : ∀ {S x},Fits S [] x→x=0 := by intro S x d;cases d;rfl
        exact inv d
      rw [e] at h
      exact (lt_irrefl 0 h))
  | (X,k)::ds => splitDigits i X k ds eq

def logOracleAll (x : GN) (c : CutAddr) : Bool :=
  if h : good c=true then ltG x (omegaG ⟨c,h⟩) else true

theorem logOracleAll_cut (x : GN) {e : O} (q : rank x=ω^e) :
    Cut epsStep e (logOracleAll x) := by
  intro c y d
  unfold logOracleAll
  split
  next h =>
    rw [ltG_spec,omegaG_rank,q,rank_eq (i:=⟨c,h⟩) d,
      (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt]
  next no =>
    simp only [true_iff]
    exact (right_le_opow e one_lt_omega0).trans_lt
      (q ▸ (rank_spec x).2.trans_le (not_good_above d no))

def logAll (x : GN) (h : ∃ e : O,rank x=ω^e) : GN :=
  cutG (logOracleAll x) (by
    obtain ⟨e,q⟩ := h
    exact ⟨e,(right_le_opow _ one_lt_omega0).trans_lt (q ▸ (rank_spec x).2),logOracleAll_cut x q⟩)

theorem logAll_rank (x : GN) (h : ∃ e : O,rank x=ω^e) {e : O} (q : rank x=ω^e) :
    rank (logAll x h)=e := cutG_rank _ _ (logOracleAll_cut x q)

theorem eps_below_fixed {b : O} (l : b<zeta) : b<ε_ b := by
  have p : b≤ε_ b := base_step.normal.strictMono.le_apply
  rcases p.eq_or_lt with eq|lt
  · have h : ∀ n, a n≤b := by
      intro n
      induction n with
      | zero => exact zero_le
      | succ n ih => rw [a_succ]; exact (base_step.normal.monotone ih).trans_eq eq.symm
    have bnd : zeta≤b := by rw [←zeta_sup]; exact Ordinal.iSup_le fun n=>h (n+1)
    exact (l.not_ge bnd).elim
  · exact lt

/-- The parser genuinely recurses on the hereditary ordinal value.
Every recursive argument is smaller, including the epsilon indices. -/
structure Parsed (i : GN) where
  term : Term
  normal : Nf term
  exact_rank : val term=rank i

def parseStep (i : GN) (rec : ∀ j : GN,rank j<rank i→Parsed j) : Parsed i :=
  if z : ltG zeroG i=true then
    let p := splitName i (by simpa only [zeroG_rank] using (ltG_spec zeroG i).mp z)
    let tail := rec p.rest p.tail_lt
    if fixed : ltG p.head (omegaG p.head)=true then
      let e := logAll p.head p.principal
      have eq : rank p.head=(ω:O)^rank e := by
        obtain ⟨u,q⟩ := p.principal
        rw [logAll_rank _ _ q,q]
      have nf : (ω:O)^rank e≠rank e := by
        intro h
        have l := (ltG_spec _ _).mp fixed
        rw [omegaG_rank,eq,h,h] at l
        exact lt_irrefl _ l
      have el : rank e<rank i := (lt_of_le_of_ne (right_le_opow _ one_lt_omega0) nf.symm).trans_le (eq ▸ p.head_le)
      let exp := rec e el
      { term := Term.pow exp.term tail.term
        normal := by rw [Nf,exp.exact_rank,tail.exact_rank,←eq];exact ⟨exp.normal,tail.normal,by rwa [eq],p.room⟩
        exact_rank := by rw [val,exp.exact_rank,tail.exact_rank,←eq];exact p.sum }
    else
      have fp : (ω:O)^rank p.head=rank p.head := le_antisymm
        (le_of_not_gt fun h=>fixed ((ltG_spec _ _).mpr (by rwa [omegaG_rank]))) (right_le_opow _ one_lt_omega0)
      let f := floorG p.head (epsilon_zero_le_of_omega0_opow_le fp.le)
      have eq : rank p.head=ε_ (rank f) := le_antisymm
        (fixed_before_next (floorG_spec _ _).2 fp) (floorG_spec _ _).1
      have fl : rank f<rank i := (eps_below_fixed (rank_spec f).2).trans_le (eq ▸ p.head_le)
      let idx := rec f fl
      { term := Term.eps idx.term tail.term
        normal := by rw [Nf,idx.exact_rank,tail.exact_rank,←eq];exact ⟨idx.normal,tail.normal,p.room⟩
        exact_rank := by rw [val,idx.exact_rank,tail.exact_rank,←eq];exact p.sum }
  else
    { term := Term.zero, normal := trivial, exact_rank := by
        rw [val];exact le_antisymm zero_le (le_of_not_gt fun h=>z ((ltG_spec _ _).mpr (by rwa [zeroG_rank]))) }

def parse (i : GN) : Parsed i :=
  parseStep i (fun j h=>parse j)
termination_by rank i

#print axioms splitName
#print axioms logAll_rank
#print axioms parse
end LogicUnity.CrossRepo.DotCrossRootZetaNormal

namespace LogicUnity.CrossRepo.DotCrossRootZetaNormal
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose
open DotCrossRootIterEpsLibrary DotCrossRootZetaNames DotCrossRootZetaPower
open scoped Ordinal

/-- The leading principal term is characterized by the single
interval [h,h*ω), independently of the chosen literal name. -/
theorem first_unique {a b r s : O} (pa : ∃ e : O,a=ω^e) (pb : ∃ f : O,b=ω^f)
    (lr : r<a*ω) (ls : s<b*ω) (eq : a+r=b+s) : a=b := by
  obtain ⟨e,rfl⟩ := pa
  obtain ⟨f,rfl⟩ := pb
  have bound : ∀ {e f r s : O}, e<f → r<(ω:O)^e*ω →
      ω^e+r≠ω^f+s := by
    intro e f r s l lr
    rw [←opow_add_one] at lr
    have h := isPrincipal_add_omega0_opow (e+1 : O)
    have p : (ω:O)^e<ω^(e+1) := (isNormal_opow one_lt_omega0).strictMono (lt_add_one _)
    have c := h p lr
    exact (c.trans_le (((isNormal_opow one_lt_omega0).monotone (Order.add_one_le_iff.mpr l)).trans le_self_add)).ne
  rcases lt_trichotomy e f with l|l|l
  · exact (bound l lr eq).elim
  · rw [l]
  · exact (bound l ls eq.symm).elim

theorem val_pos_pow (e r : Term) : 0<val (.pow e r) :=
  (opow_pos _ omega0_pos).trans_le le_self_add

theorem val_pos_eps (f r : Term) : 0<val (.eps f r) :=
  (epsilon_pos _).trans_le le_self_add

theorem val_inj : ∀ {t u : Term}, Nf t→Nf u→val t=val u→t=u := by
  intro t
  induction t with
  | zero =>
    intro u nt nu e
    cases u with
    | zero => rfl
    | pow f s => exact (val_pos_pow f s).ne' e.symm |>.elim
    | eps f s => exact (val_pos_eps f s).ne' e.symm |>.elim
  | pow a r ia ir =>
    intro u nt nu e
    cases u with
    | zero => exact (val_pos_pow a r).ne' e |>.elim
    | pow b s =>
      have eq := first_unique ⟨val a,rfl⟩ ⟨val b,rfl⟩ nt.2.2.2 nu.2.2.2 e
      have ea := (isNormal_opow one_lt_omega0).strictMono.injective eq
      have er : val r=val s := by
        change ω^val a+val r=ω^val b+val s at e
        rw [←eq] at e
        exact add_left_cancel e
      rw [ia nt.1 nu.1 ea,ir nt.2.1 nu.2.1 er]
    | eps b s =>
      have eq := first_unique ⟨val a,rfl⟩ ⟨ε_ (val b),(omega0_opow_epsilon _).symm⟩ nt.2.2.2 nu.2.2 e
      have ea := (isNormal_opow one_lt_omega0).strictMono.injective (eq.trans (omega0_opow_epsilon _).symm)
      exact (nt.2.2.1 (eq.trans ea.symm)).elim
  | eps a r ia ir =>
    intro u nt nu e
    cases u with
    | zero => exact (val_pos_eps a r).ne' e |>.elim
    | pow b s =>
      have eq := first_unique ⟨ε_ (val a),(omega0_opow_epsilon _).symm⟩ ⟨val b,rfl⟩ nt.2.2 nu.2.2.2 e
      have ea := (isNormal_opow one_lt_omega0).strictMono.injective ((omega0_opow_epsilon _).trans eq)
      exact (nu.2.2.1 (eq.symm.trans ea)).elim
    | eps b s =>
      have eq := first_unique ⟨ε_ (val a),(omega0_opow_epsilon _).symm⟩ ⟨ε_ (val b),(omega0_opow_epsilon _).symm⟩
        nt.2.2 nu.2.2 e
      have ea := base_step.normal.strictMono.injective eq
      have er : val r=val s := by
        change ε_ (val a)+val r=ε_ (val b)+val s at e
        rw [←eq] at e
        exact add_left_cancel e
      rw [ia nt.1 nu.1 ea,ir nt.2.1 nu.2.1 er]

/-- Exact decoding of arbitrary accepted addresses and exact syntactic
round trip on every normal term; no fixed finite bound on indices. -/
theorem emit_parse (i : GN) : rank (emit (parse i).term)=rank i := by
  rw [emit_rank,(parse i).exact_rank]

theorem parse_emit {t : Term} (h : Nf t) : (parse (emit t)).term=t :=
  val_inj (parse _).normal h ((parse _).exact_rank.trans (emit_rank t))

theorem parse_name_eq_iff (i j : GN) : (parse i).term=(parse j).term ↔ rank i=rank j := by
  constructor
  · intro h;rw [←(parse i).exact_rank,←(parse j).exact_rank,h]
  · intro h;exact val_inj (parse i).normal (parse j).normal
      ((parse i).exact_rank.trans (h.trans (parse j).exact_rank.symm))

def termLt (t u : Term) : Bool := ltG (emit t) (emit u)

theorem termLt_spec (t u : Term) : termLt t u=true ↔ val t<val u := by
  rw [termLt,ltG_spec,emit_rank,emit_rank]

/-- Every ordinal below ζ has an actual accepted name in the first
linked root. Thus the normal form covers the entire interval, not
merely a family of user-selected representable ordinals. -/
theorem full_range {x : O} (l : x<zeta) : ∃ t : Term,Nf t ∧ val t=x := by
  obtain ⟨ds,d⟩ := digits_exist zeta_rank l
  have p : InPlace (ceilingRows epsStep 0) zetaTape :=
    .pre (List.prefix_append ..) zeta_place
  obtain ⟨c,n,d⟩ := (d.liftTo p).name epsilon_jump
  have d' := RoadCrossRoot.Joint.denotesE_code d
  let i := ofAddr _ ⟨x,d',l⟩
  exact ⟨(parse i).term,(parse i).normal,(parse i).exact_rank.trans (ofAddr_rank d' l)⟩

#print axioms val_inj
#print axioms emit_parse
#print axioms parse_emit
#print axioms parse_name_eq_iff
#print axioms termLt_spec
#print axioms full_range
end LogicUnity.CrossRepo.DotCrossRootZetaNormal

namespace LogicUnity.CrossRepo.DotCrossRootZetaNormal
open DotCrossRootZetaNames
#eval (parse firstEpsG).term
end LogicUnity.CrossRepo.DotCrossRootZetaNormal
