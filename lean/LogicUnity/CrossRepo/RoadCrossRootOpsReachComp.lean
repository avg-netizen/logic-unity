import LogicUnity.CrossRepo.RoadCrossRootOpsReach
/-!
# CROSS-ROOT: the reached tapes are recursively enumerable, and a comparison on them

`Partrec`, `REPred` are those of mathlib.
* **`far_re`, `ordF_re`**: `FarA` and `OrdF` are recursively enumerable. The search goes over starts, their search in `OrdA`, and calls. Decidability is not claimed.
* **`compare_far`**: one partial recursive comparison of ranks. Every answer is right and says that both tapes have ranks. It halts exactly on the pairs with `Comparable` (as `compare_ranks`), on two tapes reached from one block of `OrdA` (`SameRoot`), and on the pairs `Under`:
  P is reached from S, Q reaches T, Q is `FarA` or `Q = T`, `Comparable S T`, and the rank of S is below that of T, or equal to it if S stands over a block of `OrdA` and has another rank than P.
* `farQ_pairs`: what this gives for `farQ`. That all pairs of `FarA` are in the domain is not claimed.

The comparison under one root is `BOPath.earlier_iff`, with its hypothesis `Root`, which blocks have.
-/
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RawLiteralReach RawFrozenSuffixCopy RawIsolatedProduct LogicUnity.Lanes.AstraA2
open RawMacroLeaves (Ranked)
open BOPath (earlier Root Result)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RoadCrossRoot.Walk Calc Calc.Gen Calc.Gen.Count Open
open BOPath.Above.Product (stem)
private abbrev O := Ordinal.{0}
variable {P Q R S T U : Pat} {x y : O} {k n : ℕ}

/-! ## 1. Computable parts -/

def goes (S : Pat) (xs : List ℕ) (P : Pat) : Bool := decide (RawCallOrder.walk rawStep S xs = some P)
@[rcomp] theorem c_goes : Computable fun p : Pat × List ℕ × Pat => goes p.1 p.2.1 p.2.2 := by
  have h : Primrec fun p : Pat × List ℕ × Pat => decide (RawCallOrder.walk rawStep p.1 p.2.1 = some p.2.2) :=
    (Primrec.eq (α:=Option Pat)).comp (BOPath.Primitive.walks.comp .fst (Primrec.fst.comp .snd)) (Primrec.option_some.comp (Primrec.snd.comp .snd)) |>.decide
  exact h.to_comp
def ahead (S : Pat) (xs ys : List ℕ) : Bool := earlier S xs ys
@[rcomp] theorem c_ahead : Computable fun p : Pat × List ℕ × List ℕ => ahead p.1 p.2.1 p.2.2 :=
  (BOPath.Primitive.earlier_pr .fst (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to_comp
def inOrdA (n : ℕ) (S : Pat) : Bool := decide (askB Wide.leafA n S = some true)
@[rcomp] theorem c_inOrdA : Computable fun p : ℕ × Pat => inOrdA p.1 p.2 :=
  (((Primrec.eq (α:=Option Bool)).decide.to_comp).comp ((ask_computable leafA_computable).comp .fst .snd) (Computable.const (some true)))
theorem goes_reach (h : goes S xs P = true) : Reaches S P := walk_reach (of_decide_eq_true h)
theorem reach_goes (h : Reaches S P) : ∃ xs, goes S xs P = true := (reach_walk h).imp fun _ h => decide_eq_true h

/-! ## 2. The search for a start -/

/-- A start, a list of calls, a depth for the search in `OrdA`. -/
def dec (c : ℕ) : Option (Pat × List ℕ × ℕ) := Encodable.decode c
@[rcomp] theorem c_dec : Computable fun c : ℕ => dec c := Computable.decode
def farC (P : Pat) (p : Pat × List ℕ × ℕ) : Bool := inOrdA p.2.2 p.1 && goes p.1 p.2.1 P
/-- `P` was found to be `FarA` with one of the first `k` codes. -/
def farT (k : ℕ) (P : Pat) : Bool := (List.range k).any fun c => ((dec c).map fun p => farC P p).getD false
@[rcomp] theorem c_farC : Computable fun p : Pat × (Pat × List ℕ × ℕ) => farC p.1 p.2 := by comp
@[rcomp] theorem c_farT : Computable fun p : ℕ × Pat => farT p.1 p.2 := by comp

theorem farT_iff : farT k P = true ↔ ∃ c < k, ∃ p, dec c = some p ∧ farC P p = true := by
  unfold farT
  rw [List.any_eq_true]
  refine exists_congr fun c => and_congr List.mem_range ?_
  cases dec c <;> simp
theorem farT_mono (l : k ≤ n) (h : farT k P = true) : farT n P = true := by
  obtain ⟨c,a,h⟩ := farT_iff.mp h
  exact farT_iff.mpr ⟨c,a.trans_le l,h⟩
theorem ordA_ask : (∃ n, inOrdA n S = true) ↔ Wide.OrdA S := by
  refine ⟨fun ⟨n,h⟩ => Wide.clsA_iff.mp (askB_in n (of_decide_eq_true h)),fun h => ?_⟩
  obtain ⟨n,e⟩ := askB_halts (lf:=Wide.leafA) (in_valid (c:=.ordA) h) (ranked_in (c:=.ordA) h)
  obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp e
  cases b with
  | true => exact ⟨n,decide_eq_true e⟩
  | false => exact absurd e (askB_cls (Wide.clsA_iff.mpr h) n)
theorem far_iff : FarA P ↔ ∃ k, farT k P = true := by
  constructor
  · rintro ⟨S,a,w⟩
    obtain ⟨n,a⟩ := ordA_ask.mpr a
    obtain ⟨xs,w⟩ := reach_goes w
    refine ⟨Encodable.encode (S,xs,n)+1,farT_iff.mpr ⟨_,Nat.lt_succ_self _,(S,xs,n),Encodable.encodek _,?_⟩⟩
    simp only [farC,a,w,Bool.and_self]
  · rintro ⟨k,h⟩
    obtain ⟨_,_,p,_,h⟩ := farT_iff.mp h
    obtain ⟨a,w⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨p.1,ordA_ask.mp ⟨_,a⟩,goes_reach w⟩

/-! ## 3. Recursively enumerable -/

theorem re_of {p : ℕ → Pat → Bool} (h : Computable fun q : ℕ × Pat => p q.1 q.2) {K : Pat → Prop} (e : ∀ P, K P ↔ ∃ k, p k P = true) : REPred K := by
  have c : Computable₂ fun (k : ℕ) (P : Pat) => bif p k P then some () else none := Computable.cond h (Computable.const (some ())) (Computable.const none)
  refine (run_partrec c).dom_re.of_eq fun P => ?_
  rw [e]
  refine Nat.rfindOpt_dom.trans (exists_congr fun k => ?_)
  cases h : p k P <;> simp [h]
/-- **`FarA` is recursively enumerable.** -/
theorem far_re : REPred FarA := re_of c_farT fun _ => far_iff

theorem Cls.mono {f g : Pat → Bool} (l : ∀ P, f P = true → g P = true) (h : Cls f P) : Cls g P := by
  induction h with
  | leaf v h => exact .leaf v (l _ h)
  | add _ _ s d u v => exact .add u v s d
  | times _ s d l u => exact .times u s d l
  | back _ v w q => exact .back q v w
theorem gen_cls (h : OrdF P) : ∃ k, Cls (farT k) P := by
  induction h with
  | leaf v h => exact (far_iff.mp h).imp fun _ h => .leaf v h
  | add _ _ s d u v =>
    obtain ⟨j,u⟩ := u
    obtain ⟨k,v⟩ := v
    exact ⟨max j k,.add (Cls.mono (fun _ => farT_mono (le_max_left ..)) u) (Cls.mono (fun _ => farT_mono (le_max_right ..)) v) s d⟩
  | times _ s d l u => exact u.imp fun _ u => .times u s d l
  | back _ v w q => exact q.imp fun _ q => .back q v w
theorem cls_gen (h : Cls (farT k) P) : OrdF P := by
  induction h with
  | leaf v h => exact .leaf v (far_iff.mpr ⟨_,h⟩)
  | add _ _ s d u v => exact .add u v s d
  | times _ s d l u => exact .times u s d l
  | back _ v w q => exact .back q v w
def ordFT (k : ℕ) (P : Pat) : Bool := decide (askB (farT k.unpair.1) k.unpair.2 P = some true)
theorem ordF_iff : OrdF P ↔ ∃ k, ordFT k P = true := by
  constructor
  · intro h
    obtain ⟨k,c⟩ := gen_cls h
    obtain ⟨n,e⟩ := askB_halts (lf:=farT k) h.valid ((ordF_low h).imp fun _ h => h.1)
    obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp e
    refine ⟨Nat.pair k n,decide_eq_true ?_⟩
    rw [Nat.unpair_pair]
    cases b with
    | true => exact e
    | false => exact absurd e (askB_cls c n)
  · rintro ⟨k,h⟩
    exact cls_gen (askB_in _ (of_decide_eq_true h))
/-- **`OrdF` is recursively enumerable.** -/
theorem ordF_re : REPred OrdF := by
  refine re_of (p:=ordFT) ?_ fun _ => ordF_iff
  have u : Computable fun p : (ℕ × Pat) × Pat => (p.1.1.unpair.1,p.2) := (Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp .fst))).pair .snd
  have k : Computable fun p : (ℕ × Pat) × Pat => farT p.1.1.unpair.1 p.2 := (c_farT.comp u).of_eq fun _ => rfl
  have v : Computable fun p : ℕ × Pat => p.1.unpair.2 := Computable.snd.comp (Computable.unpair.comp .fst)
  have a : Computable fun p : ℕ × Pat => askB (farT p.1.unpair.1) p.1.unpair.2 p.2 :=
    RC.plain (r_Calc_Gen_askB (f0:=fun p : ℕ × Pat => farT p.1.unpair.1) (RC.of_computable k) (RC.of_computable v) (RC.of_computable .snd))
  have d : Computable fun o : Option Bool => decide (o = some true) := (Primrec.eq (α:=Option Bool)).decide.to_comp.comp .id (.const _)
  exact d.comp a

/-! ## 4. A comparison on reached tapes -/

/-- `S` stands over a block of `OrdA`. -/
def OverA (S : Pat) : Prop := ∃ U, S = stem++U ∧ Wide.BlkA U
def overA (S : Pat) : Bool := decide (S = stem++S.drop 3) && Wide.blkAQ (S.drop 3)
theorem overA_iff : overA S = true ↔ OverA S := by
  unfold overA
  rw [Bool.and_eq_true,decide_eq_true_iff,Wide.blkA_iff]
  exact ⟨fun h => ⟨_,h⟩,fun ⟨U,e,h⟩ => by subst e; exact ⟨rfl,h⟩⟩
@[rcomp] theorem c_blkAQ : Computable fun U : Pat => Wide.blkAQ U := by
  have h : Computable fun U : Pat => blkCB (fun U => leafCB U || (rdP U).isSome) (U.length+1) U := by comp
  exact h.of_eq fun U => by rw [Wide.blkAQ,show Wide.leafAB = fun U => leafCB U || (rdP U).isSome from funext leafAB_plain]
@[rcomp] theorem c_overA : Computable fun S : Pat => overA S := by comp
theorem OverA.root (h : OverA S) : Root S := by
  obtain ⟨U,rfl,h⟩ := h
  exact h.block.choose_spec.1.root
theorem OverA.ordA (h : OverA S) : Wide.OrdA S := by
  obtain ⟨U,rfl,h⟩ := h
  exact h.ordA
def cmpS (n : ℕ) (P Q : Pat) : Option Ordering := Wide.cmpJ tabS n P Q
@[rcomp] theorem c_cmpS : Computable fun p : ℕ × Pat × Pat => cmpS p.1 p.2.1 p.2.2 := cmpJ_computable tab_computable

/-- The order of two tapes reached from one root. -/
def scanO (S : Pat) (xs ys : List ℕ) : Ordering := if ahead S xs ys = true then .lt else if ahead S ys xs = true then .gt else .eq
theorem scanO_spec (r : Root S) (h : goes S xs P = true) (k : goes S ys Q = true) (p : HasRankRaw P x) (q : HasRankRaw Q y) : (scanO S xs ys).Compares x y := by
  have a : Result S xs x := ⟨P,of_decide_eq_true h,p⟩
  have b : Result S ys y := ⟨Q,of_decide_eq_true k,q⟩
  have c := BOPath.earlier_iff r a b
  have d := BOPath.earlier_iff r b a
  unfold scanO ahead
  split
  next h => exact c.mp h
  next h =>
    split
    next k => exact d.mp k
    next k => exact le_antisymm (not_lt.mp fun l => k (d.mpr l)) (not_lt.mp fun l => h (c.mpr l))

/-- Two tapes reached from one block of `OrdA`. -/
def SameRoot (P Q : Pat) : Prop := ∃ S, OverA S ∧ Reaches S P ∧ Reaches S Q
/-- `P` is reached from `S`, `Q` reaches `T`, and `S`, `T` are compared. -/
def Under (P Q : Pat) : Prop := ∃ S T, Reaches S P ∧ Reaches Q T ∧ (FarA Q ∨ Q = T) ∧ Comparable S T ∧
  ∃ x y, HasRankRaw S x ∧ HasRankRaw T y ∧ (x < y ∨ (x = y ∧ OverA S ∧ ¬ HasRankRaw P x))

def isO (o : Ordering) (a : Option Ordering) : Bool := decide (a = some o)
@[rcomp] theorem c_isO : Computable fun p : Ordering × Option Ordering => isO p.1 p.2 :=
  (Primrec.eq (α:=Option Ordering)).decide.to_comp.comp .snd (Computable.option_some.comp .fst)
abbrev Cert := Pat × List ℕ × Pat × List ℕ × ℕ
def sameC (P Q : Pat) (c : Cert) : Option Ordering :=
  if (overA c.1 && goes c.1 c.2.1 P && goes c.1 c.2.2.2.1 Q) = true then some (scanO c.1 c.2.1 c.2.2.2.1) else none
def underC (P Q : Pat) (c : Cert) : Bool :=
  goes c.1 c.2.1 P && goes Q c.2.2.2.1 c.2.2.1 && (farT c.2.2.2.2.unpair.2 Q || decide (Q = c.2.2.1)) &&
    (isO .lt (cmpS c.2.2.2.2.unpair.1 c.1 c.2.2.1) || (isO .eq (cmpS c.2.2.2.2.unpair.1 c.1 c.2.2.1) && overA c.1 && ahead c.1 c.2.1 []))
def decC (k : ℕ) : Option Cert := Encodable.decode k
@[rcomp] theorem c_decC : Computable fun c : ℕ => decC c := Computable.decode
def stepC (P Q : Pat) (c : Cert) : Option Ordering :=
  (cmpS c.2.2.2.2 P Q).orElse fun _ => (sameC P Q c).orElse fun _ => if underC P Q c = true then some .lt else if underC Q P c = true then some .gt else none
/-- The comparison with a budget; the budget is the code of a certificate. -/
def cmpF (k : ℕ) (P Q : Pat) : Option Ordering := (decC k).bind fun c => stepC P Q c
@[rcomp] theorem c_sameC : Computable fun p : Pat × Pat × Cert => sameC p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_underC : Computable fun p : Pat × Pat × Cert => underC p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_stepC : Computable fun p : Pat × Pat × Cert => stepC p.1 p.2.1 p.2.2 := by comp
theorem cmpF_computable : Computable fun p : ℕ × Pat × Pat => cmpF p.1 p.2.1 p.2.2 := by comp

theorem sameC_spec {c : Cert} {o : Ordering} (h : sameC P Q c = some o) : SameRoot P Q ∧ ∀ x y, HasRankRaw P x → HasRankRaw Q y → o.Compares x y := by
  unfold sameC at h
  split at h
  next g =>
    simp only [Bool.and_eq_true] at g
    obtain ⟨⟨a,b⟩,d⟩ := g
    cases h
    have a := overA_iff.mp a
    exact ⟨⟨_,a,goes_reach b,goes_reach d⟩,fun x y p q => scanO_spec a.root b d p q⟩
  next => cases h
theorem same_hit (h : SameRoot P Q) : ∃ c, (sameC P Q c).isSome = true := by
  obtain ⟨S,a,p,q⟩ := h
  obtain ⟨xs,p⟩ := reach_goes p
  obtain ⟨ys,q⟩ := reach_goes q
  exact ⟨(S,xs,[],ys,0),by simp only [sameC,overA_iff.mpr a,p,q,Bool.and_self,if_true,Option.isSome_some]⟩
theorem SameRoot.ranks (h : SameRoot P Q) : ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y := by
  obtain ⟨S,a,p,q⟩ := h
  obtain ⟨x,_,r⟩ := reach_rank p a.root.ranked.choose_spec
  obtain ⟨y,_,s⟩ := reach_rank q a.root.ranked.choose_spec
  exact ⟨x,y,r,s⟩

theorem cmpS_eq {o : Ordering} (h : cmpS n S T = some o) : Comparable S T ∧ ∀ x y, HasRankRaw S x → HasRankRaw T y → o.Compares x y :=
  ⟨cmpJ_where.mp ⟨n,Option.isSome_iff_exists.mpr ⟨o,h⟩⟩,fun _ _ p q => Wide.cmpJ_spec tabS_ok h p q⟩
theorem ahead_nil {xs : List ℕ} (r : Root S) (h : goes S xs P = true) (p : HasRankRaw P x) (s : HasRankRaw S y) : ahead S xs [] = true ↔ x < y :=
  BOPath.earlier_iff r ⟨P,of_decide_eq_true h,p⟩ ⟨S,rfl,s⟩
theorem Under.lt (h : Under P Q) : ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ x < y := by
  obtain ⟨S,T,p,q,f,_,x,y,rS,rT,l⟩ := h
  obtain ⟨u,lu,rP⟩ := reach_rank p rS
  obtain ⟨v,rQ⟩ : ∃ v, HasRankRaw Q v := by
    rcases f with f|rfl
    · exact f.low.imp fun _ h => h.1
    · exact ⟨y,rT⟩
  obtain ⟨w,lv,rT'⟩ := reach_rank q rQ
  obtain rfl := hasRankRaw_unique rT rT'
  refine ⟨u,v,rP,rQ,?_⟩
  rcases l with l|⟨rfl,_,n⟩
  · exact lu.trans_lt (l.trans_le lv)
  · exact (lt_of_le_of_ne lu fun e => n (e ▸ rP)).trans_le lv
theorem underC_spec {c : Cert} (h : underC P Q c = true) : Under P Q := by
  simp only [underC,isO,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨p,q⟩,f⟩,g⟩ := h
  have g' : ∃ o, cmpS c.2.2.2.2.unpair.1 c.1 c.2.2.1 = some o := g.elim (fun g => ⟨_,g⟩) fun g => ⟨_,g.1.1⟩
  obtain ⟨o,g'⟩ := g'
  obtain ⟨x,y,r,s⟩ := (cmpS_eq g').1.ranks
  refine ⟨c.1,c.2.2.1,goes_reach p,goes_reach q,f.imp (fun f => far_iff.mpr ⟨_,f⟩) id,(cmpS_eq g').1,x,y,r,s,?_⟩
  rcases g with g|⟨⟨g,a⟩,b⟩
  · exact .inl ((cmpS_eq g).2 x y r s)
  · have a := overA_iff.mp a
    refine .inr ⟨(cmpS_eq g).2 x y r s,a,fun rP => ?_⟩
    exact lt_irrefl _ ((ahead_nil a.root p rP r).mp b)
theorem under_hit (h : Under P Q) : ∃ c, underC P Q c = true := by
  obtain ⟨S,T,p,q,f,g,x,y,r,s,l⟩ := h
  obtain ⟨u,lu,rP⟩ := reach_rank p r
  obtain ⟨xs,p⟩ := reach_goes p
  obtain ⟨ys,q⟩ := reach_goes q
  obtain ⟨n,g⟩ := cmpJ_where.mpr g
  obtain ⟨o,g⟩ := Option.isSome_iff_exists.mp g
  have oo := Wide.cmpJ_spec tabS_ok g r s
  obtain ⟨m,f⟩ : ∃ m, farT m Q = true ∨ Q = T := by
    rcases f with f|f
    · exact (far_iff.mp f).imp fun _ f => .inl f
    · exact ⟨0,.inr f⟩
  refine ⟨(S,xs,T,ys,Nat.pair n m),?_⟩
  simp only [underC,isO,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Nat.unpair_pair]
  refine ⟨⟨⟨p,q⟩,f⟩,?_⟩
  rcases l with l|⟨rfl,a,k⟩
  · left
    cases o with
    | lt => exact g
    | eq => exact absurd l (oo ▸ lt_irrefl _)
    | gt => exact absurd l (lt_asymm oo)
  · right
    cases o with
    | lt => exact absurd oo (lt_irrefl _)
    | gt => exact absurd oo (lt_irrefl _)
    | eq => exact ⟨⟨g,overA_iff.mpr a⟩,(ahead_nil a.root p rP r).mpr (lt_of_le_of_ne lu fun e => k (e ▸ rP))⟩

theorem stepC_spec {c : Cert} {o : Ordering} (h : stepC P Q c = some o) : (Comparable P Q ∨ SameRoot P Q ∨ Under P Q ∨ Under Q P) ∧
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ o.Compares x y := by
  rcases Compose.Tm.orElse_cases h with h|h
  · obtain ⟨a,b⟩ := cmpS_eq h
    obtain ⟨x,y,p,q⟩ := a.ranks
    exact ⟨.inl a,x,y,p,q,b x y p q⟩
  rcases Compose.Tm.orElse_cases h with h|h
  · obtain ⟨a,b⟩ := sameC_spec h
    obtain ⟨x,y,p,q⟩ := a.ranks
    exact ⟨.inr (.inl a),x,y,p,q,b x y p q⟩
  split at h
  next g =>
    cases h
    have u := underC_spec g
    obtain ⟨x,y,p,q,l⟩ := u.lt
    exact ⟨.inr (.inr (.inl u)),x,y,p,q,l⟩
  split at h
  next g =>
    cases h
    have u := underC_spec g
    obtain ⟨x,y,p,q,l⟩ := u.lt
    exact ⟨.inr (.inr (.inr u)),y,x,q,p,l⟩
  next => cases h
theorem stepC_hit (h : Comparable P Q ∨ SameRoot P Q ∨ Under P Q ∨ Under Q P) : ∃ c, (stepC P Q c).isSome = true := by
  rcases h with h|h|h|h
  · obtain ⟨n,h⟩ := cmpJ_where.mpr h
    obtain ⟨o,h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨([],[],[],[],n),by simp [stepC,show cmpS n P Q = some o from h]⟩
  · obtain ⟨c,h⟩ := same_hit h
    obtain ⟨o,h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨c,by unfold stepC; cases cmpS c.2.2.2.2 P Q <;> simp [h]⟩
  · obtain ⟨c,h⟩ := under_hit h
    exact ⟨c,by unfold stepC; cases cmpS c.2.2.2.2 P Q <;> cases sameC P Q c <;> simp [h]⟩
  · obtain ⟨c,h⟩ := under_hit h
    exact ⟨c,by unfold stepC; cases cmpS c.2.2.2.2 P Q <;> cases sameC P Q c <;> cases underC P Q c <;> simp [h]⟩
/-- **One partial recursive comparison of ranks, also for reached tapes.** Every answer is right and says that both tapes have ranks; the domain is described exactly. -/
theorem compare_far : ∃ f : Pat × Pat →. Ordering, Partrec f ∧ (∀ P Q, (f (P,Q)).Dom ↔ Comparable P Q ∨ SameRoot P Q ∨ Under P Q ∨ Under Q P) ∧
    ∀ P Q, ∀ o ∈ f (P,Q), ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ o.Compares x y := by
  refine ⟨run fun k p => cmpF k p.1 p.2,run_partrec cmpF_computable,fun P Q => Nat.rfindOpt_dom.trans ⟨?_,fun h => ?_⟩,fun P Q o m => ?_⟩
  · rintro ⟨k,o,h⟩
    obtain ⟨c,_,h⟩ := Option.bind_eq_some_iff.mp h
    exact (stepC_spec h).1
  · obtain ⟨c,h⟩ := stepC_hit h
    obtain ⟨o,h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨Encodable.encode c,o,Option.bind_eq_some_iff.mpr ⟨c,Encodable.encodek c,h⟩⟩
  · obtain ⟨k,h⟩ := Nat.rfindOpt_spec m
    obtain ⟨c,_,h⟩ := Option.bind_eq_some_iff.mp h
    exact (stepC_spec h).2

/-- **For `farQ`**: it is in the domain with every tape of `OrdW` whose rank is not between `C` and `ε_(C+ω)`, and with every tape reached from `farP`. It is in neither of `OrdW`, `NamedC tabS`, so `compare_pairs` says nothing on it. -/
theorem farQ_pairs : (∀ R y, Wide.OrdW R → HasRankRaw R y → (y < coreBound ∨ ε_ (coreBound+ω) ≤ y) → Under R farQ ∨ Under farQ R) ∧
    (∀ R, Reaches farP R → SameRoot farQ R) ∧ ¬ Wide.OrdW farQ ∧ ¬ NamedC tabS farQ := by
  have ov : OverA farP := ⟨farP.drop 3,rfl,.leaf (.inr farP_wide)⟩
  have step : Reaches farP farQ := .call ⟨0,farP_call.2⟩
  refine ⟨fun R y w r l => ?_,fun R h => ⟨farP,ov,step,h⟩,fun h => farQ_out (Wide.OrdW.toA h),fun h => farQ_out (Wide.OrdC.toA h.toC)⟩
  rcases l with l|l
  · have b : Reaches farQ (farQ.take 9) :=
      RawStablePrefixAccess.complete_prefix_reached farQ_block.root.valid farQ_block.root.stable ⟨_,farQ_rank⟩ (by decide) (by decide)
    have q : HasRankRaw (farQ.take 9) coreBound := by have := coreU_block.rank; rwa [core_index] at this
    have o : Wide.OrdW (farQ.take 9) := .block coreU_wide
    exact .inl ⟨R,farQ.take 9,.refl _,b,.inl farQ_far,.inl ⟨w,o⟩,y,_,r,q,.inl l⟩
  · refine .inr ⟨farP,R,step,.refl _,.inr rfl,.inl ⟨farP_in,w⟩,_,y,farP_rank,r,?_⟩
    rcases l.lt_or_eq with l|l
    · exact .inl l
    · refine .inr ⟨l,ov,fun h => ?_⟩
      have s : (ε_ (coreBound+2) : O) < ε_ (coreBound+ω) := (isNormal_veblen 1).strictMono ((add_lt_add_iff_left _).mpr (natCast_lt_omega0 2))
      exact s.ne (hasRankRaw_unique farQ_rank h)
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
