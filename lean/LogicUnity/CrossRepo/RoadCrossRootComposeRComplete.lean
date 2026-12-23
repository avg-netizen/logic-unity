import LogicUnity.CrossRepo.RoadCrossRootComposeRRead
/-!
# The parser reads every assembled block
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open BOGainMultiplication (stub)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}
namespace Tm
variable {T : ℕ → Pat} {F : O → O} {U V W X : Pat} {x y a : O} {A B : Tm} {L : Pat → Option Tm}

theorem orElse_left {α : Type} {a : Option α} {b : Unit → Option α} (h : a.isSome = true) :
    (a.orElse b).isSome = true := by cases a <;> simp_all
theorem orElse_right {α : Type} {a : Option α} {b : Unit → Option α} (h : (b ()).isSome = true) :
    (a.orElse b).isSome = true := by cases a <;> simp_all

/-- The parser returns on the block, with any larger depth. -/
def Ex (L : Pat → Option Tm) (U : Pat) : Prop := ∀ k, U.length < k → (expo L k U).isSome = true

def Sound (L : Pat → Option Tm) : Prop := ∀ {U A}, L U = some A → Reads U A

theorem Ex.get (h : Ex L U) (s : Sound L) {k : ℕ} (l : U.length < k) :
    ∃ A, expo L k U = some A ∧ Reads U A := by
  obtain ⟨A,e⟩ := Option.isSome_iff_exists.mp (h k l)
  exact ⟨A,e,expo_reads s k e⟩

theorem Ex.alts (h : ∀ k, U.length ≤ k → (pureAlt U).isSome = true ∨
    (selfAlt (expo L k) U).isSome = true ∨ (nextAlt (expo L k) U).isSome = true ∨
    (firstSome (cutAt (expo L k) U) U.length).isSome = true ∨ (L U).isSome = true) : Ex L U := by
  rintro (_|k) l
  · omega
  unfold expo
  split; · rfl
  split; · rfl
  rcases h k (by omega) with p|p|p|p|p
  · exact orElse_left (orElse_left (orElse_left (orElse_left p)))
  · exact orElse_left (orElse_left (orElse_left (orElse_right p)))
  · exact orElse_left (orElse_left (orElse_right p))
  · exact orElse_left (orElse_right p)
  · exact orElse_right p

theorem Ex.nil : Ex L [] := by
  rintro (_|k) l
  · simp at l
  · simp [expo]

theorem Ex.zero : Ex L rootZero := by
  rintro (_|k) l
  · omega
  · unfold expo; split <;> simp

theorem Ex.leaf (h : (L U).isSome = true) : Ex L U := .alts fun _ _ => .inr (.inr (.inr (.inr h)))

theorem Ex.pure (l : Linked U) (v : Valid (stem++U)) (p : RawNodeProjection.Pure (stem++U)) :
    Ex L U := .alts fun _ _ => .inl (by
  obtain ⟨A,e,_⟩ := scoreTm_reads l v p
  rw [pureAlt,if_pos (Bool.and_eq_true_iff.mpr ⟨links_iff.mpr l,pureOK_iff.mpr ⟨v,p⟩⟩),e]
  rfl)

theorem Ex.self (h : Ex L V) (n : V ≠ []) : Ex L (Calc.ready V) := .alts fun k l => .inr (.inl (by
  have e : (Calc.ready V).dropLast = V := by simp [Calc.ready]
  rw [selfAlt,e,if_pos ⟨n,rfl⟩,Option.isSome_map]
  exact h k (by simp only [Calc.ready,List.length_append,List.length_singleton] at l; omega)))

theorem Ex.next (h : Ex L V) (n : V ≠ []) : Ex L (Product.advance V) :=
    .alts fun k l => .inr (.inr (.inl (by
  have ln : (Product.advance V).length = V.length+2 := by simp [Product.advance,closeAt]
  have e : (Product.advance V).take ((Product.advance V).length-2) = V := by
    rw [ln]; simp [Product.advance,closeAt]
  rw [nextAlt,e,if_pos ⟨n,rfl⟩,Option.isSome_map]
  exact h k (by omega))))

theorem Ex.cut {i : ℕ} (l : i < U.length)
    (h : ∀ k, U.length ≤ k → (cutAt (expo L k) U i).isSome = true) : Ex L U :=
  .alts fun k m => .inr (.inr (.inr (.inl (firstSome_hits (h k m) l))))

theorem lay_parts (p : ℕ) (V W : Pat) : (layer p V W).take V.length = V ∧
    unlayer p V.length ((layer p V W).drop V.length) = W := by
  constructor
  · simp [layer]
  · rw [layer,List.drop_left]; exact unlayer_relabel _ _ _

theorem lay_len (p : ℕ) (V W : Pat) : (layer p V W).length = V.length+W.length := by
  simp [layer,relabel]

theorem Ex.mul (h : Ex L V) (j : Ex L W) : Ex L (product V W) := by
  rcases eq_or_ne V [] with rfl|v
  · have e : product [] W = W := by
      simp only [product,liftAt,List.nil_append,List.length_nil]
      exact (List.map_congr_left fun r _ => RawTransientClosure.mapRow_zero 4 r).trans (List.map_id _)
    rwa [e]
  rcases eq_or_ne W [] with rfl|w
  · rwa [show product V [] = V by simp [product,liftAt]]
  have vp := List.length_pos_iff.mpr v
  have wp := List.length_pos_iff.mpr w
  rw [←layer_mul]
  have ln := lay_len 0 V W
  obtain ⟨p,q⟩ := lay_parts 0 V W
  refine .cut (i:=V.length) (by omega) fun k l => ?_
  unfold cutAt
  dsimp only
  rw [if_pos ⟨vp,by omega⟩,p,q]
  refine orElse_left (orElse_left ?_)
  rw [if_pos layer_mul]
  obtain ⟨A,ha⟩ := Option.isSome_iff_exists.mp (h k (by omega))
  obtain ⟨B,hb⟩ := Option.isSome_iff_exists.mp (j k (by omega))
  rw [ha,hb]; rfl

theorem Ex.power (h : Ex L V) (j : Ex L W) (v : V ≠ []) : Ex L (layer 1 V W) := by
  rcases eq_or_ne W [] with rfl|w
  · rwa [layer_nil]
  have vp := List.length_pos_iff.mpr v
  have wp := List.length_pos_iff.mpr w
  have ln := lay_len 1 V W
  obtain ⟨p,q⟩ := lay_parts 1 V W
  refine .cut (i:=V.length) (by omega) fun k l => ?_
  unfold cutAt
  dsimp only
  rw [if_pos ⟨vp,by omega⟩,p,q]
  refine orElse_left (orElse_right ?_)
  rw [if_pos rfl]
  obtain ⟨A,ha⟩ := Option.isSome_iff_exists.mp (h k (by omega))
  obtain ⟨B,hb⟩ := Option.isSome_iff_exists.mp (j k (by omega))
  rw [ha,hb]; rfl

theorem Ex.index (s : Sound L) (h : Ex L V) (j : Ex L W) (b : Block V (ε_ a)) (c : Block W y)
    (l : y < (ω:O)^ω) : Ex L (V++placed epsStep W (slot V)) := by
  have vp : 0 < V.length := by
    by_contra q
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos q)
    exact (one_lt_omega0.trans (omega0_lt_epsilon a)).ne (hasRankRaw_unique unit.rank b.rank)
  have ln : (V++placed epsStep W (slot V)).length = V.length+(2+W.length) := by
    simp [Product.placed,epsStep,relabel]; omega
  have ps : placed epsStep W (slot V) =
      epsStep (slot V)++relabel (slot V-3) (V.length+2) W := by
    have : slot V-4+(epsStep (slot V)).length = V.length+2 := by simp [epsStep,slot_eq]
    rw [Product.placed,this]
  have t : (V++placed epsStep W (slot V)).take V.length = V := by simp
  have d : unlayer (slot V-3) (V.length+2)
      (((V++placed epsStep W (slot V)).drop V.length).drop 2) = W := by
    rw [List.drop_left,ps,show (2:ℕ) = (epsStep (slot V)).length from rfl,List.drop_left]
    exact unlayer_relabel _ _ _
  refine .cut (i:=V.length) (by omega) fun k m => ?_
  unfold cutAt
  dsimp only
  rw [if_pos ⟨vp,by omega⟩,t,d]
  refine orElse_right ?_
  rw [if_pos rfl]
  obtain ⟨A,ha,ra⟩ := h.get s (k:=k) (by omega)
  obtain ⟨B,hb,rb⟩ := j.get s (k:=k) (by omega)
  rw [ha,hb,Option.bind_some,Option.bind_some]
  have va := ra.unique (x:=ε_ a) (by rw [eps_fix]; exact b)
  obtain ⟨f,rfl⟩ := eps_form ra.1 (by rw [va,eps_fix])
  have vb : val B < ω := by
    rw [←hasRankRaw_unique rb.2.rank c.rank] at l
    exact (opow_lt_opow_iff_right one_lt_omega0).mp l
  obtain ⟨n,hn⟩ := nat_total rb.1 vb
  simp [indexTm,hn]

/-! ## The literal block of a term is read -/

theorem atom_ex : Ex L atomRows :=
  .pure atom_block.linked atom_block.root.valid (by unfold RawNodeProjection.Pure; decide)

theorem finite_ex : ∀ k, Ex L (finitePowerBlocks k)
  | 0 => .nil
  | k+1 => by rw [finitePowerBlocks,copies_step]; exact (finite_ex k).mul atom_ex

theorem run_ex (s : Sound L) (h : Ex L U) (b : Block U (ε_ a)) (k : ℕ) : ∀ n,
    Ex L (Product.sequence U (placed epsStep (finitePowerBlocks k) (slot U)) n) ∧
    ∃ a, Block (Product.sequence U (placed epsStep (finitePowerBlocks k) (slot U)) n) (ε_ a) := by
  have up : 0 < U.length := by
    by_contra q
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos q)
    exact (one_lt_omega0.trans (omega0_lt_epsilon a)).ne (hasRankRaw_unique unit.rank b.rank)
  have seg := base_step.toSegment.placed (finitePowerBlocks k)
  intro n
  induction n with
  | zero => rw [sequence_zero]; exact ⟨h,_,b⟩
  | succ n ih =>
    obtain ⟨p,c,q⟩ := ih
    rw [seg.repeat_step up n]
    exact ⟨p.index s (finite_ex k) q (finitePowerBlocks_rank k)
      ((opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 k)),
      _,epsilon_add q (finitePowerBlocks_rank k)⟩

theorem emit_ex (s : Sound L) : ∀ (o : ONote) {U : Pat} {a : O}, Ex L U → Block U (ε_ a) →
    Ex L (emitDigits epsStep U (epsDig o))
  | .zero,_,_,h,_ => h
  | .oadd e n c,_,_,h,b => by
    obtain ⟨p,_,q⟩ := run_ex s h b ((natOf e).getD 0) n
    exact emit_ex s c p q

theorem tow_ex (s : Sound L) (g : Option NONote) : ∀ n, Ex L (tow g n)
  | 0 => by
    cases g with
    | none => exact atom_ex
    | some f => exact emit_ex s f.1 .zero rootZero_block
  | n+1 => (tow_ex s g n).self (List.length_pos_iff.mp (tow_pos g n))

/-- **The parser reads the literal block of every normal term.** -/
theorem pTape_ex (s : Sound L) {t : Tm} (h : Nf t) : Ex L (pTape t) := by
  suffices ∀ k {t : Tm}, sz t ≤ k → Nf t → Ex L (pTape t) from this _ le_rfl h
  intro k
  induction k with
  | zero =>
    intro t l h
    cases t with
    | z => exact .nil
    | pw e r => simp [sz] at l
    | ep f r => simp [sz] at l
  | succ k ih =>
    intro t l h
    cases t with
    | z => exact .nil
    | ep f r =>
      simp only [sz] at l
      have e := pTape_cons (e:=ep f z) (r:=r) h (nf_atom f)
      rw [sT_atom] at e
      rw [show ep f r = cons (ep f z) r from rfl,e]
      exact (tow_ex s (some f) 0).mul (ih (by omega) h.1)
    | pw e r =>
      simp only [sz] at l
      have w := loc_find h.1
      have n₀ := (sub_spec h.1 (eT_spec _ _).1 w.1).1
      have a := sub_sz e (eT (top e) (findN (top e) e (sz e) 0))
      have q : cons e r = pw e r := (nf_split h rfl).1.symm
      rw [←q,pTape_cons (q ▸ h) h.1]
      exact ((tow_ex s _ _).power (ih (by omega) n₀) (List.length_pos_iff.mp (tow_pos _ _))).mul
        (ih (by omega) h.2.1)

/-! ## Names back to terms -/

/-- The leading exponent of a named ordinal, read from the block of its first digit. -/
def readName (T : ℕ → Pat) (fuel : ℕ) (i : CutAddr) : Option Tm :=
  (digitsOf T (i.1+1) fuel i).bind fun r => match r.1 with
    | [] => none
    | (X,_)::_ => expo (fun _ => none) (X.length+1) X

theorem none_sound : Sound (fun _ => none) := fun h => by cases h

theorem readName_sound (g : Jumps T F) {i : CutAddr} {fuel : ℕ} (d : denotesE T i (ω^x))
    (h : readName T fuel i = some A) : Nf A ∧ val A = x := by
  obtain ⟨r,e,h⟩ := Option.bind_eq_some_iff.mp h
  have f := digitsOf_sound g d (below_root g d (Nat.lt_succ_self _)) e
  obtain ⟨ds,w⟩ := r
  cases ds with
  | nil => cases h
  | cons p ds =>
    obtain ⟨X,k⟩ := p
    have rd := expo_reads (fun h => none_sound h) _ h
    refine ⟨rd.1,?_⟩
    have fits := f.fits
    have kp := f.pos (X,k) List.mem_cons_self
    generalize hx : (ω:O)^x = v at fits
    dsimp only at fits
    cases fits with
    | @cons _ _ x₁ y₁ _ _ b t q =>
      obtain rfl := hasRankRaw_unique rd.2.rank b.rank
      have lo : (ω:O)^val A ≤ ω^x := by
        rw [hx]
        exact (Ordinal.le_mul_left _ (by exact_mod_cast (show 0<k from kp))).trans le_self_add
      have hi : (ω:O)^x < ω^(val A+1) := by
        rw [hx,opow_add_one]
        refine (add_lt_add_right (q.lt b) _).trans_le ?_
        rw [←mul_add_one]
        exact mul_le_mul_right (by exact_mod_cast (natCast_lt_omega0 (k+1)).le) _
      exact le_antisymm ((opow_le_opow_iff_right one_lt_omega0).mp lo)
        (Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp hi))

theorem readName_settles (g : Jumps T F) {i : CutAddr} (d : denotesE T i (ω^x))
    (l : x < powerLimit) : ∃ A, Settles (fun f => readName T f i) A := by
  have lr := below_root g d (Nat.lt_succ_self _)
  obtain ⟨N,⟨ds,w⟩,h⟩ := digitsOf_halts g d lr
  have f := digitsOf_sound g d lr (h N le_rfl)
  suffices ∃ A, ∀ (X : Pat) (k : ℕ) (r : Digits), ds = (X,k)::r →
      expo (fun _ => none) (X.length+1) X = some A by
    obtain ⟨A,hA⟩ := this
    refine ⟨A,N,fun n hn => ?_⟩
    dsimp only [readName]
    rw [h n hn,Option.bind_some]
    cases ds with
    | nil =>
      have q := f.fits
      generalize hx : (ω:O)^x = v at q
      cases q
      exact absurd hx (opow_pos _ omega0_pos).ne'
    | cons p r => exact hA p.1 p.2 r rfl
  cases ds with
  | nil => exact ⟨z,fun _ _ _ e => by cases e⟩
  | cons p r =>
    obtain ⟨X,k⟩ := p
    have kp := f.pos (X,k) List.mem_cons_self
    have fits := f.fits
    generalize hx : (ω:O)^x = v at fits
    cases fits with
    | @cons _ _ x₁ y₁ _ _ b t q =>
      obtain ⟨c,rfl⟩ := (RankLinked.ofBlock b).power
      have lo : (ω:O)^c ≤ ω^x := by
        rw [hx]
        exact (Ordinal.le_mul_left _ (by exact_mod_cast (show 0<k from kp))).trans le_self_add
      have cl : c < powerLimit := ((opow_le_opow_iff_right one_lt_omega0).mp lo).trans_lt l
      obtain ⟨u,nu,rfl⟩ := term_exists cl
      have eq : X = pTape u := initial_unique (PointerCover.Stack.ceiling_block (PointerCover.Stack.support g (i.1+1))) b
        (pTape_block nu cl) t (.pre (List.prefix_append ..) (pTape_place nu cl))
      subst eq
      obtain ⟨A,hA⟩ := Option.isSome_iff_exists.mp
        (pTape_ex (L:=fun _ => none) none_sound nu _ (Nat.lt_succ_self _))
      refine ⟨A,fun X' k' r' e => ?_⟩
      obtain ⟨e1,_⟩ := List.cons.inj e
      obtain ⟨rfl,_⟩ := Prod.mk.inj e1
      exact hA

/-- The treatment of a block that is only reachable from a chain root. -/
def pathLeaf (T : ℕ → Pat) (fuel : ℕ) (U : Pat) : Option Tm :=
  if U.all formOK then (endpointE T fuel (stem++U)).bind (readName T fuel) else none

theorem pathLeaf_sound (g : Jumps T F) (fuel : ℕ) : Sound (pathLeaf T fuel) := by
  intro U A h
  unfold pathLeaf at h
  split at h
  next a =>
    obtain ⟨i,e,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,b,x,r,d⟩ := endpointE_sound g e
    have bl : Block U x := ⟨links_iff.mp a,b,r⟩
    obtain ⟨c,rfl⟩ := (RankLinked.ofBlock bl).power
    obtain ⟨p,q⟩ := readName_sound g d h
    exact ⟨p,q ▸ bl⟩
  next => cases h

theorem pathLeaf_halts (g : Jumps T F) {n : ℕ} (l : Linked U) (r : Reaches (family T n) (stem++U))
    (h : HasRankRaw (stem++U) x) (b : x < powerLimit) :
    ∃ N, ∀ fuel, N ≤ fuel → (pathLeaf T fuel U).isSome = true := by
  have bl : Block U x := ⟨l,(rootAt g n).1.reached r,h⟩
  obtain ⟨c,rfl⟩ := (RankLinked.ofBlock bl).power
  obtain ⟨i,s,d⟩ := endpointE_settles g r h
  obtain ⟨A,t⟩ := readName_settles g d ((right_le_opow c one_lt_omega0).trans_lt b)
  obtain ⟨N,u⟩ := s.bind (q:=fun f i => readName T f i) t
  refine ⟨N,fun f hf => ?_⟩
  rw [pathLeaf,if_pos (links_iff.mpr l),show (endpointE T f (stem++U)).bind (readName T f) = some A
    from u f hf]
  rfl

/-! ## Every assembled block is read -/

theorem builds_ex {l : Label} (h : blocks.Builds l) :
    ∃ N, ∀ fuel, N ≤ fuel → Ex (pathLeaf epsStep fuel) l.1 := by
  induction h with
  | @leaf i v p =>
    obtain ⟨U,j⟩ := v
    change Hits (blockStart i) _ at p
    rw [blockStart] at p
    split at p
    · generalize tapeAt i.unpair.2 = X at p
      by_cases c : (X.all formOK && pureOK (stem++X)) = true
      · rw [pureBlock,if_pos c] at p
        obtain ⟨rfl,_⟩ := Prod.mk.inj ((ret_hits _).unique p)
        obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp c
        obtain ⟨v,q⟩ := pureOK_iff.mp t
        exact ⟨0,fun _ _ => .pure (links_iff.mp s) v q⟩
      · rw [pureBlock,if_neg c] at p
        exact p.impossible.elim
    · generalize tapeAt i.unpair.2 = X at p
      obtain ⟨k,s,t⟩ := Hits.split p
      split at t
      next w =>
        obtain ⟨rfl,_⟩ := Prod.mk.inj ((ret_hits _).unique t)
        obtain ⟨n,r⟩ := (endpoint_iff epsilon_jump).mp ⟨_,s⟩
        obtain ⟨_,_,x,e,d⟩ := endpoint_sound epsilon_jump s
        obtain ⟨l,g⟩ := Bool.and_eq_true_iff.mp w
        have b := (inRange_iff epsilon_jump d).mp (Bool.and_eq_true_iff.mp g).2
        obtain ⟨N,h⟩ := pathLeaf_halts epsilon_jump (links_iff.mp l) r e b
        exact ⟨N,fun f hf => .leaf (h f hf)⟩
      next => exact t.impossible.elim
  | @join i u v w a b h p q =>
    obtain ⟨U,ij⟩ := u
    obtain ⟨V,kl⟩ := v
    obtain ⟨N,p⟩ := p
    obtain ⟨M,q⟩ := q
    refine ⟨max N M,fun f hf => ?_⟩
    have p := p f (by omega)
    have q := q f (by omega)
    dsimp only at p q
    change Hits (joinBlocks i (U,ij) (V,kl)) w at h
    match i with
    | 0 =>
      obtain ⟨_,_,t⟩ := Hits.split h
      obtain rfl := (ret_hits _).unique t
      exact p.mul q
    | 1 =>
      rw [joinBlocks] at h
      split at h
      next l =>
        obtain ⟨_,_,t⟩ := Hits.split h
        obtain ⟨_,_,t⟩ := t.split
        obtain ⟨_,_,t⟩ := t.split
        obtain rfl := (ret_hits _).unique t
        exact p.power q (List.length_pos_iff.mp l)
      next => exact h.impossible.elim
    | 2 =>
      rw [joinBlocks] at h
      split at h
      next l =>
        obtain ⟨_,_,t⟩ := Hits.split h
        obtain ⟨_,_,t⟩ := t.split
        obtain ⟨_,_,t⟩ := t.split
        obtain rfl := (ret_hits _).unique t
        exact p.self (List.length_pos_iff.mp l)
      next => exact h.impossible.elim
    | 3 =>
      rw [joinBlocks] at h
      split at h
      next l =>
        obtain ⟨_,_,t⟩ := Hits.split h
        obtain rfl := (ret_hits _).unique t
        exact p.next (List.length_pos_iff.mp l)
      next => exact h.impossible.elim
    | n+4 =>
      change Hits (emitIndex (U,ij) (V,kl)) w at h
      obtain ⟨x,c⟩ := blocks_ok a
      obtain ⟨y,d⟩ := blocks_ok b
      by_cases e : (blockFixed ij && blockSmall kl) = true
      · rw [emitIndex,if_pos e] at h
        obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp e
        obtain ⟨a',h',_⟩ := (fixedGuard_iff epsilon_jump (ij:=ij)).mp s
        obtain ⟨b',k',m⟩ := (indexGuard_iff epsilon_jump (ij:=kl)).mp t
        obtain rfl := qi_same c.name h'
        obtain rfl := qi_same d.name k'
        obtain ⟨_,_,t⟩ := Hits.split h
        obtain ⟨_,_,t⟩ := t.split
        obtain ⟨_,_,t⟩ := t.split
        obtain rfl := (ret_hits _).unique t
        exact p.index (pathLeaf_sound epsilon_jump f) q c.block d.block m
      · rw [emitIndex,if_neg e] at h
        exact h.impossible.elim

end Tm
end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.readName_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.readName_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.builds_ex
