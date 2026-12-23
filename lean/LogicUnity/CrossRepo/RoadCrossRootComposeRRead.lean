import LogicUnity.CrossRepo.RoadCrossRootComposeRPlace
/-!
# Walk names from terms, and the exponent of a literal block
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
variable {T : ℕ → Pat} {F : O → O} {U V W : Pat} {x y : O}

/-! ## The name of a term -/

def push (X : Pat) : Digits → Digits
  | [] => [(X,1)]
  | (Y,k)::r => if X = Y then (X,k+1)::r else (X,1)::(Y,k)::r

/-- The digits of a term. -/
def digs : Tm → Digits
  | z => []
  | pw e r => push (pTape e) (digs r)
  | ep f r => push (pTape (ep f z)) (digs r)

theorem push_fits {X : Pat} {e : O} {ds : Digits} (f : Fits factorRows ds y)
    (p : NonemptyDigits ds) (b : Block X (ω^e)) (d : InPlace factorRows (Calc.initial X))
    (l : y < ω^(e+1)) : Fits factorRows (push X ds) (ω^e+y) ∧ NonemptyDigits (push X ds) := by
  have one : ∀ {r : Digits} {y : O}, Fits X r y → NonemptyDigits r →
      Fits factorRows ((X,1)::r) (ω^e+y) ∧ NonemptyDigits ((X,1)::r) := by
    intro r y g q
    have := Fits.cons (k:=1) b d g
    rw [Nat.cast_one,mul_one] at this
    exact ⟨this,by
      intro u h
      rcases List.mem_cons.mp h with rfl|h
      exacts [Nat.one_pos,q u h]⟩
  cases f with
  | nil => exact one (.nil _) p
  | @cons _ Y y₁ y₂ k r v t g =>
    have kp : 0 < k := p (Y,k) List.mem_cons_self
    have pr : NonemptyDigits r := fun u h => p u (List.mem_cons_of_mem _ h)
    simp only [push]
    split_ifs with eq
    · subst eq
      obtain rfl := hasRankRaw_unique b.rank v.rank
      have w := Fits.cons (k:=k+1) b d g
      have e1 : ((k+1:ℕ):O) = 1+(k:O) := by exact_mod_cast Nat.add_comm k 1
      rw [e1,mul_add,mul_one,add_assoc] at w
      exact ⟨w,by
        intro u h
        rcases List.mem_cons.mp h with rfl|h
        exacts [Nat.succ_pos _,pr u h]⟩
    · obtain ⟨c,rfl⟩ := (RankLinked.ofBlock v).power
      have le : (ω:O)^c ≤ ω^c*(k:O)+y₂ :=
        (Ordinal.le_mul_left _ (by exact_mod_cast kp)).trans le_self_add
      have ce := Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp (le.trans_lt l))
      rcases ce.lt_or_eq with lt|rfl
      · exact one (.cons v (initial_below factor_block b v d.forget t
          ((opow_lt_opow_iff_right one_lt_omega0).mpr lt)) g) p
      · exact absurd (initial_unique factor_block b v d t) eq

theorem digs_fits : ∀ {t : Tm}, Nf t → val t < powerLimit →
    Fits factorRows (digs t) (val t) ∧ NonemptyDigits (digs t)
  | z,_,_ => ⟨.nil _,by simp [digs,NonemptyDigits]⟩
  | pw e r,h,l => by
    obtain ⟨a,b⟩ := digs_fits h.2.1 (lt_of_le_of_lt le_add_self l)
    have le : val e < powerLimit := lt_of_le_of_lt
      ((right_le_opow _ one_lt_omega0).trans le_self_add) l
    exact push_fits a b (pTape_block h.1 le) (pTape_place h.1 le) h.2.2.1
  | ep f r,h,l => by
    obtain ⟨a,b⟩ := digs_fits h.1 (lt_of_le_of_lt le_add_self l)
    have le : val (ep f z) < powerLimit := by
      rw [val_atom]; exact lt_of_le_of_lt le_self_add l
    have w := push_fits a b (pTape_block (nf_atom f) le) (pTape_place (nf_atom f) le)
      (by rw [val_atom]; exact h.2)
    rw [val_atom,eps_fix] at w
    exact w

/-- **The walk name of a term.** -/
def termName (T : ℕ → Pat) (fuel : ℕ) (t : Tm) : Option CutAddr :=
  endpointE T fuel (base++sumRows (digs t))

theorem termName_sound (g : Jumps T F) {t : Tm} {fuel : ℕ} {i : CutAddr} (h : Nf t)
    (l : val t < powerLimit) (e : termName T fuel t = some i) : denotesE T i (val t) :=
  endpointE_rank g e (digs_fits h l).1.body.rank

theorem termName_halts (g : Jumps T F) {t : Tm} (h : Nf t) (l : val t < powerLimit) :
    ∃ N, ∀ fuel, N ≤ fuel → (termName T fuel t).isSome = true := by
  have f : Fits (ceilingRows T 0) (digs t) (val t) :=
    (digs_fits h l).1.liftTo (.pre (List.prefix_append ..) (.refl _))
  exact endpointE_halts g (Walk.Fits.tape_reach g f)

/-! ## The exponent of a block -/

def unjump (p d x : ℕ) : ℕ := if x < 3 then x else if x = 3+min p d then 3 else x-d

def unlayer (p d : ℕ) (R : Pat) : Pat := R.map (mapRow (unjump p d))

theorem unlayer_relabel (p d : ℕ) (W : Pat) : unlayer p d (relabel p d W) = W := by
  have e : unjump p d ∘ jump p d = id := by
    funext i
    simp only [Function.comp_apply,unjump,jump,sh,id]
    split_ifs <;> omega
  unfold unlayer relabel
  rw [List.map_map]
  refine (List.map_congr_left fun r _ => ?_).trans (List.map_id W)
  simp [mapRow,List.map_map,e]

def scoreTm (P : Pat) : Option Tm :=
  match (PointerCover.Stack.score P).1 with
  | .zero => none
  | .oadd e _ _ => some (ofNote e)

def indexTm (A B : Tm) : Option Tm :=
  match A,nat B with
  | ep f z,some n => some (ep (f+PointerCover.Stack.pow (NONote.ofNat n)) z)
  | _,_ => none

def nextTm (A : Tm) : Tm :=
  match top A with
  | none => ep 0 z
  | some f => ep (f+NONote.ofNat 1) z

/-- One reading of a block with blocks read before and after position `i`. -/
def cutAt (rec : Pat → Option Tm) (U : Pat) (i : ℕ) : Option Tm :=
  let V := U.take i
  let R := U.drop i
  let W₀ := unlayer 0 i R
  let W₁ := unlayer 1 i R
  let j := slot V
  let W₂ := unlayer (j-3) (i+2) (R.drop 2)
  if 0 < i ∧ i < U.length then
    ((if U = product V W₀ then (rec V).bind fun A => (rec W₀).map fun B => add A B else none).orElse
      fun _ => (if U = layer 1 V W₁ then (rec V).bind fun A => (rec W₁).map fun B => mulPow A B
        else none)).orElse
      fun _ => if U = V++placed epsStep W₂ j then
        (rec V).bind fun A => (rec W₂).bind fun B => indexTm A B else none
  else none

def pureAlt (U : Pat) : Option Tm :=
  if U.all formOK && pureOK (stem++U) then scoreTm (stem++U) else none

def selfAlt (rec : Pat → Option Tm) (U : Pat) : Option Tm :=
  if U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast then
    (rec U.dropLast).map fun A => mulPow A A else none

def nextAlt (rec : Pat → Option Tm) (U : Pat) : Option Tm :=
  if U.take (U.length-2) ≠ [] ∧ U = Product.advance (U.take (U.length-2)) then
    (rec (U.take (U.length-2))).map nextTm else none

/-- **The exponent of a literal block**, read from its rows. `leaf` treats what cannot be cut. -/
def expo (leaf : Pat → Option Tm) : ℕ → Pat → Option Tm
  | 0,_ => none
  | k+1,U =>
    if U = [] then some z else
    if U = rootZero then some (ep 0 z) else
    ((((pureAlt U).orElse fun _ => selfAlt (expo leaf k) U).orElse
      fun _ => nextAlt (expo leaf k) U).orElse
      fun _ => firstSome (cutAt (expo leaf k) U) U.length).orElse fun _ => leaf U

/-- A term is the exponent of a block. -/
def Reads (U : Pat) (A : Tm) : Prop := Nf A ∧ Block U (ω^val A)

theorem Reads.pos (h : Reads U A) (l : U ≠ []) : 0 < val A :=
  positive_exponent h.2 (List.length_pos_iff.mpr l)

theorem Reads.unique (h : Reads U A) (b : Block U (ω^x)) : val A = x :=
  (isNormal_opow one_lt_omega0).strictMono.injective (hasRankRaw_unique h.2.rank b.rank)

theorem scoreTm_reads (l : Linked U) (v : Valid (stem++U)) (p : RawNodeProjection.Pure (stem++U)) :
    ∃ A, scoreTm (stem++U) = some A ∧ Reads U A := by
  have r := PointerCover.Stack.score_exact v p
  have b : Block U (PointerCover.Stack.score (stem++U)).repr :=
    ⟨l,BOPath.Projection.pure_ready v p,r⟩
  unfold scoreTm
  generalize PointerCover.Stack.score (stem++U) = s at b ⊢
  obtain ⟨o,nf⟩ := s
  change Block U o.repr at b
  cases o with
  | zero => exact absurd b.positive (lt_irrefl _)
  | oadd e n a =>
    refine ⟨_,rfl,?_⟩
    obtain ⟨p,q⟩ := ofNote_spec nf.fst
    refine ⟨p,?_⟩
    obtain ⟨c,hc⟩ := (RankLinked.ofBlock b).power
    have lo : (ω:O)^e.repr ≤ (ONote.oadd e n a).repr :=
      (Ordinal.le_mul_left _ (by exact_mod_cast n.pos)).trans le_self_add
    have hi : (ONote.oadd e n a).repr < (ω:O)^(e.repr+1) := by
      have up : (ONote.oadd e n a).repr = ω^e.repr*(n:O)+a.repr := rfl
      rw [up,opow_add_one]
      refine (add_lt_add_right nf.snd'.repr_lt _).trans_le ?_
      rw [←mul_add_one]
      exact mul_le_mul_right (by exact_mod_cast (natCast_lt_omega0 (n+1)).le) _
    rw [hc] at lo hi
    have e1 := (opow_le_opow_iff_right one_lt_omega0).mp lo
    have e2 := Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp hi)
    rw [q,le_antisymm e1 e2,←hc]
    exact b

theorem indexTm_spec {A B C : Tm} (h : indexTm A B = some C) (p : Reads V A) (q : Reads W B) :
    Reads (V++placed epsStep W (slot V)) C := by
  unfold indexTm at h
  split at h
  next f n e =>
    obtain rfl := Option.some.inj h
    refine ⟨nf_atom _,?_⟩
    have a := p.2
    rw [val_atom,eps_fix] at a
    have b := q.2
    rw [nat_val e] at b
    have w := epsilon_add a b
    rw [val_atom,eps_fix,NONote.repr_add,PointerCover.Stack.repr_pow]
    convert w using 4
    exact ONote.repr_ofNat n
  next => cases h

theorem Zone.pow {g : Option NONote} (h : Zone g x) : Zone g (ω^x) := by
  cases g with
  | none => exact ((opow_lt_opow_iff_right one_lt_omega0).mpr h).trans_eq (eps_fix 0)
  | some f => exact ⟨h.1.trans (right_le_opow _ one_lt_omega0),
      ((opow_lt_opow_iff_right one_lt_omega0).mpr h.2).trans_eq (eps_fix _)⟩

theorem nextTm_spec (p : Reads U A) (l : U ≠ []) : Reads (Product.advance U) (nextTm A) := by
  have big : ω ≤ (ω:O)^val A := by
    simpa using opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr (p.pos l))
  have w := p.2.advance big
  have t := (top_spec p.1).pow
  unfold nextTm
  cases q : top A with
  | none =>
    rw [q] at t
    rw [next_small big t] at w
    refine ⟨nf_atom _,?_⟩
    rw [val_atom,eps_fix]
    exact w
  | some f =>
    rw [q] at t
    rw [next_between t.1 t.2] at w
    refine ⟨nf_atom _,?_⟩
    rw [val_atom,eps_fix,NONote.repr_add]
    convert w using 3
    exact (ONote.repr_ofNat 1).trans Nat.cast_one

theorem Reads.mul (p : Reads V A) (q : Reads W B) : Reads (product V W) (add A B) := by
  obtain ⟨a,b⟩ := add_spec p.1 q.1
  refine ⟨a,?_⟩
  rw [b,opow_add]
  exact p.2.mul q.2

theorem Reads.power (p : Reads V A) (q : Reads W B) (l : V ≠ []) :
    Reads (layer 1 V W) (mulPow A B) := by
  obtain ⟨a,b⟩ := mulPow_spec p.1 q.1 (p.pos l)
  refine ⟨a,?_⟩
  rw [b,opow_mul]
  exact p.2.opow q.2 (List.length_pos_iff.mpr l)

theorem Reads.self (p : Reads V A) (l : V ≠ []) : Reads (Calc.ready V) (mulPow A A) := by
  obtain ⟨a,b⟩ := mulPow_spec p.1 p.1 (p.pos l)
  refine ⟨a,?_⟩
  rw [b]
  exact powerBody_block (d:=true) p.2 p.2 (List.length_pos_iff.mpr l) (fun _ => rfl)

theorem orElse_cases {α : Type} {a : Option α} {b : Unit → Option α} {c : α}
    (h : a.orElse b = some c) : a = some c ∨ b () = some c := by
  cases a with
  | none => exact .inr h
  | some v => exact .inl h

theorem cutAt_reads {rec : Pat → Option Tm} (r : ∀ {U A}, rec U = some A → Reads U A) {i : ℕ}
    (h : cutAt rec U i = some A) : Reads U A := by
  unfold cutAt at h
  dsimp only at h
  split at h
  next lt =>
    have ne : U.take i ≠ [] := by
      intro e
      have := congrArg List.length e
      rw [List.length_take,List.length_nil] at this
      omega
    rcases orElse_cases h with h|h
    · rcases orElse_cases h with h|h
      · split at h
        next e =>
          obtain ⟨a,p,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨b,q,rfl⟩ := Option.map_eq_some_iff.mp h
          rw [e]; exact (r p).mul (r q)
        next => cases h
      · split at h
        next e =>
          obtain ⟨a,p,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨b,q,rfl⟩ := Option.map_eq_some_iff.mp h
          rw [e]; exact (r p).power (r q) ne
        next => cases h
    · split at h
      next e =>
        obtain ⟨a,p,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b,q,h⟩ := Option.bind_eq_some_iff.mp h
        rw [e]; exact indexTm_spec h (r p) (r q)
      next => cases h
  next => cases h

/-- **Soundness of the parser**, for any sound treatment of the leaves. -/
theorem expo_reads {leaf : Pat → Option Tm} (r : ∀ {U A}, leaf U = some A → Reads U A) :
    ∀ k {U A}, expo leaf k U = some A → Reads U A
  | 0,_,_,h => by cases h
  | k+1,U,A,h => by
    have ih := @expo_reads leaf r k
    unfold expo at h
    split at h
    next e => obtain rfl := Option.some.inj h; subst e; exact ⟨trivial,by simpa [val] using unit⟩
    split at h
    next e =>
      obtain rfl := Option.some.inj h
      subst e
      refine ⟨nf_atom _,?_⟩
      rw [val_atom,eps_fix]
      exact rootZero_block
    rcases orElse_cases h with h|h
    · rcases orElse_cases h with h|h
      · rcases orElse_cases h with h|h
        · rcases orElse_cases h with h|h
          · unfold pureAlt at h
            split at h
            next e =>
              obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
              obtain ⟨v,p⟩ := pureOK_iff.mp b
              obtain ⟨B,q,w⟩ := scoreTm_reads (links_iff.mp a) v p
              rw [q] at h
              exact Option.some.inj h ▸ w
            next => cases h
          · unfold selfAlt at h
            split at h
            next e =>
              obtain ⟨B,p,rfl⟩ := Option.map_eq_some_iff.mp h
              rw [e.2]; exact (ih p).self e.1
            next => cases h
        · unfold nextAlt at h
          split at h
          next e =>
            obtain ⟨B,p,rfl⟩ := Option.map_eq_some_iff.mp h
            rw [e.2]; exact nextTm_spec (ih p) e.1
          next => cases h
      · obtain ⟨i,h⟩ := firstSome_some h
        exact cutAt_reads (fun h => ih h) h
    · exact r h

end Tm
end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.termName_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.termName_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.expo_reads
