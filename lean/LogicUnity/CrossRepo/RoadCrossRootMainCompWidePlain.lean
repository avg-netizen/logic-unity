import LogicUnity.CrossRepo.RoadCrossRootMainCompWideType
/-!
# The wide reader, the comparisons and the terms, in plain form

`Wide.leafA`, `cmpC` and `Wide.cmpJ` are fast programs: they use tables of delayed values (`Thunk`), and terms `Te Ix`, `Te NA` whose letters carry proofs. Here each is equal to a program without tables and with terms `Wide.Tm`:

* `wdT_eq`: the readings of a word without the table. `rdF_plain`: the exponent of a block by `rdP`, the reader `blF` without the table.
* `expM`, `valG`: the exponents of blocks and the terms of ranks with values in `Tm`. `expM_eq`, `valP_eq`, `valW_eq`: they are the images of `expP`, `valP`, `valW`. A normal term is determined by its value (`Tm.inj`), so it is enough that both sides are normal and have the same value.
* `cmpC_plain`, `cmpJ_plain`: the comparisons with these terms.
-/
set_option linter.all false
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open RawStableFrontier RawCallOrder RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot.Walk Calc.Gen Calc.Gen.Wide
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te unLift childOf AtomsOk)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc (firstSome stableOK isolatedOK)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
abbrev WT := Calc.Gen.Wide.Tm

/-! ## Words and blocks without tables -/

section words
variable (rb : Rb) (a : At) (Ks : List SK)
theorem wdB_congr {rec rec' : ℕ → Pat → List (Ke × List It)} {S : Pat} (h : ∀ j X, X.length < S.length → rec j X = rec' j X) (j : ℕ) : wdB rb a Ks rec j S = wdB rb a Ks rec' j S := by
  unfold wdB
  split
  swap
  · rfl
  congr 2
  refine List.flatMap_congr fun i m => ?_
  have l := List.mem_range.mp m
  by_cases z : i = 0
  · rw [if_pos z,if_pos z]
  · rw [if_neg z,if_neg z,h j (S.take i) (by rw [List.length_take]; omega),h (j+i) (S.drop i) (by rw [List.length_drop]; omega)]
theorem wdF_long : ∀ (m n j : ℕ) (S : Pat), S.length < m → S.length < n → wdF rb a Ks m j S = wdF rb a Ks n j S
  | 0,_,_,_,h,_ => absurd h (Nat.not_lt_zero _)
  | _+1,0,_,_,_,h => absurd h (Nat.not_lt_zero _)
  | m+1,n+1,j,S,h,k => wdB_congr rb a Ks (fun j X l => wdF_long m n j X (by omega) (by omega)) j
theorem wlk_eq : ∀ (l : List (ℕ × Pat)) (j : ℕ) (S : Pat), wlk rb a Ks (wtab rb a Ks l) j S = wdF rb a Ks (S.length+1) j S := by
  intro l
  induction l with
  | nil => intro j S; rfl
  | cons p l ih =>
    intro j S
    obtain ⟨j',S'⟩ := p
    unfold wlk
    rw [wtab]
    by_cases e : (j',S') = (j,S)
    · rw [List.find?_cons_of_pos (by simpa using e)]
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      show wdB rb a Ks (wlk rb a Ks (wtab rb a Ks l)) j' S' = wdB rb a Ks (wdF rb a Ks S'.length) j' S'
      exact wdB_congr rb a Ks (fun i X q => (ih i X).trans (wdF_long rb a Ks _ _ i X (Nat.lt_succ_self _) q)) j'
    · rw [List.find?_cons_of_neg (by simpa using e)]
      exact ih j S
/-- **The table of readings changes nothing.** -/
theorem wdT_eq (j : ℕ) (S : Pat) : wdT rb a Ks j S = wdF rb a Ks (S.length+1) j S := wlk_eq rb a Ks _ j S
end words

/-! ## Terms -/

/-- `t·ω`. -/
def mulO (t : WT) : WT := if t = .z then .z else mulPow t oneT
theorem mulO_spec {t : WT} (h : t.Nf) : (mulO t).Nf ∧ (mulO t).val = t.val*ω := by
  unfold mulO
  split_ifs with c
  · subst c; exact ⟨nz_z,by rw [vz,zero_mul]⟩
  · obtain ⟨p,q⟩ := mulPow_spec h one_spec.1 (Tm.pos_of c)
    exact ⟨p,by rw [q,one_spec.2,opow_one]⟩
section hom
variable {s t : Te Ix} {s' t' : Te NA}
theorem ofT_add (h : Nz s) (k : Nz t) : ofT (Te.add s t) = add (ofT s) (ofT t) := by
  obtain ⟨n,v⟩ := Te.add_spec h k
  obtain ⟨a,b⟩ := ofT_spec n
  obtain ⟨p,q⟩ := add_spec (ofT_spec h).1 (ofT_spec k).1
  exact Tm.inj _ _ a p (by rw [b,q,(ofT_spec h).2,(ofT_spec k).2]; exact v)
theorem ofT_mulPow (h : Nz s) (k : Nz t) (l : 0 < vl s) : ofT (Te.mulPow s t) = mulPow (ofT s) (ofT t) := by
  obtain ⟨n,v⟩ := Te.mulPow_spec h k l
  obtain ⟨a,b⟩ := ofT_spec n
  obtain ⟨p,q⟩ := mulPow_spec (ofT_spec h).1 (ofT_spec k).1 (by rw [(ofT_spec h).2]; exact l)
  exact Tm.inj _ _ a p (by rw [b,q,(ofT_spec h).2,(ofT_spec k).2]; exact v)
theorem ofT_pow (h : Nz s) : ofT (Te.pow s) = pow (ofT s) := by
  obtain ⟨n,v⟩ := Te.pow_spec h
  obtain ⟨a,b⟩ := ofT_spec n
  obtain ⟨p,q⟩ := pow_spec (ofT_spec h).1
  exact Tm.inj _ _ a p (by rw [b,q,(ofT_spec h).2]; exact v)
theorem ofT_one : ofT (Te.one : Te Ix) = oneT := by
  obtain ⟨n,v⟩ := Te.one_spec (κ:=Ix.pos)
  obtain ⟨a,b⟩ := ofT_spec n
  exact Tm.inj _ _ a one_spec.1 (by rw [b,one_spec.2]; exact v)
theorem ofT_mulO (h : Nz s) : ofT (Te.mulT s (Te.pow Te.one)) = mulO (ofT s) := by
  obtain ⟨n,v⟩ := Te.mulT_spec h omega_spec.1
  obtain ⟨a,b⟩ := ofT_spec n
  obtain ⟨p,q⟩ := mulO_spec (ofT_spec h).1
  have w := omega_spec.2
  rw [vl] at w
  exact Tm.inj _ _ a p (by rw [b,q,(ofT_spec h).2,vl,v,w])
theorem ofT_cmp (h : Nz s) (k : Nz t) : cmpT (ofT s) (ofT t) = Te.cmp s t := by
  have a := cmpT_spec (ofT_spec h).1 (ofT_spec k).1
  have b := Te.cmp_spec h k
  rw [(ofT_spec h).2,(ofT_spec k).2] at a
  exact a.inj b
theorem back_add (h : Nw s') (k : Nw t') : Wide.back (Te.add s' t') = add (Wide.back s') (Wide.back t') := by
  obtain ⟨n,v⟩ := Te.add_spec h k
  obtain ⟨a,b⟩ := back_spec n
  obtain ⟨p,q⟩ := add_spec (back_spec h).1 (back_spec k).1
  exact Tm.inj _ _ a p (by rw [b,q,(back_spec h).2,(back_spec k).2]; exact v)
theorem back_pow (h : Nw s') : Wide.back (Te.pow s') = pow (Wide.back s') := by
  obtain ⟨n,v⟩ := Te.pow_spec h
  obtain ⟨a,b⟩ := back_spec n
  obtain ⟨p,q⟩ := pow_spec (back_spec h).1
  exact Tm.inj _ _ a p (by rw [b,q,(back_spec h).2]; exact v)
theorem back_one : Wide.back (Te.one : Te NA) = oneT := by
  obtain ⟨n,v⟩ := Te.one_spec (κ:=NA.pos)
  obtain ⟨a,b⟩ := back_spec n
  exact Tm.inj _ _ a one_spec.1 (by rw [b,one_spec.2]; exact v)
theorem back_mulO (h : Nw s') : Wide.back (Te.mulT s' (Te.pow Te.one)) = mulO (Wide.back s') := by
  obtain ⟨n,v⟩ := Te.mulT_spec h omegaW_spec.1
  obtain ⟨a,b⟩ := back_spec n
  obtain ⟨p,q⟩ := mulO_spec (back_spec h).1
  have w := omegaW_spec.2
  rw [vw] at w
  exact Tm.inj _ _ a p (by rw [b,q,(back_spec h).2,vw,v,w])
theorem back_cmp (h : Nw s') (k : Nw t') : cmpT (Wide.back s') (Wide.back t') = Te.cmp s' t' := by
  have a := cmpT_spec (back_spec h).1 (back_spec k).1
  have b := Te.cmp_spec h k
  rw [(back_spec h).2,(back_spec k).2] at a
  exact a.inj b
end hom

theorem orElse_map {α β : Type} (φ : α → β) (a : Option α) (b : Unit → Option α) : (a.orElse b).map φ = (a.map φ).orElse fun _ => (b ()).map φ := by cases a <;> rfl
theorem firstSome_map {α β : Type} (φ : α → β) (g : ℕ → Option α) : ∀ n, (firstSome g n).map φ = firstSome (fun m => (g m).map φ) n
  | 0 => rfl
  | n+1 => by rw [firstSome,firstSome,orElse_map,firstSome_map φ g n]
theorem firstSome_ext {α : Type} {g h : ℕ → Option α} (e : ∀ m, g m = h m) (n : ℕ) : firstSome g n = firstSome h n := by rw [funext e]

/-! ### The exponent of a block -/

/-- A term over the notes, with values in `Tm`. -/
def ofC : Compose.Tm → WT
  | .z => .z
  | .pw e r => .pw (ofC e) (ofC r)
  | .ep f r => .at (mkI (noteT f)) (ofC r)
theorem ofC_eq : ∀ t : Compose.Tm, ofT (ofTmZ t) = ofC t
  | .z => rfl
  | .pw e r => by rw [ofTmZ,ofC,← ofC_eq e,← ofC_eq r]; rfl
  | .ep f r => by rw [ofTmZ,ofC,← ofC_eq r]; rfl
def cutE (rec : Pat → Option WT) (U : Pat) (i : ℕ) : Option WT :=
  if 0 < i ∧ i < U.length then
    (if U = product (U.take i) (unlayer 0 i (U.drop i)) then (rec (U.take i)).bind fun A => (rec (unlayer 0 i (U.drop i))).map fun B => add A B else none).orElse
      fun _ => if U = layer 1 (U.take i) (unlayer 1 i (U.drop i)) then (rec (U.take i)).bind fun A => (rec (unlayer 1 i (U.drop i))).map fun B => mulPow A B else none
  else none
/-- `expP` with values in `Tm`. -/
def expM : ℕ → Pat → Option WT
  | 0,_ => none
  | k+1,U => (((((Compose.Tm.expo (Calc.Gen.pathQ (rowsFuel U.length)) (U.length+1) U).map ofC).orElse fun _ => (descT U).map fun D => Tm.at (ofD D) .z).orElse
      fun _ => if U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast then (expM k U.dropLast).map fun A => mulPow A A else none).orElse
        fun _ => firstSome (cutE (expM k) U) U.length)

theorem bind_img {α β δ : Type} (φ : α → β) {a : Option α} {k : α → Option δ} {k' : β → Option δ} (h : ∀ t, a = some t → k t = k' (φ t)) : a.bind k = (a.map φ).bind k' := by
  cases a with
  | none => rfl
  | some t => exact h t rfl
theorem take_ne {U : Pat} {i : ℕ} (h : 0 < i ∧ i < U.length) : U.take i ≠ [] := by
  intro e
  have := congrArg List.length e
  rw [List.length_take,List.length_nil] at this
  omega
theorem ite_map {α β : Type} (φ : α → β) (c : Prop) [Decidable c] (a : Option α) : (if c then a else none).map φ = if c then a.map φ else none := by split <;> rfl
theorem descI_eq (U : Pat) : (descI U).map ofT = (descT U).map fun D => Tm.at (ofD D) .z := by
  unfold descI
  split
  next e => rw [e]; rfl
  next D e => exact (congrArg (Option.map fun D => Tm.at (ofD D) .z) e).symm
theorem cutE_eq {rec : Pat → Option (Te Ix)} {rec' : Pat → Option WT} (e : ∀ U, (rec U).map ofT = rec' U) (r : ∀ {U A}, rec U = some A → ReadsP U A) (U : Pat) (i : ℕ) :
    (cutMul rec U i).map ofT = cutE rec' U i := by
  unfold cutMul cutE
  dsimp only
  rw [ite_map]
  split
  swap
  · rfl
  next l =>
  rw [orElse_map,ite_map,ite_map]
  congr 1
  · split
    swap
    · rfl
    rw [← e,← e,Option.map_bind]
    refine bind_img ofT fun A p => ?_
    cases q : rec (unlayer 0 i (U.drop i)) with
    | none => rfl
    | some B => exact congrArg some (ofT_add (r p).1 (r q).1)
  · funext _
    split
    swap
    · rfl
    rw [← e,← e,Option.map_bind]
    refine bind_img ofT fun A p => ?_
    cases q : rec (unlayer 1 i (U.drop i)) with
    | none => rfl
    | some B => exact congrArg some (ofT_mulPow (r p).1 (r q).1 ((r p).pos (take_ne l)))
/-- **The exponents with values in `Tm`** are the images of the exponents. -/
theorem expM_eq : ∀ k U, (expP k U).map ofT = expM k U
  | 0,_ => rfl
  | k+1,U => by
    have ih := expM_eq k
    rw [expP,expM,orElse_map,orElse_map,orElse_map,firstSome_map,descI_eq]
    congr 1
    · congr 1
      · congr 1
        rw [asmI,Option.map_map]
        exact congrArg (fun f => Option.map f _) (funext ofC_eq)
      · funext _
        rw [selfP,ite_map]
        split
        swap
        · rfl
        next c =>
        rw [← ih]
        cases q : expP k U.dropLast with
        | none => rfl
        | some A => exact congrArg some (ofT_mulPow (expP_reads q).1 (expP_reads q).1 ((expP_reads q).pos c.1))
    · funext _
      exact firstSome_ext (fun i => cutE_eq ih (fun h => expP_reads h) U i) _

/-! ### The reader of the wide blocks -/

/-- The exponents that `blB` takes from `expQF`, with values in `Tm`. -/
def blP (rb : Rb) (U : Pat) : Wide.Ab := grp (((expM (U.length+1) U).toList.map fun t => (t,nte t U [])) ++ (ansF rb U ++
  (List.range U.length).flatMap fun i => if i = 0 then [] else
    ansM rb U (U.take i) (Calc.Gen.unlift i (U.drop i)) ++ (ansP rb U (U.take i) (unlayer 1 i (U.drop i)) ++
      (ansU rb U (U.take i) ++ ansB rb U (U.take i) (U.drop i) (4+i)))))
theorem blB_eq (rb : Rb) (U : Pat) : blB rb U = blP rb U := by
  unfold blB blP
  rw [expQF_eq,← expM_eq]
  congr 2
  show List.map _ (expP (U.length+1) U).toList = _
  cases expP (U.length+1) U <;> rfl
/-- `rdF` without the table. -/
def rdP (U : Pat) : Option WT := (blF (U.length+1) U).head?.map (·.1)
/-- **The table of blocks changes nothing.** -/
theorem rdF_plain (U : Pat) : rdF U = rdP U := by
  refine Option.ext fun t => rdF_iff.trans ⟨?_,?_⟩
  · rintro ⟨B,e,x⟩
    obtain ⟨L,m,_⟩ := blF_cmp _ U (Nat.lt_succ_self _) B t e x
    have p := blF_snd (U.length+1) U
    unfold rdP
    cases hl : blF (U.length+1) U with
    | nil => rw [hl] at m; cases m
    | cons u l =>
      obtain ⟨A,e',x'⟩ := (p u (by rw [hl]; exact List.mem_cons_self)).1
      rw [List.head?_cons,Option.map_some,ex_unique x x' (e.trans e'.symm)]
  · intro h
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (blF_snd _ U u (List.mem_of_mem_head? hu)).1

/-! ### The terms of the ranks -/

def omG (rec : Pat → Option WT) (P : Pat) : Option WT :=
  if P = omegaPointer (P.dropLast.drop 2) ∧ stableOK (base++P.dropLast.drop 2) = true ∧ isolatedOK (P.dropLast.drop 2) = true ∧ 0 < (P.dropLast.drop 2).length then
    (rec (base++P.dropLast.drop 2)).map mulO else none
def sumG (rec : Pat → Option WT) (P : Pat) (c : ℕ) : Option WT :=
  if (2 < c ∧ c < P.length) ∧ P = inflate (P.take c) (unLift (c-2) (P.drop c)) ∧ stableOK (P.take c) = true ∧ isolatedOK (unLift (c-2) (P.drop c)) = true then
    (rec (P.take c)).bind fun s => (rec (base++unLift (c-2) (P.drop c))).map fun t => add s t else none
def backG (rec : Pat → Option WT) (P : Pat) : Option WT :=
  (childOf P).bind fun Q => (rec Q).map fun t => if Raw.case P = .successor then add t oneT else t
/-- The search for the term of a rank, from any reader of the leaves. `valP` and `valW` are two cases. -/
def valG (lf : Pat → Option WT) : ℕ → Pat → Option WT
  | 0,_ => none
  | k+1,P => if OmegaLinedSeeds.patternSyntax P = true then
      (((lf P).orElse fun _ => omG (valG lf k) P).orElse fun _ => firstSome (sumG (valG lf k) P) P.length).orElse fun _ => backG (valG lf k) P
    else none
/-- The leaves of `OrdP`. -/
def lfP (P : Pat) : Option WT := ((noteFor P).map fun m => ofC (Compose.Tm.ofNote m.1)).orElse fun _ =>
  if P = stem ++ P.drop 3 then (expM ((P.drop 3).length+1) (P.drop 3)).map pow else none
/-- The leaves of `OrdW`. -/
def lfW (P : Pat) : Option WT := ((noteFor P).map fun m => noteT m).orElse fun _ => if P = stem ++ P.drop 3 then (rdP (P.drop 3)).map pow else none
theorem leafP_eq (P : Pat) : (leafP P).map ofT = lfP P := by
  rw [leafP,lfP,orElse_map,ite_map,Option.map_map]
  congr 1
  · exact congrArg (fun f => Option.map f _) (funext fun m => ofC_eq _)
  · funext _
    split
    swap
    · rfl
    rw [← expM_eq]
    show Option.map ofT (Option.map Te.pow (expP _ _)) = _
    cases q : expP ((P.drop 3).length+1) (P.drop 3) with
    | none => rfl
    | some A => exact congrArg some (ofT_pow (expP_reads q).1)
theorem leafW_eq (P : Pat) : (leafW P).map Wide.back = lfW P := by
  rw [leafW,lfW,orElse_map,ite_map,Option.map_map]
  congr 1
  · exact congrArg (fun f => Option.map f _) (funext fun m => back_toW _ _)
  · funext _
    split
    swap
    · rfl
    rw [← rdF_plain,rdF_eq,rdW]
    split
    next e => rw [e]; rfl
    next t e =>
      refine Eq.trans ?_ (congrArg (Option.map Wide.pow) e).symm
      have n := toW_spec t (rdX_reads e).1.1
      show some (Wide.back (Te.pow (toW t _))) = some (pow t)
      rw [back_pow n.1,back_toW]
section val
variable {ι : Type} {op : Pat → Option (Te ι)}
theorem valP_eq : ∀ k P, (valP k P).map ofT = valG lfP k P
  | 0,_ => rfl
  | k+1,P => by
    have ih := valP_eq k
    rw [valP,valG,ite_map]
    split
    swap
    · rfl
    rw [orElse_map,orElse_map,orElse_map,firstSome_map,leafP_eq]
    congr 1
    · congr 1
      · congr 1
        funext _
        rw [omegaV,omG,ite_map]
        split
        swap
        · rfl
        rw [← ih]
        cases q : valP k (base++P.dropLast.drop 2) with
        | none => rfl
        | some t => exact congrArg some (ofT_mulO (valP_sound _ q).nf)
      · funext _
        refine firstSome_ext (fun c => ?_) _
        rw [sumV,sumG,ite_map]
        split
        swap
        · rfl
        rw [← ih,← ih,Option.map_bind]
        refine bind_img ofT fun s p => ?_
        cases q : valP k (base++unLift (c-2) (P.drop c)) with
        | none => simp only [Function.comp,q]; rfl
        | some t => simp only [Function.comp,q]; exact congrArg some (ofT_add (valP_sound _ p).nf (valP_sound _ q).nf)
    · funext _
      rw [backV,backG,Option.map_bind]
      refine congrArg _ (funext fun Q => ?_)
      rw [← ih]
      show Option.map ofT (Option.map _ (valP k Q)) = _
      cases q : valP k Q with
      | none => rfl
      | some t =>
        refine congrArg some ?_
        dsimp only
        split
        · rw [ofT_add (valP_sound _ q).nf (Te.one_spec (κ:=Ix.pos)).1,ofT_one]
        · rfl
theorem valW_eq : ∀ k P, (valW k P).map Wide.back = valG lfW k P
  | 0,_ => rfl
  | k+1,P => by
    have ih := valW_eq k
    rw [valW,valG,ite_map]
    split
    swap
    · rfl
    rw [orElse_map,orElse_map,orElse_map,firstSome_map,leafW_eq]
    congr 1
    · congr 1
      · congr 1
        funext _
        rw [omegaW,omG,ite_map]
        split
        swap
        · rfl
        rw [← ih]
        cases q : valW k (base++P.dropLast.drop 2) with
        | none => rfl
        | some t => exact congrArg some (back_mulO (valW_sound _ q).nf)
      · funext _
        refine firstSome_ext (fun c => ?_) _
        rw [sumW,sumG,ite_map]
        split
        swap
        · rfl
        rw [← ih,← ih,Option.map_bind]
        refine bind_img Wide.back fun s p => ?_
        cases q : valW k (base++unLift (c-2) (P.drop c)) with
        | none => simp only [Function.comp,q]; rfl
        | some t => simp only [Function.comp,q]; exact congrArg some (back_add (valW_sound _ p).nf (valW_sound _ q).nf)
    · funext _
      rw [backW,backG,Option.map_bind]
      refine congrArg _ (funext fun Q => ?_)
      rw [← ih]
      show Option.map Wide.back (Option.map _ (valW k Q)) = _
      cases q : valW k Q with
      | none => rfl
      | some t =>
        refine congrArg some ?_
        dsimp only
        split
        · rw [back_add (valW_sound _ q).nf (Te.one_spec (κ:=NA.pos)).1,back_one]
        · rfl
end val

/-! ## The comparisons -/

/-- The first term found below a budget. -/
def pickG (lf : Pat → Option WT) (f : ℕ) (P : Pat) : Option WT := firstSome (fun m => valG lf m P) f
theorem pickTe_eq (f : ℕ) (P : Pat) : (pickTe f P).map ofT = pickG lfP f P := by
  rw [pickTe,pickG,firstSome_map]; exact firstSome_ext (fun m => valP_eq m P) f
def midG (A : ℕ → Pat) (f : ℕ) (P Q : Pat) : Option Ordering :=
  (pickG lfP f P).bind fun t => (pickN A f Q).bind fun j => firstSome (fun n =>
    (pickG lfP f (nthT n)).bind fun s => (pickN A f (nthT n)).bind fun i => joinO (cmpT t s) (cmpE epsStep i j)) f
theorem cmpMid_plain (A : ℕ → Pat) (f : ℕ) (P Q : Pat) : cmpMid A f P Q = midG A f P Q := by
  rw [cmpMid,midG,← pickTe_eq]
  refine bind_img ofT fun t p => congrArg _ (funext fun j => firstSome_ext (fun n => ?_) f)
  rw [← pickTe_eq]
  exact bind_img ofT fun s q => by rw [ofT_cmp (pickTe_spec p).nf (pickTe_spec q).nf]
def cmpG' (A : ℕ → Pat) (f : ℕ) (P Q : Pat) : Option Ordering :=
  ((((pickN A f P).bind fun i => (pickN A f Q).map fun j => cmpE epsStep i j).orElse
    fun _ => (pickG lfP f P).bind fun s => (pickG lfP f Q).map fun t => cmpT s t).orElse
    fun _ => midG A f P Q).orElse fun _ => (midG A f Q P).map Ordering.swap
theorem term_img {ι : Type} {a b : Option ι} {φ : ι → WT} {c : ι → ι → Ordering} (h : ∀ s t, a = some s → b = some t → cmpT (φ s) (φ t) = c s t) :
    (a.bind fun s => b.map fun t => c s t) = (a.map φ).bind fun s => (b.map φ).map fun t => cmpT s t :=
  bind_img φ fun s p => by
    cases b with
    | none => rfl
    | some t => exact congrArg some (h s t p rfl).symm
theorem cmpC_plain (A : ℕ → Pat) (f : ℕ) (P Q : Pat) : cmpC A f P Q = cmpG' A f P Q := by
  rw [cmpC,cmpG',cmpMid_plain,cmpMid_plain,← pickTe_eq,← pickTe_eq,term_img fun s t p q => ofT_cmp (pickTe_spec p).nf (pickTe_spec q).nf]
theorem cmpJ_plain (A : ℕ → Pat) (f : ℕ) (P Q : Pat) :
    cmpJ A f P Q = ((valG lfW f P).bind fun s => (valG lfW f Q).map fun t => cmpT s t).orElse fun _ => cmpG' A f P Q := by
  rw [cmpJ,cmpC_plain,valWF_eq,← valW_eq,← valW_eq,term_img fun s t p q => back_cmp (valW_sound _ p).nf (valW_sound _ q).nf]

/-! ## The leaf tests -/

theorem rdF_some (U : Pat) : (rdF U).isSome = (rdP U).isSome := by rw [rdF_plain]
/-- `leafAB` in plain form. -/
theorem leafAB_plain (U : Pat) : leafAB U = (leafCB U || (rdP U).isSome) := by rw [leafAB,leafBF_eq,rdF_plain]
theorem leafA_plain (P : Pat) : leafA P = (leafK P || (decide (P = stem ++ P.drop 3) && blkCB (fun U => leafCB U || (rdP U).isSome) ((P.drop 3).length+1) (P.drop 3))) := by
  rw [leafA,Tool.leafKR_eq,blkAQ,show leafAB = fun U => leafCB U || (rdP U).isSome from funext leafAB_plain]
/-- The test for the leaves of `OrdW`: the term of a leaf is not needed. -/
theorem leafWB_plain (P : Pat) : leafWB P = (lfW P).isSome := by rw [leafWB,← leafW_eq,Option.isSome_map]
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
