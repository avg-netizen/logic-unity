import LogicUnity.CrossRepo.RoadCrossRootMainCompRead
/-!
# The names: the programs are computable

Operations on names, canonical names, and the translator `nameCl`.
The statements `c_…`, `r_…`, `m_…` are generated, one for each definition on which the translator depends, and proved by the tactics of `RoadCrossRootMainCompTac`. `c_f` says that `f` is `Computable`; `r_f`, for an `f` with functions or budgeted searches among its arguments, is a rule for `RC`; `m_f` is a mutual recursion. The parts with a heading are written by hand.
-/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.TrackA.Raw
variable {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}

/-! ### Terms over `Fin n` as terms over `ℕ` -/
namespace TeUp
open Compose Compose.Te
variable {n : ℕ} {π : ℕ → Pat}
theorem up_z {t : Te (Fin n)} : up t = .z ↔ t = .z := by cases t <;> simp [up]
theorem up_inj : ∀ {s t : Te (Fin n)}, up s = up t → s = t
  | .z,.z,_ => rfl
  | .pw a b,.pw c d,h => by rw [up,up] at h; injection h with h k; rw [up_inj h,up_inj k]
  | .ep a b,.ep c d,h => by rw [up,up] at h; injection h with h k; rw [Fin.ext h,up_inj k]
  | .z,.pw _ _,h => by cases h
  | .z,.ep _ _,h => by cases h
  | .pw _ _,.z,h => by cases h
  | .ep _ _,.z,h => by cases h
  | .pw _ _,.ep _ _,h => by cases h
  | .ep _ _,.pw _ _,h => by cases h
theorem up_cons (e r : Te (Fin n)) : up (cons e r) = cons (up e) (up r) := by
  unfold cons
  split
  · rfl
  · rename_i h
    split
    · rename_i f g r' q
      cases e with
      | ep a b => rw [up] at q; injection q with q q'; exact absurd (by rw [up_z.mp q']) (h a)
      | _ => cases q
    · rfl
theorem up_split (t : Te (Fin n)) : split (up t) = (split t).map fun p => (up p.1,up p.2) := by cases t <;> rfl
theorem up_vs : ∀ (t : Te (Fin n)) f, vsEps (up t) f.1 = vsEps t f
  | .z,_ => rfl
  | .pw e _,f => by rw [up,vsEps,vsEps,up_vs e f]
  | .ep g r,f => by rw [up,vsEps,vsEps]; simp only [Fin.lt_def,up_z]
theorem up_cmp : ∀ s t : Te (Fin n), cmp (up s) (up t) = cmp s t
  | .z,.z => rfl
  | .z,.pw _ _ => rfl
  | .z,.ep _ _ => rfl
  | .pw _ _,.z => rfl
  | .ep _ _,.z => rfl
  | .pw a b,.pw c d => by rw [up,up,Te.cmp,Te.cmp,up_cmp a c,up_cmp b d]
  | .pw a b,.ep c d => by rw [up,up,Te.cmp,Te.cmp,up_vs]
  | .ep a b,.pw c d => by rw [up,up,Te.cmp,Te.cmp,up_vs]
  | .ep a b,.ep c d => by rw [up,up,Te.cmp,Te.cmp,up_cmp b d]; simp only [Fin.lt_def]
theorem up_place (e s : Te (Fin n)) : up (place e s) = place (up e) (up s) := by
  unfold place
  rw [up_split]
  cases h : split s with
  | none => exact up_cons _ _
  | some p => simp only [Option.map_some,up_cmp]; split; · rfl
              exact up_cons _ _
theorem up_add : ∀ a b : Te (Fin n), up (add a b) = add (up a) (up b)
  | .z,_ => rfl
  | .pw e r,b => by rw [add,up_place,up_add r b,up,add]
  | .ep f r,b => by rw [add,up_place,up_add r b]; rfl
theorem up_pow (e : Te (Fin n)) : up (pow e) = pow (up e) := up_cons _ _
theorem up_sub : ∀ a d : Te (Fin n), up (sub a d) = sub (up a) (up d)
  | .z,_ => rfl
  | .pw e r,d => by
    rw [Te.sub,up,Te.sub,up_split]
    cases h : split d with
    | none => rfl
    | some p => simp only [Option.map_some,up_cmp]; split; · exact up_sub _ _
                rfl
  | .ep f r,d => by
    rw [Te.sub,up,Te.sub,up_split]
    cases h : split d with
    | none => rfl
    | some p =>
      simp only [Option.map_some,show (Te.ep f.1 Te.z : Te ℕ) = up (.ep f .z) from rfl,up_cmp]; split; · exact up_sub _ _
      rfl
theorem up_lead (t : Te (Fin n)) : up (lead t) = lead (up t) := by
  unfold lead; rw [up_split]; cases split t <;> rfl
theorem up_mulPow (a b : Te (Fin n)) : up (mulPow a b) = mulPow (up a) (up b) := by
  unfold mulPow; simp only [up_z]; split; · rfl
  rw [up_pow,up_add,up_lead]
theorem up_top : ∀ t : Te (Fin n), top (up t) = (top t).map Fin.val
  | .z => rfl
  | .pw e _ => up_top e
  | .ep _ _ => rfl
theorem up_sz : ∀ t : Te (Fin n), sz (up t) = sz t
  | .z => rfl
  | .pw e r => by rw [up,sz,sz,up_sz e,up_sz r]
  | .ep _ r => by rw [up,sz,sz,up_sz r]
theorem up_eT (g : Option (Fin n)) : ∀ k, up (eT g k) = eT (g.map Fin.val) k
  | 0 => by cases g <;> rfl
  | k+1 => by rw [eT,up_add,up_pow,up_eT g k,eT]
theorem up_find (g : Option (Fin n)) (e : Te (Fin n)) : ∀ k m, findN (g.map Fin.val) (up e) k m = findN g e k m
  | 0,_ => rfl
  | k+1,m => by rw [findN,findN,← up_eT,up_cmp,up_find g e k]
theorem up_bot (g : Option (Fin n)) : bot π (g.map Fin.val) = bot (fun m => π m.1) g := by cases g <;> rfl
theorem up_tow (g : Option (Fin n)) : ∀ k, tow π (g.map Fin.val) k = tow (fun m : Fin n => π m.1) g k
  | 0 => up_bot g
  | k+1 => by rw [tow,tow,up_tow g k]
theorem up_pT : ∀ k (t : Te (Fin n)), pT π k (up t) = pT (fun m : Fin n => π m.1) k t
  | 0,_ => rfl
  | k+1,.z => rfl
  | k+1,.ep f r => by rw [up,pT,pT,up_pT k r]; rfl
  | k+1,.pw e r => by
    rw [up,pT,pT]
    simp only [up_top,up_sz,up_find,up_tow,← up_eT,← up_sub,up_pT k]
theorem up_pTape (t : Te (Fin n)) : pTape π (up t) = pTape (fun m : Fin n => π m.1) t := by rw [pTape,pTape,up_sz,up_pT]
theorem up_digs : ∀ t : Te (Fin n), digs π (up t) = digs (fun m : Fin n => π m.1) t
  | .z => rfl
  | .pw e r => by rw [up,digs,digs,up_pTape,up_digs r]
  | .ep f r => by rw [up,digs,digs,up_digs r,← up_pTape]; rfl
theorem up_name (T : ℕ → Pat) (f : ℕ) (t : Te (Fin n)) : nameT T (fun m : Fin n => π m.1) f t = nameT T π f (up t) := by rw [nameT,nameT,up_digs]
theorem up_mulGo (t : Te (Fin n)) : ∀ s, up (mulGo t s) = mulGo (up t) (up s)
  | .z => rfl
  | .pw e r => by rw [mulGo,up_add,up_mulPow,up_mulGo t r,up,mulGo]
  | .ep f r => by rw [mulGo,up_add,up_mulPow,up_mulGo t r]; rfl
theorem up_mulT (t s : Te (Fin n)) : up (mulT t s) = mulT (up t) (up s) := by
  unfold mulT; simp only [up_z]; split; · rfl
  exact up_mulGo t s
theorem up_one : up (one : Te (Fin n)) = one := up_pow _
theorem up_powStep (t e : Te (Fin n)) : up (powStep t e) = powStep (up t) (up e) := by
  unfold powStep; simp only [← up_lead,up_z]
  split; · rfl
  split
  · rw [up_pow,up_pow,up_sub,up_one]
  · rw [up_pow,up_mulPow]
theorem up_powGo (t : Te (Fin n)) : ∀ s, up (powGo t s) = powGo (up t) (up s)
  | .z => up_one
  | .pw e r => by rw [powGo,up_mulT,up_powStep,up_powGo t r,up,powGo]
  | .ep f r => by rw [powGo,up_mulT,up_powStep,up_powGo t r]; rfl
theorem up_opow (t s : Te (Fin n)) : up (opowT t s) = opowT (up t) (up s) := by
  have o : up t = one ↔ t = one := ⟨fun h => up_inj (h.trans up_one.symm),fun h => by rw [h,up_one]⟩
  unfold opowT; simp only [up_z,o]
  split; · exact up_one
  split; · rfl
  split; · exact up_one
  exact up_powGo t s
theorem up_on (o : Op) (s t : Te (Fin n)) : up (o.on s t) = o.on (up s) (up t) := by
  cases o
  exacts [up_pow s,up_mulT s t,up_opow s t]
end TeUp
/-- `Te.norm` with values over `ℕ`. -/
def normN (n : ℕ) : Compose.Te ℕ → Compose.Te ℕ
  | .z => .z
  | .pw e r => Compose.Te.place (normN n e) (normN n r)
  | .ep k r => if k < n then Compose.Te.place (.ep k .z) (normN n r) else normN n r
theorem normN_eq (n : ℕ) : ∀ t, Compose.Te.up (Compose.Te.norm n t) = normN n t
  | .z => rfl
  | .pw e r => by rw [Compose.Te.norm,TeUp.up_place,normN_eq n e,normN_eq n r,normN]
  | .ep k r => by
    rw [Compose.Te.norm,normN]
    split
    · rw [TeUp.up_place,normN_eq n r]; rfl
    · exact normN_eq n r
/-- `tryAt` with terms over `ℕ`. -/
@[rceq] theorem tryAt_eq (T A : ℕ → Pat) (o : Compose.Op) (f : ℕ) (i j : Walk.CutAddr) (c : Compose.Cand) : Compose.tryAt T A o f i j c =
    if Compose.Rising T A f c.1 then
      (Compose.Te.nameT T (fun m => A (c.1.getD m 0)) f (normN c.1.length c.2.1)).bind fun a =>
        (Compose.Te.nameT T (fun m => A (c.1.getD m 0)) f (normN c.1.length c.2.2)).bind fun b =>
          if Walk.cmpE T a i = .eq ∧ Walk.cmpE T b j = .eq then
            Compose.Te.nameT T (fun m => A (c.1.getD m 0)) f (o.on (normN c.1.length c.2.1) (normN c.1.length c.2.2)) else none
    else none := by
  have e : Compose.atomsAt A c.1 = fun m : Fin c.1.length => A (c.1.getD m.1 0) := by
    funext m; rw [Compose.atomsAt,List.getD_eq_getElem _ _ m.2]; rfl
  unfold Compose.tryAt
  simp only [e,TeUp.up_name (π:=fun m => A (c.1.getD m 0)),TeUp.up_on,normN_eq]

/-! ### The canonical name: a search without a budget that always ends -/
/-- A total search is computable. -/
theorem search_comp {α σ : Type} [Primcodable α] [Primcodable σ] {p : α → ℕ → Option σ} (h : Computable fun x : α × ℕ => p x.1 x.2) {b : α → Bool} (hb : Computable b) {g : α → Option σ}
    (yes : ∀ a, b a = true → ∃ n, p a n = g a ∧ (g a).isSome = true ∧ ∀ m < n, (p a m).isSome = false) (no : ∀ a, b a = false → g a = none) : Computable g := by
  have k : Partrec fun a => cond (b a) ((Nat.rfindOpt (p a)).map some) (Part.some (none : Option σ)) :=
    Partrec.cond hb ((Partrec.rfindOpt (f:=p) h).map (Computable.option_some.comp .snd).to₂) (Computable.const none).partrec
  refine Partrec.of_eq k fun a => ?_
  cases e : b a with
  | false => show _ = Part.some (g a); rw [cond_false,no a e]
  | true =>
    obtain ⟨n,q,s,l⟩ := yes a e
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp s
    have m : x ∈ Nat.rfindOpt (p a) := by
      refine Part.mem_bind_iff.mpr ⟨n,Nat.mem_rfind.mpr ⟨?_,fun {m} hm => ?_⟩,?_⟩
      · show true ∈ Part.some _; rw [q,s]; exact Part.mem_some _
      · show false ∈ Part.some _; rw [l m hm]; exact Part.mem_some _
      · rw [q,hx]; exact Part.mem_coe.mpr rfl
    show _ = Part.some (g a)
    rw [cond_true,Part.eq_some_iff.mpr m,hx]
    exact Part.map_some _ _
@[rcomp] theorem c_canO : Computable fun i : Walk.CutAddr => Calc.Gen.canO i := by
  have h : Computable fun x : Walk.CutAddr × ℕ => Walk.nameOfCut BOPath.Above.Product.epsStep (Calc.Gen.cutNm x.1) x.2 := by comp
  have b : Computable fun i : Walk.CutAddr => Calc.Gen.isName i := by comp
  refine search_comp (p:=fun i f => Walk.nameOfCut BOPath.Above.Product.epsStep (Calc.Gen.cutNm i) f) h b (fun i e => ?_) fun i e => ?_
  · refine ⟨Nat.find (Calc.Gen.cutNm_halts e),?_,?_,fun m hm => Bool.eq_false_iff.mpr (Nat.find_min (Calc.Gen.cutNm_halts e) hm)⟩
    · rw [Calc.Gen.canO,dif_pos e,Calc.Gen.canN,Option.some_get]
    · rw [Calc.Gen.canO,dif_pos e]; rfl
  · rw [Calc.Gen.canO,dif_neg (by rw [e]; exact Bool.false_ne_true)]
/-- `leafCB` does not need the value of `asmI`, only whether there is one. -/
@[rceq] theorem leafCB_eq (U : Pat) : Calc.Gen.leafCB U = ((Calc.Gen.descT U).isSome || (Compose.Tm.expo (Calc.Gen.pathQ (Calc.Gen.rowsFuel U.length)) (U.length+1) U).isSome || (Calc.Gen.gapT U).isSome ||
    (U.all Calc.formOK && (Calc.Gen.endpointQ (Walk.tapeFuel (BOPath.Above.Product.stem++U).length) (BOPath.Above.Product.stem++U)).isSome)) := by
  rw [Calc.Gen.leafCB,Calc.Gen.asmI,Option.isSome_map]

@[rcomp] theorem c_Compose_pureName : Computable fun p : ℕ × Pat => @Compose.pureName p.1 p.2 := by comp
@[rcomp] theorem c_Compose_lowT : Computable fun p : Compose.Tm => @Compose.lowT p := by comp_rec fun p => tsz p
@[rcomp] theorem c_Compose_blockName : Computable fun p : ℕ × Pat => @Compose.blockName p.1 p.2 := by comp
@[rcomp] theorem c_RawIsolatedProduct_omegaPointer : Computable fun p : Pat => @RawIsolatedProduct.omegaPointer p := by comp
@[rcomp] theorem c_TrackA_Raw_suitable : Computable fun p : LogicUnity.TrackA.Raw.Row => @LogicUnity.TrackA.Raw.suitable p := by comp
@[rcomp] theorem c_Calc_stableOK : Computable fun p : Pat => @Calc.stableOK p := by comp
@[rcomp] theorem c_Calc_highOK : Computable fun p : LogicUnity.TrackA.Raw.Row => @Calc.highOK p := by comp
@[rcomp] theorem c_Calc_shellOK : Computable fun p : (LogicUnity.TrackA.Raw.Row × ℕ) => @Calc.shellOK p := by comp
@[rcomp] theorem c_Calc_isolatedOK : Computable fun p : Pat => @Calc.isolatedOK p := by comp
@[rcomb] theorem r_Walk_timesOmegaR {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Walk.CutAddr} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Walk.timesOmegaR (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_Compose_omegaName {f0 : γ → Pat → Option Walk.CutAddr} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Compose.omegaName (f0 c) (a1 c) (a2 c) := by rel
@[rcomp] theorem c_Compose_unLift : Computable fun p : ℕ × Pat => @Compose.unLift p.1 p.2 := by comp
@[rcomp] theorem c_RawFrozenSuffixCopy_inflate : Computable fun p : Pat × Pat => @RawFrozenSuffixCopy.inflate p.1 p.2 := by comp
@[rcomb] theorem r_Walk_joinR {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Calc.Digits} {a3 : γ → Calc.Digits} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Walk.joinR (f0 c) (a1 c) (a2 c) (a3 c) := by 
  have k : RC F (fun p : γ × (ℕ × Calc.Digits × Calc.Digits) => I p.1) (fun p => R p.1) fun p => @Walk.joinR (f0 p.1) p.2.1 p.2.2.1 p.2.2.2 := by rel_rec fun p => p.2.2.1.length
  exact k.sub (RC.id.pair (h1.pair (h2.pair h3))) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Walk_addR {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Walk.CutAddr} {a3 : γ → Walk.CutAddr} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Walk.addR (f0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_Compose_sumAt {f0 : γ → Pat → Option Walk.CutAddr} {a1 : γ → ℕ} {a2 : γ → Pat} {a3 : γ → ℕ} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Compose.sumAt (f0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomp] theorem c_TrackA_Raw_comp : Computable fun p : Pat × ℕ × (List ℕ) => @LogicUnity.TrackA.Raw.comp p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_TrackA_Raw_chainXs : Computable fun p : Pat × ℕ × ℕ × ℕ => @LogicUnity.TrackA.Raw.chainXs p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp_rec fun p => p.2.2.1
@[rcomp] theorem c_TrackA_Raw_fullcomp : Computable fun p : Pat × ℕ => @LogicUnity.TrackA.Raw.fullcomp p.1 p.2 := by comp
@[rcomp] theorem c_TrackA_Raw_M : Computable fun p : Pat => @LogicUnity.TrackA.Raw.M p := by comp
@[rcomp] theorem c_Compose_childOf : Computable fun p : Pat => @Compose.childOf p := by comp
@[rcomb] theorem r_Walk_backR {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Pat} {a3 : γ → Walk.CutAddr} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Walk.backR (f0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_Compose_backName {f0 : γ → Pat → Option Walk.CutAddr} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Compose.backName (f0 c) (a1 c) (a2 c) := by rel
@[rcomp] theorem c_Calc_omegaLetter : Computable fun p : ℕ => @Calc.omegaLetter p := by comp_rec fun p => p
@[rcomp] theorem c_Calc_smallMul : Computable fun p : Calc.SmallCode × Calc.SmallCode => @Calc.smallMul p.1 p.2 := by comp
@[rcomp] theorem c_Calc_smallPow : Computable fun p : Calc.SmallCode × Calc.SmallCode => @Calc.smallPow p.1 p.2 := by comp
@[rcomp] theorem c_Calc_smallDiag : Computable fun p : Calc.SmallCode => @Calc.smallDiag p := by comp
@[rcomp] theorem c_Calc_smallRead : Computable fun p : ℕ × ℕ => @Calc.smallRead p.1 p.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_Calc_smallAt : Computable fun p : ℕ => @Calc.smallAt p := by comp
@[rcomp] theorem c_Walk_smallTestR : Computable fun p : NONote × ℕ × ℕ => @Walk.smallTestR p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_Walk_pickR : Computable fun p : NONote × ℕ => @Walk.pickR p.1 p.2 := by comp
@[rcomp] theorem c_Walk_pickQ : Computable fun p : NONote × ℕ => @Walk.pickQ p.1 p.2 := by comp
@[rcomb] theorem r_Walk_smallTrialQ {a0 : γ → NONote} {n : γ → ℕ} (h0 : RC F I R a0) (hn : RC F I R n) : RC F I R fun c => (@Walk.smallTrialQ (a0 c)).run (n c) := by rel
theorem m_Walk_writeExprQ {f0 : γ → ℕ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) : (RC F (fun p : γ × (PointerCover.Stack.Expr × ℕ) => I p.1) (fun p => R p.1) fun p => (@Walk.writeExprQ (f0 p.1) p.2.1).run p.2.2) ∧ (RC F (fun p : γ × (PointerCover.Stack.Cnf × ℕ) => I p.1) (fun p => R p.1) fun p => (@Walk.writeSumQ (f0 p.1) p.2.1).run p.2.2) := fix_two (fun p => tsz p.2.1) (fun p => tsz (show PointerCover.Stack.Cnf from p.2.1)) (by rel_mut) (by rel_mut)
@[rcomb] theorem r_Walk_writeExprQ {f0 : γ → ℕ → Pat} {a1 : γ → PointerCover.Stack.Expr} {n : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (hn : RC F I R n) : RC F I R fun c => (@Walk.writeExprQ (f0 c) (a1 c)).run (n c) := (m_Walk_writeExprQ h0).1.sub (RC.id.pair (h1.pair hn)) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Walk_writeSumQ {f0 : γ → ℕ → Pat} {a1 : γ → PointerCover.Stack.Cnf} {n : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (hn : RC F I R n) : RC F I R fun c => (@Walk.writeSumQ (f0 c) (a1 c)).run (n c) := (m_Walk_writeExprQ h0).2.sub (RC.id.pair (h1.pair hn)) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Walk_transMixedQ {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Walk.transMixedQ (f0 c) (a1 c) (a2 c) := by rel
@[rcomp] theorem c_Compose_leafName : Computable fun p : ℕ × Pat => @Compose.leafName p.1 p.2 := by comp
@[rcomb] theorem r_Joint_leafJ {f0 : γ → Joint.Clause} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Joint.leafJ (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_Joint_compJ {f0 : γ → Joint.Clause} {a1 : γ → ℕ} {a2 : γ → ℕ} {a3 : γ → Pat} (h0 : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Joint.compJ (f0 c) (a1 c) (a2 c) (a3 c) := by 
  have k : RC F (fun p : γ × (ℕ × ℕ × Pat) => I p.1) (fun p => R p.1) fun p => @Joint.compJ (f0 p.1) p.2.1 p.2.2.1 p.2.2.2 := by rel_rec fun p => p.2.2.1
  exact k.sub (RC.id.pair (h1.pair (h2.pair h3))) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Joint_nameJ {f0 : γ → Joint.Clause} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2.1 p.2.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Joint.nameJ (f0 c) (a1 c) (a2 c) := by rel
@[rcomp] theorem c_Calc_Gen_nameK : Computable fun p : ℕ × Pat => @Calc.Gen.nameK p.1 p.2 := by comp
@[rcomp] theorem c_Calc_Gen_leafN : Computable fun p : ℕ × Pat => @Calc.Gen.leafN p.1 p.2 := by comp
@[rcomb] theorem r_Compose_Te_bot {f1 : γ → ℕ → Pat} {a2 : γ → Option ℕ} (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) : RC F I R fun c => @Compose.Te.bot ℕ (f1 c) (a2 c) := by rel
@[rcomp] theorem c_Compose_Te_top : Computable fun p : (Compose.Te ℕ) => @Compose.Te.top ℕ p := by comp_rec fun p => tsz p
@[rcomp] theorem c_Compose_Te_vsEps : Computable fun p : (Compose.Te ℕ) × ℕ => @Compose.Te.vsEps ℕ Nat.instLinearOrder p.1 p.2 := by comp_rec fun p => tsz p.1
@[rcomp] theorem c_Compose_Te_cmp : Computable fun p : (Compose.Te ℕ) × (Compose.Te ℕ) => @Compose.Te.cmp ℕ Nat.instLinearOrder p.1 p.2 := by comp_rec fun p => tsz p.1
@[rcomp] theorem c_Compose_Te_split : Computable fun p : (Compose.Te ℕ) => @Compose.Te.split ℕ p := by comp
@[rcomp] theorem c_Compose_Te_cons : Computable fun p : (Compose.Te ℕ) × (Compose.Te ℕ) => @Compose.Te.cons ℕ p.1 p.2 := by comp
@[rcomp] theorem c_Compose_Te_place : Computable fun p : (Compose.Te ℕ) × (Compose.Te ℕ) => @Compose.Te.place ℕ Nat.instLinearOrder p.1 p.2 := by comp
@[rcomp] theorem c_Compose_Te_add : Computable fun p : (Compose.Te ℕ) × (Compose.Te ℕ) => @Compose.Te.add ℕ Nat.instLinearOrder p.1 p.2 := by comp_rec fun p => tsz p.1
@[rcomp] theorem c_Compose_Te_pow : Computable fun p : (Compose.Te ℕ) => @Compose.Te.pow ℕ p := by comp
@[rcomp] theorem c_Compose_Te_eT : Computable fun p : (Option ℕ) × ℕ => @Compose.Te.eT ℕ Nat.instLinearOrder p.1 p.2 := by comp_rec fun p => p.2
@[rcomp] theorem c_Compose_Te_findN : Computable fun p : (Option ℕ) × (Compose.Te ℕ) × ℕ × ℕ => @Compose.Te.findN ℕ Nat.instLinearOrder p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp_rec fun p => p.2.2.1
@[rcomp] theorem c_Compose_Te_sz : Computable fun p : (Compose.Te ℕ) => @Compose.Te.sz ℕ p := by comp_rec fun p => tsz p
@[rcomb] theorem r_Compose_Te_tow {f1 : γ → ℕ → Pat} {a2 : γ → Option ℕ} {a3 : γ → ℕ} (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Compose.Te.tow ℕ (f1 c) (a2 c) (a3 c) := by 
  have k : RC F (fun p : γ × ((Option ℕ) × ℕ) => I p.1) (fun p => R p.1) fun p => @Compose.Te.tow ℕ (f1 p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.2
  exact k.sub (RC.id.pair (h2.pair h3)) (fun _ h => h) fun _ _ _ h => h
@[rcomp] theorem c_Compose_Te_sub : Computable fun p : (Compose.Te ℕ) × (Compose.Te ℕ) => @Compose.Te.sub ℕ Nat.instLinearOrder p.1 p.2 := by comp_rec fun p => tsz p.1
@[rcomb] theorem r_Compose_Te_pT {f2 : γ → ℕ → Pat} {a3 : γ → ℕ} {a4 : γ → Compose.Te ℕ} (h2 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2) (h3 : RC F I R a3) (h4 : RC F I R a4) : RC F I R fun c => @Compose.Te.pT ℕ Nat.instLinearOrder (f2 c) (a3 c) (a4 c) := by 
  have k : RC F (fun p : γ × (ℕ × (Compose.Te ℕ)) => I p.1) (fun p => R p.1) fun p => @Compose.Te.pT ℕ Nat.instLinearOrder (f2 p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (h3.pair h4)) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Compose_Te_pTape {f2 : γ → ℕ → Pat} {a3 : γ → Compose.Te ℕ} (h2 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2) (h3 : RC F I R a3) : RC F I R fun c => @Compose.Te.pTape ℕ Nat.instLinearOrder (f2 c) (a3 c) := by rel
@[rcomb] theorem r_Compose_Te_digs {f2 : γ → ℕ → Pat} {a3 : γ → Compose.Te ℕ} (h2 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2) (h3 : RC F I R a3) : RC F I R fun c => @Compose.Te.digs ℕ Nat.instLinearOrder (f2 c) (a3 c) := by 
  have k : RC F (fun p : γ × ((Compose.Te ℕ)) => I p.1) (fun p => R p.1) fun p => @Compose.Te.digs ℕ Nat.instLinearOrder (f2 p.1) p.2 := by rel_rec fun p => tsz p.2
  exact k.sub (RC.id.pair h3) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Compose_Te_nameT {f2 : γ → ℕ → Pat} {f3 : γ → ℕ → Pat} {a4 : γ → ℕ} {a5 : γ → Compose.Te ℕ} (h2 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2) (h3 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f3 p.1 p.2) (h4 : RC F I R a4) (h5 : RC F I R a5) : RC F I R fun c => @Compose.Te.nameT ℕ Nat.instLinearOrder (f2 c) (f3 c) (a4 c) (a5 c) := by rel
@[rcomp] theorem c_normN : Computable fun p : ℕ × (Compose.Te ℕ) => @normN p.1 p.2 := by comp_rec fun p => tsz p.2
@[rcomb] theorem r_Walk_cmpE {f0 : γ → ℕ → Pat} {a1 : γ → Walk.CutAddr} {a2 : γ → Walk.CutAddr} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Walk.cmpE (f0 c) (a1 c) (a2 c) := by rel
@[rcomp] theorem c_Compose_Te_lead : Computable fun p : (Compose.Te ℕ) => @Compose.Te.lead ℕ p := by comp
@[rcomp] theorem c_Compose_Te_mulPow : Computable fun p : (Compose.Te ℕ) × (Compose.Te ℕ) => @Compose.Te.mulPow ℕ Nat.instLinearOrder p.1 p.2 := by comp
@[rcomp] theorem c_Compose_Te_mulGo : Computable fun p : (Compose.Te ℕ) × (Compose.Te ℕ) => @Compose.Te.mulGo ℕ Nat.instLinearOrder p.1 p.2 := by comp_rec fun p => tsz p.2
@[rcomp] theorem c_Compose_Te_mulT : Computable fun p : (Compose.Te ℕ) × (Compose.Te ℕ) => @Compose.Te.mulT ℕ Nat.instLinearOrder p.1 p.2 := by comp
@[rcomp] theorem c_Compose_Te_powStep : Computable fun p : (Compose.Te ℕ) × (Compose.Te ℕ) => @Compose.Te.powStep ℕ Nat.instLinearOrder p.1 p.2 := by comp
@[rcomp] theorem c_Compose_Te_powGo : Computable fun p : (Compose.Te ℕ) × (Compose.Te ℕ) => @Compose.Te.powGo ℕ Nat.instLinearOrder p.1 p.2 := by comp_rec fun p => tsz p.2
@[rcomp] theorem c_Compose_Te_opowT : Computable fun p : (Compose.Te ℕ) × (Compose.Te ℕ) => @Compose.Te.opowT ℕ Nat.instLinearOrder p.1 p.2 := by comp
@[rcomp] theorem c_Compose_Op_on : Computable fun p : Compose.Op × (Compose.Te ℕ) × (Compose.Te ℕ) => @Compose.Op.on ℕ Nat.instLinearOrder p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_Compose_codeCand : Computable fun p : ℕ => @Compose.codeCand p := by comp
@[rcomp] theorem c_Compose_cand : Computable fun p : ℕ => @Compose.cand p := by comp
@[rcomb] theorem r_Compose_opR {f0 : γ → ℕ → Pat} {f1 : γ → ℕ → Pat} {a2 : γ → Compose.Op} {a3 : γ → ℕ} {a4 : γ → Walk.CutAddr} {a5 : γ → Walk.CutAddr} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (h5 : RC F I R a5) : RC F I R fun c => @Compose.opR (f0 c) (f1 c) (a2 c) (a3 c) (a4 c) (a5 c) := by rel
@[rcomb] theorem r_Calc_Gen_selfA {f0 : γ → ℕ → Pat} {f1 : γ → Pat → Option Walk.CutAddr} {a2 : γ → ℕ} {a3 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Calc.Gen.selfA (f0 c) (f1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_Calc_Gen_cutA {f0 : γ → ℕ → Pat} {f1 : γ → Pat → Option Walk.CutAddr} {a2 : γ → ℕ} {a3 : γ → ℕ} {a4 : γ → Compose.Op} {a5 : γ → Pat} {a6 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2) (h2 : RC F I R a2) (h3 : RC F I R a3) (h4 : RC F I R a4) (h5 : RC F I R a5) (h6 : RC F I R a6) : RC F I R fun c => @Calc.Gen.cutA (f0 c) (f1 c) (a2 c) (a3 c) (a4 c) (a5 c) (a6 c) := by rel
@[rcomb] theorem r_Calc_Gen_blkNm {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → ℕ} {a3 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) (h3 : RC F I R a3) : RC F I R fun c => @Calc.Gen.blkNm (f0 c) (a1 c) (a2 c) (a3 c) := by 
  have k : RC F (fun p : γ × (ℕ × ℕ × Pat) => I p.1) (fun p => R p.1) fun p => @Calc.Gen.blkNm (f0 p.1) p.2.1 p.2.2.1 p.2.2.2 := by rel_rec fun p => p.2.2.1
  exact k.sub (RC.id.pair (h1.pair (h2.pair h3))) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_Calc_Gen_clauseC {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Calc.Gen.clauseC (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_Calc_Gen_nameCl {f0 : γ → ℕ → Pat} {a1 : γ → ℕ} {a2 : γ → Pat} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => @Calc.Gen.nameCl (f0 c) (a1 c) (a2 c) := by rel
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
