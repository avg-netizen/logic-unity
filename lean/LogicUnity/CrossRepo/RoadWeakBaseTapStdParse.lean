import LogicUnity.CrossRepo.RoadWeakBaseTapStdRow

/-!
# WEAK BASE, finite objects: on ℕ the coded parser is the parser of the library, and the canonical codes are the type `QiCode`

`oc c x`: 0 for none, c x + 1 for some x. `fir_std`: `fir` is the first success in a range.
* `St_std` (stream), `Mv_std` (moves), `DD_std`, **`prs_std`**: `prs (ct U)` is the code of `decode (epsStep 5) U`.
* `leg_std`: the legal sources of the model ℕ are the codes of the legal sources `Mixed`.
* **`cod_std`**: u is a canonical code in the model ℕ iff it is the code of a tape in `QiCode`. **`clt_std`**: the order is `before`. **`cov_std`**: covering is `Covers`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover LogicUnity.CrossRepo.GeminiFiniteProofL1
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse (Event Events decode source)
open LogicUnity.CrossRepo.BOPath.Above.Product (stem factorRows largeRows epsStep slot)

set_option autoImplicit false

/-! ### Optional values and the first success -/

/-- Each function on ℕ is a function of the model ℕ. -/
theorem fn_all (g : standard.N → standard.N) : Fn fun v : Fin 1 → standard.N => g (v 0) :=
  ⟨(Fn0.memF (𝔐 := standard) (X := relSet fun i y => i = g y) (Set.mem_univ _) (.pair (.var 0) (.var 1))).of_iff fun v => (mem_relSet (R := fun i y => i = g y) (x := v 0) (y := v 1)).symm⟩
def oc {A : Type} (c : A → standard.N) : Option A → standard.N
  | none => 0
  | some x => c x + 1
theorem oc_zero {A : Type} (c : A → standard.N) (x : Option A) : oc c x = 0 ↔ x = none := by
  cases x with
  | none => exact iff_of_true rfl rfl
  | some x => exact iff_of_false (RCA0.succ_ne_zero _) nofun
theorem fir_std {A : Type} (c : A → standard.N) (f : ℕ → Option A) (g : standard.N → standard.N) (B : ℕ) (h : ∀ i, i < B → g (nn i) = oc c (f i)) : fir (nn B) g = oc c ((List.range B).findSome? f) := by
  refine ((fir_iff (fn_all g)).mpr ?_).symm
  induction B with
  | zero => exact .inr ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ B ih =>
    have ih := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hB := h B (Nat.lt_succ_self B)
    rw [List.range_succ, List.findSome?_append]
    cases e : (List.range B).findSome? f with
    | some x =>
      rw [e] at ih
      rcases ih with ⟨i, hi, k⟩ | ⟨k, -⟩
      · exact .inl ⟨i, Nat.lt_succ_of_lt hi, k⟩
      · exact absurd k (RCA0.succ_ne_zero _)
    | none =>
      rw [e] at ih
      have z : ∀ i, i < nn B → g i = 0 := by
        rcases ih with ⟨i, hi, k⟩ | ⟨-, k⟩
        · exact absurd rfl k.2.1
        · exact k
      have r : (none : Option A).or (List.findSome? f [B]) = f B := by simp only [Option.none_or, List.findSome?_cons, List.findSome?_nil]; cases f B <;> rfl
      rw [r]
      cases e' : f B with
      | none => exact .inr ⟨rfl, fun i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (z i) fun q => by rw [show i = nn B from q, hB, e']; rfl⟩
      | some x => exact .inl ⟨nn B, Nat.lt_succ_self B, by rw [hB, e'], RCA0.succ_ne_zero _, z⟩

/-! ### The stream -/

def evc : Event → standard.N
  | .kid p => ekd (cm p)
  | .link l => elk (nn l)
/-- The code of a list of events. -/
def cv (s : Events) : standard.N := cl (s.map evc)

section
variable (R : Pat → Option Mixed) (La : Pat) (o : ℕ) (xs : List ℕ) (U : Pat)
/-- The choice number i of the text, as one list: links first. -/
def chE (i : ℕ) : Option Event :=
  if i < xs.length then (if U.take 1 = [TapeText.node (o + (xs.take i).sum) (o + xs.sum)] then some (.link i) else none)
  else
    let B := TapeText.up o xs.sum La
    let X := (U.drop B.length).take (i - xs.length)
    let Q := TapeText.ren (TapeText.unrel (o - 4 + La.length)) (TapeText.ren (TapeText.dn o xs.sum) X)
    if U.take B.length = B ∧ TapeText.up o xs.sum (TapeText.ren (TapeText.rel (o - 3) (o - 4 + La.length)) Q) = X then (R Q).map .kid else none
def wdE (i : ℕ) : ℕ := if i < xs.length then 1 else La.length + (i - xs.length)
end
theorem up_len (o W : ℕ) (V : Pat) : (TapeText.up o W V).length = V.length := by simp [TapeText.up, TapeText.ren]

theorem orElse_or {A : Type} (x y : Option A) : (x <|> y) = x.or y := by cases x <;> rfl
theorem findSome_none {A : Type} (l : List ℕ) : l.findSome? (fun _ => (none : Option A)) = none := by simp
theorem findSome_congr' {A : Type} {l : List ℕ} {f g : ℕ → Option A} (h : ∀ i ∈ l, f i = g i) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.findSome?_cons, List.findSome?_cons, h a List.mem_cons_self, ih fun i hi => h i (List.mem_cons_of_mem _ hi)]

/-- The stream of the text, with one list of choices. -/
theorem St_norm (R : Pat → Option Mixed) (La : Pat) (o n : ℕ) (xs : List ℕ) (U : Pat) (hU : U ≠ []) :
    TapeText.St R La o (n + 1) xs U = (List.range (xs.length + ((U.drop La.length).length + 1))).findSome? fun i => (chE R La o xs U i).bind fun e =>
      (TapeText.St R La o n (xs ++ [wdE La xs i]) (U.drop (wdE La xs i))).map (e :: ·) := by
  rw [TapeText.St, if_neg hU, List.range_add, List.findSome?_append, List.findSome?_map]
  have L1 : U.length - (U.drop 1).length = 1 := by
    have := List.length_pos_iff.mpr hU; rw [List.length_drop]; omega
  dsimp only
  rw [orElse_or]
  congr 1
  · refine findSome_congr' fun i hi => ?_
    have hi := List.mem_range.mp hi
    simp only [chE, wdE, if_pos hi]
    split_ifs
    · rw [L1]; rfl
    · rfl
  · rw [up_len]
    by_cases b : U.take La.length = TapeText.up o xs.sum La
    · rw [if_pos b]
      refine findSome_congr' fun i hi => ?_
      have hi := List.mem_range.mp hi
      have ni : ¬ xs.length + i < xs.length := by omega
      have sb : xs.length + i - xs.length = i := by omega
      have bl : La.length ≤ U.length := by have := congrArg List.length b; rw [up_len, List.length_take] at this; omega
      have wl : U.length - (U.drop (La.length + i)).length = La.length + i := by
        have := List.length_drop (i := La.length) (l := U); rw [List.length_drop]; omega
      simp only [Function.comp, chE, wdE, if_neg ni, sb, up_len, b, true_and, wl, List.drop_drop]
      split_ifs
      · cases R _ <;> rfl
      · rfl
    · rw [if_neg b, findSome_congr' (g := fun _ => none), findSome_none]
      intro i _
      have ni : ¬ xs.length + i < xs.length := by omega
      simp only [Function.comp, chE, if_neg ni, up_len, b, false_and, if_false]; rfl

theorem ecn_std (e : Option Event) (y : Option Events) : ecn (oc evc e) (oc cv y) = oc cv (e.bind fun e => y.map (e :: ·)) := by
  cases e with
  | none => exact if_pos (.inl rfl)
  | some e => cases y with
    | none => exact if_pos (.inr rfl)
    | some y => exact (if_neg (not_or.mpr ⟨RCA0.succ_ne_zero _, RCA0.succ_ne_zero _⟩)).trans (by rw [oc, oc, pd_succ, pd_succ]; rfl)

section
variable {t : standard.N} {R : Pat → Option Mixed} {La : Pat} {o : ℕ}
theorem kfx_std (xs : List ℕ) : kfx (std t (ct La) (nn o)) (cw xs) = ct (TapeText.up o xs.sum La) := by
  rw [kfx, std]; simp only [fst_pair, snd_pair]; rw [tot_std, tup_std]
theorem kpc_std (xs : List ℕ) (U : Pat) (i : ℕ) : kpc (std t (ct La) (nn o)) (cw xs) (ct U) (nn i) = ct ((U.drop La.length).take i) := by
  rw [kpc, kfx_std, ct_len, up_len, ct_drp, ct_tak]
theorem kun_std (xs : List ℕ) (U : Pat) (i : ℕ) : kun (std t (ct La) (nn o)) (cw xs) (ct U) (nn i) =
    ct (TapeText.ren (TapeText.unrel (o - 4 + La.length)) (TapeText.ren (TapeText.dn o xs.sum) ((U.drop La.length).take i))) := by
  rw [kun, kpc_std, std]; simp only [fst_pair, snd_pair]; rw [nn_nu, nn_mns, ct_len, nn_add, tot_std, tdn_std, tunr_std]
theorem evt_std {U : Pat} (ht : ∀ Q, ct Q ≤ ct U → ent t (ct Q) = oc cm (R Q)) (xs : List ℕ) (i : ℕ) : evt (std t (ct La) (nn o)) (cw xs) (ct U) (nn i) = oc evc (chE R La o xs U i) := by
  rw [evt, chE, cw_len', nn_mns, kfx_std, kun_std, kpc_std, ct_len, up_len]
  have s0 : fst (std t (ct La) (nn o)) = t := by rw [std, fst_pair]
  have s1 : fst (snd (std t (ct La) (nn o))) = ct La := by rw [std, snd_pair, fst_pair]
  have s2 : snd (snd (std t (ct La) (nn o))) = nn o := by rw [std, snd_pair, snd_pair]
  rw [s0, s1, s2, ct_len, nn_nu, nn_nu, nn_mns, nn_mns, nn_add, trel_std, tot_std, tup_std, cw_tak, tot_std, nn_add, nn_add, nod_std, nn_one, ct_tak, ct_tak]
  by_cases h : i < xs.length
  · rw [if_pos h, if_pos (nn_lt.mpr h)]
    have e : ct (U.take 1) = cons (cr (TapeText.node (o + (xs.take i).sum) (o + xs.sum))) 0 ↔ U.take 1 = [TapeText.node (o + (xs.take i).sum) (o + xs.sum)] := ct_iff (V := [_])
    by_cases k : U.take 1 = [TapeText.node (o + (xs.take i).sum) (o + xs.sum)]
    · rw [if_pos (e.mpr k), if_pos k]; rfl
    · rw [if_neg (mt e.mp k), if_neg k]; rfl
  · rw [if_neg h, if_neg (mt nn_lt.mp h)]
    have le : ct (TapeText.ren (TapeText.unrel (o - 4 + La.length)) (TapeText.ren (TapeText.dn o xs.sum) ((U.drop La.length).take (i - xs.length)))) ≤ ct U := by
      rw [← kun_std (t := t)]; exact kun_le _ _ _ _
    rw [ht _ le]
    dsimp only
    simp only [up_len]
    generalize TapeText.ren (TapeText.unrel (o - 4 + La.length)) (TapeText.ren (TapeText.dn o xs.sum) ((U.drop La.length).take (i - xs.length))) = Q
    by_cases k : U.take La.length = TapeText.up o xs.sum La ∧ TapeText.up o xs.sum (TapeText.ren (TapeText.rel (o - 3) (o - 4 + La.length)) Q) = (U.drop La.length).take (i - xs.length)
    · rw [if_pos k]
      cases r : R Q with
      | none => rw [if_neg (fun q => q.2.2 rfl)]; rfl
      | some p => rw [if_pos ⟨congrArg ct k.1, congrArg ct k.2, RCA0.succ_ne_zero _⟩, oc, pd_succ]; rfl
    · rw [if_neg k, if_neg fun q => k ⟨ct_inj q.1, ct_inj q.2.1⟩]; rfl
theorem wid_std (xs : List ℕ) (i : ℕ) : wid (std t (ct La) (nn o)) (cw xs) (nn i) = nn (wdE La xs i) := by
  rw [wid, wdE, cw_len', nn_mns, kfx_std, ct_len, up_len]; simp only [nn_lt]; split_ifs <;> rfl
/-- **The stream.** The fuel of the library is not needed: any n ≥ |U| gives the same. -/
theorem St_std (hL : La ≠ []) {U₀ : Pat} (ht : ∀ Q, ct Q ≤ ct U₀ → ent t (ct Q) = oc cm (R Q)) : ∀ (n : ℕ) (xs : List ℕ) (U : Pat), U.length ≤ n → ct U ≤ ct U₀ →
    St (std t (ct La) (nn o)) (cw xs) (ct U) = oc cv (TapeText.St R La o n xs U)
  | 0, xs, U, h, _ => by
    obtain rfl : U = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp h)
    rw [TapeText.St, if_pos rfl]; exact St_nil _ _
  | n + 1, xs, U, h, hU => by
    by_cases u : U = []
    · subst u; rw [TapeText.St, if_pos rfl]; exact St_nil _ _
    have c0 : fst (snd (std t (ct La) (nn o))) ≠ 0 := by rw [std, snd_pair, fst_pair]; exact mt ct_zero.mp hL
    rw [St_def c0 _ (mt ct_zero.mp u), St_norm _ _ _ _ _ _ u]
    have B : nch (std t (ct La) (nn o)) (cw xs) (ct U) = nn (xs.length + ((U.drop La.length).length + 1)) := by
      rw [nch, kfx_std, ct_len, up_len, ct_drp, ct_len, cw_len']; rfl
    rw [B]
    refine fir_std cv _ _ _ fun i _ => ?_
    have w0 : 1 ≤ wdE La xs i := by have := List.length_pos_iff.mpr hL; rw [wdE]; split_ifs <;> omega
    have up := List.length_pos_iff.mpr u
    rw [evt_std (fun Q hQ => ht Q (hQ.trans hU)), wid_std, cw_snc, ct_drp, St_std hL ht n _ _ (by rw [List.length_drop]; omega) (by rw [← ct_drp]; exact (drp_le _ _).trans hU), ecn_std]
end

/-! ### The source of the events -/

theorem pkK_std (s : Events) : pkK (cv s) = cl (s.map fun a => match a with | .kid p => cm p | .link _ => 0) := by
  induction s with
  | nil => exact pkK_nil
  | cons a s h =>
    rw [cv, List.map_cons, cl, pkK_cons, show cl (s.map evc) = cv s from rfl, h, List.map_cons, cl]
    refine congrArg (fun x => cons x _) ?_
    cases a with
    | kid p => rw [evc, ekd, hd_cons, tl_cons, if_neg one_ne]
    | link l => rw [evc, elk, hd_cons, if_pos rfl]
theorem pkW_std (d : ℕ) (s : Events) (j : ℕ) : pkW (nn d) (nn j) (cv s) = cw (s.mapIdx fun i a => match a with | .kid _ => j + i | .link l => d + l) := by
  induction s generalizing j with
  | nil => exact pkW_nil _ _
  | cons a s h =>
    rw [cv, List.map_cons, cl, pkW_cons, show cl (s.map evc) = cv s from rfl, List.mapIdx_cons, cw, nn_one, nn_add, h]
    have e : (fun i a => match a with | Event.kid _ => j + 1 + i | .link l => d + l) = fun i a => match a with | Event.kid _ => j + (i + 1) | .link l => d + l := by
      funext i a; cases a <;> simp only []; omega
    rw [e]
    refine congrArg (fun x => cons x _) ?_
    cases a with
    | kid p => rw [evc, ekd, hd_cons, if_neg one_ne]; rfl
    | link l => rw [evc, elk, hd_cons, tl_cons, if_pos rfl]; rfl
theorem cv_len (s : Events) : leng (cv s) = nn s.length := by rw [cv, leng_std, List.length_map]; rfl
theorem pak_std (p q : Mixed) (s : Events) : pak (cm p) (cm q) (cv s) =
    cm (.move p q s.length (fun i => match s[i] with | .kid p => p | .link _ => .seed) (s.mapIdx fun i a => match a with | .kid _ => i | .link l => s.length + l)) := by
  rw [pak, cm, pkK_std, cv_len, nn_zero, pkW_std]
  congr 1
  · congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_ofFn, Fin.getElem_fin]
    cases s[i]'(by simpa using h1) <;> rfl
  · congr 1
    have : (fun i a => match a with | Event.kid _ => 0 + i | .link l => s.length + l) = fun i a => match a with | Event.kid _ => i | .link l => s.length + l := by
      funext i a; cases a <;> simp only [Nat.zero_add]
    rw [this]

/-! ### Moves and the parser -/

section
variable {t : standard.N} {R : Pat → Option Mixed} (k : ℕ)
theorem plk_std (P : Pat) : plk (nn k) (ct P) = nn (slot P + (TapeText.T k (slot P)).length) := by rw [plk, slo_std, Tb_std, ct_len]; rfl
theorem fxd_std (P : Pat) : fxd (nn k) (ct P) = ct (P ++ (TapeText.T k (slot P) ++ TapeText.Bl P (slot P) (slot P + (TapeText.T k (slot P)).length))) := by
  rw [fxd, plk_std, slo_std, Tb_std, Bl_std, ct_app, ct_app]
theorem shf_std (P : Pat) : shf (nn k) (ct P) = nn (slot P + (TapeText.T k (slot P)).length - 4 + (TapeText.Bl P (slot P) (slot P + (TapeText.T k (slot P)).length)).length) := by
  rw [shf, plk_std, slo_std, Bl_std, ct_len, nn_nu, nn_mns]; rfl
theorem L_ne (S : ℕ → Pat) (P Q : Pat) (j : ℕ) : TapeText.L S P Q j ≠ [] := by simp [TapeText.L, TapeText.dbl, TapeText.Bl]

theorem fsh_std {U : Pat} (ht : ∀ Q, ct Q ≤ ct U → ent t (ct Q) = oc cm (R Q)) (p q : Mixed) (V : Pat) (hV : ct V ≤ ct U) : fsh t (nn k) (cm p) (cm q) (ct V) =
    oc cm (let W := p.rows (TapeText.T k) ++ TapeText.L (TapeText.T k) (p.rows (TapeText.T k)) (q.rows (TapeText.T k)) (slot (p.rows (TapeText.T k)))
      (TapeText.St R (TapeText.L (TapeText.T k) (p.rows (TapeText.T k)) (q.rows (TapeText.T k)) (slot W)) (slot W) V.length [] V).map fun s =>
        .move p q s.length (fun i => match s[i] with | .kid p => p | .link _ => .seed) (s.mapIdx fun i a => match a with | .kid _ => i | .link l => s.length + l)) := by
  dsimp only
  rw [fsh, mdt, RR_std, RR_std, frs, slo_std, Lb_std, ct_app, slo_std, Lb_std, show (0 : standard.N) = cw [] from rfl, St_std (L_ne _ _ _ _) ht V.length [] V le_rfl hV]
  cases TapeText.St _ _ _ _ _ _ with
  | none => exact if_pos rfl
  | some s => exact (if_neg (RCA0.succ_ne_zero _)).trans (by rw [oc, pd_succ, pak_std]; rfl)

/-- **A move**, for a table t of the values of R. -/
theorem Mv_std {P : Pat} (ht : ∀ Q, ct Q ≤ ct P → ent t (ct Q) = oc cm (R Q)) : Mv t (nn k) (ct P) = oc cm (TapeText.Mv (TapeText.T k) R P) := by
  rw [Mv, ct_len, TapeText.Mv]
  refine fir_std cm _ _ _ fun i _ => ?_
  have le1 : ct (P.take i) ≤ ct P := by rw [← ct_tak]; exact tak_le _ _
  dsimp only
  rw [ct_tak, mvO, fxd_std, ct_len, ct_tak, ht _ le1]
  generalize P.take i = P1
  set A := P1 ++ (TapeText.T k (slot P1) ++ TapeText.Bl P1 (slot P1) (slot P1 + (TapeText.T k (slot P1)).length)) with hA
  by_cases a : P.take A.length = A
  swap; · rw [if_neg a, if_neg fun q => a (ct_inj q.1)]; rfl
  rw [if_pos a]
  cases r : R P1 with
  | none => rw [if_neg fun q => q.2 rfl]; rfl
  | some p =>
    have le1' : ent t (ct P1) = cm p + 1 := by
      have : ct P1 ≤ ct P := by
        have h : P1 = P.take P1.length := by
          have := congrArg (List.take P1.length) a
          rw [hA, List.take_append_of_le_length le_rfl, List.take_length, List.take_take, min_eq_left (by simp)] at this
          exact this.symm
        rw [h, ← ct_tak]; exact tak_le _ _
      rw [ht _ this, r]; rfl
    rw [if_pos ⟨congrArg ct a, RCA0.succ_ne_zero _⟩, ct_drp, ct_len, Option.bind_some]
    refine fir_std cm _ _ _ fun m _ => ?_
    rw [mvI, plk_std, shf_std, nn_nu, nn_mns, ct_tak, tunr_std, trel_std, ct_drp, le1', pd_succ]
    have le2 : ct (P.drop A.length) ≤ ct P := by rw [← ct_drp]; exact drp_le _ _
    have le3 : ct (TapeText.ren (TapeText.unrel (slot P1 + (TapeText.T k (slot P1)).length - 4 + (TapeText.Bl P1 (slot P1) (slot P1 + (TapeText.T k (slot P1)).length)).length)) ((P.drop A.length).take m)) ≤ ct P := by
      rw [← tunr_std, ← ct_tak]; exact (tunr_le _ _).trans ((tak_le _ _).trans le2)
    rw [ht _ le3]
    generalize TapeText.ren (TapeText.unrel _) ((P.drop A.length).take m) = Q
    by_cases b : TapeText.ren (TapeText.rel (slot P1 + (TapeText.T k (slot P1)).length - 3) (slot P1 + (TapeText.T k (slot P1)).length - 4 + (TapeText.Bl P1 (slot P1) (slot P1 + (TapeText.T k (slot P1)).length)).length)) Q = (P.drop A.length).take m
    swap; · rw [if_neg b, if_neg fun q => b (ct_inj q.1)]; rfl
    rw [if_pos b]
    cases r' : R Q with
    | none => rw [if_neg fun q => q.2 rfl]; rfl
    | some q => rw [if_pos ⟨congrArg ct b, RCA0.succ_ne_zero _⟩, oc, pd_succ, fsh_std k ht p q _ (by rw [← ct_drp]; exact (drp_le _ _).trans le2)]; rfl
end

/-- **D(m,k,P).** -/
theorem DD_std (m k : ℕ) (P : Pat) : DD (nn m) (nn k) (ct P) = oc cm (TapeText.Dp m k P) := by
  induction m generalizing k P with
  | zero =>
    rw [DD_def, dst, fac_std, TapeText.Dp]
    by_cases h : P = factorRows
    · rw [if_pos h, if_pos (congrArg ct h)]; rfl
    · rw [if_neg h, if_neg (mt ct_inj h), if_pos (.inl rfl)]; rfl
  | succ m ih =>
    have pm : pd (nn (m + 1)) = nn m := pd_succ _
    have ht : ∀ Q, ct Q ≤ ct P → ent (mkS (ct P + 1) (DD (nn m) (nn k))) (ct Q) = oc cm (TapeText.Dp m k Q) := fun Q hQ =>
      ((mkS_spec (fn_all _) _).2.2 _ ((RCA0.lt_succ_le _ _).mpr hQ)).trans (ih k Q)
    rw [DD_def, dst, pm, Mv_std k ht, nn_one, nn_add, ih, fac_std, nn_nu, nn_nu, ct_tak, Tb_std, ct_len, ct_len, nn_add, TapeText.Dp]
    by_cases h : P = factorRows
    · rw [if_pos h, if_pos (congrArg ct h)]; rfl
    rw [if_neg h, if_neg (mt ct_inj h)]
    by_cases h' : ¬ P.take 5 = factorRows ∨ P.length < (TapeText.T k 5).length + 19
    · rw [if_pos h', if_pos (.inr (h'.imp (fun a => mt ct_inj a) id))]; rfl
    rw [if_neg h', if_neg]
    swap
    · rintro (a | a | a)
      · exact absurd a (Nat.succ_ne_zero m)
      · exact h' (.inl fun q => a (congrArg ct q))
      · exact h' (.inr a)
    cases TapeText.Mv (TapeText.T k) (TapeText.Dp m k) P with
    | some x => exact if_pos (RCA0.succ_ne_zero _)
    | none =>
      refine (if_neg (not_not.mpr (rfl : oc cm none = 0))).trans ?_
      cases TapeText.Dp m (k + 1) P with
      | none => exact if_pos rfl
      | some x => exact (if_neg (RCA0.succ_ne_zero _)).trans (by rw [oc, pd_succ]; rfl)
/-- **On ℕ the coded parser is the parser of the library.** -/
theorem prs_std (U : Pat) : prs (ct U) = oc cm (decode (epsStep 5) U) := by
  rw [prs, TapeText.parse_t, nn_nu, nn_nu, ct_tak, ct_drp, ct_len, nn_mns, stm_std, nn_zero, DD_std]
  by_cases h : U.take 3 = stem
  · rw [if_pos h, if_pos (congrArg ct h)]
  · rw [if_neg h, if_neg (mt ct_inj h)]; rfl
theorem srcT_std (U : Pat) : srcT (ct U) = cm (source (epsStep 5) U) := by
  rw [srcT, prs_std, TapeText.src_t]
  cases decode (epsStep 5) U with
  | none => exact pd_zero
  | some p => exact pd_succ _

/-! ### Legal sources -/

theorem ls_cw {l : standard.N} (h : Ls l) : ∃ w : List ℕ, l = cw w := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rcases ls_iff.mp h with h | ⟨e, k⟩
    · exact ⟨[], h⟩
    · have l0 : l ≠ 0 := by rw [e]; exact cons_ne _ _
      obtain ⟨w, hw⟩ := ih _ (tl_lt l0) k
      exact ⟨(show ℕ from (hd l : standard.N)) :: w, by rw [cw, ← hw]; exact e⟩
theorem cl_nth (l : List standard.N) (i : ℕ) (h : i < l.length) : nth (cl l) (nn i) = l[i] := nth_std l i h
theorem cw_cl (w : List ℕ) : cw w = cl (w.map nn) := by
  induction w with
  | nil => rfl
  | cons a w h => rw [cw, h]; rfl
theorem cw_nth (w : List ℕ) (i : ℕ) (h : i < w.length) : nth (cw w) (nn i) = nn w[i] := by rw [cw_cl, cl_nth _ i (by simpa using h), List.getElem_map]
/-- **The legal sources of the model ℕ are the codes of the legal sources.** -/
theorem leg_std {x : standard.N} : Leg x ↔ ∃ p : Mixed, p.legal ∧ cm p = x := by
  constructor
  · intro h
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      rcases leg_iff.mp h with h | ⟨e, k⟩ | ⟨e, k1, k2, ⟨k3, k4⟩, k5, k6⟩
      · exact ⟨.seed, trivial, h.symm⟩
      · have x0 : x ≠ 0 := by rw [e]; exact cons_ne _ _
        obtain ⟨p, hp, e'⟩ := ih _ (tl_lt x0) k
        exact ⟨.raise p, hp, by rw [cm, e']; exact e.symm⟩
      · have x0 : x ≠ 0 := by rw [e]; exact cons_ne _ _
        obtain ⟨a, b, c, -⟩ := mp_lt (𝔐 := standard) (x := x) x0
        obtain ⟨p, hp, e1⟩ := ih _ a k1
        obtain ⟨q, hq, e2⟩ := ih _ b k2
        obtain ⟨l, hl⟩ := ls_cw k3
        obtain ⟨w, hw⟩ := ls_cw k5
        rw [hl, cw_len'] at k4 k6
        have kids : ∀ i : Fin l.length, ∃ p : Mixed, p.legal ∧ cm p = nn l[i] := fun i => by
          have h1 := k4 (nn i) i.2
          have h2 : nth (mpk x) (nn i) < x := (nth_le _ _).trans_lt c
          rw [cw_nth l i i.2] at h1
          rw [hl, cw_nth l i i.2] at h2
          exact ih _ h2 h1
        choose K hK1 hK2 using kids
        refine ⟨.move p q l.length K w, (TapeText.legal_t l.length p q .seed K w).2.2.mpr ⟨hp, hq, hK1, fun i hi => ?_⟩, ?_⟩
        · have := k6 (nn i) (by rw [hw, cw_len']; exact hi)
          rw [hw, cw_nth w i hi] at this; exact this
        · rw [cm, e1, e2, ← hw]
          have : cl (List.ofFn fun i => cm (K i)) = mpk x := by
            rw [hl, cw_cl]; congr 1
            refine List.ext_getElem (by simp) fun i h1 h2 => ?_
            rw [List.getElem_ofFn, List.getElem_map]; exact hK2 ⟨i, by simpa using h1⟩
          rw [this]; exact e.symm
  · rintro ⟨p, hp, rfl⟩
    induction p with
    | seed => exact leg_seed
    | raise t h => exact leg_rai.mpr (h hp)
    | move p q d K w h1 h2 h3 =>
      obtain ⟨a, b, c, e⟩ := (TapeText.legal_t d p q .seed K w).2.2.mp hp
      have lk (l : List standard.N) : Ls (cl l) := by
        induction l with
        | nil => exact ls_nil
        | cons a l h => exact ls_cons.mpr h
      refine leg_mov.mpr ⟨h1 a, h2 b, ⟨lk _, fun i hi => ?_⟩, by rw [cw_cl]; exact lk _, fun i hi => ?_⟩
      · rw [leng_std, List.length_ofFn] at hi
        rw [show i = nn i from rfl, nth_fn _ (show (show ℕ from i) < d from hi)]; exact h3 _ (c _)
      · rw [cw_len'] at hi
        rw [show i = nn i from rfl, cw_nth w i hi, leng_std, List.length_ofFn]; exact e i hi

/-! ### Canonical codes -/

/-- **On ℕ the canonical codes of the model are the codes of the tapes in `QiCode`.** -/
theorem cod_std {u : standard.N} : Cod u ↔ ∃ U : QiCode, ct U.val = u := by
  have key (U : Pat) : Cod (ct U) ↔ LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.standard (epsStep 5) U := by
    rw [TapeText.code_t, Cod, srcT, prs_std]
    cases e : decode (epsStep 5) U with
    | none => exact iff_of_false (fun h => h.1 rfl) (by simp)
    | some p =>
      rw [oc, pd_succ, prt_std, ct_iff]
      exact ⟨fun h => ⟨p, rfl, h.2⟩, fun ⟨q, a, b⟩ => ⟨RCA0.succ_ne_zero _, by cases a; exact b⟩⟩
  constructor
  · intro h
    obtain ⟨p, -, e⟩ := leg_std.mp (srcT_leg u)
    have := h.2
    rw [← e, prt_std] at this
    rw [← this] at h ⊢
    exact ⟨⟨_, (key _).mp h⟩, rfl⟩
  · rintro ⟨U, rfl⟩; exact (key _).mpr U.2
/-- **On ℕ the order of canonical codes is `before`.** -/
theorem clt_std (U V : QiCode) : cLt (ct U.val) (ct V.val) ↔ before U V := by
  rw [cLt, srcT_std, srcT_std, can_std, can_std, sLt_std, TapeText.before_t]; rfl
/-- **On ℕ covering is `Covers`.** -/
theorem cov_std (U V : Pat) : Cov (ct U) (ct V) ↔ RoadFiniteProof.Reduce.Covers U V := by
  rw [TapeText.cov_t, Cov, srcT_std, srcT_std, sh_std, sh_std, emb_std, Four.check_iff, prs_std, prs_std, Ne, Ne, oc_zero, oc_zero, Option.isSome_iff_ne_none, Option.isSome_iff_ne_none]

end LogicUnity.CrossRepo.WeakBase.Std
