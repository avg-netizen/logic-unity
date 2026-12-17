import LogicUnity.CrossRepo.Wilken2021W22Witness
namespace LogicUnity.CrossRepo.Wilken2021W23LexCover
open Ordinal Order
open LogicUnity.CrossRepo.Wilken2021
noncomputable section
open scoped Classical

def coverCandidates (t g b : TSOrd) : List (List TSOrd) :=
  (locList g b).sublists.filter fun s => decide (CovPath t g b s)

theorem mem_candidates {t g b : TSOrd} (eg : IsE1 g) (hb : IsTheta0 (baseΩ g) b)
    (s : List TSOrd) : s ∈ coverCandidates t g b ↔ CovPath t g b s := by
  simp only [coverCandidates,List.mem_filter,decide_eq_true_eq,List.mem_sublists]
  exact ⟨And.right,fun h => ⟨h.sublist eg hb,h⟩⟩

def lexLe (s r : List TSOrd) : Prop := s=r ∨ SeqLexLT s r

theorem lexLe_trans {a b c : List TSOrd} (h : lexLe a b) (k : lexLe b c) : lexLe a c := by
  rcases h with rfl | h
  · exact k
  rcases k with rfl | k
  · exact .inr h
  · exact .inr (SeqLexLT.trans h k)

def select (a : List TSOrd) : List (List TSOrd) → List TSOrd
  | [] => a
  | b::bs => if SeqLexLT a b then select b bs else select a bs

theorem select_spec (a : List TSOrd) (bs : List (List TSOrd)) :
    select a bs ∈ a::bs ∧ ∀ x ∈ a::bs, lexLe x (select a bs) := by
  induction bs generalizing a with
  | nil => simp [select,lexLe]
  | cons b bs ih =>
    rw [select]
    split
    next ab =>
      obtain ⟨mem,top⟩ := ih b
      refine ⟨List.mem_cons_of_mem _ mem,?_⟩
      intro x h
      rcases List.mem_cons.mp h with rfl | h
      · exact lexLe_trans (.inr ab) (top _ (by simp))
      · exact top x h
    next ab =>
      obtain ⟨mem,top⟩ := ih a
      refine ⟨?_,?_⟩
      · rcases List.mem_cons.mp mem with e | hx
        · simp [e]
        · simp [hx]
      · intro x h
        rcases List.mem_cons.mp h with rfl | h
        · exact top _ (by simp)
        rcases List.mem_cons.mp h with rfl | h
        · have ba : lexLe x a := by
            rcases SeqLexLT.trichotomy a x with lt | eq | lt
            · exact (ab lt).elim
            · exact .inl eq.symm
            · exact .inr lt
          exact lexLe_trans ba (top _ (by simp))
        · exact top _ (by simp [h])

def lexCover (t g b : TSOrd) : List TSOrd :=
  match coverCandidates t g b with
  | [] => [g]
  | a::as => select a as

theorem lexCover_spec {t g b : TSOrd} (eg : IsE1 g) (hb : IsTheta0 (baseΩ g) b)
    (hex : ∃ s, CovPath t g b s) :
    CovPath t g b (lexCover t g b) ∧
    ∀ s, CovPath t g b s → lexLe s (lexCover t g b) := by
  unfold lexCover
  split
  next h =>
    obtain ⟨s,p⟩ := hex
    have mm := (mem_candidates eg hb s).2 p
    rw [h] at mm
    exact (List.not_mem_nil mm).elim
  next a as h =>
    have ss := select_spec a as
    refine ⟨(mem_candidates eg hb _).1 (h ▸ ss.1),fun s p => ?_⟩
    have mm := (mem_candidates eg hb s).2 p
    exact ss.2 s (h.symm ▸ mm)

theorem cover_split {T g b : TSOrd} {cover : List TSOrd} (ht : IsE1 T) (eg : IsEps g) (Tg : T < g) (gb : g < b)
    (pb : IsAddPrincipal b) (bu : b < infOp T) (hc : CovPath T g b cover) :
    ∃ M y, cover = M ++ [b] ∧ M.head? = some g ∧ M.getLast? = some y ∧ y < b ∧
      b ≤ muBase T y ∧ IsEps y ∧ T < y ∧ y < infOp T ∧ (∀ z ∈ M, z < b) ∧
      ∀ c0, RefEnd T (c0 ++ [g]) g → RefEnd T (c0 ++ M) y := by
  have hg : IsE1 g := .inr eg
  have gu : g < infOp T := gb.trans bu
  have bu' : b < infOp g := by rw [infOp_of_between ht eg Tg gu]; exact bu
  have hb : IsTheta0 (baseΩ g) b := evalTheta hg pb gb.le bu'
  obtain ⟨M, y, eM, p, yb, bm, ye, hy⟩ := covPath_last hg (theta_self eg) hb hc gb
  have yu : y < infOp T := yb.trans bu
  have ey : IsEps y := ye.elim (fun e => e ▸ eg) (fun h => h.1)
  have gy : g ≤ y := ye.elim (fun e => e.ge) (fun h => h.2.le)
  have R0 : RefEnd T ([] ++ [g]) g := by simpa using RefEnd.first Tg eg gu
  obtain ⟨s', hs', _⟩ := covPath_ref eg p hy yu (ye.imp id (fun h => h.1)) [] R0
  refine ⟨M, y, eM, by rw [hs']; rfl, covPath_getLast p, yb, bm, ey, Tg.trans_le gy, yu,
    fun z hz => (covPath_le hg p hy z hz).trans_lt yb, fun c0 R => ?_⟩
  obtain ⟨s'', hs'', R'⟩ := covPath_ref eg p hy yu (ye.imp id (fun h => h.1)) c0 R
  rw [hs'']; exact R'

theorem reject_of_cover_max {T g b : TSOrd} {cover : List TSOrd} (ht : IsE1 T) (eg : IsEps g) (Tg : T < g) (gb : g < b)
    (pb : IsAddPrincipal b) (bu : b < infOp T) (hc : CovPath T g b cover)
    (H : ∀ s, CovPath T g b s → lexLe s cover) :
    ∀ P c y Q, cover = P ++ c :: y :: Q → Q ≠ [] → muBase T c < (tsMult y b).headD 0 := by
  intro P c y Q hm hQ
  by_contra hle
  rw [not_lt] at hle
  have hg : IsE1 g := .inr eg
  have gu : g < infOp T := gb.trans bu
  have bu' : b < infOp g := by rw [infOp_of_between ht eg Tg gu]; exact bu
  have hb : IsTheta0 (baseΩ g) b := evalTheta hg pb gb.le bu'
  obtain ⟨M, yM, eM, hM, _, _, _, _, _, _, Mb, hR⟩ := cover_split ht eg Tg gb pb bu hc
  -- `y` is an interior entry: `M = P ++ c :: y :: Q'`
  obtain ⟨Q', bb, hQ'⟩ : ∃ Q' bb, Q = Q' ++ [bb] := by
    rcases List.eq_nil_or_concat Q with h | ⟨Q', bb, h⟩
    · exact absurd h hQ
    · exact ⟨Q', bb, by rw [h, List.concat_eq_append]⟩
  have hMe : M = P ++ c :: y :: Q' := by
    rw [eM, hQ'] at hm
    have k : M ++ [b] = (P ++ c :: y :: Q') ++ [bb] := by rw [hm]; simp
    exact (List.append_singleton_inj.mp k).1
  have RM : RefEnd T M yM := by simpa using hR [] (by simpa using RefEnd.first Tg eg gu)
  rw [hMe] at RM
  obtain ⟨e1, R1⟩ := RM.prefix (P ++ [c, y]) Q' (by simp) (by simp)
  have R1' : RefEnd T ((P ++ [c]) ++ [y]) e1 := by simpa using R1
  have ye1 : y = e1 := by
    have k := R1'.facts.1
    rw [List.getLast?_concat] at k
    exact Option.some.inj k
  subst ye1
  obtain ⟨_, ty, ey, yu, _⟩ := R1'.facts
  obtain ⟨e2, Rc, cy, _, _, _⟩ := R1'.snoc_inv (by simp)
  have ce2 : c = e2 := by
    have k := Rc.facts.1
    rw [List.getLast?_concat] at k
    exact Option.some.inj k
  subst ce2
  have yb : y < b := Mb y (by rw [hMe]; simp)
  have hPc : (P ++ [c]).head? = some g := by
    rw [← head_append_cons P c (y :: Q'), ← hMe]; exact hM
  have Wc : MuWalk T g c (P ++ [c]) := refEnd_muWalk' Rc g hPc
  have gy : g < y := (muWalk_ge Wc).trans_lt cy
  have hy1 : IsE1 y := .inr ey
  have byu : b < infOp y := by rw [infOp_of_between ht ey ty yu]; exact bu
  have hby : IsTheta0 (baseΩ y) b := evalTheta hy1 pb yb.le byu
  have MC := (tsMult_maxCov hy1 hby yb).1
  obtain ⟨u0, u', hu⟩ : ∃ u0 u', tsMult y b = u0 :: u' := by
    cases h : tsMult y b with
    | nil => exact absurd h (tsMult_ne_nil y b)
    | cons u0 u' => exact ⟨u0, u', rfl⟩
  have yu0 : y < u0 := (maxCandidate_head MC).2 u0 (by rw [hu]; simp)
  rw [hu] at hle MC
  simp only [List.headD_cons] at hle
  have bmem : b ∈ locList g b :=
    List.mem_map.mpr ⟨locLen (baseΩ g) b, List.mem_range.mpr (Nat.lt_succ_self _),
      loc_locLen (baseLadder hg) hb⟩
  obtain ⟨mem, ext⟩ := maxCand_extend ht eg Tg ey gy hb bu MC hby bmem le_rfl
  have W := ext (P ++ [c]) c Wc (by
    intro h hh
    obtain rfl : u0 = h := by simpa using hh
    exact ⟨cy.trans yu0, hle⟩)
  have sub : P ++ [c] ++ u0 :: u' ⊆ locList g b := by
    intro w hw
    rcases List.mem_append.mp hw with k | k
    · have k' : w ∈ cover := by
        rw [hm]
        rcases List.mem_append.mp k with k | k
        · exact List.mem_append_left _ k
        · rw [List.mem_singleton.mp k]; simp
      exact (hc.sublist hg hb).subset k'
    · exact mem w k
  have C := W.toCov hg hb sub
  have lt : SeqLexLT cover (P ++ [c] ++ u0 :: u') := by
    rw [hm]
    have k := SeqLexLT.mid (P ++ [c]) yu0 Q u'
    simpa using k
  rcases H _ C with e | e
  · rw [e] at lt; exact SeqLexLT.irrefl _ lt
  · exact SeqLexLT.irrefl _ (SeqLexLT.trans e lt)


theorem lexCover_reject {T g b : TSOrd} (ht : IsE1 T) (eg : IsEps g) (Tg : T < g)
    (gb : g < b) (pb : IsAddPrincipal b) (bu : b < infOp T)
    (hex : ∃ s, CovPath T g b s) :
    ∀ P c y Q, lexCover T g b = P ++ c :: y :: Q → Q ≠ [] →
      muBase T c < (tsMult y b).headD 0 := by
  have I := infOp_eq_of_mem_Ico ht (.inr eg) Tg.le (gb.trans bu)
  have hB : IsTheta0 (baseΩ g) b := evalTheta (.inr eg) pb gb.le (I.symm ▸ bu)
  have h := lexCover_spec (.inr eg) hB hex
  exact reject_of_cover_max ht eg Tg gb pb bu h.1 h.2

theorem choose_eq_of_max {t g b : TSOrd} (eg : IsE1 g) (hb : IsTheta0 (baseΩ g) b)
    {s : List TSOrd} (path : CovPath t g b s)
    (top : ∀ r, CovPath t g b r → lexLe r s) : lexCover t g b=s := by
  have h := lexCover_spec eg hb ⟨s,path⟩
  rcases top _ h.1 with e | e
  · exact e
  rcases h.2 _ path with e' | e'
  · exact e'.symm
  · exact (SeqLexLT.irrefl _ (SeqLexLT.trans e e')).elim

open LogicUnity.CrossRepo.Wilken2021W22Witness

theorem case_c_bound_eps {z : TSOrd} (ez : IsEps z) (hz : z<w) : z≤u := by
  by_contra! uh
  have l := omega_mul_lt_larger_eps u_data.1 ez uh
  exact hz.not_ge (((opow_lt_opow_iff_right one_lt_omega0).2 l).trans_eq ez).le

theorem ref_le {T : TSOrd} {s : List TSOrd} {a : TSOrd}
    (p : RefEnd T s a) : ∀ x∈s, x≤a := by
  induction p with
  | first =>
    intro x hx
    exact (List.mem_singleton.mp hx).le
  | step p c _ _ _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with he | he
    · exact (ih _ he).trans c.le
    · exact (List.mem_singleton.mp he).le

theorem ref_pair {T : TSOrd} {s : List TSOrd} {a : TSOrd}
    (p : RefEnd T s a) : s.Pairwise (· < ·) := by
  induction p with
  | first => simp
  | @step s a b p ab _ _ _ ih =>
    exact List.pairwise_append.mpr ⟨ih,by simp,by
      intro x hx z hz
      simp at hz
      exact hz ▸ (ref_le p x hx).trans_lt ab⟩

theorem lexCover_cw : lexCover 1 c w=[c,u,w] := by
  let E := concrete_eval
  apply choose_eq_of_max (.inr c_data.1) E.crux.wTc E.crux.cov_cuw
  intro s p
  obtain ⟨M,z,es,hd,last,_,zm,ez,_,_,ltM,R⟩ :=
    cover_split (.inl rfl) c_data.1 c_data.2.1 E.crux.cw w_data.2.2.1 w_data.2.2.2 p
  cases M with
  | nil => simp at hd
  | cons p0 xs =>
    have hc : p0=c := Option.some.inj hd
    subst p0
    cases xs with
    | nil =>
      have eq : c = z := by simpa using last
      exact (E.crux.c_lt_w.not_ge (eq.symm ▸ zm)).elim
    | cons a r =>
      have ref : RefEnd 1 (c::a::r) z := by
        simpa using R [] (by simpa using RefEnd.first c_data.2.1 c_data.1 E.crux.cInf)
      have ae := ref.all_eps a (by simp)
      have ab := ltM a (by simp)
      rcases (case_c_bound_eps ae ab).lt_or_eq with lt | eq
      · exact .inr (es ▸ List.Lex.cons (List.Lex.rel lt))
      · subst a
        have nr : r=[] := by
          by_contra ne
          obtain ⟨q,qs,rfl⟩ := List.exists_cons_of_ne_nil ne
          have pq : u<q := by
            have k := (List.pairwise_cons.mp (ref_pair ref)).2
            exact (List.pairwise_cons.mp k).1 q (by simp)
          exact pq.not_ge (case_c_bound_eps (ref.all_eps q (by simp)) (ltM q (by simp)))
        subst r
        exact .inl es

theorem lexCover_yw : lexCover 1 y w=[y,w] := by
  let E := concrete_eval
  have direct : CovPath 1 y w [y,w] := by
    let L := baseLadder (τ := y) (.inr y_data.1)
    have length : 0 < locLen B w := by rw [w_loc_B]; decide
    have z := CovPath.step (t := 1) (a := y) (i := 0) (b := w) length
      (by rw [loc_zero,baseΩ_zero]; exact E.crux.w_le_y)
      (show CovPath 1 y (loc B w 0) [y] from .start)
    exact z
  apply choose_eq_of_max (.inr y_data.1) w_in_B direct
  intro s p
  obtain ⟨M,z,es,hd,last,lt,zm,ez,_,_,ltM,R⟩ :=
    cover_split (.inl rfl) y_data.1 E.one_y E.crux.yw E.crux.pw E.crux.wInf p
  cases M with
  | nil => simp at hd
  | cons p0 xs =>
    have hc : p0=y := Option.some.inj hd
    subst p0
    cases xs with
    | nil => exact .inl es
    | cons a r => exact .inr (es ▸ List.Lex.cons (List.Lex.rel (ltM a (by simp))))

def repairedH (b : TSOrd) (s : List TSOrd) (g : TSOrd) : List TSOrd :=
  if g < b then
    let p := (lexCover (evalBase g) g b).dropLast
    s ++ p.dropLast ++ sk b (p.getLast?.getD g)
  else if b ≤ muBase (evalBase g) g then s ++ sk b g else s ++ [g]

theorem repaired_y_call : repairedH w [c] y=c::sk w y := by
  simp [repairedH,concrete_eval.crux.yw,evalBase_one_of concrete_eval.one_y concrete_eval.crux.yInf,lexCover_yw]
theorem repaired_c_call : repairedH w [] c=c::sk w u := by
  simp [repairedH,concrete_eval.crux.cw,evalBase_one_of concrete_eval.one_c concrete_eval.crux.cInf,lexCover_cw]

theorem sk_head (a b : TSOrd) : (sk b a).head?=some a := by
  unfold sk
  rw [skAt.eq_def]
  split
  · dsimp only
    split <;> rfl
  · rfl

theorem repaired_calls_distinct : repairedH w [c] y ≠ repairedH w [] c := by
  rw [repaired_y_call,repaired_c_call]
  intro he
  have q := congrArg List.head? (List.cons.inj he).2
  rw [sk_head,sk_head] at q
  exact y_lt_u.ne (Option.some.inj q)

theorem sk_cons (a b : TSOrd) : ∃ s, sk b a = a::s := by
  cases h : sk b a with
  | nil => have e := sk_head a b; simp [h] at e
  | cons x r =>
    have e := sk_head a b
    rw [h] at e
    exact ⟨r,congrArg (fun v => v::r) (Option.some.inj e)⟩

theorem repaired_calls_decrease :
    SeqLexLT (repairedH w [c] y) [c,u,w] ∧
    SeqLexLT (repairedH w [] c) [y,u,w] ∧
    SeqLexLT (repairedH w [c] y) (repairedH w [] c) := by
  obtain ⟨s,es⟩ := sk_cons y w
  obtain ⟨t,et⟩ := sk_cons u w
  rw [repaired_y_call,repaired_c_call,es,et]
  exact ⟨List.Lex.cons (List.Lex.rel y_lt_u),List.Lex.rel y_data.2.1,
    List.Lex.cons (List.Lex.rel y_lt_u)⟩

end
end LogicUnity.CrossRepo.Wilken2021W23LexCover

#print axioms LogicUnity.CrossRepo.Wilken2021W23LexCover.mem_candidates
#print axioms LogicUnity.CrossRepo.Wilken2021W23LexCover.select_spec
#print axioms LogicUnity.CrossRepo.Wilken2021W23LexCover.lexCover_spec
#print axioms LogicUnity.CrossRepo.Wilken2021W23LexCover.cover_split
#print axioms LogicUnity.CrossRepo.Wilken2021W23LexCover.reject_of_cover_max
#print axioms LogicUnity.CrossRepo.Wilken2021W23LexCover.lexCover_reject
#print axioms LogicUnity.CrossRepo.Wilken2021W23LexCover.lexCover_cw
#print axioms LogicUnity.CrossRepo.Wilken2021W23LexCover.lexCover_yw
#print axioms LogicUnity.CrossRepo.Wilken2021W23LexCover.repaired_calls_distinct
#print axioms LogicUnity.CrossRepo.Wilken2021W23LexCover.repaired_calls_decrease
