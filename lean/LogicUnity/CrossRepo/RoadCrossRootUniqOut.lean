import LogicUnity.CrossRepo.RoadCrossRootUniqRead

/-!
# CROSS-ROOT: the tapes of `canonG` can leave the class

`canonG_outside`: there is a tape of the class whose canonical tape `canonG` is not in the class. The
expression is a move with an empty sum whose coefficient has the digit `ω^(C+ω)`. A tree for it has to
contain a literal leaf for a move of this kind (`Tr.her`), and the 65 rows contain none (`outer_scan`, a
finite check). `succ_out`, `empty_out`: two well-formed descriptions without any tree.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
variable {T : ℕ → Pat} {G : O → O} {U V W X P : Pat} {x y : O} {c d : Cnf} {u v w : Expr} {D E : Desc} {i j n a b : ℕ}
variable {o : Op} {k k' : SKey}

/-! ## Tapes inside tapes -/

/-- The renaming of a block placed inside a tape. -/
def ju (a b x : ℕ) : ℕ := if x < 3 then x else if x = 3 then a else x+b

/-- `V` stands inside `X`, up to the renaming of a placed block. -/
def Emb (V X : Pat) : Prop := ∃ a b, 3 ≤ a ∧ a ≤ 3+b ∧ V.map (mapRow (ju a b)) <:+: X

theorem mapRow_comp (f g : ℕ → ℕ) : mapRow f ∘ mapRow g = mapRow (f ∘ g) := by
  funext r; simp [mapRow]

theorem Emb.refl (X : Pat) : Emb X X := by
  refine ⟨3,0,le_rfl,le_rfl,?_⟩
  have e : ju 3 0 = id := by funext x; simp only [ju,id]; split_ifs <;> omega
  have : (mapRow (ju 3 0)) = id := by funext r; rw [e]; simp [mapRow]
  rw [this,List.map_id]

theorem Emb.sub (h : Emb V W) (k : W <:+: X) : Emb V X := by
  obtain ⟨a,b,l,m,h⟩ := h
  exact ⟨a,b,l,m,h.trans k⟩

theorem Emb.trans (h : Emb V W) (k : Emb W X) : Emb V X := by
  obtain ⟨a,b,l,m,h⟩ := h
  obtain ⟨a',b',l',m',k⟩ := k
  refine ⟨if a = 3 then a' else a+b',b+b',by split_ifs <;> omega,by split_ifs <;> omega,?_⟩
  have e : ju a' b' ∘ ju a b = ju (if a = 3 then a' else a+b') (b+b') := by
    funext x; simp only [Function.comp_apply,ju]; split_ifs <;> omega
  have q := h.map (mapRow (ju a' b'))
  rw [List.map_map,mapRow_comp,e] at q
  exact q.trans k

theorem emb_relabel (p d : ℕ) (X : Pat) : Emb X (relabel p d X) := by
  refine ⟨3+min p d,d,by omega,by omega,?_⟩
  have e : ju (3+min p d) d = jump p d := by
    funext x; simp only [ju,jump,sh]; split_ifs <;> omega
  rw [e]
  exact List.infix_rfl

theorem emb_placed (T : ℕ → Pat) (X : Pat) (j : ℕ) : Emb X (Product.placed T X j) :=
  (emb_relabel _ _ X).sub (List.suffix_append _ _).isInfix

/-- Every literal leaf inside `P` describes an expression with the property. -/
def LC (H : Expr → Prop) (P : Pat) : Prop :=
  ∀ V, Emb V P → ∀ w, describe (epsStep 5) (stem ++ V) = some w → H w

section
variable {H : Expr → Prop}

theorem LC.emb (h : LC H X) (e : Emb W X) : LC H W := fun V k => h V (k.trans e)
theorem LC.sub (h : LC H X) (e : W <:+: X) : LC H W := fun V k => h V (k.sub e)
theorem LC.left (h : LC H (U ++ V)) : LC H U := h.sub (List.prefix_append _ _).isInfix
theorem LC.right (h : LC H (U ++ V)) : LC H V := h.sub (List.suffix_append _ _).isInfix

/-! ## A property of the leaves holds for the tree -/

def DH (H : Expr → Prop) : Desc → Prop
  | .low _ => True
  | .idx c => Digs H c

def KH (H : Expr → Prop) : SKey → Prop
  | none => True
  | some k => H k.2.1 ∧ H k.2.2

theorem DH.expr (h : DH H D) (e : asExpr D = some w) : H w := by
  obtain rfl := asExpr_some e
  exact h _ _ List.mem_cons_self w rfl

theorem DH.add (h : DH H D) (hd : Digs H d) : DH H (D.add d) := by
  cases D with
  | idx c => exact Digs.add (show Digs H c from h) hd
  | low f =>
    rcases d with _|⟨⟨_|w,e⟩,t⟩
    · trivial
    · trivial
    · exact hd

theorem her_fin (her : Her H) (h : finS o k D c = some E) (hD : DH H D) (hk : KH H k) (gc : Good c)
    (hc : Digs H c) : DH H E := by
  unfold finS at h
  split at h
  · cases h
  next ne =>
  cases k with
  | none =>
    obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
    exact hD.add (amt_digs hd hc)
  | some k =>
    obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,nd,_⟩ := opAmt_spec hd gc (val_pos_ne ne)
    split at h
    swap
    · cases h
    obtain rfl := Option.some.inj h
    exact digs_single (held_head her hk.1 hk.2
      ((held_idxDS her fun c e => by subst e; exact hD).add (amt_digs hd hc)) (add_ne nd)) 0

theorem rows_in (o : Op) (U S : Pat) : U ++ S <:+: opRows o U S := by
  cases o with
  | opn => exact List.infix_rfl
  | cls => exact (List.prefix_append _ _).isInfix
  | inn => rw [opRows,closeAt,List.append_assoc]; exact (List.prefix_append _ _).isInfix

theorem LC.placed (h : LC H (Product.placed T X j)) : LC H (T j) ∧ LC H X :=
  ⟨LC.left h,h.emb (emb_placed T X j)⟩

theorem LC.cap {S : ℕ → Pat} (h : LC H (capStep S j)) : LC H (S j) := LC.left h

theorem step_emb (i : ℕ) (P Q : Pat) (j : ℕ) : Emb P (stp i P Q j) ∧ Emb Q (stp i P Q j) := by
  have e : stp i P Q j = lifted epsStep i j ++ Product.placed (atBlock P j) Q (j+(lifted epsStep i j).length) := rfl
  have q : ∀ m, Emb P (atBlock P j m) := fun m => (emb_placed _ P _).sub (List.suffix_append _ _).isInfix
  rw [e]
  exact ⟨((q _).sub (List.prefix_append _ _).isInfix).sub (List.suffix_append _ _).isInfix,
    (emb_placed _ Q _).sub (List.suffix_append _ _).isInfix⟩

theorem Sp.has_emb {s : Sp} (h : s.has X = true) (j : ℕ) : Emb X (s.step j) := by
  cases s with
  | eps => cases h
  | ins i p q =>
    rw [Sp.step]
    rcases Bool.or_eq_true_iff.mp h with h|h
    · obtain rfl := of_decide_eq_true h; exact (step_emb _ _ _ _).1
    · obtain rfl := of_decide_eq_true h; exact (step_emb _ _ _ _).2

theorem pre_in (A B : Pat) : A <:+: A ++ B := (List.prefix_append _ _).isInfix
theorem suf_in (A B : Pat) : B <:+: A ++ B := (List.suffix_append _ _).isInfix

/-- The words inside a word. -/
theorem Wd.den_ptr (s : Sp) (a b : Wd) (j : ℕ) : a.den j <:+: (Wd.ptr s a b).den j ∧
    b.den (j+(a.den j).length) <:+: (Wd.ptr s a b).den j := by
  rw [Wd.den,ptrStep,capStep,Calc.two]
  exact ⟨((pre_in _ _).trans (pre_in _ _)).trans (pre_in _ _),
    ((suf_in _ _).trans (pre_in _ _)).trans (pre_in _ _)⟩

theorem Wd.den_nst (s : Sp) (a b c : Wd) (j : ℕ) : a.den j <:+: (Wd.nst s a b c).den j ∧
    b.den (j+(a.den j).length) <:+: (Wd.nst s a b c).den j ∧
    c.den (j+(a.den j).length+(b.den (j+(a.den j).length)).length) <:+: (Wd.nst s a b c).den j := by
  rw [Wd.den,nestS]
  exact ⟨((pre_in _ _).trans (pre_in _ _)).trans (pre_in _ _),
    ((suf_in _ _).trans (pre_in _ _)).trans (pre_in _ _),
    (((pre_in _ _).trans (pre_in _ _)).trans (suf_in _ _)).trans (pre_in _ _)⟩

theorem Wd.den_hi (s : Sp) (w : Wd) (N j : ℕ) : w.den j <:+: (Wd.hi s w N).den j := by
  obtain ⟨Z,h⟩ := Wd.hi_ext s w N j
  rw [h]; exact pre_in _ _

theorem Wd.den_mk (s : Sp) (w : Wd) (p : List Dir) (v j : ℕ) : w.den j <:+: (Wd.mk s w p v).den j := by
  obtain ⟨Z,h⟩ := Wd.mk_ext s w p v j
  rw [h]; exact pre_in _ _

theorem Wd.den_inn (s : Sp) (a : Wd) (j : ℕ) : a.den j <:+: (Wd.inn s a).den j := by
  rw [Wd.den,innStep,capStep]; exact (pre_in _ _).trans (pre_in _ _)

theorem Wd.has_emb : ∀ (e : Wd) (j : ℕ), e.has X = true → Emb X (e.den j)
  | .one s, j, h => by rw [Wd.den]; exact Sp.has_emb h j
  | .put s Y, j, h => by
    rw [Wd.den]
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact (Sp.has_emb h j).sub (pre_in _ _)
    · obtain rfl := of_decide_eq_true h; exact emb_placed _ _ _
  | .sm s Y n, j, h => by rw [Wd.den]; exact (Sp.has_emb h j).sub (pre_in _ _)
  | .cat a b, j, h => by
    rw [Wd.den]
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact (a.has_emb j h).sub (pre_in _ _)
    · exact (b.has_emb _ h).sub (suf_in _ _)
  | .cap s a, j, h => by rw [Wd.den]; exact (a.has_emb j h).sub (pre_in _ _)
  | .inn s a, j, h => (a.has_emb j h).sub (Wd.den_inn s a j)
  | .ptr s a b, j, h => by
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact (a.has_emb j h).sub (Wd.den_ptr s a b j).1
    · exact (b.has_emb _ h).sub (Wd.den_ptr s a b j).2
  | .ovr s a Y n, j, h => by rw [Wd.den]; exact (a.has_emb j h).sub (pre_in _ _)
  | .nst s a b c, j, h => by
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with h|h
      · exact (a.has_emb j h).sub (Wd.den_nst s a b c j).1
      · exact (b.has_emb _ h).sub (Wd.den_nst s a b c j).2.1
    · exact (c.has_emb _ h).sub (Wd.den_nst s a b c j).2.2
  | .hi s w N, j, h => (w.has_emb j (by simpa only [Wd.has] using h)).sub (Wd.den_hi s w N j)
  | .mk s w p v, j, h => (w.has_emb j (by simpa only [Wd.has] using h)).sub (Wd.den_mk s w p v j)

/-- The sum passes to the larger step, and with it the step, unless nothing is left. -/
theorem absorb_her (h : absorbS D k k' c = some d) (g : KGoodS k) (g' : KGoodS k') (hc : Digs H c)
    (hk : KH H k') : Digs H d ∧ (d ≠ [] → KH H k) := by
  refine ⟨digs_absorb h hc,fun ne => ?_⟩
  cases k <;> cases k'
  · trivial
  · trivial
  · change (if _ then some [] else none) = some d at h
    split at h
    · obtain rfl := Option.some.inj h; exact absurd rfl ne
    · cases h
  · next k k' =>
    change absorb D k k' c = some d at h
    unfold absorb at h
    split at h
    next q =>
      have e : some k' = some k := sameS_eq (k:=some k) (k':=some k') g g' q
      rw [← e]; exact hk
    next =>
    split at h
    · obtain rfl := Option.some.inj h; exact absurd rfl ne
    · cases h

/-- The sum of a closed word. -/
theorem closed_her {f : NONote} (h : absorbS D k k' (cnfMulPow c f) = some d) (g : KGoodS k) (g' : KGoodS k')
    (ne : c ≠ []) (q : Digs H c ∧ (c ≠ [] → KH H k')) : Digs H d ∧ (d ≠ [] → KH H k) :=
  absorb_her h g g' (digs_pow q.1 _) (q.2 ne)

theorem add_her (q : Digs H c ∧ (c ≠ [] → KH H k)) (r : Digs H d ∧ (d ≠ [] → KH H k)) :
    Digs H (cnfAdd c d) ∧ (cnfAdd c d ≠ [] → KH H k) := by
  refine ⟨q.1.add r.1,fun ne => ?_⟩
  by_cases e : d = []
  · subst e; exact q.2 ne
  · exact r.2 e

theorem ne_of {c : Cnf} (h : ¬ c.isEmpty = true) : c ≠ [] := by simpa using h

mutual
/-- **A property that passes to moves with a nonempty sum holds in a description if it holds for
all literal leaves inside the rows.** -/
theorem Tr.her (her : Her H) (src : ∀ p : Src, H (form p.term)) : ∀ (s : Tr) {D : Desc}, s.desc = some D →
    LC H s.rows → DH H D
  | .leaf U n, D, h, l => by
    rw [Tr.desc] at h
    rw [Tr.rows] at l
    unfold leafG at h
    cases e : describe (epsStep 5) (stem ++ U) with
    | some w =>
      rw [e] at h
      obtain rfl := Option.some.inj h
      exact digs_single (l U (Emb.refl U) w e) 0
    | none =>
      rw [e] at h
      obtain ⟨A,_,h⟩ := Option.bind_eq_some_iff.mp (show (Compose.Tm.expo
        (Compose.Tm.pathLeaf epsStep n) (U.length+1) U).bind _ = some D from h)
      split at h
      · obtain rfl := Option.some.inj h; trivial
      · cases h
  | .src p, D, h, _ => by
    rw [Tr.desc] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact digs_single (src p) 0
    · cases h
  | .stub U, D, h, l => by
    rw [Tr.desc] at h
    rw [Tr.rows,innRows,closeAt,List.append_assoc,List.append_assoc] at l
    obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (Tr.her her src U hE l.left).add (digs_one _)
  | .row o U s w, D, h, l => by
    rw [Tr.desc] at h
    rw [Tr.rows] at l
    have l := l.sub (rows_in _ _ _)
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    obtain ⟨g,jl⟩ := Sp.jumps s hk
    have q := Wd.her her src w g hc l.right
    have ne : c ≠ [] := by rintro rfl; cases k <;> cases h
    exact her_fin her h (Tr.her her src U hE l.left) (q.2 ne)
      (Wd.spec w (U.reads hE).ok g jl le_rfl E.rank_eps hc).good q.1
  | .big o U X s w, D, h, l => by
    rw [Tr.desc] at h
    rw [Tr.rows] at l
    have l := l.sub (rows_in _ _ _)
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next t =>
    obtain ⟨Dx,hX,hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨g,jl⟩ := Sp.jumps s hk
    have q := Wd.her her src w g hc l.right
    have ne : c ≠ [] := by rintro rfl; cases k <;> cases h
    have okx := pureD_ok ((X.reads hX).ok.expr hx).1
    have hhx := (Tr.her her src X hX (l.right.emb (w.has_emb _ t.2.1))).expr hx
    exact her_fin her h (digs_single hhx 0) (q.2 ne)
      (Wd.spec w okx g jl le_rfl (pureD x).rank_eps hc).good q.1
theorem Sp.her (her : Her H) (src : ∀ p : Src, H (form p.term)) : ∀ (s : Sp) {k : SKey} {j : ℕ},
    s.key = some k → LC H (s.step j) → KH H k
  | .eps, k, j, h, _ => by
    rw [Sp.key] at h
    obtain rfl := Option.some.inj h
    trivial
  | .ins i p q, k, j, h, l => by
    rw [Sp.key] at h
    rw [Sp.step] at l
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
    exact ⟨(Tr.her her src p hp (l.emb (step_emb _ _ _ _).1)).expr hu,
      (Tr.her her src q hq (l.emb (step_emb _ _ _ _).2)).expr hv⟩
theorem Wd.her (her : Her H) (src : ∀ p : Src, H (form p.term)) : ∀ (e : Wd) {D : Desc} {k : SKey} {c : Cnf}
    {j : ℕ}, KGoodS k → e.inc D k = some c → LC H (e.den j) → Digs H c ∧ (c ≠ [] → KH H k)
  | .one s, D, k, c, j, g, h, l => by
    rw [Wd.inc] at h
    rw [Wd.den] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    exact absorb_her h g (Sp.jumps s hk).1 (digs_one 0) (Sp.her her src s hk l)
  | .put s X, D, k, c, j, g, h, l => by
    rw [Wd.inc] at h
    rw [Wd.den] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Dx,hx,hw⟩ := Option.bind_eq_some_iff.mp hw
    exact absorb_her h g (Sp.jumps s hk).1 (digs_single ((Tr.her her src X hx l.placed.2).expr hw) 0)
      (Sp.her her src s hk l.placed.1)
  | .sm s X n, D, k, c, j, g, h, l => by
    rw [Wd.inc] at h
    rw [Wd.den] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,_,h⟩ := Option.bind_eq_some_iff.mp h
    exact absorb_her h g (Sp.jumps s hk).1 (digs_one f) (Sp.her her src s hk l.placed.1)
  | .cat a b, D, k, c, j, g, h, l => by
    rw [Wd.inc] at h
    rw [Wd.den,Calc.two] at l
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    exact add_her (Wd.her her src a g hx l.left) (Wd.her her src b g hy l.right)
  | .cap s a, D, k, c, j, g, h, l => by
    rw [Wd.inc] at h
    rw [Wd.den] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have g' := (Sp.jumps s hk).1
    exact closed_her h g g' (ne_of ne) (Wd.her her src a g' hx l.cap)
  | .inn s a, D, k, c, j, g, h, l => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have g' := (Sp.jumps s hk).1
    exact closed_her h g g' (ne_of ne) (Wd.her her src a g' hx (l.sub (Wd.den_inn s a j)))
  | .ptr s a b, D, k, c, j, g, h, l => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have g' := (Sp.jumps s hk).1
    have z := Wd.den_ptr s a b j
    exact closed_her h g g' (ne_of ne) (add_her (Wd.her her src a g' hx (l.sub z.1))
      (Wd.her her src b g' hy (l.sub z.2)))
  | .ovr s a X n, D, k, c, j, g, h, l => by
    rw [Wd.inc] at h
    rw [Wd.den] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have g' := (Sp.jumps s hk).1
    exact closed_her h g g' (ne_of fun q => ne (.inl q)) (Wd.her her src a g' hx l.placed.1)
  | .nst s a b e, D, k, c, j, g, h, l => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have g' := (Sp.jumps s hk).1
    have t := Wd.den_nst s a b e j
    exact closed_her h g g' (ne_of ne) (add_her (add_her (Wd.her her src a g' hx (l.sub t.1))
      (Wd.her her src b g' hy (l.sub t.2.1))) (Wd.her her src e g' hz (l.sub t.2.2)))
  | .hi s w N, D, k, c, j, g, h, l => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have g' := (Sp.jumps s hk).1
    exact closed_her h g g' (ne_of fun q => ne (.inl q)) (Wd.her her src w g' hx (l.sub (Wd.den_hi s w N j)))
  | .mk s w p v, D, k, c, j, g, h, l => by
    rw [Wd.inc] at h
    obtain ⟨m,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have g' := (Sp.jumps s hk).1
    exact closed_her h g g' (ne_of ne) (Wd.her her src w g' hx (l.sub (Wd.den_mk s w p v j)))
end
end

/-! ## The property: no digit `ω^(…+ω)` below a move with an empty sum -/

def fin1 (e : NONote) : Bool := (natOf e.1).isSome

mutual
/-- All digits have a finite small part. -/
def loB : Expr → Bool
  | .seed => true
  | .move _ u v s => loB u && loB v && loS s
def loS : Cnf → Bool
  | [] => true
  | (none,e)::t => fin1 e && loS t
  | (some w,e)::t => loB w && fin1 e && loS t
end

mutual
def frB : Expr → Bool
  | .seed => true
  | .move _ u v s => (frB u && frB v && frS s) && (!s.isEmpty || (loB u && loB v))
def frS : Cnf → Bool
  | [] => true
  | (none,_)::t => frS t
  | (some w,_)::t => frB w && frS t
end

theorem frS_iff : ∀ c : Cnf, frS c = true ↔ Digs (fun w => frB w = true) c
  | [] => ⟨fun _ => digs_nil,fun _ => rfl⟩
  | (none,e)::t => by
    rw [frS]
    refine (frS_iff t).trans ⟨fun h o f m w q => ?_,fun h o f m => h o f (List.mem_cons_of_mem _ m)⟩
    rcases List.mem_cons.mp m with m|m
    · obtain ⟨rfl,_⟩ := Prod.mk.inj m; cases q
    · exact h o f m w q
  | (some w,e)::t => by
    rw [frS,Bool.and_eq_true_iff,frS_iff t]
    constructor
    · rintro ⟨a,b⟩ o f m w' q
      rcases List.mem_cons.mp m with m|m
      · obtain ⟨rfl,_⟩ := Prod.mk.inj m
        obtain rfl := Option.some.inj q
        exact a
      · exact b o f m w' q
    · intro h
      exact ⟨h _ _ List.mem_cons_self w rfl,fun o f m => h o f (List.mem_cons_of_mem _ m)⟩

theorem her_fr : Her fun w => frB w = true := by
  constructor
  · intro i u v s h
    simp only [frB,Bool.and_eq_true_iff] at h
    exact ⟨h.1.1.1,h.1.1.2,(frS_iff s).mp h.1.2⟩
  · intro i u v s hu hv hs ne
    have : s.isEmpty = false := by simpa using ne
    simp only [frB,Bool.and_eq_true_iff,this]
    exact ⟨⟨⟨hu,hv⟩,(frS_iff s).mpr hs⟩,rfl⟩

/-- All sums are empty. -/
def nilE : Expr → Prop
  | .seed => True
  | .move _ u v s => nilE u ∧ nilE v ∧ s = []

theorem nil_lo : ∀ w : Expr, nilE w → loB w = true ∧ frB w = true
  | .seed, _ => ⟨rfl,rfl⟩
  | .move _ u v s, ⟨a,b,e⟩ => by
    subst e
    have p := nil_lo u a
    have q := nil_lo v b
    simp [loB,frB,loS,frS,p,q]

theorem nil_tidy : ∀ w : Expr, nilE w → nilE (tidy w)
  | .seed, _ => trivial
  | .move i u v s, ⟨a,b,e⟩ => by
    subst e
    have p := nil_tidy u a
    have q := nil_tidy v b
    rw [tidy,tidySum]
    unfold Mixed.Normal.collapse
    dsimp only
    split_ifs
    · exact q
    · trivial
    · exact ⟨p,q,rfl⟩

theorem nil_src : ∀ (p : Src) (n : ℕ), nilE (p.term.toExpr n)
  | .seed, _ => trivial
  | .mv p q, n => ⟨nil_src p n,nil_src q n,rfl⟩

theorem fr_src (p : Src) : frB (form p.term) = true := (nil_lo _ (nil_tidy _ (nil_src p 0))).2

/-! ## A finite check of all literal tapes inside a tape -/

theorem factor_front (T : ℕ → Pat) (p : Mixed) : factorRows <+: p.rows T := by
  induction p generalizing T with
  | seed => exact List.prefix_rfl
  | raise p ih => exact ih _
  | move p q d kids w a _ _ =>
    exact ((a T).trans (List.prefix_append _ _)).trans (List.prefix_append _ _)

/-- Undo a renaming. -/
def unj (a b : ℕ) (X : Pat) : Pat := X.map (mapRow fun y => if y < 3 then y else if y = a then 3 else y-b)

theorem unj_map (l : 3 ≤ a) (m : a ≤ 3+b) (V : Pat) : unj a b (V.map (mapRow (ju a b))) = V := by
  have e : (fun y => if y < 3 then y else if y = a then 3 else y-b) ∘ ju a b = id := by
    funext x; simp only [Function.comp_apply,ju,id]; split_ifs <;> omega
  rw [unj,List.map_map,mapRow_comp,e]
  have : mapRow id = id := by funext r; simp [mapRow]
  rw [this,List.map_id]

/-- The candidate of length `l` at `m`. -/
def cnd (X : Pat) (m l : ℕ) : Pat :=
  let r := (X[m]?.getD ([],0)).1
  unj (r.getD 3 0) (r.getD 4 0 - 4) ((X.drop m).take l)

/-- One candidate. -/
def one (q : Expr → Bool) (X : Pat) (m l : ℕ) : Bool :=
  match descF (cnd X m l) with
  | some w => q w
  | none => true

/-- The starts of a literal tape. -/
def starts (X : Pat) : List ℕ := (List.range (X.length+1)).filter fun m =>
  factorRows.isPrefixOf (cnd X m X.length)

def scanL (q : Expr → Bool) (X : Pat) : Prop :=
  ∀ m ∈ starts X, ∀ l, m+l ≤ X.length → one q X m l = true

theorem scanL_spec {q : Expr → Bool} (h : scanL q X) : LC (fun w => q w = true) X := by
  rintro V ⟨a,b,l,m,s,t,e⟩ w hw
  obtain ⟨p,hp,_⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨_,ht⟩ := PointerCover.Stack.Mixed.Parse.decoded epsilon_jump.toSegment hp
  have ht : p.rows epsStep = V := List.append_cancel_left (as:=stem) ht
  obtain ⟨Z,hZ⟩ : factorRows <+: V := ht ▸ factor_front epsStep p
  have lX : X.length = s.length + V.length + t.length := by
    rw [← e]; simp [Nat.add_assoc]
  have dr : X.drop s.length = V.map (mapRow (ju a b)) ++ t := by
    rw [← e,List.append_assoc,List.drop_left]
  have hd : X[s.length]? = some (mapRow (ju a b) (nodeRow 3 4)) := by
    have : X[s.length]? = (X.drop s.length)[0]? := by rw [List.getElem?_drop,Nat.add_zero]
    rw [this,dr,← hZ]; rfl
  have r3 : ((X[s.length]?.getD ([],0)).1).getD 3 0 = a := by rw [hd]; rfl
  have r4 : ((X[s.length]?.getD ([],0)).1).getD 4 0 - 4 = b := by
    rw [hd]; change (4+b)-4 = b; omega
  have c : ∀ n, cnd X s.length n = unj a b ((X.drop s.length).take n) := by
    intro n; unfold cnd; dsimp only; rw [r3,r4]
  have cV : cnd X s.length V.length = V := by
    rw [c,dr,List.take_left' (by simp),unj_map l m]
  have cX : factorRows <+: cnd X s.length X.length := by
    rw [c,dr,List.take_of_length_le (by simp; omega),unj,List.map_append]
    refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
    change _ <+: unj a b _
    rw [unj_map l m]; exact ⟨Z,hZ⟩
  have cb : factorRows.isPrefixOf (cnd X s.length X.length) = true := List.isPrefixOf_iff_prefix.mpr cX
  have st : s.length ∈ starts X := by
    unfold starts
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr (by omega),cb⟩
  have h2 : one q X s.length V.length = true := h _ st _ (by omega)
  have h3 : descF V = some w := (descF_eq V).symm.trans hw
  unfold one at h2
  rw [cV,h3] at h2
  exact h2

/-! ## The counterexample -/

/-- The coefficient, with the sum `ω^(C+ω)`. -/
def innerE : Expr := .move 0 .seed .seed [(some .seed,omegaNote)]
/-- The move with an empty sum. -/
def outerE : Expr := .move 0 .seed innerE []

mutual
/-- Equality of expressions, computed. -/
def eqE : Expr → Expr → Bool
  | .seed, .seed => true
  | .move i u v s, .move i' u' v' s' => decide (i = i') && eqE u u' && eqE v v' && eqS s s'
  | _, _ => false
def eqS : Cnf → Cnf → Bool
  | [], [] => true
  | (none,e)::t, (none,e')::t' => decide (e = e') && eqS t t'
  | (some w,e)::t, (some w',e')::t' => eqE w w' && decide (e = e') && eqS t t'
  | _, _ => false
end

mutual
theorem eqE_sound : ∀ u v : Expr, eqE u v = true → u = v
  | .seed, .seed, _ => rfl
  | .seed, .move _ _ _ _, h => by simp [eqE] at h
  | .move _ _ _ _, .seed, h => by simp [eqE] at h
  | .move i u v s, .move i' u' v' s', h => by
    simp only [eqE,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    rw [h.1.1.1,eqE_sound u u' h.1.1.2,eqE_sound v v' h.1.2,eqS_sound s s' h.2]
theorem eqS_sound : ∀ c d : Cnf, eqS c d = true → c = d
  | [], [], _ => rfl
  | [], _::_, h => by simp [eqS] at h
  | _::_, [], h => by simp [eqS] at h
  | (none,e)::t, (none,e')::t', h => by
    simp only [eqS,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    rw [h.1,eqS_sound t t' h.2]
  | (some w,e)::t, (some w',e')::t', h => by
    simp only [eqS,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    rw [eqE_sound w w' h.1.1,h.1.2,eqS_sound t t' h.2]
  | (none,_)::_, (some _,_)::_, h => by simp [eqS] at h
  | (some _,_)::_, (none,_)::_, h => by simp [eqS] at h
end

theorem outer_read : describe (epsStep 5) (stem ++ blkW outerE) = some outerE := by
  rw [descF_eq]
  have h : ((descF (blkW outerE)).map (eqE · outerE)) = some true := by
    decide +kernel
  obtain ⟨w,e,q⟩ := Option.map_eq_some_iff.mp h
  rw [e,eqE_sound _ _ q]

theorem outer_good : GoodE outerE := by
  obtain ⟨_,_,cl,wf⟩ := describe_in epsilon_jump outer_read
  exact ⟨wf,cl,fine_of_printable _ (described_printable epsilon_jump outer_read)⟩

/-- The rows of `tapeD (pureD outerE)`. -/
def outRows : Pat := [([0, 1, 2, 3, 4, 5], 3), ([3, 4, 5, 6], 1), ([0, 1, 2, 5, 6, 7], 3), ([3, 4, 7, 8], 1), ([0, 1, 2, 7, 8, 9], 3), ([0, 1, 2, 7, 9, 10], 3), ([7, 9, 10, 11], 1), ([7, 9, 10, 11, 12], 2), ([10, 11, 12, 13], 1), ([0, 1, 2, 11, 13, 14], 3), ([7, 9, 14, 15], 1), ([0, 1, 2, 14, 15, 16], 3), ([7, 9, 14, 16, 17], 2), ([0, 1, 2, 14, 17, 18], 3), ([7, 9, 14, 16, 18, 19], 3), ([0, 1, 2, 14, 19, 20], 3), ([0, 1, 2, 18, 20, 21], 3), ([18, 20, 21, 22], 1), ([18, 20, 21, 22, 23], 2), ([21, 22, 23, 24], 1), ([0, 1, 2, 22, 24, 25], 3), ([0, 1, 2, 16, 25, 26], 3), ([16, 25, 26, 27], 1), ([16, 25, 26, 27, 28], 2), ([26, 27, 28, 29], 1), ([0, 1, 2, 27, 29, 30], 3), ([16, 25, 30, 31], 1), ([0, 1, 2, 30, 31, 32], 3), ([16, 25, 30, 32, 33], 2), ([0, 1, 2, 30, 33, 34], 3), ([16, 25, 30, 32, 34, 35], 3), ([0, 1, 2, 30, 35, 36], 3), ([0, 1, 2, 34, 36, 37], 3), ([34, 36, 37, 38], 1), ([34, 36, 37, 38, 39], 2), ([37, 38, 39, 40], 1), ([0, 1, 2, 38, 40, 41], 3), ([0, 1, 2, 32, 41, 42], 3), ([32, 41, 42, 43], 1), ([32, 41, 42, 43, 44], 2), ([42, 43, 44, 45], 1), ([0, 1, 2, 43, 45, 46], 3), ([16, 25, 46, 47], 1), ([0, 1, 2, 46, 47, 48], 3), ([16, 25, 46, 48, 49], 2), ([0, 1, 2, 46, 49, 50], 3), ([16, 25, 46, 48, 50, 51], 3), ([0, 1, 2, 46, 51, 52], 3), ([0, 1, 2, 50, 52, 53], 3), ([50, 52, 53, 54], 1), ([50, 52, 53, 54, 55], 2), ([53, 54, 55, 56], 1), ([0, 1, 2, 54, 56, 57], 3), ([0, 1, 2, 48, 57, 58], 3), ([48, 57, 58, 59], 1), ([48, 57, 58, 59, 60], 2), ([58, 59, 60, 61], 1), ([0, 1, 2, 59, 61, 62], 3), ([0, 1, 2, 46, 62, 63], 3), ([46, 62, 63, 64], 1), ([46, 62, 63, 64, 65], 2), ([63, 64, 65, 66], 1), ([0, 1, 2, 64, 66, 67], 3), ([0, 1, 2, 46, 67, 68], 3), ([46, 67, 68, 69], 1)]

-- one kernel computation at a time, to limit the memory
set_option Elab.async false

theorem out_eq : tapeD (pureD outerE) = outRows := by decide +kernel
theorem out_starts : starts outRows = [5,16,21,32,37,48,53,58] := by decide +kernel
theorem out_scan1 : ((List.range 44).all fun l => one frB outRows 5 l) = true := by decide +kernel
theorem out_scan2 : ([44,45,46,47,48,49,50,51].all fun l => one frB outRows 5 l) = true := by decide +kernel
theorem out_scan3 : ([52,53,54,55,56].all fun l => one frB outRows 5 l) = true := by decide +kernel
theorem out_scan4 : ([57,58,59,60].all fun l => one frB outRows 5 l) = true := by decide +kernel
theorem out_scan5 : ([16,21,32,37,48,53,58].all fun m => (List.range (66-m)).all fun l =>
    one frB outRows m l) = true := by decide +kernel

theorem outer_scan : scanL frB (tapeD (pureD outerE)) := by
  rw [out_eq]
  intro m hm l hl
  have n : outRows.length = 65 := by decide +kernel
  rw [out_starts] at hm
  rw [n] at hl
  rcases List.mem_cons.mp hm with rfl|hm
  · by_cases a : l < 44
    · exact List.all_eq_true.mp out_scan1 l (List.mem_range.mpr a)
    by_cases b : l < 52
    · exact List.all_eq_true.mp out_scan2 l (by simp only [List.mem_cons,List.not_mem_nil]; omega)
    by_cases c : l < 57
    · exact List.all_eq_true.mp out_scan3 l (by simp only [List.mem_cons,List.not_mem_nil]; omega)
    · exact List.all_eq_true.mp out_scan4 l (by simp only [List.mem_cons,List.not_mem_nil]; omega)
  · exact List.all_eq_true.mp (List.all_eq_true.mp out_scan5 m hm) l (List.mem_range.mpr (by omega))

/-- **The tape that `canonG` writes for this rank is not in the class.** -/
theorem outer_out : ¬ TreeBase (tapeD (pureD outerE)) := by
  rintro ⟨s,e,h⟩
  obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
  have r := s.reads h
  rw [e] at r
  obtain rfl := r.unique (tapeD_reads (pureD_ok outer_good))
  have l : LC (fun w => frB w = true) s.rows := by rw [e]; exact scanL_spec outer_scan
  have q := (Tr.her her_fr fr_src s h l).expr (asExpr_pure outerE)
  exact absurd q (by decide)

/-- **The canonical tape `canonG` of a tape in the class need not be in the class.** -/
theorem canonG_outside : ∃ P Q N, TreeIn P ∧ (∀ n, N ≤ n → canonG n P = some Q) ∧ ¬ TreeIn Q := by
  have at' : Att (pureD outerE) :=
    ⟨held_of_printable _ (described_printable epsilon_jump outer_read),trivial⟩
  have d := treeW_desc (pureD_ok outer_good) at'
  have t : TreeBase (tapeW (pureD outerE)) := ⟨_,treeW_rows _,by rw [d]; rfl⟩
  obtain ⟨D,r,N,f⟩ := t.found
  obtain rfl := r.unique (tapeW_reads (pureD_ok outer_good))
  refine ⟨stem ++ tapeW (pureD outerE),stem ++ tapeD (pureD outerE),N,⟨_,rfl,t⟩,fun n hn => ?_,?_⟩
  · have e : (stem ++ tapeW (pureD outerE)).drop 3 = tapeW (pureD outerE) := rfl
    rw [canonG,e,if_pos rfl,f n hn]; rfl
  · rintro ⟨U,e,h⟩
    rw [← List.append_cancel_left e] at h
    exact outer_out h

/-! ## Two well-formed descriptions without a tree -/

/-- The index `ω^ω+1`. -/
theorem succ_out : ¬ ∃ s : Tr, s.desc = some (.low (powN omegaNote + NONote.ofNat 1)) := by
  rintro ⟨s,h⟩
  have e : (powN omegaNote + NONote.ofNat 1).repr = (ω:O)^(ω:O)+1 := by
    rw [NONote.repr_add,powN_repr,omegaNote_repr,show (NONote.ofNat 1).repr = ((1:ℕ):O) from ONote.repr_ofNat 1,
      Nat.cast_one]
  rcases s.att h with q|q
  · rw [e] at q; exact absurd q (not_lt.mpr le_self_add)
  · rw [e] at q; exact q.2 _ (Order.covBy_add_one _)

/-- The coefficient, with the sum `ω`. -/
def smallE : Expr := .move 0 .seed .seed [(none,NONote.ofNat 1)]

theorem good_seed : GoodE .seed := ⟨trivial,trivial,trivial⟩

theorem small_good : GoodE smallE := by
  have p : Pos [(none,NONote.ofNat 1)] := by
    intro e m
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    rw [show (NONote.ofNat 1).repr = ((1:ℕ):O) from ONote.repr_ofNat 1]
    exact_mod_cast Nat.one_pos
  exact (headS_spec (k:=0) good_seed good_seed trivial trivial (Good.one _)
    (fineSum_of (Good.one _).fine p) p (List.cons_ne_nil _ _)).1

/-- The move with an empty sum over it. -/
def emptyE : Expr := .move 0 smallE .seed []

theorem empty_good : GoodE emptyE := by
  have g := epsilon_jump
  refine ⟨⟨small_good.wf,trivial,trivial,trivial⟩,⟨⟨?_,?_⟩,small_good.clean,trivial,trivial,trivial,trivial⟩,
    ⟨le_rfl,small_good.fine,trivial,trivial⟩⟩
  · exact seed_lt g _ _ _ _
  · exact Expr.val_pos g _

theorem empty_out : (pureD emptyE).Ok ∧ ¬ ∃ s : Tr, s.desc = some (pureD emptyE) := by
  refine ⟨pureD_ok empty_good,?_⟩
  rintro ⟨s,h⟩
  have q : Held emptyE := (s.att h).1
  exact (q.2 rfl).2.1.2.2.2

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
