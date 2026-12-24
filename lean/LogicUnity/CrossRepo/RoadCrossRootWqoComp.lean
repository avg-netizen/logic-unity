import LogicUnity.CrossRepo.RoadCrossRootWqoTop
/-!
# CROSS-ROOT: the amount program finds every amount

`Comp`: what is proved of a word of the class with an amount: it has a canonical form with the same rows, and `Co.am` gives the same amount for it.
Here are the steps; the induction is `comp` in `RoadCrossRootWqoFind`.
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
variable {U V X Y Z T : Pat} {D E : Desc} {i j n m x : ℕ} {c d : Cnf} {u v w : Expr} {k k' : SKey} {f h : NONote}
variable {g : Rdr}
namespace Co

/-- What the canonical form `C` of the word `e` gives. -/
structure Comp (g : Rdr) (D : Desc) (e : Wd) (j : ℕ) (k : SKey) (c : Cnf) (C : Co) : Prop where
  ok : C.Ok j
  can : C.canon = C
  den : C.den j = e.den j
  am : am (keyG g) (letG g) D C j k = some c
  has : ∀ V x, e.has V = true → (g.tp V).bind asExpr = some x → x ∈ prt (keyG g) (letG g) C j
  fin : e.fin k = true → lastK (keyG g) C j = some k
  shut : e.shut = true → shC (letG g) C j = true
  dep : ∀ p o d, e.dep p o = some d → dpC o C j (e.mkpos p j) = some d
  dS : ∀ p t, e.dS p = some t → ds (keyG g) (letG g) D C j (e.mkpos p j) = some t

/-- Slots over the base. -/
def Over (D : Desc) : Prop := ∀ j, 4 < j → AtT D.rank j

theorem over_reads {U : Pat} (r : Reads U D) : Over D := fun j hj => by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ j by omega)
  exact at_all r n

/-- The amount of a form is the one of any word with the same rows. -/
theorem am_value (hg : ExaR g) (ok : D.Ok) (ov : Over D) {C : Co} {e : Wd} (hj : 4 < j) (sk : ∃ s : Sp, s.key = some k)
    (h : e.inc D k = some c) (dn : C.den j = e.den j) (a : (am (keyG g) (letG g) D C j k).isSome = true) :
    am (keyG g) (letG g) D C j k = some c := by
  obtain ⟨d,a⟩ := Option.isSome_iff_exists.mp a
  obtain ⟨e',E⟩ := am_word hg.snd ok C hj sk a
  obtain ⟨s,sk⟩ := sk
  obtain ⟨g1,j1⟩ := s.jumps sk
  rw [a,Wd.inc_unique ok g1 j1 (ov j hj) h E.inc (E.den.trans dn)]

theorem key_has {s : Sp} (hg : ExaR g) (h : s.key = some k) (hs : s.has V = true) (hx : (g.tp V).bind asExpr = some w) :
    w ∈ kx (some k) := by
  cases s with
  | eps => cases hs
  | ins i p q =>
    rw [Sp.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Sp.has,Bool.or_eq_true] at hs
    rcases hs with q|q <;> have q := of_decide_eq_true q <;> rw [← q] at hx
    · rw [exp_of hg hu] at hx; obtain rfl := Option.some.inj hx; exact List.mem_cons_self
    · rw [exp_of hg hv] at hx; obtain rfl := Option.some.inj hx; exact List.mem_cons_of_mem _ List.mem_cons_self

theorem letOK_some (hg : SndR g) (h : (letG g).dig Z = some d) : LetOK Z := by
  rcases letG_some hg h with q|⟨X,w,hw,⟨rfl,_⟩|⟨Y,rfl,q⟩⟩
  · exact .inl (clM_digit hg.1 q).2.1
  · exact .inr ⟨X,w,[],hw,(product_nil_right _).symm,.inl rfl⟩
  · exact .inr ⟨X,w,Y,hw,rfl,.inr (clM_digit hg.1 q).2.1⟩

/-- A closing over a word whose form has an amount. -/
theorem comp_ov (hg : ExaR g) (ok : D.Ok) (ov : Over D) {a e : Wd} {A : Co} {s : Sp} (hj : 4 < j) (sk : s.key = some k')
    (P : Comp g D a j k' c A) (s1 : Sml X f) (hX : Headed X) (cl : Closed D a e k' d X j) (dg : Digit c d)
    (hf : ∀ k, e.fin k = true → s.key.map (sameS k) = some true) (gk : KGoodS k)
    (hdep : ∀ p o t, e.dep p o = some t → X = c34 ∧ ∃ p' r, a.dep p' true = some r ∧ t = (if o = true then r else r+1) ∧ e.mkpos p j = a.mkpos p' j)
    (hdS : ∀ p t, e.dS p = some t → X = c34 ∧ ∃ p', e.mkpos p j = a.mkpos p' j ∧ ((a.dep p' true = some t.1 ∧ t.2 = 0) ∨ a.dS p' = some t))
    (h : absorbS D k k' d = some c') : Comp g D e j k c' (ovN A X) := by
  have g1 := (s.jumps sk).1
  have ne : c ≠ [] := by obtain ⟨_,_,_,_,rfl,_⟩ := dg; simp
  have o1 : (Co.ov A X).Ok j := ⟨P.ok,hX,s1.ne.1⟩
  obtain ⟨o2,d2⟩ := ok_canon hj o1
  have ce : (Co.ov A X).canon = ovN A X := by rw [canon,P.can]
  rw [ce] at o2 d2
  have de : (ovN A X).den j = e.den j := by rw [d2,Co.den,P.den,cl.den]
  obtain ⟨m,tA,_,tm⟩ := am_top hg.snd g1 A hj P.am
  obtain rfl := tm ne
  have eI : e.inc D m = some d := by rw [cl.inc,absorbS_same g1]
  -- the largest step, and an amount
  have key : top (keyG g) (ovN A X) j = some m ∧ (am (keyG g) (letG g) D (ovN A X) j m).isSome = true := by
    have gen : A.asSt = none → top (keyG g) (.ov A X) j = some m ∧ (Co.am (keyG g) (letG g) D (.ov A X) j m).isSome = true := by
      intro q
      refine ⟨by rw [top]; exact tA,?_⟩
      obtain ⟨d',hd'⟩ : ∃ d', (letG g).cls X c = some d' := Option.isSome_iff_exists.mp (clM_of hg.1 ne s1)
      rw [Co.am,q]
      simp only [tA,Option.bind_some,P.am,hd',absorbS_same g1]; rfl
    cases A with
    | st T =>
      refine ⟨tA,?_⟩
      rw [top] at tA
      obtain ⟨d',hd'⟩ := Option.isSome_iff_exists.mp (letG_of hg (.inl ⟨f,s1⟩))
      change (Co.am (keyG g) (letG g) D (.ov (.st T) X) j m).isSome = true
      rw [Co.am]
      simp only [asSt,tA,Option.bind_some,hd',absorbS_same g1]; rfl
    | cat _ _ => exact gen rfl
    | mk _ _ _ => exact gen rfl
    | ov B Y =>
      refine ⟨tA,?_⟩
      have p := P.am
      rw [Co.am] at p
      rw [ovN,Co.am]
      split at p
      next T hT =>
        obtain ⟨m1,h1,p⟩ := Option.bind_eq_some_iff.mp p
        obtain ⟨c1,h2,p⟩ := Option.bind_eq_some_iff.mp p
        obtain rfl := asSt_some hT
        obtain ⟨d',hd'⟩ := Option.isSome_iff_exists.mp (letG_of hg ((letOK_some hg.snd h2).app s1))
        rw [top,top] at tA
        simp only [tA,Option.bind_some,hd',absorbS_same g1]; rfl
      next hT =>
        obtain ⟨m1,h1,p⟩ := Option.bind_eq_some_iff.mp p
        obtain ⟨c1,h2,p⟩ := Option.bind_eq_some_iff.mp p
        obtain ⟨d1,h3,p⟩ := Option.bind_eq_some_iff.mp p
        rw [top] at tA
        rw [tA] at h1; obtain rfl := Option.some.inj h1
        obtain ⟨ne1,⟨r,s2⟩,_⟩ := clM_digit hg.snd.1 h3
        obtain ⟨r',s3⟩ := s2.app s1
        obtain ⟨d',hd'⟩ : ∃ d', (letG g).cls (product Y X) c1 = some d' := Option.isSome_iff_exists.mp (clM_of hg.1 ne1 s3)
        simp only [tA,Option.bind_some,h2,hd',absorbS_same g1]; rfl
  obtain ⟨tC,aC⟩ := key
  have pc : (ovN A X).isCat = false := by cases A <;> rfl
  have vC := am_value hg ok ov hj ⟨s,sk⟩ eI de aC
  have lC : lastK (keyG g) (ovN A X) j = top (keyG g) (ovN A X) j := by cases A <;> rfl
  refine ⟨o2,by rw [← ce,canon_canon],de,by rw [am_piece hg.snd hj pc tC,vC]; exact h,fun V x hV hx => ?_,fun r => ?_,fun _ => ?_,
    fun p o t r => ?_,fun p t r => ?_⟩
  · have m1 := P.has V x (by rw [← cl.has]; exact hV) hx
    cases A with
    | st T => change _ ∈ prt _ _ (.ov _ X) j; rw [prt]; exact List.mem_append_left _ m1
    | cat _ _ => change _ ∈ prt _ _ (.ov _ X) j; rw [prt]; exact List.mem_append_left _ m1
    | mk _ _ _ => change _ ∈ prt _ _ (.ov _ X) j; rw [prt]; exact List.mem_append_left _ m1
    | ov B Y =>
      rw [ovN,prt]; rw [prt] at m1
      rcases List.mem_append.mp m1 with m2|m2
      · exact List.mem_append_left _ m2
      · refine List.mem_append_right _ ?_
        split_ifs at m2 ⊢ with q
        · exact absurd m2 List.not_mem_nil
        obtain ⟨T,hT⟩ := Option.ne_none_iff_exists'.mp q
        obtain rfl := asSt_some hT
        have p := P.am
        rw [top,top] at tA
        rw [Co.am] at p
        simp only [asSt,tA,Option.bind_some] at p
        obtain ⟨c1,h2,p⟩ := Option.bind_eq_some_iff.mp p
        rw [absorbS_same g1] at p; obtain rfl := Option.some.inj p
        rw [ovN,Co.am] at vC
        simp only [asSt,tA,Option.bind_some] at vC
        obtain ⟨c2,h4,p⟩ := Option.bind_eq_some_iff.mp vC
        rw [absorbS_same g1] at p; obtain rfl := Option.some.inj p
        rw [h2] at m2
        rw [h4,dx_digit dg]; exact m2
  · have r := hf k r
    rw [sk] at r
    rw [lC,tC,sameS_eq gk g1 (Option.some.inj r)]
  · have gen : ∀ B Z, ovN A X = .ov B Z → shC (letG g) (ovN A X) j = true := by
      intro B Z q
      rw [q] at vC tC ⊢
      rw [shC]
      split
      next T hT =>
        obtain rfl := asSt_some hT
        rw [top,top] at tC
        rw [Co.am] at vC
        simp only [asSt,tC,Option.bind_some] at vC
        obtain ⟨c2,h4,p⟩ := Option.bind_eq_some_iff.mp vC
        rw [absorbS_same g1] at p; obtain rfl := Option.some.inj p
        obtain ⟨o,e,t,e',rfl,rfl,e0⟩ := dg
        rw [h4]; exact decide_eq_true e0
      next => rfl
    cases A with
    | ov B Y => exact gen _ _ rfl
    | _ => exact gen _ _ rfl
  · obtain ⟨rfl,p',r1,h1,rfl,e1⟩ := hdep p o t r
    rw [e1]; exact ovN_dpC A (P.dep _ _ _ h1)
  · obtain ⟨rfl,p',e1,⟨h1,h2⟩|h1⟩ := hdS p t r
    · rw [e1,ovN_new _ _ A (P.dep _ _ _ h1)]; rw [← h2]
    · rw [e1]; exact ovN_ds _ _ A (P.dS _ _ h1)

/-- The rows to a cut, from any good form with the same rows. -/
theorem cut_ok {a0 A : Co} {x x' v : ℕ} {U : Pat} (hj : 4 < j) (h : (Co.mk a0 x' v).Ok j)
    (e : (Co.mk a0 x' v).den j = U ++ rowsTo x (j+U.length) (v+1)) (hA : A.Ok j) (hU : A.den j = U) (hx : j < x) : (Co.mk A x v).Ok j := by
  rw [Co.den] at e
  obtain ⟨e1,e2⟩ := List.append_inj' e (by rw [rowsTo_length,rowsTo_length])
  have xx : x' = x := by
    have p := h.2.1
    have a := mem_rowsTo (x:=x') (by omega) (v:=v+1) (p:=j+(a0.den j).length) (nodeRow x' (j+(a0.den j).length)) (by rw [rowsTo]; exact List.mem_cons_self)
    rw [e1,rowsTo,rowsTo] at e2
    have b := (List.cons.inj e2).1
    have t := congrArg tgt b
    rw [tgt_node (by omega),tgt_node (by omega)] at t
    exact Option.some.inj t
  subst xx
  exact ok_congr hj h.1 hA (hU.trans e1.symm) h

/-- Rows to a cut. -/
theorem comp_mk (hg : ExaR g) (ok : D.Ok) (ov : Over D) {w e : Wd} {A : Co} {s : Sp} {x v : ℕ} (hj : 4 < j)
    (sk : s.key = some k') (ne : c ≠ []) (okA : A.Ok j) (canA : A.canon = A) (tA : top (keyG g) A j = some k')
    (o1 : (Co.mk A x v).Ok j) (de : (Co.mk A x v).den j = e.den j)
    (hs : (∃ t, ds (keyG g) (letG g) D A j x = some t ∧ Co.am (keyG g) (letG g) D A j k' = some c) ∨
      (∃ t n, v = 0 ∧ A.isCat = false ∧ (∀ B y u, A ≠ .mk B y u) ∧ fl (keyG g) (letG g) D A j x k' = some (t,n+1) ∧ t ≠ []))
    (hi : ∀ k, e.inc D k = absorbS D k k' d) (gk : KGoodS k)
    (hh : ∀ V x, e.has V = true → (g.tp V).bind asExpr = some x → x ∈ prt (keyG g) (letG g) A j)
    (hf : ∀ k, e.fin k = true → s.key.map (sameS k) = some true)
    (hdep : ∀ p o, e.dep p o = none) (hdS : ∀ p t, e.dS p = some t → e.mkpos p j = x ∧ ∃ r, ds (keyG g) (letG g) D A j x = some r ∧
      Co.am (keyG g) (letG g) D A j k' = some c ∧ t = (r.1,r.2+v+1))
    (h : absorbS D k k' d = some c') : Comp g D e j k c' (mkN A x v) := by
  have g1 := (s.jumps sk).1
  obtain ⟨o2,d2⟩ := ok_canon hj o1
  have ce : (Co.mk A x v).canon = mkN A x v := by rw [canon,canA]
  rw [ce] at o2 d2
  have eI : e.inc D k' = some d := by rw [hi,absorbS_same g1]
  have key : top (keyG g) (mkN A x v) j = some k' ∧ (Co.am (keyG g) (letG g) D (mkN A x v) j k').isSome = true ∧
      (∀ r, ds (keyG g) (letG g) D A j x = some r → Co.am (keyG g) (letG g) D A j k' = some c →
        ds (keyG g) (letG g) D (mkN A x v) j x = some (r.1,r.2+v+1)) := by
    have gen : top (keyG g) (.mk A x v) j = some k' ∧ (Co.am (keyG g) (letG g) D (.mk A x v) j k').isSome = true ∧
      (∀ r, ds (keyG g) (letG g) D A j x = some r → Co.am (keyG g) (letG g) D A j k' = some c →
        ds (keyG g) (letG g) D (.mk A x v) j x = some (r.1,r.2+v+1)) := by
      refine ⟨by rw [top]; exact tA,?_,fun r hr ha => ?_⟩
      · rw [Co.am,tA,Option.bind_some]
        simp only [absorbS_same g1]
        rw [Option.bind_fun_some] 
        rcases hs with ⟨t,ht,ha⟩|⟨t,n,rfl,cA,_,hf,nt⟩
        · refine isSome_orElse' ?_
          rw [ht,Option.bind_some,ha,Option.bind_some,if_neg (by rw [List.isEmpty_iff]; exact ne)]; rfl
        · refine isSome_orElse ?_
          rw [if_pos ⟨rfl,cA⟩,hf,Option.bind_some]
          dsimp only
          rw [if_neg (by rw [List.isEmpty_iff]; exact nt)]; rfl
      · rw [ds,if_pos rfl,tA,Option.bind_some,ha,Option.bind_some,if_neg (by rw [List.isEmpty_iff]; exact ne),hr]; rfl
    cases A with
    | mk B y u =>
      rw [mkN]
      split_ifs with q
      · subst q
        rcases hs with ⟨t,ht,ha⟩|⟨t,n,_,_,q,_⟩
        swap
        · exact absurd rfl (q _ _ _)
        rw [top] at tA
        rw [ds,if_pos rfl,tA,Option.bind_some] at ht
        obtain ⟨c1,h1,ht⟩ := Option.bind_eq_some_iff.mp ht
        split at ht
        · cases ht
        next n1 =>
        obtain ⟨t1,h2,_⟩ := Option.map_eq_some_iff.mp ht
        refine ⟨by rw [top]; exact tA,?_,fun r hr _ => ?_⟩
        · rw [Co.am,tA,Option.bind_some]
          simp only [absorbS_same g1]
          rw [Option.bind_fun_some]
          refine isSome_orElse' ?_
          rw [h2,Option.bind_some,h1,Option.bind_some,if_neg n1]; rfl
        · rw [ds,if_pos rfl,tA,Option.bind_some,h1,Option.bind_some,if_neg n1,h2,Option.map_some] at hr ⊢
          obtain rfl := Option.some.inj hr
          simp only [Option.some.injEq,Prod.mk.injEq,true_and]; omega
      · exact gen
    | _ => exact gen
  obtain ⟨tC,aC,sC⟩ := key
  have pc : (mkN A x v).isCat = false := by
    have := mkN_piece A x v
    cases h : mkN A x v <;> rw [h] at this <;> first | exact this.elim | rfl
  have dC : (mkN A x v).den j = e.den j := d2.trans de
  have vC := am_value hg ok ov hj ⟨s,sk⟩ eI dC aC
  have oth : lastK (keyG g) (mkN A x v) j = top (keyG g) (mkN A x v) j ∧ shC (letG g) (mkN A x v) j = true ∧
      prt (keyG g) (letG g) (mkN A x v) j = prt (keyG g) (letG g) A j := by
    cases A with
    | mk B y u => rw [mkN]; split_ifs <;> exact ⟨rfl,rfl,rfl⟩
    | _ => exact ⟨rfl,rfl,rfl⟩
  refine ⟨o2,by rw [← ce,canon_canon],dC,by rw [am_piece hg.snd hj pc tC,vC]; exact h,fun V x hV hx => by rw [oth.2.2]; exact hh V x hV hx,
    fun r => ?_,fun _ => oth.2.1,fun p o t r => (by rw [hdep] at r; cases r),fun p t r => ?_⟩
  · have r := hf k r
    rw [sk] at r
    rw [oth.1,tC,sameS_eq gk g1 (Option.some.inj r)]
  · obtain ⟨e1,r1,h1,h2,rfl⟩ := hdS p t r
    rw [e1]; exact sC r1 h1 h2

end Co

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
