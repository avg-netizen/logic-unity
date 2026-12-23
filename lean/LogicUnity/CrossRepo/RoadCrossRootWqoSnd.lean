import LogicUnity.CrossRepo.RoadCrossRootWqoSound
/-!
# CROSS-ROOT: every answer of the amount program comes from a word, the induction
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

/-- A closed word over a word for `a`. -/
theorem word_ov {a : Co} {e e' : Wd} (ha : a.asSt = none) (W : Word g D a j k' c e)
    (ht : top (keyG g) a j = some k') (C : Closed D e e' k' d X j) (q : X = capsP X.length → CapCuts e e' j) (h : absorbS D k k' d = some c') :
    Word g D (.ov a X) j k c' e' := by
  refine ⟨by rw [C.den,W.den,den],by rw [C.inc,h],fun x m => ?_,fun r => ?_,fun _ => C.shut,fun o x d r => ?_,fun x t r => ?_⟩
  · rw [prt,if_pos ha,List.append_nil] at m
    obtain ⟨Y,y,z⟩ := W.has x m
    exact ⟨Y,by rw [C.has]; exact y,z⟩
  · rw [lastK,ht] at r
    obtain rfl := Option.some.inj r
    exact C.fin
  · rw [dpC] at r
    split at r
    next z =>
      obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp r
      obtain ⟨p,a1,b1⟩ := W.dep _ _ _ ht
      obtain ⟨p',a2,b2⟩ := (q z).dep p o t a1
      exact ⟨p',a2,b2.trans b1⟩
    next => cases r
  · rw [ds] at r
    split at r
    next z =>
      split at r
      next t' ht =>
        obtain rfl := Option.some.inj r
        obtain ⟨p,a1,b1⟩ := W.dep _ _ _ ht
        obtain ⟨p',a2,b2⟩ := (q z).new p _ a1
        exact ⟨p',a2,b2.trans b1⟩
      next =>
        obtain ⟨p,a1,b1⟩ := W.dS _ _ r
        obtain ⟨p',a2,b2⟩ := (q z).old p _ a1
        exact ⟨p',a2,b2.trans b1⟩
    next => cases r

/-- A step with a letter. -/
theorem word_let (hg : SndR g) (hj : 4 < j) (hk : keyG g j T = some k') (hl : (letG g).dig X = some d) (h : absorbS D k k' d = some c) :
    ∃ e, Word g D (.ov (.st T) X) j k c e := by
  obtain ⟨s,sk,rfl⟩ := keyG_some hg hj hk
  have g1 := (s.jumps sk).1
  have dd : ∀ (e : Wd), (∀ Y, s.has Y = true → e.has Y = true) → (∀ x ∈ dx (some d), ∃ X : Tr, e.has X.rows = true ∧ X.desc.bind asExpr = some x) →
      ∀ x ∈ prt (keyG g) (letG g) (.ov (.st (s.step j)) X) j, ∃ X : Tr, e.has X.rows = true ∧ X.desc.bind asExpr = some x := by
    intro e hs hd x m
    rw [prt,prt,hk,if_neg (by simp [asSt]),hl] at m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨Y,y,z⟩ := key_parts sk x m; exact ⟨Y,hs _ y,z⟩
    · exact hd x m
  have cl : ∀ {e : Wd}, e.den j = s.step j ++ relabel (j-3) (j-4+(s.step j).length) X → e.inc D k = absorbS D k k' d →
      e.fin k' = true → e.shut = true → (∀ Y, s.has Y = true → e.has Y = true) →
      (∀ x ∈ dx (some d), ∃ X : Tr, e.has X.rows = true ∧ X.desc.bind asExpr = some x) → Word g D (.ov (.st (s.step j)) X) j k c e := by
    intro e hd hi hf hu hs hx
    refine ⟨by rw [hd,den,den],by rw [hi,h],dd e hs hx,fun r => ?_,fun _ => hu,fun o x d r => ?_,fun x t r => ?_⟩
    · rw [lastK,top,hk] at r; obtain rfl := Option.some.inj r; exact hf
    · simp [dpC] at r
    · simp [ds,dpC] at r
  rcases letG_some hg hl with q|⟨Y,w,hw,⟨rfl,rfl⟩|⟨Z,rfl,q⟩⟩
  · obtain ⟨e,C,_⟩ := closed_clM hg.1 (D:=D) hj sk (a:=.one s) (by rw [Wd.inc,sk,Option.bind_some,absorbS_same g1]) q
    refine ⟨e,cl (by rw [C.den,Wd.den]) (C.inc k) C.fin C.shut (fun Y y => by rw [C.has,Wd.has]; exact y) fun x m => ?_⟩
    rw [dx_digit (clM_digit hg.1 q).2.2] at m; exact absurd m List.not_mem_nil
  · refine ⟨.put s Y,by rw [Wd.den,Product.placed,den,den],by rw [Wd.inc,sk,Option.bind_some,hw,Option.bind_some]; exact h,
      dd _ (fun Y y => by rw [Wd.has,y]; rfl) (fun x m => ⟨Y,by simp [Wd.has],by rw [List.mem_singleton.mp m]; exact hw⟩),fun r => ?_,fun r => ?_,
      fun o x d r => ?_,fun x t r => ?_⟩
    · rw [lastK,top,hk] at r; obtain rfl := Option.some.inj r; rw [Wd.fin,key_fin sk,sameS_refl g1]
    · rw [sh_digit rfl hl] at r; cases r
    · simp [dpC] at r
    · simp [ds,dpC] at r
  · obtain ⟨e,C,_⟩ := closed_clM hg.1 (D:=D) hj sk (a:=.put s Y) (by rw [Wd.inc,sk,Option.bind_some,hw,Option.bind_some,absorbS_same g1]) q
    refine ⟨e,cl ?_ (C.inc k) C.fin C.shut (fun Y y => by rw [C.has,Wd.has,y]; rfl) fun x m => ⟨Y,by rw [C.has]; simp [Wd.has],?_⟩⟩
    · rw [C.den,Wd.den,Product.placed,relabel_product (by omega) _ _ _ (s.pos j),List.append_assoc,List.length_append,relabel_length]
    · rw [dx_digit (clM_digit hg.1 q).2.2] at m; rw [List.mem_singleton.mp m]; exact hw

theorem has_cat {a b : Co} {e e' : Wd} (h : ∀ x ∈ prt (keyG g) (letG g) a j, ∃ X : Tr, e.has X.rows = true ∧ X.desc.bind asExpr = some x)
    (h' : ∀ x ∈ prt (keyG g) (letG g) b (j+(a.den j).length), ∃ X : Tr, e'.has X.rows = true ∧ X.desc.bind asExpr = some x) :
    ∀ x ∈ prt (keyG g) (letG g) (.cat a b) j, ∃ X : Tr, (Wd.cat e e').has X.rows = true ∧ X.desc.bind asExpr = some x := by
  intro x m
  rw [prt] at m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨X,y,z⟩ := h x m; exact ⟨X,by rw [Wd.has,y]; rfl,z⟩
  · obtain ⟨X,y,z⟩ := h' x m; exact ⟨X,by rw [Wd.has,y,Bool.or_true],z⟩

theorem hiT_zero (s : Sp) (w : Wd) : hiT s 0 w = w := by cases w <;> rfl

mutual
/-- **Every computed amount is the amount of a word with the same rows.** -/
theorem am_word (hg : SndR g) (ok : D.Ok) : ∀ (C : Co) {j : ℕ} {k : SKey} {c : Cnf}, 4 < j → (∃ s : Sp, s.key = some k) →
    am (keyG g) (letG g) D C j k = some c → ∃ e, Word g D C j k c e
  | .st T, j, k, c, hj, _, h => by
    rw [am] at h
    obtain ⟨m,hm,h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,sk,rfl⟩ := keyG_some hg hj hm
    refine ⟨.one s,by rw [Wd.den,den],by rw [Wd.inc,sk,Option.bind_some]; exact h1,fun x m => ?_,fun r => ?_,fun r => (by cases r),
      fun o x d r => by simp [dpC] at r,fun x t r => by simp [ds] at r⟩
    · rw [prt,hm] at m; obtain ⟨X,y,z⟩ := key_parts sk x m; exact ⟨X,by rw [Wd.has]; exact y,z⟩
    · rw [lastK,top,hm] at r; obtain rfl := Option.some.inj r; rw [Wd.fin,key_fin sk,sameS_refl (s.jumps sk).1]
  | .cat a b, j, k, c, hj, sk, h => by
    rw [am] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨e,A⟩ := am_word hg ok a hj sk hx
    obtain ⟨e',B⟩ := am_word hg ok b (by omega) sk hy
    refine ⟨.cat e e',by rw [Wd.den,two,A.den,B.den,den],by rw [Wd.inc,A.inc,Option.bind_some,B.inc]; rfl,has_cat A.has B.has,
      fun r => by rw [Wd.fin]; exact B.fin r,fun r => (by cases r),fun o x d r => ?_,fun x t r => ?_⟩
    · rw [dpC] at r
      split_ifs at r with p q
      · obtain ⟨p,a1,b1⟩ := A.dep _ _ _ r
        exact ⟨.l::p,by rw [Wd.dep]; exact a1,by rw [Wd.mkpos]; exact b1⟩
      · obtain rfl := Option.some.inj r
        exact ⟨[],by rw [Wd.dep],by rw [Wd.mkpos,A.den,q]⟩
      · obtain ⟨p,a1,b1⟩ := B.dep _ _ _ r
        exact ⟨.r::p,by rw [Wd.dep]; exact a1,by rw [Wd.mkpos,A.den]; exact b1⟩
    · rw [ds] at r
      split_ifs at r with p
      obtain ⟨p,a1,b1⟩ := A.dS _ _ r
      exact ⟨.l::p,by rw [Wd.dS]; exact a1,by rw [Wd.mkpos]; exact b1⟩
  | .ov a X, j, k, c, hj, sk, h => by
    rw [am] at h
    split at h
    next T hT =>
      obtain rfl := asSt_some hT
      obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
      exact word_let hg hj hm hd h
    next hT =>
      obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s,ms⟩ := top_step hg a hj hm
      obtain ⟨e,A⟩ := am_word hg ok a hj ⟨s,ms⟩ hx
      obtain ⟨e',C,q⟩ := closed_clM hg.1 hj ms A.inc hd
      exact ⟨e',word_ov hT A hm C q h⟩
  | .mk a x v, j, k, c, hj, sk, h => by
    rw [am] at h
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,ms⟩ := top_step hg a hj hm
    have g1 := (s.jumps ms).1
    -- the case of a marked cut
    have reg : ∀ {t : ℕ × ℕ} {y : Cnf}, ds (keyG g) (letG g) D a j x = some t → am (keyG g) (letG g) D a j m = some y → y.isEmpty ≠ true →
        d = cnfMulPow y (rpN t.1 (t.2+v)) → ∃ e, Word g D (.mk a x v) j k c e := by
      intro t y ht hy ne hd
      obtain ⟨e,A⟩ := am_word hg ok a hj ⟨s,ms⟩ hy
      obtain ⟨p,a1,b1⟩ := A.dS _ _ ht
      refine ⟨.mk s e p v,by rw [Wd.mk_den a1,A.den,b1,den],?_,fun x m => ?_,fun r => ?_,fun _ => rfl,fun o x d r => by simp [dpC] at r,fun x' t' r => ?_⟩
      · rw [Wd.inc,a1,Option.bind_some,ms,Option.bind_some,A.inc,Option.bind_some,if_neg ne,← hd]; exact h
      · obtain ⟨X,y,z⟩ := A.has x m; exact ⟨X,by rw [Wd.has]; exact y,z⟩
      · rw [lastK,hm] at r; obtain rfl := Option.some.inj r; rw [Wd.fin,key_fin ms,sameS_refl g1]
      · rw [ds] at r
        split_ifs at r with q
        subst q
        rw [hm,Option.bind_some,hy,Option.bind_some,if_neg ne,ht] at r
        obtain rfl := Option.some.inj r
        exact ⟨[.s],by rw [Wd.dS,a1]; rfl,by rw [Wd.mkpos]; exact b1⟩
    rcases orElse_split hd with q|q
    · obtain ⟨t,ht,q⟩ := Option.bind_eq_some_iff.mp q
      obtain ⟨y,hy,q⟩ := Option.bind_eq_some_iff.mp q
      split at q
      · cases q
      next ne => exact reg ht hy ne (Option.some.inj q).symm
    · split at q
      swap
      · cases q
      next hv =>
      obtain ⟨rfl,hc⟩ := hv
      by_cases rg : ∃ t y, ds (keyG g) (letG g) D a j x = some t ∧ am (keyG g) (letG g) D a j m = some y ∧ y.isEmpty ≠ true
      · obtain ⟨t,y,ht,hy,ne⟩ := rg
        rw [ht,Option.bind_some,hy,Option.bind_some,if_neg ne] at hd
        exact reg ht hy ne (Option.some.inj hd).symm
      obtain ⟨t,ht,q⟩ := Option.bind_eq_some_iff.mp q
      obtain ⟨w,hw,hx,N⟩ := fl_word hg ok a hj ⟨s,ms⟩ ht
      rw [if_neg (by rw [hc]; decide)] at N
      obtain ⟨n,hn,lw,N⟩ := N
      obtain ⟨t1,t2⟩ := t
      dsimp only at hn hw q
      subst hn
      dsimp only at q
      split at q
      · cases q
      next ne =>
      obtain rfl := Option.some.inj q
      obtain ⟨N1,N2⟩ := N s
      have fn : ∀ e : Wd, e.fin m = true → lastK (keyG g) (.mk a x 0) j = some k → e.fin k = true := by
        intro e he r
        rw [lastK,hm] at r; obtain rfl := Option.some.inj r; exact he
      have dn : ∀ x' t', ds (keyG g) (letG g) D (.mk a x 0) j x' = some t' → False := by
        intro x' t' r
        rw [ds] at r
        split_ifs at r with q
        subst q
        rw [hm,Option.bind_some] at r
        obtain ⟨y,hy,r1⟩ := Option.bind_eq_some_iff.mp r
        split at r1
        · cases r1
        next ne' =>
        obtain ⟨t',ht',_⟩ := Option.map_eq_some_iff.mp r1
        exact rg ⟨t',y,ht',hy,ne'⟩
      cases n with
      | zero =>
        obtain ⟨p,q,rfl⟩ := wide_cat lw
        refine ⟨.ptr s p q,?_,?_,fun x m => ?_,fn _ (by rw [Wd.fin,key_fin ms,sameS_refl g1]),fun _ => rfl,
          fun o x d r => by simp [dpC] at r,fun x' t' r => (dn _ _ r).elim⟩
        · have r := rep_ptr s p q j
          have e1 : (Wd.ptr s p q).den j = (Wd.mk s (.cap s (.cat p q)) [.c] 0).den j := by
            rw [r]; simp only [Wd.den,ptrStep,capStep,Calc.two,List.length_append,List.length_singleton,Nat.add_assoc]
          rw [e1,Wd.mk_den (m:=(0,0)) (by simp [Wd.dS,Wd.dep]),den]
          change (hiW s 0 (.cat p q)).den j ++ rowsTo ((hiW s 0 (.cat p q)).mkpos (hiD 0) j) (j+((hiW s 0 (.cat p q)).den j).length) (0+1) = _
          rw [N1,N2]
        · rw [Wd.inc] at hw
          obtain ⟨y,hy,hw⟩ := Option.bind_eq_some_iff.mp hw
          obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hw
          rw [Wd.inc,ms,Option.bind_some,hy,Option.bind_some,hz,Option.bind_some,if_neg ne,← rpN_zero]; exact h
        · obtain ⟨X,y,z⟩ := hx x m; exact ⟨X,by simp only [Wd.has] at y ⊢; exact y,z⟩
      | succ n =>
        refine ⟨.hi s w n,?_,?_,fun x m => ?_,fn _ (by rw [Wd.fin,key_fin ms,sameS_refl g1]),fun _ => rfl,
          fun o x d r => by simp [dpC] at r,fun x' t' r => (dn _ _ r).elim⟩
        · rw [Wd.den,if_pos lw,← high_mk s w n j lw,Wd.mk_den (hiW_dS s lw),N1,N2,den]
        · rw [Wd.inc,ms,Option.bind_some,hw,Option.bind_some,if_neg (not_or.mpr ⟨ne,not_not.mpr lw⟩),← rpN_tow]; exact h
        · obtain ⟨X,y,z⟩ := hx x m; exact ⟨X,by rw [Wd.has]; exact y,z⟩
theorem fl_word (hg : SndR g) (ok : D.Ok) : ∀ (C : Co) {j x : ℕ} {k : SKey} {t : Cnf × ℕ}, 4 < j → (∃ s : Sp, s.key = some k) →
    fl (keyG g) (letG g) D C j x k = some t → ∃ w, Nest g D C j x k t w
  | .st _, _, _, _, _, _, _, h => by simp [fl] at h
  | .mk _ _ _, _, _, _, _, _, _, h => by simp [fl] at h
  | .ov a X, j, x, k, t, hj, sk, h => by
    rw [fl] at h
    split_ifs at h with q
    obtain ⟨rfl,hc⟩ := q
    obtain ⟨t',ht,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨w,hw,hx,N⟩ := fl_word hg ok a hj sk ht
    rw [if_pos hc] at N
    have hT : ¬ a.asSt = none → False := fun h => by cases a <;> simp [isCat,asSt] at hc h
    refine ⟨w,hw,fun x m => ?_,?_⟩
    · rw [prt,if_pos (not_not.mp hT),List.append_nil] at m; exact hx x m
    · rw [if_neg (by simp [isCat])]
      refine ⟨t'.2,rfl,N.1,fun s => ?_⟩
      obtain ⟨N1,N2⟩ := N.2 s
      rw [hiW_T,hiD_E,Wd.den,capStep,Wd.mkpos,N1,N2,den]
      refine ⟨?_,rfl⟩
      rw [show capsP 1 = c34 from rfl,cap_c34 hj (by rw [← N1]; exact (hiT s t'.2 w).pos j)]
  | .cat a b, j, x, k, t, hj, sk, h => by
    rw [fl] at h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e,A⟩ := am_word hg ok a hj sk hc
    split_ifs at h with q
    · obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨e',B⟩ := am_word hg ok b (by omega) sk hd
      refine ⟨.cat e e',by rw [Wd.inc,A.inc,Option.bind_some,B.inc]; rfl,has_cat A.has B.has,?_⟩
      rw [if_pos (show (Co.cat a b).isCat = true from rfl)]
      refine ⟨by simp [Wd.wide],fun s => ⟨by rw [hiT,Wd.den,two,A.den,B.den,den]; simp,by rw [hiT,hiE,Wd.mkpos,A.den,q]; simp⟩⟩
    · obtain ⟨t',ht,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨w,hw,hx,N⟩ := fl_word hg ok b (by omega) sk ht
      obtain ⟨s0,ks⟩ := sk
      obtain ⟨g1,j1⟩ := s0.jumps ks
      split_ifs at N with bc
      · obtain ⟨p,r,rfl⟩ := wide_cat N.1
        have G := fun (e : Wd) (c : Cnf) (h : e.inc D k = some c) => (e.spec ok g1 j1 le_rfl D.rank_eps h).good
        have hw0 := hw
        rw [Wd.inc] at hw
        obtain ⟨y,hy,hw⟩ := Option.bind_eq_some_iff.mp hw
        obtain ⟨z,hz,hw⟩ := Option.map_eq_some_iff.mp hw
        refine ⟨.cat (.cat e p) r,?_,fun x m => ?_,?_⟩
        · rw [Wd.inc,Wd.inc,A.inc,Option.bind_some,hy,Option.map_some,Option.bind_some,hz,Option.map_some,
            add_assoc' (G _ _ A.inc) (G _ _ hy) (G _ _ hz),hw]
        · obtain ⟨X,y,z⟩ := has_cat A.has hx x m
          exact ⟨X,by simp only [Wd.has] at y ⊢; rw [Bool.or_assoc]; exact y,z⟩
        · rw [if_pos (show (Co.cat a b).isCat = true from rfl)]
          refine ⟨by have := N.1; rw [Wd.wide] at this ⊢; exact this,fun s => ?_⟩
          obtain ⟨N1,N2⟩ := N.2 s
          dsimp only at N1 N2 ⊢
          have de : ∀ r' : Wd, (Wd.cat (.cat e p) r').den j = e.den j ++ (Wd.cat p r').den (j+(e.den j).length) := fun r' => by
            simp only [Wd.den,Calc.two,List.append_assoc,List.length_append,Nat.add_assoc]
          cases ho : t'.2 with
          | zero =>
            rw [ho] at N1 N2
            rw [hiT_zero] at N1 N2 ⊢
            rw [de,A.den,N1,den]
            refine ⟨rfl,?_⟩
            rw [hiE,Wd.mkpos] at N2 ⊢
            rw [Wd.den,two,A.den,List.length_append,← Nat.add_assoc]; exact N2
          | succ m =>
            rw [ho] at N1 N2
            rw [hiT] at N1 N2 ⊢
            rw [de,A.den,N1,den]
            refine ⟨rfl,?_⟩
            rw [hiE,Wd.mkpos] at N2 ⊢
            rw [Wd.den,two,A.den,List.length_append,← Nat.add_assoc]; exact N2
      · obtain ⟨m,hm,lw,N⟩ := N
        refine ⟨.cat e w,by rw [Wd.inc,A.inc,Option.bind_some,hw]; rfl,has_cat A.has hx,?_⟩
        rw [if_pos (show (Co.cat a b).isCat = true from rfl)]
        dsimp only
        rw [hm]
        refine ⟨by rw [Wd.wide]; omega,fun s => ?_⟩
        obtain ⟨N1,N2⟩ := N s
        rw [hiT,Wd.den,two,A.den,N1,den,hiE,Wd.mkpos,A.den,N2]
        exact ⟨rfl,rfl⟩
end

end Co

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
