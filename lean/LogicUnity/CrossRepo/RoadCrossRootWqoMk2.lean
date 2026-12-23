import LogicUnity.CrossRepo.RoadCrossRootWqoEv
import LogicUnity.CrossRepo.RoadCrossRootWqoMkt
/-!
# CROSS-ROOT: the builder of a tree without repeated work

The builder of `WqoMkw` and `WqoMkt`, with `Co.ev`, `sxD` and `rowE` where it evaluated `Co.am`, `sx` and `rowN`. What it returns is stated by its types.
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
variable {g : Rdr} {B : Pat → Option Desc}

/-! ## Products of small blocks -/

def sxW2 {S : Pat → Option NONote} (hS : ∀ X f, S X = some f → {n // smallG n X = some f}) : (n : ℕ) → (X : Pat) → (f : NONote) →
    X.length < n → sxD S X = some f → SmlD X f
  | 0, _, _, l, _ => absurd l (Nat.not_lt_zero _)
  | n+1, X, f, l, e =>
    have e1 : sxB S X (fun m => sxD S (endP X m)) = some f := by
      rw [sxD_eq,sx_body] at e; rw [← e]; exact sxB_congr fun m _ => sxD_eq _ _
    match orS (show (nzS S X).orElse _ = some f from e1) with
    | .inl e => let r := nzW hS e; .one r.1 r.2.1 r.2.2
    | .inr e =>
      let ⟨i,_,e⟩ := fsE _ e.2
      if q : BCut X i then
        have e2 : ((nzS S (X.take i)).bind fun f => (sxD S (endP X i)).map fun h => f+h) = some f := by rw [if_pos q] at e; exact e
        let ⟨f1,h1,e⟩ := bindE e2
        let ⟨f2,h2,e⟩ := mapE e
        let ⟨m,h,ne⟩ := nzW hS h1
        let r := SmlD.mul m h ne (sxW2 hS n (endP X i) f2 (by rw [endP_len]; have := q.1; omega) h2)
        cast (by rw [show product (X.take i) (endP X i) = X from cut_prod q,e]) r
      else absurd e (by rw [if_neg q]; simp)

def clMW2 (hS : ∀ X f, g.sm X = some f → {n // smallG n X = some f}) {s : Sp} (hj : 4 < j) (sk : s.key = some k') {a : Wd}
    (ha : a.inc D k' = some c) (h : clM g.sm X c = some d) : (r : ClW D a k' d X j) × (X = capsP X.length → CapW a r.e j) :=
  if p : c.isEmpty = true ∨ X = [] then absurd h (by rw [clM,if_pos p]; simp) else
  have ne : c ≠ [] := fun e => p (.inl (by rw [e]; rfl))
  if q : X = capsP X.length then
    let ⟨⟨e,r,kd⟩,t⟩ := capsW hj sk ha ne (X.length-1)
    have l : X.length-1+1 = X.length := Nat.succ_pred_eq_of_pos (List.length_pos_iff.mpr fun e => p (.inr e))
    ⟨⟨e,by
      rw [clM,if_neg p,if_pos q] at h
      rw [l,← q] at r; rw [← Option.some.inj h]; exact r,kd⟩,fun _ => t⟩
  else
    have h2 : (sxD g.sm X).map (cnfMulPow c) = some d := by rw [clM,if_neg p,if_neg q,← sxD_eq] at h; exact h
    let ⟨f,hf,e1⟩ := mapE h2
    let r := smlW sk hj (sxW2 hS (X.length+1) X f (Nat.lt_succ_self _) hf) a c ha ne
    ⟨⟨r.e,by rw [← e1]; exact r.cl,r.kd⟩,fun q' => absurd q' q⟩

/-- `clM` with the table. -/
def clF2 (S : Pat → Option NONote) (X : Pat) (c : Cnf) : Option Cnf := clE (fun _ => sxD S X) X c
theorem clF2_eq (S : Pat → Option NONote) (X : Pat) (c : Cnf) : clF2 S X c = clM S X c := clE_eq fun _ => sxD_eq _ _

theorem ev_fl (K : ℕ → Pat → Option SKey) (Λ : Lam) (D : Desc) (C : Co) (j x : ℕ) (k : SKey) : (Co.ev K Λ D C j).f x k = Co.fl K Λ D C j x k := by rw [Co.ev_eq]

namespace Co

/-- A step with a letter. -/
def letW2 (G : Got g) (hj : 4 < j) (hk : keyG g j T = some k') (hl : (letG g).dig X = some d) (h : absorbS D k k' d = some c) :
    Wrd g D (.ov (.st T) X) j k c :=
  let ⟨s,sk,ts,ks⟩ := keyW G hj hk
  have g1 := (s.jumps sk).1
  have hS := G.snd.1
  have hl' : (clF2 g.sm X [(none,0)]).orElse (fun _ => (List.range (X.length+1)).findSome? fun i =>
      ((g.tp (X.take i)).bind asExpr).bind fun w => if i = X.length then some [(some w,0)] else
        if BCut X i then clF2 g.sm (unlift i (X.drop i)) [(some w,0)] else none) = some d := by simp only [clF2_eq]; exact hl
  match orS hl' with
  | .inl q =>
    have q : clM g.sm X [(none,0)] = some d := by rw [← clF2_eq]; exact q
    let r := (clMW2 G.sm (D:=D) hj sk (a:=.one s) (by rw [Wd.inc,sk,Option.bind_some,absorbS_same g1]) q).1
    letCl sk hk hl h r.e (by rw [r.cl.den,Wd.den,ts]) (r.cl.inc k) r.cl.fin (fun _ => r.cl.shut) (by rw [r.kd]; exact ks)
      (fun Y y => by rw [r.kd]; exact y) fun x m => by rw [dx_digit (clM_digit hS q).2.2] at m; exact absurd m List.not_mem_nil
  | .inr ⟨_,q⟩ =>
    let ⟨i,_,q⟩ := fsE _ q
    let ⟨w,hw,q⟩ := bindE q
    let ⟨E,hE,ax⟩ := bindE hw
    let ⟨Y,rY,dY⟩ := G.tp _ _ hE
    have aY : Y.desc.bind asExpr = some w := by rw [dY]; exact ax
    have kY : KidsOk g (Wd.put s Y).kids := fun Z m => by
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨E,dY,by rw [rY]; exact hE⟩
      · exact ks Z m
    if p : i = X.length then
      have e1 : d = [(some w,0)] := by rw [if_pos p] at q; exact (Option.some.inj q).symm
      have e2 : Y.rows = X := by rw [rY,p,List.take_length]
      letCl sk hk hl h (.put s Y) (by rw [Wd.den,Product.placed,← ts,e2])
        (by rw [Wd.inc,sk,Option.bind_some,aY,Option.bind_some,e1]) (by rw [Wd.fin,key_fin sk,sameS_refl g1])
        (fun r => by rw [sh_digit rfl (by rw [hl,e1])] at r; cases r) kY (fun Z z => List.mem_cons_of_mem _ z)
        fun x m => ⟨Y,List.mem_cons_self,by rw [e1] at m; rw [List.mem_singleton.mp m]; exact aY⟩
    else if p' : BCut X i then
      have q1 : clM g.sm (unlift i (X.drop i)) [(some w,0)] = some d := by rw [if_neg p,if_pos p',clF2_eq] at q; exact q
      let r := (clMW2 G.sm (D:=D) hj sk (a:=.put s Y) (by rw [Wd.inc,sk,Option.bind_some,aY,Option.bind_some,absorbS_same g1]) q1).1
      letCl sk hk hl h r.e (by
          rw [r.cl.den,Wd.den,Product.placed,← cut_prod p',relabel_product (by omega) _ _ _ (by rw [ts]; exact s.pos j),
            List.append_assoc,List.length_append,relabel_length,ts,rY,cut_prod p']) (r.cl.inc k) r.cl.fin (fun _ => r.cl.shut) (by rw [r.kd]; exact kY)
        (fun Z z => by rw [r.kd]; exact List.mem_cons_of_mem _ z) fun x m => ⟨Y,by rw [r.kd]; exact List.mem_cons_self,by
          rw [dx_digit (clM_digit hS q1).2.2] at m; rw [List.mem_singleton.mp m]; exact aY⟩
    else absurd q (by rw [if_neg p,if_neg p']; simp)


theorem am_of {C : Co} (h : (ev (keyG g) (letE g) D C j).a k = some c) : am (keyG g) (letG g) D C j k = some c := by rw [ev_am,letE_eq] at h; exact h
theorem ds_of {C : Co} {t : ℕ × ℕ} (h : (ev (keyG g) (letE g) D C j).d x = some t) : ds (keyG g) (letG g) D C j x = some t := by rw [ev_ds,letE_eq] at h; exact h
theorem fl_of {C : Co} {t : Cnf × ℕ} (h : (ev (keyG g) (letE g) D C j).f x k = some t) : fl (keyG g) (letG g) D C j x k = some t := by rw [ev_fl,letE_eq] at h; exact h

mutual
/-- **The word of a computed amount**, as `amW`. -/
def amW2 (G : Got g) (ok : D.Ok) : (C : Co) → {j : ℕ} → {k : SKey} → {c : Cnf} → 4 < j → (∃ s : Sp, s.key = some k) →
    am (keyG g) (letG g) D C j k = some c → Wrd g D C j k c
  | .st T, j, k, c, hj, _, h => by
    rw [am] at h
    obtain ⟨m,hm,h1⟩ := bindE h
    obtain ⟨s,sk,ts,ks⟩ := keyW G hj hm
    exact { e := .one s
            den := by rw [Wd.den,den,ts]
            inc := by rw [Wd.inc,sk,Option.bind_some]; exact h1
            kd := ks
            has := fun x m => by rw [prt,hm] at m; exact kid_parts sk x m
            fin := fun r => by rw [lastK,top,hm] at r; obtain rfl := Option.some.inj r; rw [Wd.fin,key_fin sk,sameS_refl (s.jumps sk).1]
            shut := fun r => by cases r
            dep := fun o x d r => absurd r (by simp [dpC])
            dS := fun x t r => absurd r (by simp [ds])
            tp := fun m' r => ⟨s,by rw [top,hm] at r; rw [sk]; exact r⟩
            la := fun m' r => ⟨s,by rw [lastK,top,hm] at r; rw [sk]; exact r⟩ }
  | .cat a b, j, k, c, hj, sk, h => by
    rw [am] at h
    simp only [← letE_eq,← ev_am] at h
    obtain ⟨x,hx,h⟩ := bindE h
    obtain ⟨y,hy,e1⟩ := mapE h
    have A := amW2 G ok a hj sk (am_of hx)
    have B := amW2 G ok b (by omega) sk (am_of hy)
    exact { e := .cat A.e B.e
            den := by rw [Wd.den,two,A.den,B.den,den]
            inc := by rw [Wd.inc,A.inc,Option.bind_some,B.inc,← e1]; rfl
            kd := A.kd.app B.kd
            has := kid_cat A.has B.has
            fin := fun r => by rw [Wd.fin]; exact B.fin r
            shut := fun r => by cases r
            dep := fun o x d r =>
              if p : x < j+(a.den j).length then
                let ⟨p,a1,b1⟩ := A.dep o x d (by rw [dpC,if_pos p] at r; exact r)
                ⟨.l::p,by rw [Wd.dep]; exact a1,by rw [Wd.mkpos]; exact b1⟩
              else if q : x = j+(a.den j).length then
                ⟨[],by rw [dpC,if_neg p,if_pos q] at r; rw [Wd.dep]; exact r,by rw [Wd.mkpos,A.den,q]⟩
              else
                let ⟨p,a1,b1⟩ := B.dep false x d (by rw [dpC,if_neg p,if_neg q] at r; exact r)
                ⟨.r::p,by rw [Wd.dep]; exact a1,by rw [Wd.mkpos,A.den]; exact b1⟩
            dS := fun x t r =>
              if p : x < j+(a.den j).length then
                let ⟨p,a1,b1⟩ := A.dS x t (by rw [ds,if_pos p] at r; exact r)
                ⟨.l::p,by rw [Wd.dS]; exact a1,by rw [Wd.mkpos]; exact b1⟩
              else absurd r (by rw [ds,if_neg p]; simp)
            tp := topCat A.tp B.tp
            la := fun m r => B.la m r }
  | .ov a X, j, k, c, hj, sk, h => by
    cases hT : a.asSt with
    | some T =>
      obtain rfl := asSt_some hT
      rw [am] at h
      dsimp only [asSt] at h
      simp only [← letE_eq] at h
      obtain ⟨m,hm,h⟩ := bindE h
      obtain ⟨d,hd,h⟩ := bindE h
      exact letW2 G hj hm (by rw [← letE_eq]; exact hd) h
    | none =>
      rw [am,hT] at h
      dsimp only at h
      simp only [← letE_eq,← ev_am] at h
      obtain ⟨m,hm,h⟩ := bindE h
      obtain ⟨x,hx,h⟩ := bindE h
      obtain ⟨d,hd,h⟩ := bindE h
      have A := amW2 G ok a hj (top_step G.snd a hj hm) (am_of hx)
      have R := clMW2 G.sm (D:=D) hj (A.tp m hm).2 A.inc (by rw [letE_eq] at hd; exact hd)
      exact ovW hT A hm R.1 R.2 h
  | .mk a x v, j, k, c, hj, sk, h => by
    rw [am] at h
    simp only [← letE_eq,← ev_am,← ev_ds,← ev_fl] at h
    obtain ⟨m,hm,h⟩ := bindE h
    obtain ⟨d,hd,h⟩ := bindE h
    have mk := top_step G.snd a hj hm
    rcases orS hd with q|⟨rg,q⟩
    · obtain ⟨t,ht,q⟩ := bindE q
      obtain ⟨y,hy,q⟩ := bindE q
      by_cases ne : y.isEmpty = true
      · exact absurd q (by rw [if_pos ne]; simp)
      · rw [if_neg ne] at q
        exact regW (amW2 G ok a hj mk (am_of hy)) hm (am_of hy) (ds_of ht) ne (Option.some.inj q) h
    · by_cases hv : v = 0 ∧ a.isCat = false
      swap
      · exact absurd q (by rw [if_neg hv]; simp)
      rw [if_pos hv] at q
      obtain ⟨⟨t1,t2⟩,ht,q⟩ := bindE q
      have N := flW2 G ok a hj mk (fl_of ht)
      simp only [ev_am,ev_ds,letE_eq] at rg
      obtain ⟨s,ms⟩ := N.tp m hm
      have fn : ∀ e : Wd, e.fin m = true → lastK (keyG g) (.mk a x v) j = some k → e.fin k = true := by
        intro e he r
        rw [lastK,hm] at r; obtain rfl := Option.some.inj r; exact he
      have dn : ∀ x' t', ds (keyG g) (letG g) D (.mk a x v) j x' = some t' → False := by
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
        rw [ht',Option.bind_some,hy,Option.bind_some,if_neg ne'] at rg
        cases rg
      have g1 := (s.jumps ms).1
      have hc := hv.2
      have hw := N.inc
      have sh := N.sh
      rw [if_neg (by rw [hc]; decide)] at sh
      cases t2 with
      | zero => exact absurd q (by simp)
      | succ n =>
      dsimp only at q hw sh
      by_cases ne : t1.isEmpty = true
      · exact absurd q (by rw [if_pos ne]; simp)
      rw [if_neg ne] at q
      have eq := Option.some.inj q
      have sh1 : n+1 ≤ N.w.wide ∧ (hiW s n N.w).den j = a.den j ∧ (hiW s n N.w).mkpos (hiD n) j = x := by
        obtain ⟨n',en,lw,N'⟩ := sh
        obtain rfl : n = n' := by omega
        exact ⟨lw,N' s⟩
      cases n with
      | zero =>
        obtain ⟨⟨p,r⟩,ew⟩ := catE N.w sh1.1
        dsimp only at ew
        exact { e := .ptr s p r
                den := by
                  obtain ⟨_,N1,N2⟩ := sh1
                  rw [ew] at N1 N2
                  have r' := rep_ptr s p r j
                  have e1 : (Wd.ptr s p r).den j = (Wd.mk s (.cap s (.cat p r)) [.c] 0).den j := by
                    rw [r']; simp only [Wd.den,ptrStep,capStep,Calc.two,List.length_append,List.length_singleton,Nat.add_assoc]
                  rw [e1,Wd.mk_den (m:=(0,0)) (by simp [Wd.dS,Wd.dep]),den,hv.1]
                  change (hiW s 0 (.cat p r)).den j ++ rowsTo ((hiW s 0 (.cat p r)).mkpos (hiD 0) j) (j+((hiW s 0 (.cat p r)).den j).length) (0+1) = _
                  rw [N1,N2]
                inc := by
                  rw [ew,Wd.inc] at hw
                  obtain ⟨y,hy,hw⟩ := Option.bind_eq_some_iff.mp hw
                  obtain ⟨z,hz,hw⟩ := Option.map_eq_some_iff.mp hw
                  rw [Wd.inc,ms,Option.bind_some,hy,Option.bind_some,hz,Option.bind_some,hw,if_neg ne,← rpN_zero,eq]; exact h
                kd := by have := N.kd; rw [ew] at this; exact this
                has := fun x m => by have := N.has x m; rw [ew] at this; exact this
                fin := fn _ (by rw [Wd.fin,key_fin ms,sameS_refl g1])
                shut := fun _ => rfl
                dep := fun o x d r => absurd r (by simp [dpC])
                dS := fun x' t' r => (dn _ _ r).elim
                tp := fun m' r => N.tp m' r
                la := fun m' r => N.tp m' r }
      | succ n =>
        exact { e := .hi s N.w n
                den := by rw [Wd.den,if_pos sh1.1,← high_mk s N.w n j sh1.1,Wd.mk_den (hiW_dS s sh1.1),sh1.2.1,sh1.2.2,den,hv.1]
                inc := by
                  rw [Wd.inc,ms,Option.bind_some,hw,Option.bind_some,if_neg (not_or.mpr ⟨ne,not_not.mpr sh1.1⟩),← rpN_tow,eq]; exact h
                kd := N.kd
                has := fun x m => N.has x m
                fin := fn _ (by rw [Wd.fin,key_fin ms,sameS_refl g1])
                shut := fun _ => rfl
                dep := fun o x d r => absurd r (by simp [dpC])
                dS := fun x' t' r => (dn _ _ r).elim
                tp := fun m' r => N.tp m' r
                la := fun m' r => N.tp m' r }
def flW2 (G : Got g) (ok : D.Ok) : (C : Co) → {j x : ℕ} → {k : SKey} → {t : Cnf × ℕ} → 4 < j → (∃ s : Sp, s.key = some k) →
    fl (keyG g) (letG g) D C j x k = some t → NestW g D C j x k t
  | .st _, _, _, _, _, _, _, h => absurd h (by simp [fl])
  | .mk _ _ _, _, _, _, _, _, _, h => absurd h (by simp [fl])
  | .ov a X, j, x, k, t, hj, sk, h => by
    rw [fl] at h
    simp only [← letE_eq,← ev_fl] at h
    by_cases q : X = capsP 1 ∧ a.isCat = true
    swap
    · exact absurd h (by rw [if_neg q]; simp)
    rw [if_pos q] at h
    obtain ⟨t',ht,e1⟩ := mapE h
    have N := flW2 G ok a hj sk (fl_of ht)
    exact { w := N.w
            inc := by rw [← e1]; exact N.inc
            kd := N.kd
            has := fun x m => by
              have hT : ¬ a.asSt = none → False := fun h => by have hc := q.2; cases a <;> simp [isCat,asSt] at hc h
              rw [prt,if_pos (not_not.mp hT),List.append_nil] at m; exact N.has x m
            sh := by
              obtain ⟨rfl,hc⟩ := q
              have N' := N.sh
              rw [if_pos hc] at N'
              rw [if_neg (by simp [isCat]),← e1]
              refine ⟨t'.2,rfl,N'.1,fun s => ?_⟩
              obtain ⟨N1,N2⟩ := N'.2 s
              rw [hiW_T,hiD_E,Wd.den,capStep,Wd.mkpos,N1,N2,den]
              refine ⟨?_,rfl⟩
              rw [show capsP 1 = c34 from rfl,cap_c34 hj (by rw [← N1]; exact (hiT s t'.2 N.w).pos j)]
            tp := fun m r => N.tp m r }
  | .cat a b, j, x, k, t, hj, sk, h => by
    rw [fl] at h
    simp only [← letE_eq,← ev_am,← ev_fl] at h
    obtain ⟨c,hc,h⟩ := bindE h
    have A := amW2 G ok a hj sk (am_of hc)
    by_cases q : x = j+(a.den j).length
    · rw [if_pos q] at h
      obtain ⟨d,hd,e1⟩ := mapE h
      have B := amW2 G ok b (by omega) sk (am_of hd)
      exact { w := .cat A.e B.e
              inc := by rw [Wd.inc,A.inc,Option.bind_some,B.inc,← e1]; rfl
              kd := A.kd.app B.kd
              has := kid_cat A.has B.has
              sh := by
                rw [if_pos (show (Co.cat a b).isCat = true from rfl),← e1]
                exact ⟨by simp [Wd.wide],fun s => ⟨by rw [hiT,Wd.den,two,A.den,B.den,den]; simp,by rw [hiT,hiE,Wd.mkpos,A.den,q]; simp⟩⟩
              tp := topCat A.tp B.tp }
    · rw [if_neg q] at h
      obtain ⟨t',ht,e1⟩ := mapE h
      have N := flW2 G ok b (by omega) sk (fl_of ht)
      by_cases bc : b.isCat = true
      · have sh := N.sh
        rw [if_pos bc] at sh
        obtain ⟨⟨p,r⟩,ew⟩ := catE N.w sh.1
        dsimp only at ew
        exact { w := .cat (.cat A.e p) r
                inc := by
                  obtain ⟨s0,ks⟩ := sk
                  obtain ⟨g1,j1⟩ := s0.jumps ks
                  have hw := N.inc
                  rw [ew] at hw
                  have G := fun (e : Wd) (c : Cnf) (h : e.inc D k = some c) => (e.spec ok g1 j1 le_rfl D.rank_eps h).good
                  rw [Wd.inc] at hw
                  obtain ⟨y,hy,hw⟩ := Option.bind_eq_some_iff.mp hw
                  obtain ⟨z,hz,hw⟩ := Option.map_eq_some_iff.mp hw
                  rw [Wd.inc,Wd.inc,A.inc,Option.bind_some,hy,Option.map_some,Option.bind_some,hz,Option.map_some,
                    add_assoc' (G _ _ A.inc) (G _ _ hy) (G _ _ hz),hw,← e1]
                kd := by
                  have := A.kd.app N.kd
                  rw [ew,show (Wd.cat p r).kids = p.kids ++ r.kids from rfl,← List.append_assoc] at this; exact this
                has := fun x m => by
                  have := kid_cat A.has N.has x m
                  rw [ew,show (Wd.cat p r).kids = p.kids ++ r.kids from rfl,← List.append_assoc] at this; exact this
                sh := by
                  rw [ew] at sh
                  rw [if_pos (show (Co.cat a b).isCat = true from rfl),← e1]
                  refine ⟨by have := sh.1; rw [Wd.wide] at this ⊢; exact this,fun s => ?_⟩
                  obtain ⟨N1,N2⟩ := sh.2 s
                  dsimp only at N1 N2 ⊢
                  have de : ∀ r' : Wd, (Wd.cat (.cat A.e p) r').den j = A.e.den j ++ (Wd.cat p r').den (j+(A.e.den j).length) := fun r' => by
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
                tp := topCat A.tp N.tp }
      · exact { w := .cat A.e N.w
                inc := by rw [Wd.inc,A.inc,Option.bind_some,N.inc,← e1]; rfl
                kd := A.kd.app N.kd
                has := kid_cat A.has N.has
                sh := by
                  have sh := N.sh
                  rw [if_neg bc] at sh
                  obtain ⟨m,hm,lw,N'⟩ := sh
                  rw [if_pos (show (Co.cat a b).isCat = true from rfl),← e1]
                  dsimp only
                  rw [hm]
                  refine ⟨by rw [Wd.wide]; omega,fun s => ?_⟩
                  obtain ⟨N1,N2⟩ := N' s
                  rw [hiT,Wd.den,two,A.den,N1,den,hiE,Wd.mkpos,A.den,N2]
                  exact ⟨rfl,rfl⟩
                tp := topCat A.tp N.tp }
end

end Co

/-! ## Rows and trees -/

/-- **The row that `rowE` finds.** -/
def rowW2 (G : Got g) {W : Tr} {C : Co} (hW : W.desc = some D) (h : rowE g D C (slot W.rows) = some E) :
    TreeW (W.rows ++ C.den (slot W.rows)) E :=
  have r := W.reads hW
  have hj : 4 < slot W.rows := slot_gt r.len
  let ⟨k,hk,h⟩ := bindE h
  have sk := Co.last_step G.snd C hj hk
  match orS h with
  | .inl h =>
    let ⟨c,hc,h⟩ := bindE h
    let P := Co.amW2 G r.ok C hj sk (Co.am_of hc)
    let s := P.la k hk
    ⟨.row .opn W s.1 P.e,by rw [Tr.rows,opRows,P.den],by
      rw [Tr.desc,hW,Option.bind_some,s.2,Option.bind_some,P.inc,Option.bind_some,if_neg (by rw [P.fin hk]; simp)]
      exact h⟩
  | .inr ⟨_,h⟩ =>
    if sh : Co.shC (letE g) C (slot W.rows) = true then
      have h2 : (Co.prt (keyG g) (letE g) C (slot W.rows)).findSome? (fun x => if (cmpG D (pureD x) != Ordering.gt) = true then
        ((Co.ev (keyG g) (letE g) (pureD x) C (slot W.rows)).a k).bind (finS .opn k (pureD x)) else none) = some E := by rw [if_pos sh] at h; exact h
      let ⟨x,hx,h⟩ := fsE _ h2
      if cm : (cmpG D (pureD x) != Ordering.gt) = true then
        have h2 : ((Co.ev (keyG g) (letE g) (pureD x) C (slot W.rows)).a k).bind (finS .opn k (pureD x)) = some E := by rw [if_pos cm] at h; exact h
        let ⟨c,hc,h⟩ := bindE h2
        have ok : (pureD x).Ok := by
          obtain ⟨X0,ax⟩ := Co.prt_tree G.snd C hj x (by rw [← letE_eq]; exact hx)
          obtain ⟨F,hF,ax'⟩ := Option.bind_eq_some_iff.mp ax
          obtain rfl := asExpr_some ax'
          exact (X0.reads hF).ok
        let P := Co.amW2 G ok C hj sk (Co.am_of hc)
        let s := P.la k hk
        let X := fnE (p:=isLet g x) P.e.kids (by
          obtain ⟨X,m,hX⟩ := P.has x (by rw [← letE_eq]; exact hx)
          obtain ⟨F,a,b⟩ := P.kd X m
          rw [a,Option.bind_some] at hX
          exact ⟨X,m,by unfold isLet; rw [b,Option.bind_some,hX]; dsimp only; rw [same_refl (X.reads a).ok hX]; rfl⟩)
        have ax : X.1.desc.bind asExpr = some x := by
          obtain ⟨F,a,b⟩ := P.kd X.1 X.2.1
          obtain ⟨Y,m,hY⟩ := P.has x (by rw [← letE_eq]; exact hx)
          obtain ⟨F',a',_⟩ := P.kd Y m
          rw [a',Option.bind_some] at hY
          have q := X.2.2
          unfold isLet at q
          rw [b,Option.bind_some] at q
          rw [a,Option.bind_some]
          split at q
          next y hy => rw [hy,same_expr (X.1.reads a).ok (Y.reads a').ok hy hY (eq_of_beq q)]
          next => cases q
        ⟨.big .opn W X.1 s.1 P.e,by rw [Tr.rows,opRows,P.den],by
          rw [Tr.desc,hW,Option.bind_some,ax,Option.bind_some,s.2,Option.bind_some,P.inc,Option.bind_some,
            if_pos ⟨.inr ⟨P.shut (by rw [← letE_eq]; exact sh),P.fin hk⟩,P.e.kid_has X.2.1,cm⟩]
          exact h⟩
      else absurd h (by rw [if_neg cm]; simp)
    else absurd h (by rw [if_neg sh]; simp)

/-- **One level**: the tree of an answer of `levE`. -/
def levW2 (hB : ∀ U D, B U = some D → {n // leafG n U = some D}) (G : Got g) (h : levE B g (nfT U) = some D) : TreeW U D := by
  unfold levE rowsE at h
  rw [nf_rows] at h
  rcases orS h with h|⟨_,h⟩
  · exact botW hB h
  cases q : peelT U with
  | none =>
    rw [nf_none q] at h
    by_cases e1 : U = innRows (U.take (U.length-3))
    · have e : baF nfT U = .stub (nfT (U.take (U.length-3))) := by unfold baF; rw [if_pos e1]
      rw [e] at h
      obtain ⟨F,hF,e3⟩ := mapE h
      obtain ⟨s,e2,ds⟩ := G.tp _ _ hF
      exact ⟨.stub s,by rw [Tr.rows,e2,nf_rows]; exact e1.symm,by rw [Tr.desc,ds,← e3]; rfl⟩
    · have e : baF nfT U = .lit U := by unfold baF; rw [if_neg e1]
      rw [e] at h
      exact absurd h (by simp)
  | some y =>
    obtain ⟨m,d⟩ := y
    have h1 : (d.sfx (slot (baF nfT (U.take m)).rows)).findSome? (fun p => (g.tp (U.take (p.1-4))).bind fun D => rowE g D p.2 p.1) = some D := by
      obtain ⟨ps,ls,e⟩ := nf_some q
      rw [e] at h; exact h
    have wa := (peel_some.mp q).1
    obtain ⟨⟨q0,C⟩,mem,h2⟩ := fsE _ h1
    obtain ⟨F,hF,h3⟩ := bindE h2
    obtain ⟨W,e2,dW⟩ := G.tp _ _ hF
    have lm : (U.take m).length = m := by rw [List.length_take]; have := wa.1; omega
    have F1 : slot W.rows = q0 ∧ W.rows ++ C.den q0 = U := by
      rw [ba_rows,slot4,lm] at mem
      obtain ⟨o,l,dr⟩ := Co.sfx_den d wa.2.1.1 mem
      dsimp only at dr e2
      rw [wa.2.2,List.drop_drop] at dr
      have o := o.pos
      have lU : q0-4 < U.length := by rw [← dr,List.length_drop] at o; omega
      refine ⟨by rw [slot4,e2,List.length_take]; omega,?_⟩
      rw [← dr,e2,show m+(q0-(4+m)) = q0-4 by omega,List.take_append_drop]
    have R := rowW2 G (C:=C) dW (by rw [F1.1]; exact h3)
    exact ⟨R.1,by rw [R.2.1,F1.1]; exact F1.2,R.2.2⟩

/-- **The tree of every answer of a test `g`** whose answers come from a level over the shorter tapes. -/
def bldW2 (hS : ∀ X f, g.sm X = some f → {n // smallG n X = some f}) (hB : ∀ U D, B U = some D → {n // leafG n U = some D})
    (hg : ∀ U D, g.tp U = some D → levE B (shortR g U.length) (nfT U) = some D) :
    (n : ℕ) → (U : Pat) → (D : Desc) → U.length < n → g.tp U = some D → TreeW U D
  | 0, _, _, l, _ => absurd l (Nat.not_lt_zero _)
  | n+1, U, D, l, h => levW2 hB (g:=shortR g U.length) ⟨hS,fun V E e =>
      if q : V.length < U.length then bldW2 hS hB hg n V E (by omega) (by
        change (if V.length < U.length then _ else _) = _ at e; rw [if_pos q] at e; exact e)
      else absurd e (by change (if V.length < U.length then _ else _) = _ → False; rw [if_neg q]; simp)⟩ (hg U D h)



end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
