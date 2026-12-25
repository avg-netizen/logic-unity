import LogicUnity.CrossRepo.DotRankWidthFiveReplayPlain

namespace LogicUnity.CrossRepo.DotRankWidthFiveReplay
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableCopy RawPairEncoding RawPairWords Band Packets RawCompletionPrefix
open RawCallOrder RawMacroLeaves

variable {P H:Pat} {t r s:R} {i:ℕ}

/-- A single even row copied by a genuinely moving terminal
row needs no completion. This is the literal alias rule
used by the long column replay, not an assumed macro
evaluation or termination claim. -/
theorem even_alias (v:Valid (P++[t])) (st:Stable P)
    (lo:cutLo t=i) (hi:cutHi t=i+1) (ip:1 ≤ i) (ib:i ≤ P.length)
    (at':P[i-1]? = some r) (ok:ap r.1 t.1 t.2 = some s.1) (same:r.2=s.2)
    (ev:suitable s.1=false) (kindM:kind (P++[t])=.M) :
    Raw.case (P++[t])=.M∧M (P++[t]) = some (P++[s]) := by
  have h:=rowAt_last v
  have fit:t.2+2 ≤ t.1.length:=h.step_fits
  have big:(P++[t]).length≠2:=by intro eq;simp [kind,eq] at kindM
  have lp:2≤P.length:=by have :=v.base_len;simp at big this;omega
  have cp:copied (P++[t]) = some (P++[s]):=by
    rw [copied_concat (by omega)]
    unfold copiedWith
    change (if t.1.length<t.2+2∨cutLo t<1 then none else
      (optMap _ (((P++[t]).drop (cutLo t-1)).take (cutHi t-cutLo t))).map ((P++[t]).dropLast++·))=_
    rw [lo,hi,if_neg (by omega),show i+1-i=1 by omega]
    have E:((P++[t]).drop (i-1)).take 1=[r]:=by
      have a:(P++[t])[i-1]? = some r:=by rwa [List.getElem?_append_left (by omega)]
      obtain ⟨il,ee⟩:=List.getElem?_eq_some_iff.mp a
      rw [List.drop_eq_getElem_cons il,ee]
      rfl
    rw [E,List.dropLast_concat]
    simp [optMap,ok,same]
  constructor
  · unfold Raw.case
    rw [if_neg big,cp,if_neg (by simp)]
    exact kindM
  rw [M_attach v st cp]
  simp [attach,ev,faces]

/-- Four consecutive column names provide two transparent
row templates. The first header is the native 0,1,2,3;
a newer header's node and face donor rows are explicitly
stored in the unchanged prefix. -/
structure Header where
  h : ℕ
  b : ℕ
  deriving DecidableEq

def Header.c (u:Header):ℕ:=u.b+1
def Header.d (u:Header):ℕ:=u.b+2
def firstHeader : Header:=⟨0,1⟩
def nodeM (u:Header) (z n:ℕ):R:=([u.h,u.b,u.c,z,n,n+1],3)
def faceM (u:Header) (z w n:ℕ):R:=([u.h,u.b,u.c,u.d,z,w,n,n+1],4)

inductive Ladder (H:Pat):Header→Prop
  | base (row2:H[1]? = some ([0,1,2,3],1)):Ladder H firstHeader
  | next {u:Header} (h b:ℕ) (old:Ladder H u)
      (early:u.d<h) (hb:h<b)
      (node:H[b-1]? = some (nodeM u h b))
      (face:H[b]? = some (faceM u h b (b+1))) :
      Ladder H ⟨h,b⟩

theorem Ladder.hb (q:Ladder H u):u.h<u.b:=by
  cases q with
  | base=>decide
  | next h b _ _ hb _ _=>exact hb

theorem Ladder.mono (q:Ladder H u) (pre:H<+:P):Ladder P u:=by
  obtain ⟨D,rfl⟩:=pre
  induction q with
  | base row2=>exact .base (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp row2).1])
  | next h b old early hb node face ih=>
    exact .next h b ih early hb
      (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp node).1])
      (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp face).1])

theorem node_alias {u:Header} {h b z n:ℕ}
    (early:u.d<h) (hb:h<b) (bz:b+2<z) (zn:z<n)
    (nP:P.length+1=n)
    (at':P[b-1]? = some (nodeM u h b))
    (v:Valid (P++[nodeM ⟨h,b⟩ z n])) (st:Stable P) :
    Raw.case (P++[nodeM ⟨h,b⟩ z n])=.M∧
      M (P++[nodeM ⟨h,b⟩ z n]) = some (P++[nodeM u z n]) := by
  have u0:u.h ≤ u.d:=by
    have := (rowAt_last v).increasing
    -- all older header entries occur in the actual donor; use validity of that row.
    have hfit:b-1<P.length:=(List.getElem?_eq_some_iff.mp at').1
    have row:RowAt (b-1+1) (nodeM u h b):=by
      have V:=v.rows (b-1) (by simp;omega)
      rw [List.getElem_append_left hfit, (List.getElem?_eq_some_iff.mp at').2] at V
      exact V
    have E: u.h<u.b:=by
      have K:=List.pairwise_iff_getElem.mp row.increasing 0 1 (by simp [nodeM]) (by simp [nodeM]) (by decide)
      simpa [nodeM] using K
    simp [Header.d];omega
  have ub:u.b<h:=by simp [Header.d] at early;omega
  have uc:u.c<h:=by simp [Header.c,Header.d] at early ⊢;omega
  have uh:u.h<h:=u0.trans_lt early
  have ud:u.b+2<h:=by simpa [Header.d] using early
  have uc':u.b+1<h:=by simpa [Header.c] using uc
  have ok:ap (nodeM u h b).1 (nodeM ⟨h,b⟩ z n).1 3 = some (nodeM u z n).1:=by
    simp [ap,nodeM,Header.c,fromEnd,optMap,apEntry,show ¬h=0 by omega,show ¬b=0 by omega,
      uh,ub,uc,uc',ud,hb,show ¬b<h by omega,show ¬h<h by omega,show b+1 ≤ b+1 by omega,
      show ¬b+1<h by omega,show ¬b+1<b by omega]
    simp [show ¬b+1<u.h by omega,show ¬b+1<u.b by omega,show ¬b<u.b by omega,
      show ¬b+2<u.h by omega,show ¬b+2<u.b by omega,show ¬b+2 ≤ u.b by omega,
      show h ≤ b by omega,List.idxOf_cons,hb.ne, hb.ne',show n+(b+1)-b=n+1 by omega,show n+(b+1+1)-(b+1)=n+1 by omega]
  apply even_alias v st (t:=nodeM ⟨h,b⟩ z n) (i:=b)
     (by simp [cutLo,nodeM,Header.c,fromEnd])
     (by simp [cutHi,nodeM,Header.c,fromEnd]) (by omega) (by omega) at' ok rfl
     (by simp [suitable,nodeM])
  rw [nodeM,kind_concat (by omega)]
  simp [Header.c,show h≠0 by omega]

theorem face_alias {u:Header} {h b z w n:ℕ}
    (early:u.d<h) (hb:h<b) (bz:b+2<z) (zw:z<w) (wn:w<n)
    (nP:P.length+1=n)
    (at':P[b]? = some (faceM u h b (b+1)))
    (v:Valid (P++[faceM ⟨h,b⟩ z w n])) (st:Stable P) :
    Raw.case (P++[faceM ⟨h,b⟩ z w n])=.M∧
      M (P++[faceM ⟨h,b⟩ z w n]) = some (P++[faceM u z w n]) := by
  have hfit:b<P.length:=(List.getElem?_eq_some_iff.mp at').1
  have row:RowAt (b+1) (faceM u h b (b+1)):=by
    have V:=v.rows b (by simp;omega)
    rw [List.getElem_append_left hfit,(List.getElem?_eq_some_iff.mp at').2] at V
    exact V
  have E:u.h<u.b:=by
    have K:=List.pairwise_iff_getElem.mp row.increasing 0 1 (by simp [faceM]) (by simp [faceM]) (by decide)
    simpa [faceM] using K
  have ub:u.b<h:=by simp [Header.d] at early;omega
  have uc:u.c<h:=by simp [Header.c,Header.d] at early ⊢;omega
  have uh:u.h<h:=E.trans ub
  have ud:u.b+2<h:=by simpa [Header.d] using early
  have uc':u.b+1<h:=by simpa [Header.c] using uc
  have ok:ap (faceM u h b (b+1)).1 (faceM ⟨h,b⟩ z w n).1 4 = some (faceM u z w n).1:=by
    simp [ap,faceM,Header.c,Header.d,fromEnd,optMap,apEntry,show ¬h=0 by omega,show ¬b+1=0 by omega,
      uh,ub,uc,uc',ud,early,hb,show ¬b<h by omega,show ¬h<h by omega,
      show ¬b+1<h by omega,show ¬b+1<b by omega,show ¬b+2<h by omega,
      show ¬b+2<b+1 by omega]
    simp [show ¬b+1<u.h by omega,show ¬b+1<u.b by omega,show ¬b<u.b by omega,
      show ¬b+2<u.h by omega,show ¬b+2<u.b by omega,show ¬b+2 ≤ u.b by omega,
      show h ≤ b by omega,List.idxOf_cons,hb.ne, hb.ne',show n+(b+1)-b=n+1 by omega,show n+(b+1+1)-(b+1)=n+1 by omega]
  apply even_alias v st (t:=faceM ⟨h,b⟩ z w n) (i:=b+1)
    (by simp [cutLo,faceM,Header.c,Header.d,fromEnd])
    (by simp [cutHi,faceM,Header.c,Header.d,fromEnd]) (by omega) (by omega)
    (by simpa using at') ok rfl (by simp [suitable,faceM])
  rw [faceM,kind_concat (by omega)]
  simp

#print axioms even_alias
#print axioms Ladder.mono
#print axioms node_alias
#print axioms face_alias
end LogicUnity.CrossRepo.DotRankWidthFiveReplay
