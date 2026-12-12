import LogicUnity.CrossRepo.WideArchiveWord
import LogicUnity.CrossRepo.WideCoreDeletion

/-! An old lower slice is fixed, the named head is mapped,
and the whole band at the parent is affine. These are the
exact conditions for transporting a core and its packet word. -/
namespace LogicUnity.CrossRepo.WideArchiveMap

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideRenewedWarm WideLimitPair WidePacketWord WideCoreDeletion

structure HeadMap (f : ℕ→ℕ) (u v p u' v' p' : ℕ) : Prop where
  fixed : ∀ x<u,f x=x
  atU : f u=u'
  atV : f v=v'
  atV1 : f (v+1)=v'+1
  atV2 : f (v+2)=v'+2
  band : ∀ i,f (p+i)=p'+i

theorem HeadMap.affine {f : ℕ→ℕ} {u v p u' v' p' : ℕ}
    (H : HeadMap f u v p u' v' p') (b : ℕ) (pb : p≤b) (i : ℕ) :
    f (b+i)=p'+(b-p)+i := by
  have h := H.band (b-p+i)
  rwa [show p+(b-p+i)=b+i by omega,←Nat.add_assoc] at h

theorem shift_map (u v p d : ℕ) (uv : u<v) (vp : v+2<p) :
    HeadMap (sh p d) u v p u v (p+d) := by
  refine ⟨fun x hx=>if_pos (by omega),if_pos (by omega),if_pos (by omega),
     if_pos (by omega),if_pos vp,?_⟩
  intro i
  rw [sh,if_neg (by omega)]
  omega

theorem map_children {f : ℕ→ℕ} {b c b' c' d : ℕ}
    (zero : f 0=0) (one : f 1=1) (two : f 2=2)
    (old : b≠0) (new : b'≠0) (fb : f b=b') (fc : ∀ i,f (c+i)=c'+i) :
    (children b c d).map (mapRow f)=children b' c' d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [children,children,List.map_append,List.map_singleton,ih]
    have own := fc d
    have next : f (c+d+1)=c'+d+1 := by simpa [Nat.add_assoc] using fc (d+1)
    simp [mapRow,nodeRow,old,new,zero,one,two,fb,own,next]

theorem HeadMap.packet {f : ℕ→ℕ} {u v p u' v' p' : ℕ}
    (H : HeadMap f u v p u' v' p') (lo : 3<u) (b k d : ℕ) (pb : p≤b)
    (bpos : 0<b) (newpos : 0<p'+(b-p)) :
    (WidePacketWord.packet u v p k b d).map (mapRow f)=
      WidePacketWord.packet u' v' p' k (p'+(b-p)) d := by
  have fp := H.band 0
  simp only [Nat.add_zero] at fp
  have ar := H.affine b pb
  rw [WidePacketWord.packet,WidePacketWord.packet,List.map_append]
  rw [warmAt_map H.atU H.atV H.atV1 H.atV2 fp (fun i _=>ar i)]
  apply congrArg (fun C : Pat=>warmAt u' v' p' (p'+(b-p)) k++C)
  apply map_children (H.fixed 0 (by omega)) (H.fixed 1 (by omega)) (H.fixed 2 (by omega))
    (by omega) (by omega) (by simpa only [Nat.add_zero] using ar 0)
  intro i
  simpa only [Nat.add_assoc] using ar (3*k+6+i)

theorem HeadMap.rows {f : ℕ→ℕ} {u v p u' v' p' : ℕ}
    (H : HeadMap f u v p u' v' p') (lo : 3<u) (b k : ℕ) (pb : p≤b) (op : 0<p) (np : 0<p')
    (w : List ℕ) :
    (WidePacketWord.rows u v p k b w).map (mapRow f)=
      WidePacketWord.rows u' v' p' k (p'+(b-p)) w := by
  induction w generalizing b with
  | nil => rfl
  | cons d w ih =>
    rw [WidePacketWord.rows,WidePacketWord.rows,List.map_append,H.packet lo b k d pb (by omega) (by omega)]
    rw [ih (b+width k d) (by omega)]
    rw [show p'+(b+width k d-p)=p'+(b-p)+width k d by omega]

theorem HeadMap.core_and_rows {f : ℕ→ℕ} {u v p u' v' p' : ℕ}
    (H : HeadMap f u v p u' v' p') (lo : 3<u) (a b k : ℕ) (ab : a<b) (bu : b<u)
    (op : 0<p) (np : 0<p') (w : List ℕ) :
    ([core a b u v p]++WidePacketWord.rows u v p k (p+1) w).map (mapRow f)=
      [core a b u' v' p']++WidePacketWord.rows u' v' p' k (p'+1) w := by
  have f0 : f p=p' := by simpa only [Nat.add_zero] using H.band 0
  rw [List.map_append,List.map_singleton,core_rehead f a b u v p u' v' p' H.fixed
    lo ab bu H.atU H.atV H.atV1 H.atV2 f0 (H.band 1),
    H.rows lo (p+1) k (by omega) op np]
  rw [show p+1-p=1 by omega]

end LogicUnity.CrossRepo.WideArchiveMap

#print axioms LogicUnity.CrossRepo.WideArchiveMap.HeadMap.rows
#print axioms LogicUnity.CrossRepo.WideArchiveMap.HeadMap.core_and_rows
