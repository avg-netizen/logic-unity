import LogicUnity.Lanes.AstraA7.RepeatMap
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

/-- The first pointer is the only one allowed to address the external
name h. In every later row, only a high head may refer to it. -/
def Tall (h b : ℕ) (r : R) := 4≤r.1.length ∧ ∀ x∈r.1,x=h ∨ b≤x

def Inside (h b : ℕ) (r : R) := Tall h b r ∨
  ∃ p i j,b≤p ∧ b≤ i ∧ b≤j ∧ r=([0,1,2,p,i,j],3)

def Zone (h b : ℕ) (x : ℕ) := x≤2 ∨ x=h ∨ b≤x

def Enclosed (h b : ℕ) (D : Pat) :=
  ∃ B,D=[pt h b]++B ∧ ∀ r∈B,Inside h b r

theorem Tall.map (z : Tall h b r) (m : ∀ x∈r.1,f x=h ∨ b≤f x) :
    Tall h b (mapRow f r) := by
  refine ⟨by simpa [mapRow] using z.1,fun y e=>?_⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp e
  exact m _ hx

theorem Tall.bounds (z : Tall h b r) (u : RowAt i r) (hb : h<b) :
    h≤hd r ∧ hd r<cutLo r ∧ b≤cutLo r ∧ (suitable r.1=true → b≤gapLo r) := by
  have l := z.1
  have d := u.step
  unfold StepAllowed at d
  have a := z.2 _ (head_mem u)
  have aux (j : ℕ) (p : 0<j) (q : j<r.1.length) :
      hd r<r.1.getD j 0 ∧ b≤r.1.getD j 0 := by
    have c := List.pairwise_iff_getElem.mp u.increasing 0 j (by omega) q p
    have y := z.2 _ (List.getElem_mem q)
    rw [hd,head_getD,List.getD_eq_getElem _ _ (by omega)] at a ⊢
    rw [List.getD_eq_getElem _ _ q]
    omega
  have w := aux (r.1.length-(r.2+2)) (by omega) (by omega)
  refine ⟨by omega,w.1,w.2,fun su=>?_⟩
  have := suitable_size u su
  exact (aux _ (by omega : 0<r.2-1) (by omega)).2

theorem Inside.zone (z : Inside h b r) : ∀ x∈r.1,Zone h b x := by
  rcases z with t|⟨p,i,j,_,_,_,rfl⟩
  · exact fun x e=>Or.inr (t.2 x e)
  simp [Zone];omega

theorem Enclosed.zone (z : Enclosed h b D) : OnRows (Zone h b) D := by
  obtain ⟨B,rfl,k⟩ := z
  intro r hr
  rcases List.mem_append.mp hr with e|e
  · obtain rfl := List.mem_singleton.mp e
    simp [pt,Zone]
  exact (k _ e).zone

theorem Inside.move (z : Inside h b r)
    (lo : ∀ x,x≤2 → f x=x) (mid : f h=h ∨ b≤f h)
    (up : ∀ x,b≤x → b≤f x) : Inside h b (mapRow f r) := by
  rcases z with t|⟨p,i,j,a,d,e,rfl⟩
  · left
    apply t.map
    intro x hx
    rcases t.2 _ hx with rfl|a
    · exact mid
    exact .inr (up _ a)
  exact .inr ⟨_,_,_,up _ a,up _ d,up _ e,by simp [mapRow,lo]⟩

theorem Inside.applyRow (z : Inside h b r) (hh : 3<h) (hb : h<b)
    (u : RowAt i t) (tall : Tall h b t) (dm : ∀ x∈r.1,Dom t x) :
    Inside h b (mapRow (act t) r) := by
  obtain ⟨head,_,cut,_⟩ := tall.bounds u hb
  have keep (x) (hx : x∈r.1) (a : x=h ∨ b≤x) : act t x=h ∨ b≤act t x := by
    by_cases g : x<hd t
    · rw [Loose.fix u g];exact a
    exact .inr (cut.trans (act_band u (dm _ hx) (by omega)))
  rcases z with z|⟨p,j,k,a,d,e,rfl⟩
  · exact .inl (z.map fun x hx=>keep x hx (z.2 x hx))
  have up (x) (hx : x∈[0,1,2,p,j,k]) (q : b≤x) : b≤act t x := by
    by_cases g : x<hd t
    · rw [Loose.fix u g];exact q
    exact cut.trans (act_band u (dm _ hx) (by omega))
  exact .inr ⟨_,_,_,up _ (by simp) a,up _ (by simp) d,up _ (by simp) e,
    by simp [mapRow,Loose.fix u (show 0<hd t by omega),Loose.fix u (show 1<hd t by omega),
      Loose.fix u (show 2<hd t by omega)]⟩

theorem inside_copy (z : Enclosed h b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (u : RowAt i t) (tall : Tall h b t) (fit : Fits t (spanRows (U++D) t)) :
    ∀ r∈tr (act t) (spanRows (U++D) t),Inside h b r := by
  obtain ⟨head,lt,cut,_⟩ := tall.bounds u hb
  obtain ⟨B,rfl,k⟩ := z
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  have mem := List.mem_of_mem_take hq
  by_cases g : b<cutLo t
  · rw [←List.append_assoc] at mem
    exact (k _ (tail_drop (H:=U++[pt h b]) (by simp;omega) B mem)).applyRow hh hb u tall (fit.dom _ hq)
  rcases List.mem_append.mp (tail_drop (H:=U) (by omega) _ mem) with e|e
  · obtain rfl := List.mem_singleton.mp e
    have he : hd t=h := by have := tall.2 _ (head_mem u);omega
    have up (x) (hx : x∈(pt h b).1) (l : h≤x) := cut.trans (act_band u (fit.dom _ hq _ hx) (by omega))
    exact .inr ⟨_,_,_,up h (by simp [pt]) le_rfl,up b (by simp [pt]) hb.le,
      up (b+1) (by simp [pt]) (by omega),by simp [pt,mapRow,Loose.fix u (show 0<hd t by omega),
        Loose.fix u (show 1<hd t by omega),Loose.fix u (show 2<hd t by omega)]⟩
  exact (k _ e).applyRow hh hb u tall (fit.dom _ hq)

#print axioms Tall.map
#print axioms Tall.bounds
#print axioms Inside.zone
#print axioms Enclosed.zone
#print axioms Inside.move
#print axioms Inside.applyRow
#print axioms inside_copy
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
