import LogicUnity.CrossRepo.WideNativeArchiveWord

/-! The next native fan moves its third fixed address.
It is not generally adjacent to the second address after
an archive has been copied. Keep that address explicit. -/
namespace LogicUnity.CrossRepo.WideNativeThirdPort

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideNativeColdCopy WideNativeCompanionScope WideNativeArchiveWord
open LogicUnity.CrossRepo.WideMixedLimit WideWarmExit WideWarmRibbon WideCompletionWord

def at3 (u v w a x : ℕ) : ℕ :=
  if x=0 then u else if x=1 then v else if x=2 then w else a+x-3

def body3 (u v w a n : ℕ) : Pat :=
  ([nodeRow 0 3,nodeRow 0 4]++body n).map (mapRow (at3 u v w a))

def x3 (u v w a c : ℕ) : ℕ → Pat
  | 0 => []
  | d+1 => x3 u v w a c d++[([u,v,w,a,c+d,c+d+1],3)]

def word3 (u v w a n d : ℕ) : Pat := body3 u v w a n++x3 u v w a (a+3*n+4) d

def tape3 (u v w a n : ℕ) : List ℕ→Pat
  | [] => []
  | d::ds => word3 u v w a n d++tape3 u v w (a+width n d) n ds

theorem body3_eq (u v a n : ℕ) : body3 u v (v+1) a n=bodyAt u v a n := rfl

theorem x3_eq (u v a c d : ℕ) : x3 u v (v+1) a c d=xRows u v a c d := by
  induction d with
  | zero => rfl
  | succ n ih => rw [x3,xRows,ih]; rfl

theorem tape3_eq (u v a n : ℕ) : ∀ z,tape3 u v (v+1) a n z=words u v a n z
  | [] => rfl
  | d::ds => by rw [tape3,words,word3,WideNativeArchiveWord.word,body3_eq,x3_eq,tape3_eq]

theorem at3_map {f : ℕ→ℕ} {u v w a u' v' w' a' x : ℕ}
    (fu : f u=u') (fv : f v=v') (fw : f w=w') (aff : ∀ i,f (a+i)=a'+i) :
    f (at3 u v w a x)=at3 u' v' w' a' x := by
  unfold at3
  split_ifs with z o t
  · exact fu
  · exact fv
  · exact fw
  · have lo : 3≤x := by omega
    have e : a+x-3=a+(x-3) := by omega
    have e' : a'+x-3=a'+(x-3) := by omega
    rw [e,e',aff]

theorem body3_map {f : ℕ→ℕ} {u v w a u' v' w' a' n : ℕ}
    (fu : f u=u') (fv : f v=v') (fw : f w=w') (aff : ∀ i,f (a+i)=a'+i) :
    (body3 u v w a n).map (mapRow f)=body3 u' v' w' a' n := by
  unfold body3
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,mapRow,List.map_map]
  congr 1
  exact List.map_congr_left (fun x _=>at3_map fu fv fw aff)

theorem x3_map {f : ℕ→ℕ} {u v w a c u' v' w' a' c' d : ℕ}
    (fu : f u=u') (fv : f v=v') (fw : f w=w') (fa : f a=a')
    (aff : ∀ i,f (c+i)=c'+i) :
    (x3 u v w a c d).map (mapRow f)=x3 u' v' w' a' c' d := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [x3,x3,List.map_append,ih]
    have last : f (c+n+1)=c'+n+1 := by
      simpa only [Nat.add_assoc] using aff (n+1)
    simp only [List.map_cons,List.map_nil,mapRow,fu,fv,fw,fa,aff n,last]

theorem word3_map {f : ℕ→ℕ} {u v w a u' v' w' a' n d : ℕ}
    (fu : f u=u') (fv : f v=v') (fw : f w=w') (aff : ∀ i,f (a+i)=a'+i) :
    (word3 u v w a n d).map (mapRow f)=word3 u' v' w' a' n d := by
  have fa : f a=a' := by simpa only [Nat.add_zero] using aff 0
  unfold word3
  rw [List.map_append,body3_map fu fv fw aff,x3_map fu fv fw fa]
  intro i
  simpa only [Nat.add_assoc] using aff (3*n+4+i)

theorem tape3_map {f : ℕ→ℕ} {u v w a u' v' w' a' n : ℕ}
    (fu : f u=u') (fv : f v=v') (fw : f w=w') :
    ∀ z,(∀ i,f (a+i)=a'+i) → (tape3 u v w a n z).map (mapRow f)=tape3 u' v' w' a' n z := by
  intro z
  induction z generalizing a a' with
  | nil => intro _; rfl
  | cons d ds ih =>
    intro aff
    rw [tape3,tape3,List.map_append,word3_map fu fv fw aff,ih]
    intro i
    simpa only [Nat.add_assoc] using aff (width n d+i)

theorem tape3_shift {u v w a n : ℕ} (uv : u<v) (vw : v<w) (wa : w≤a)
    (d : ℕ) (z : List ℕ) :
    (tape3 u v w a n z).map (mapRow (sh w d))=tape3 u v (w+d) (a+d) n z := by
  have ueq : sh w d u=u := if_pos (by omega)
  have veq : sh w d v=v := if_pos vw
  have weq : sh w d w=w+d := if_neg (Nat.lt_irrefl _)
  refine tape3_map ueq veq weq z ?_
  intro i
  simp [sh,show ¬a+i<w by omega]
  omega

theorem body3_length (u v w a n : ℕ) : (body3 u v w a n).length=3*n+4 := by
  simp [body3,body,repeatWord_length]

theorem x3_length (u v w a c d : ℕ) : (x3 u v w a c d).length=d := by
  induction d with
  | zero => rfl
  | succ n ih => simp [x3,ih]

theorem tape3_length (u v w a n : ℕ) :
    ∀ z,(tape3 u v w a n z).length=span n z
  | [] => rfl
  | d::ds => by simp [tape3,word3,body3_length,x3_length,span,width,tape3_length,Nat.add_assoc]

theorem tape3_append (u v w a n : ℕ) (x y : List ℕ) :
    tape3 u v w a n (x++y)=tape3 u v w a n x++tape3 u v w (a+span n x) n y := by
  induction x generalizing a with
  | nil => simp [tape3,span]
  | cons d ds ih => simp [tape3,span,ih,List.append_assoc,Nat.add_assoc]

theorem body3_entries {u v w a n : ℕ} (uv : u<v) (vw : v<w) (wa : w<a) :
    ∀ r∈body3 u v w a n,∀ x∈r.1,x≤a+3*n+4 := by
  intro r hr x hx
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have bound : y≤7+3*n := by
    simp only [body,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with (rfl|rfl)|(old|rfl|rfl)
    · simp [nodeRow] at hy; omega
    · simp [nodeRow] at hy; omega
    · exact (repeatWord_bound n s old y hy).trans (by omega)
    · simp [nodeRow] at hy; omega
    · simp at hy; omega
  unfold at3
  split_ifs <;> omega

theorem x3_entries {u v w a c : ℕ} (uv : u<v) (vw : v<w) (wa : w<a) (ac : a<c) :
    ∀ d,∀ r∈x3 u v w a c d,∀ x∈r.1,x≤c+d
  | 0 => by simp [x3]
  | d+1 => by
    intro r hr x hx
    rw [x3] at hr
    rcases List.mem_append.mp hr with old|last
    · exact (x3_entries uv vw wa ac d r old x hx).trans (by omega)
    · obtain rfl := List.mem_singleton.mp last
      simp at hx
      omega

theorem tape3_entries {u v w a n : ℕ} (uv : u<v) (vw : v<w) (wa : w<a) :
    ∀ z,∀ r∈tape3 u v w a n z,∀ x∈r.1,x≤a+span n z := by
  intro z
  induction z generalizing a with
  | nil => simp [tape3]
  | cons d ds ih =>
    intro r hr x hx
    simp only [tape3,word3,List.mem_append] at hr
    rcases hr with (body|words)|later
    · have h := body3_entries uv vw wa r body x hx
      unfold span width
      omega
    · have h := x3_entries uv vw wa (show a<a+3*n+4 by omega) d r words x hx
      unfold span width
      omega
    · have h := ih (a:=a+width n d) (by omega) r later x hx
      unfold span
      omega

theorem body3_roots (u v w a n : ℕ) :
    ∀ r∈body3 u v w a n,suitable r.1=true → ∃ j l : ℕ,r=([u,v,w,j,l],2) := by
  intro r hr fit
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  have old : suitable s.1=true := by simpa [mapRow,suitable] using fit
  simp only [body,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with (rfl|rfl)|(band|rfl|rfl)
  · exact ⟨a,a+1,by simp [nodeRow,mapRow,at3]⟩
  · exact ⟨a+1,a+2,by simp [nodeRow,mapRow,at3]⟩
  · rw [repeatWord_even n s band] at old
    cases old
  · simp [nodeRow,suitable] at old
  · simp [suitable] at old

theorem x3_even (u v w a c : ℕ) :
    ∀ d,∀ r∈x3 u v w a c d,suitable r.1=false
  | 0 => by simp [x3]
  | d+1 => by
    intro r hr
    rw [x3] at hr
    rcases List.mem_append.mp hr with old|last
    · exact x3_even _ _ _ _ _ d r old
    · obtain rfl := List.mem_singleton.mp last
      simp [suitable]

theorem tape3_roots (u v w a n : ℕ) :
    ∀ z,∀ r∈tape3 u v w a n z,suitable r.1=true → ∃ j l : ℕ,r=([u,v,w,j,l],2) := by
  intro z
  induction z generalizing a with
  | nil => simp [tape3]
  | cons d ds ih =>
    intro r hr fit
    simp only [tape3,word3,List.mem_append] at hr
    rcases hr with (body|x)|later
    · exact body3_roots _ _ _ _ _ r body fit
    · rw [x3_even _ _ _ _ _ _ r x] at fit
      cases fit
    · exact ih _ r later fit

end LogicUnity.CrossRepo.WideNativeThirdPort

#print axioms LogicUnity.CrossRepo.WideNativeThirdPort.tape3_shift
