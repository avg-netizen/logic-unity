import LogicUnity.CrossRepo.DotRecoverFullSplitData
namespace LogicUnity.CrossRepo.DotRecoverFullResidualFamily
open Function DotRecoverFullWindowTypes DotRecoverFullAnchorTransport DotRecoverFullAnchorUniform
open DotRecoverFullFamily DotRecoverFullSplitData
variable {ι : Type}

namespace Family
variable (S : Family ι)

theorem sigma_map_inj {T U : ι→Type} (g : ∀ i,T i→U i)
    (G : ∀ i,Injective (g i)) :
    Injective (fun x : Sigma T=>(⟨x.1,g x.1 x.2⟩ : Sigma U)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ E
  have H : i=j := congrArg Sigma.fst E
  subst j
  have F : g i a=g i b := eq_of_heq (Sigma.mk.inj_iff.mp E).2
  exact congrArg (Sigma.mk i) (G i F)

def restrict {J : Type} (f : J→ι) (F : Injective f) : Family J where
  n j := S.n (f j)
  w j := S.w (f j)
  priority j := S.priority (f j)
  all j := S.all (f j)
  nodup j := S.nodup (f j)
  lt x y := S.lt ⟨f x.1,x.2⟩ ⟨f y.1,y.2⟩
  irrefl x := S.irrefl _
  trans := S.trans
  total := by
    rintro ⟨i,a⟩ ⟨j,b⟩ N
    apply S.total
    intro E
    have H : i=j := F (congrArg Sigma.fst E)
    subst j
    exact N (congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj_iff.mp E).2))
  within j := S.within (f j)
  equiv := S.equiv

/-- Passing to the equal-primary fiber genuinely produces a new
family of the same abstract kind, with fewer coordinates in
every type and all newly split windows independent. -/
noncomputable def residual (R : ∀ i,Split (S.w i) (S.priority i)) (k : ℕ)
    (K : ∀ i,S.w i (R i).head=k) : Family ι where
  n i := (R i).m
  w i := (R i).newWindow
  priority i := (R i).newPriority
  all i := (R i).newAll
  nodup i := (R i).newNodup
  lt x y := S.lt ⟨x.1,(R x.1).expand 0 x.2⟩ ⟨y.1,(R y.1).expand 0 y.2⟩
  irrefl x := S.irrefl _
  trans := S.trans
  total := by
    intro x y N
    apply S.total
    exact fun E=>N (sigma_map_inj (fun i=>(R i).expand 0) (fun i=>(R i).expand_inj 0) E)
  within i a b := (S.within i _ _).trans ((R i).expand_lex 0 a b)
  equiv := by
    intro i j a b f F
    have H := S.equiv ((R i).expand 0 a) ((R j).expand 0 b)
      (liftFamily k 0 f) (liftFamily_mono k 0 F)
    have A := (R i).expand_move 0 a f F
    have B := (R j).expand_move 0 b f F
    rw [K i] at A
    rw [K j] at B
    simpa only [←A,←B] using H

/-- Every equal-primary fiber has exactly the normalized residual
order, not merely the fiber at a single rational anchor. -/
theorem residual_compare (R : ∀ i,Split (S.w i) (S.priority i)) (k : ℕ)
    (K : ∀ i,S.w i (R i).head=k) (r : ℚ) {i j : ι}
    (a : Tuple (R i).newWindow) (b : Tuple (R j).newWindow) :
    (residual S R k K).lt ⟨i,a⟩ ⟨j,b⟩ ↔
      S.lt ⟨i,(R i).expand r a⟩ ⟨j,(R j).expand r b⟩ := by
  have H := S.equiv ((R i).expand 0 a) ((R j).expand 0 b)
    (translate k r) (translate_mono k r)
  have A := (R i).expand_translate r a
  have B := (R j).expand_translate r b
  rw [K i] at A
  rw [K j] at B
  simpa only [←A,←B,residual] using H

#print axioms restrict
#print axioms residual
#print axioms residual_compare
end Family
end LogicUnity.CrossRepo.DotRecoverFullResidualFamily
