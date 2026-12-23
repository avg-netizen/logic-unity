R='/home/other/storage/projects/palace2/projects/logic-unity'
src=open(R+'/lean/LogicUnity/CrossRepo/RoadCrossRootFastMove.lean').read()
tp=open(R+'/lean/LogicUnity/CrossRepo/RoadCrossRootFastTape.lean').read()
def cut(s,a,b): i=s.index(a); return s[i:s.index(b,i)]
def rep(s,a,b):
    assert a in s,a; return s.replace(a,b)
cs=cut(tp,"theorem copy_step {t","end LogicUnity")
cs=rep(cs,"theorem copy_step","theorem copy_step_at")
cs=rep(cs,"    ∃ Q, copied (tape g (n+1)) = some Q ∧ TrackA.Raw.M (tape g (n+1)) = some Q ∧ Lawful Q := by","    Goes g n (glue g st d (n+1) k) (n+(en-st)) := by")
cs=rep(cs,"  exact ⟨_,c,M_eq H' c,_,_,rfl,H'⟩","  exact ⟨⟨_,c⟩,M_eq H' c,H'⟩")
fs=cut(src,"theorem step_FS","theorem step_F (")
fs=rep(fs,"theorem step_FS","theorem step_FS_at")
fs=rep(fs,"(at1 : ","(hk : (∃ a, g st = N a ∧ k' = N z) ∨ ∃ t a, g st = S t a ∧ k' = S t z)\n    (at1 : ")
fs=rep(fs,"(Kn : Key g en)","(k : g en = K st) (nf : ∀ x, g st ≠ F x)")
fs=rep(fs,"    ∃ Q, copied (tape g (n+1)) = some Q ∧ TrackA.Raw.M (tape g (n+1)) = some Q ∧ Lawful Q := by\n  obtain ⟨st,k,nf⟩ := Kn","    Goes g n (glue g st (n+1-st) (n+1) k') (n+(en-st)) := by")
i=fs.index("  obtain ⟨k',hk⟩"); j=fs.index("  have nk :",i); fs=fs[:i]+fs[j:]
fs=rep(fs,"copy_step n2","copy_step_at n2")
v=cut(src,"theorem step_V","/-! ## The row `K` -/")
v=rep(v,"theorem step_V","theorem step_V_at")
v=rep(v,"(e : g (n+1) = V) :\n    ∃ Q, copied (tape g (n+1)) = some Q ∧ TrackA.Raw.M (tape g (n+1)) = some Q ∧ Lawful Q := by","(e : g (n+1) = V) (e' : g (n-1) = F t) :\n    Goes g n (glue g t (n+1-t) (n+1) (K n)) (n+(n-1-t)) := by")
v=rep(v,"  obtain ⟨n5,t,es,ef⟩ := (law_V e).mp (G (n+1) (by omega) (by omega))","  obtain ⟨n5,t0,es,ef⟩ := (law_V e).mp (G (n+1) (by omega) (by omega))\n  obtain rfl : t = t0 := by\n    rw [show n+1-2 = n-1 by omega,e'] at ef; cases ef; rfl")
v=rep(v,"  generalize zz : n+1-2 = z at *\n  have zn : z+1 = n := by omega\n  subst zn\n","  clear e'\n  generalize zz : n+1-2 = z at *\n  have zn : z+1 = n := by omega\n  subst zn\n  rw [Nat.add_sub_cancel]\n")
v=rep(v,"copy_step (st","copy_step_at (st")
v=v.replace("obtain ⟨t3,tz,⟨y,k,nf⟩,o⟩","obtain ⟨t3,tz,⟨y,k,nf⟩,o⟩")
k=src[src.index("theorem step_K (n2"):src.index("/-! ## Openings -/")]
k=rep(k,"theorem step_K","theorem step_K_at")
k=rep(k,"(e : g (n+1) = K b) :\n    (∃ Q, copied (tape g (n+1)) = some Q) ∧\n      ∃ Q, TrackA.Raw.M (tape g (n+1)) = some Q ∧ Lawful Q := by","(e : g (n+1) = K b) (hF : ∀ a, g b ≠ F a)\n    (hk : (∃ a, g b = N a ∧ k' = N b) ∨ ∃ t a, g b = S t a ∧ k' = S t b) :\n    Goes g n (glue g b (n+1-b) (n+1) k') (n+(n+1-b)) := by")
k=rep(k,"""  by_cases hF : ∃ a, g b = F a
  · obtain ⟨a,f⟩ := hF; exact step_KF n2 G e f
  have hF : ∀ a, g b ≠ F a := fun a f => hF ⟨a,f⟩
""","")
i=k.index("  obtain ⟨k',hk⟩"); j=k.index("  have nk :",i); k=k[:i]+k[j:]
k=rep(k,"  obtain ⟨Q,q1,q2,q3⟩ := copy_step","  exact copy_step_at"); k=rep(k,"  exact ⟨⟨Q,q1⟩,Q,q2,q3⟩\n","")
kf=cut(src,"theorem step_KF","theorem step_K (n2")
kf=rep(kf,"theorem step_KF","theorem step_KF_at")
kf=rep(kf,"    (∃ Q, copied (tape g (n+1)) = some Q) ∧\n      ∃ Q, TrackA.Raw.M (tape g (n+1)) = some Q ∧ Lawful Q := by","    Goes g n (fun i => if i < n+1 then g i else if i = n+1 then S a n else V) (n+2) := by")
kf=rep(kf,"  refine ⟨⟨_,c⟩,?_⟩\n","")
kf=rep(kf,"  refine ⟨tape h (b+2),?_,_,_,rfl,H⟩","  refine ⟨⟨_,c⟩,?_,H⟩")
hd='''import LogicUnity.CrossRepo.RoadCrossRootFastCone

/-!
# CROSS-ROOT: the raw steps on lawful tapes, with their results

The theorems of `RoadCrossRootFastMove` say that a step gives some lawful tape. Here the result is written down; the proofs are those of that module.
* `Goes g n h m`: rule 5 takes the first `n+1` rows of `g` to the first `m` rows of `h`. `step_FS_at`, `step_V_at`, `step_KF_at`, `step_K_at`: the four kinds of transient rows.
* `openH`, `open_at`: one round of rule 4.
* `raw_of_goes`, `raw_open`: these are the raw steps.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F K
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder
open Kd

variable {g h : ℕ → Kd} {k' : Kd} {n m a b d q r s t y z st en x l j : ℕ}

/-- Rule 5 takes the first `n+1` rows of `g` to the first `m` rows of `h`. -/
def Goes (g : ℕ → Kd) (n : ℕ) (h : ℕ → Kd) (m : ℕ) : Prop :=
  (∃ Q, copied (tape g (n+1)) = some Q) ∧ TrackA.Raw.M (tape g (n+1)) = some (tape h m) ∧ Good h (m+1)

'''
tail='''/-! ## Rule 4, one round -/

/-- The shapes after one round of the opening of a row `N a` in place `n+1`. -/
def openH (g : ℕ → Kd) (a n i : ℕ) : Kd := if i < n+1 then g i else (g (i-(n+1-a))).up a (n+1-a)

theorem open_at (G : Good g (n+1)) (W : Wide g a (n+1)) (p : 3 ≤ a) (l : a < n+1) :
    Estep a (tape g n) = some (tape (openH g a n) (n+(n+1-a))) ∧ Good (openH g a n) (n+(n+1-a)+1) := by
  let h : ℕ → Kd := openH g a n
  have C : Round g h a (n+1) (n+1-a) := ⟨p,l,by omega,fun i c => if_pos c,fun i u v => by
    show (if _ then _ else _) = _
    rw [if_neg (by omega),Nat.add_sub_cancel],W⟩
'''
rs=cut(src,"  have split : tape g n = tape g (a-1)","theorem rounds")
tail+="  refine ⟨?_,by simpa [Nat.add_right_comm] using open_good G C⟩\n"+rs
tail+='''
/-! ## The raw step -/

theorem raw_of_goes (n2 : 2 ≤ n) (hd : 3 ≤ (row g (n+1)).1.headD 0) (H : Goes g n h m) : rawStep (tape g (n+1)) 0 = some (tape h m) := by
  obtain ⟨⟨C,c⟩,e,_⟩ := H
  have : Raw.case (tape g (n+1)) = .M := by
    obtain ⟨s,l',re⟩ : ∃ s l, row g (n+1) = (s,l) := ⟨_,_,rfl⟩
    unfold Raw.case
    rw [if_neg (by simp; omega),if_neg (by simp [c]),tape_succ,re,kind_concat (by simp; omega)]
    rw [re] at hd
    have ne : s.take 3 ≠ [0,1,2] := fun e => by
      cases s with
      | nil => cases e
      | cons x xs =>
        rw [List.take_succ_cons] at e
        have := (List.cons.inj e).1
        simp at *; omega
    rw [if_neg (fun h => ne h.1),if_neg (fun h => ne h.1)]
  unfold rawStep; rw [this]; exact e

theorem raw_open (G : Good g (n+1+1)) (e : g (n+1) = N a) (cs : Raw.case (tape g (n+1)) = .limit) :
    rawStep (tape g (n+1)) 0 = some (tape (openH g a n) (n+(n+1-a))) ∧ Good (openH g a n) (n+(n+1-a)+1) := by
  obtain ⟨a3,an,fr⟩ := (law_N e).mp (G (n+1) (by omega) (by omega))
  obtain ⟨p,q⟩ := open_at (G.mono (by omega)) fr.wide a3 an
  refine ⟨?_,q⟩
  unfold rawStep; rw [cs]; dsimp only
  rw [tape_succ,row_N e,E_concat]
  show (Estep a (tape g n)).bind (Eiter a 0) = _
  rw [p]; rfl

/-- A row `N a` makes a limit tape or a tape on which rule 2 applies. -/
theorem case_of_N (n2 : 2 ≤ n) (e : g (n+1) = N a) : Raw.case (tape g (n+1)) = .limit ∨ Raw.case (tape g (n+1)) = .del := by
  unfold Raw.case
  rw [if_neg (by simp; omega)]
  split
  · exact .inr rfl
  · rw [tape_succ,row_N e,kind_concat (by simp; omega),if_pos (by simp)]; exact .inl rfl
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
'''
open('OpsGrowStep.lean','w').write(hd+cs+fs+v+kf+k+tail)
