import LogicUnity.CrossRepo.RawCompletionLocality

/-! Predecessor transport preserves the whole completion
chain, not merely its emptiness. The source and target
numeric fuels may differ; both suffice because each
predecessor really moves to an earlier address. -/
namespace LogicUnity.CrossRepo.RawCompletionTransport

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed RawStableCopy RawCompletionLocality

theorem chain_transport {P Q : Pat} (v : Valid P) (f : ℕ→ℕ) (inc : StrictMono f)
    (commute : ∀ x,0<x→x≤P.length→predecessor Q (f x)=f (predecessor P x))
    (l : ℕ) :
    ∀ x,x≤P.length→∀ n m,x≤n→f x≤m→
      (chainXs P l n x).map f=chainXs Q (f l) m (f x) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x use =>
    intro fit n m a b
    by_cases active : l<x
    · have tActive : f l<f x := inc active
      have p := predecessor_lt v (by omega : 0<x) fit
      have e := commute x (by omega) fit
      have hN : n≠0 := by omega
      have hM : m≠0 := by omega
      obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
      obtain ⟨M,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM
      simp only [chainXs,if_pos active,if_pos tActive,List.map_cons]
      change f x::(chainXs P l N (predecessor P x)).map f=
        f x::chainXs Q (f l) M (predecessor Q (f x))
      rw [e,use _ p (p.le.trans fit) N M (by omega) (by have z := inc p; omega)]
    · have tStop : ¬f l<f x := not_lt.mpr (inc.monotone (not_lt.mp active))
      cases n <;> cases m <;> simp [chainXs,active,tStop]

theorem inserted_transport {P Q : Pat} (v : Valid P) (f : ℕ→ℕ) (inc : StrictMono f)
    (commute : ∀ x,0<x→x≤P.length→predecessor Q (f x)=f (predecessor P x))
    {l h : ℕ} (fit : h≤P.length) :
    (inserted P l h).map f=inserted Q (f l) (f h) := by
  unfold inserted
  rw [List.map_dropLast,List.map_drop,chain_transport v f inc commute l h fit h (f h) le_rfl le_rfl]

theorem copied_insertions {U B X : Pat} (v : Valid (U++B)) (keep : U<+:X)
    {l h : ℕ} (bound : h≤(U++B).length) :
    let f := sh (U.length+1) (X.length-U.length)
    ((inserted (U++B) l h).map f)=inserted (X++B.map (mapRow f)) (f l) (f h) := by
  intro f
  have mono : StrictMono f := shift_mono .. 
  exact inserted_transport v f mono
    (fun x a b=>by simpa only [List.append_nil] using predecessor_after_copy (D:=[]) v keep a b) bound

theorem spliced_insertions {P : Pat} (v : Valid P) {i : ℕ} (h : i<P.length)
    (awake : suitable P[i].1=true) {S : Row} (live : S≠[])
    (ord : RawOrderedCopy.Increasing S)
    (fits : ∀ x∈S,gapLo P[i]<x ∧ x<gapHi P[i]) {l u : ℕ} (bound : u≤P.length) :
    let f := sh (i+2) S.length
    (inserted P l u).map f=inserted (splice P i P[i] S) (f l) (f u) :=
  inserted_transport v _ (shift_mono ..) (predecessor_splice v h awake live ord fits) bound

end LogicUnity.CrossRepo.RawCompletionTransport

#print axioms LogicUnity.CrossRepo.RawCompletionTransport.inserted_transport
