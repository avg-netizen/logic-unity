import LogicUnity.Lanes.AstraA8.HistoryProfileAgreement

/-! Profiles can be carried as predecessor-closed finite archives.
Only recorded addresses must be ordered; no claim about omitted
addresses or equality of the two complete histories is needed. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
variable {Γ : List ℕ} {P Q H K B : Pat} {L : ℕ→Prop} {f : ℕ→ℕ} {lo hi x : ℕ}

structure ArchiveMap (P Q : Pat) (f : ℕ→ℕ) (L : ℕ→Prop) : Prop where
  zero : L 0
  fix : f 0=0
  lt : ∀ {x y}, L x → L y → x<y → f x<f y
  closed : ∀ x, L x → 0<x → x≤P.length → L (predecessor P x)
  edge : ∀ x, L x → 0<x → x≤P.length → predecessor Q (f x)=f (predecessor P x)

/-- Numeric fuels can differ. Compare the full predecessor profiles using
only the address set closed under the recorded predecessor edges. -/
theorem ArchiveMap.chain (m : ArchiveMap P Q f L) (v : Valid P) (x : ℕ)
    (used : L x) (bound : x≤P.length) :
    ∀ n k, x≤n → f x≤k →
      (chainXs P 0 n x).map f=chainXs Q 0 k (f x) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro n k nx kx
    by_cases pos : 0<x
    · have down := predecessor_lt v pos bound
      have foot := m.lt m.zero used pos
      rw [m.fix] at foot
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
      have used' : L (predecessor P x) := m.closed _ used pos bound
      have step := m.lt used' used down
      simp only [chainXs,if_pos pos,if_pos foot,List.map_cons]
      change f x::(chainXs P 0 n (predecessor P x)).map f =
        f x::chainXs Q 0 k (predecessor Q (f x))
      rw [m.edge _ used pos bound,ih _ down used' (down.le.trans bound) n k (by omega) (by omega)]
    have ex : x=0 := by omega
    subst x
    rw [m.fix] at kx ⊢
    cases n <;> cases k <;> simp [chainXs,m.fix]

theorem ArchiveMap.profile (m : ArchiveMap P Q f L) (v : Valid P)
    (used : L x) (bound : x≤P.length) : Profile Q (f x)=(Profile P x).map f := by
  unfold Profile
  rw [List.map_drop,m.chain v _ used bound _ _ le_rfl le_rfl]

theorem ArchiveMap.support (m : ArchiveMap P Q f L) (v : Valid P)
    (used : L x) (bound : x≤P.length) : ∀ y∈Profile P x,L y := by
  have track : ∀ n z, L z → z≤P.length → ∀ y∈chainXs P 0 n z,L y := by
    intro n
    induction n with
    | zero =>
      intro z l _ y h
      have e : y=z := List.mem_singleton.mp h
      exact e.symm ▸ l
    | succ n ih =>
      intro z l bound y h
      by_cases pos : 0<z
      · have down := predecessor_lt v pos bound
        have rooted := m.closed _ l pos bound
        have h' : y∈z::chainXs P 0 n (predecessor P z) := by simpa only [chainXs,if_pos pos,predecessor] using h
        rcases List.mem_cons.mp h' with rfl|tail
        · exact l
        exact ih _ rooted (down.le.trans bound) _ tail
      have h' : y=z := by simpa [chainXs,pos] using h
      exact h'.symm ▸ l
  exact fun y hy=>track _ _ used bound _ (List.mem_of_mem_drop hy)

/-- On an aligned literal append, the only archive assumptions are
against the old histories. New predecessor edges come from row lookup. -/
theorem ArchiveMap.append (old : ArchiveMap H K f L)
    (F : Ren H.length K.length L f) (v : Valid (H++B)) (on : OnRows L B) :
    ArchiveMap (H++B) (K++B.map (mapRow f)) f L := by
  have pred (x : ℕ) (pos : 0<x) (oldx : x≤H.length) :
      predecessor (H++B) x=predecessor H x := by
    symm
    exact RawSpineCompletion.preceding_same
      (RawPersistentPrefix.prefix_take (List.prefix_append H B) le_rfl) pos oldx
  have tgt (x : ℕ) (lx : L x) (pos : 0<x) (oldx : x≤H.length) :
      predecessor (K++B.map (mapRow f)) (f x)=predecessor K (f x) := by
    have newpos := old.lt old.zero lx pos
    rw [old.fix] at newpos
    symm
    exact RawSpineCompletion.preceding_same
      (RawPersistentPrefix.prefix_take (List.prefix_append K _) le_rfl) newpos (F.low lx oldx)
  refine ⟨old.zero,old.fix,old.lt,?_,?_⟩
  · intro x lx pos high
    by_cases oldx : x≤H.length
    · rw [pred _ pos oldx]
      exact old.closed _ lx pos oldx
    exact predecessor_supported v on (by omega) high
  intro x lx pos high
  by_cases oldx : x≤H.length
  · rw [pred _ pos oldx,tgt _ lx pos oldx]
    exact old.edge _ lx pos oldx
  exact mapped_predecessor F (by omega) high

/-- A retained-prefix insertion with the usual tail shift carries
the old predecessor archive without any extra path assumptions. -/
theorem ArchiveMap.shift_prefix (v : Valid H) (p : H<+:K) :
    ArchiveMap H K (sh (H.length+1) (K.length-H.length)) (fun _=>True) := by
  have mono := RawStableCopy.shift_mono (H.length+1) (K.length-H.length)
  refine ⟨trivial,if_pos (by omega),fun _ _ h=>mono h,by intros;trivial,?_⟩
  intro x _ pos fit
  simpa only [List.map_nil,List.append_nil] using
    (RawStableCopy.predecessor_after_copy (P:=H) (B:=[]) (Q:=K) (D:=[])
      (by simpa using v) p pos (by simpa using fit))

def Receipts (P : Pat) (cuts : List ℕ) : List (ℕ×Row) :=
  cuts.map (fun x=>(x,Profile P x))

theorem receipts_persist (v : Valid P) (pre : P<+:Q) (bounds : ∀ x∈Γ,x≤P.length) :
    Receipts Q Γ=Receipts P Γ := by
  unfold Receipts
  apply List.map_congr_left
  intro x mx
  rw [profile_prefix_eq v pre (bounds _ mx)]

#print axioms ArchiveMap.chain
#print axioms ArchiveMap.profile
#print axioms ArchiveMap.append
#print axioms ArchiveMap.support
#print axioms receipts_persist
#print axioms ArchiveMap.shift_prefix
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
