import Frontier

/-! A change of rank on the physical line. The unaffordable side of a
matched pair can be used even when it has the larger physical address.
Every active comparison at the new rank has an actual previous source. -/
namespace Row314

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def Valid (b : ℕ) := 0 < b ∧ b%9=1
def Q (P : ℕ → Prop) (b : ℕ) := P b ↔ P (9*b-1)
def Below (W : ℕ → ℕ) (P : ℕ → Prop) (b : ℕ) :=
  ∀ c, 0<c → c%9=1 → W c < W b → Q P c
def Active (W : ℕ → ℕ) (b : ℕ) :=
  Valid b ∧ ∃ P : ℕ → Prop, Inv P ∧ Below W P b ∧ ¬ Q P b

theorem Match.same {P : ℕ → Prop} (inv : Inv P) {a b : ℕ} (h : Match a b) :
    Q P a ↔ Q P b := by
  rcases h with ⟨p,q⟩|⟨p,q⟩
  · exact iff_congr (equal inv p) (equal inv q)
  · exact (iff_congr (equal inv p) (equal inv q)).trans iff_comm

def lane : Link :=
  ⟨⟨1594570459248377103657415396188907553853000475096,
    7398852038987696023406154465626182787008158498816⟩,
   ⟨18774085094880199475434566970977165714935,
    87112285931760246646623899502532662132736⟩,
   false,32,12,156,136⟩

theorem lane_ok : lane.good := by decide +kernel

def low (t : ℕ) := B (lane.lo.atN t)
def high (t : ℕ) := B (lane.hi.atN t)
def scale := 134217728

theorem hard (n : ℕ) :
    2^136 ∣ X n + 1 ↔ ∃ t, n = lane.lo.atN t := by
  have e : (2:ℕ)^136 = 87112285931760246646623899502532662132736 := by decide +kernel
  rw [e]
  unfold X lane F.atN
  dsimp
  constructor
  · rintro ⟨w,hw⟩
    let M : ℕ := 87112285931760246646623899502532662132736
    let a : ℕ := 36388620379562706291141680724982144391371
    let r : ℕ := 18774085094880199475434566970977165714935
    have id : n + M*(8222*n+212) = r + M*(a*w) := by
      calc
        _ = r + a*(506+19683*n+1) := by unfold M r a; ring
        _ = _ := by rw [hw]; unfold M; ring
    have md := congrArg (fun x => x%M) id
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (show r<M by decide +kernel)] at md
    refine ⟨n/M,?_⟩
    have eq := Nat.mod_add_div n M
    rw [md] at eq
    exact eq.symm
  · rintro ⟨t,rfl⟩
    exact ⟨4242+19683*t,by ring⟩


theorem move_index (t : ℕ) :
    lane.hi.atN t = 2187736 + 84934656 * lane.lo.atN t := by
  unfold F.atN lane
  dsimp
  omega

theorem link (t : ℕ) : Match (high t) (low t) := (Link.sound lane_ok t).2.1

theorem sizes (t : ℕ) : low t < high t ∧ high t ≤ scale * low t := by
  unfold low high scale B
  rw [move_index]
  omega

theorem valid (n : ℕ) : Valid (B n) := by unfold Valid B; omega

theorem disjoint (s t : ℕ) : high s ≠ low t := by
  unfold high low B lane F.atN
  dsimp
  omega

theorem low_inj : Function.Injective low := by
  intro s t h
  unfold low B F.atN lane at h
  dsimp at h
  omega

theorem high_inj : Function.Injective high := by
  intro s t h
  unfold high B F.atN lane at h
  dsimp at h
  omega

def On (b : ℕ) := ∃ t, b=low t
def Image (b : ℕ) := ∃ t, b=high t

noncomputable def push (b : ℕ) : ℕ := by
  classical
  exact if h : On b then high (Classical.choose h) else b

noncomputable def pull (b : ℕ) : ℕ := by
  classical
  exact if h : Image b then low (Classical.choose h) else b

theorem push_low (t : ℕ) : push (low t) = high t := by
  have h : On (low t) := ⟨t,rfl⟩
  rw [push,dif_pos h,low_inj (Classical.choose_spec h).symm]

theorem pull_high (t : ℕ) : pull (high t) = low t := by
  have h : Image (high t) := ⟨t,rfl⟩
  rw [pull,dif_pos h,high_inj (Classical.choose_spec h).symm]

theorem off (t : ℕ) : ¬ On (high t) := by
  rintro ⟨u,h⟩
  exact disjoint _ _ h

theorem stays (b : ℕ) : ¬ On (push b) := by
  by_cases h : On b
  · obtain ⟨t,rfl⟩ := h
    rw [push_low]
    exact off _
  · rwa [push,dif_neg h]

theorem move {b : ℕ} (v : Valid b) :
    Valid (push b) ∧ push b ≤ scale*b ∧ ∀ P, Inv P → (Q P (push b) ↔ Q P b) := by
  by_cases h : On b
  · obtain ⟨t,rfl⟩ := h
    rw [push_low]
    exact ⟨valid _,(sizes t).2,fun _ inv => (link t).same inv⟩
  · rw [push,dif_neg h]
    exact ⟨v,by unfold scale; omega,fun _ _ => Iff.rfl⟩

noncomputable def price (W : ℕ → ℕ) (b : ℕ) := by
  classical
  exact if On b then scale * W b + 1 else scale * min (W b) (W (pull b))

variable {P : ℕ → Prop} {W : ℕ → ℕ} {b d : ℕ}

theorem ceiling (W : ℕ → ℕ) (b : ℕ) : price W b ≤ scale * W b + 1 := by
  rw [price]
  split <;> unfold scale <;> omega

theorem offer (W : ℕ → ℕ) (b : ℕ) : price W (push b) ≤ scale * W b := by
  by_cases h : On b
  · obtain ⟨t,rfl⟩ := h
    rw [push_low, price, if_neg (off _), pull_high]
    exact Nat.mul_le_mul_left _ (min_le_right _ _)
  · rw [push,dif_neg h,price,if_neg h]
    exact Nat.mul_le_mul_left _ (min_le_left _ _)

theorem direct (W : ℕ → ℕ) (t : ℕ) : price W (high t) < price W (low t) := by
  have r := offer W (low t)
  rw [push_low] at r
  change price W (high t) < _
  conv_rhs => rw [price,if_pos (show On (low t) from ⟨t,rfl⟩)]
  exact Nat.lt_succ_of_le r

theorem pay (inv : Inv P) (t : ℕ) (below : Below (price W) P (low t)) :
    Q P (low t) :=
  ((link t).same inv).mp (below _ (valid _).1 (valid _).2 (direct W t))

theorem no_low (W : ℕ → ℕ) (t : ℕ) : ¬ Active (price W) (low t) := by
  rintro ⟨_,P,i,l,bad⟩
  exact bad (pay i t l)

theorem origin (W : ℕ → ℕ) {d : ℕ} (v : Valid d) (h : ¬ On d) :
    ∃ b, Valid b ∧ push b=d ∧ price W d=scale*W b := by
  rw [price,if_neg h]
  by_cases le : W d ≤ W (pull d)
  · exact ⟨d,v,by rw [push,dif_neg h],by rw [min_eq_left le]⟩
  have p : Image d := by
    by_contra n
    rw [pull,dif_neg n] at le
    exact le le_rfl
  obtain ⟨t,rfl⟩ := p
  exact ⟨low t,valid _,push_low _,by rw [min_eq_right (le_of_not_ge le),pull_high]⟩

theorem to_old (l : Below (price W) P d) (e : price W d = scale*W b) :
    Below W P b := by
  intro c p q lt
  have z := ceiling W c
  exact l c p q (by unfold scale at *; omega)

theorem to_new (inv : Inv P) (l : Below W P b) (e : price W d ≤ scale*W b) :
    Below (price W) P d := by
  intro c p q lt
  by_cases h : On c
  · rw [price,if_pos h] at lt
    exact l c p q (by unfold scale at *; omega)
  obtain ⟨x,v,rfl,g⟩ := origin W ⟨p,q⟩ h
  exact ((move v).2.2 P inv).mpr (l x v.1 v.2 (by unfold scale at *; omega))

theorem lift (a : Active W b) :
    Active (price W) (push b) ∧ price W (push b) = scale*W b := by
  obtain ⟨v,P,inv,l,bad⟩ := a
  obtain ⟨ok,_,e⟩ := move v
  have z := offer W b
  have u : ¬ Q P (push b) := fun h => bad ((e P inv).mp h)
  refine ⟨⟨ok,P,inv,to_new inv l z,u⟩,?_⟩
  obtain ⟨x,q,f,g⟩ := origin W ok (stays b)
  have out : ¬W x < W b := by
    intro lt
    apply u
    rw [← f]
    exact ((move q).2.2 P inv).mpr (l x q.1 q.2 lt)
  unfold scale at *
  omega

theorem active_iff :
    Active (price W) d ↔ ∃ b, Active W b ∧ push b=d := by
  constructor
  · rintro ⟨v,P,inv,l,bad⟩
    have h : ¬On d := by
      rintro ⟨t,rfl⟩
      exact bad (pay inv t l)
    obtain ⟨b,q,rfl,e⟩ := origin W v h
    exact ⟨b,⟨q,P,inv,to_old l e,fun a => bad (((move q).2.2 P inv).mpr a)⟩,rfl⟩
  · rintro ⟨b,a,rfl⟩
    exact (lift a).1

theorem floor_price (floor : ∀ x, Active W x → x ≤ W x) (a : Active (price W) d) :
    d ≤ price W d := by
  obtain ⟨b,p,rfl⟩ := active_iff.mp a
  rw [(lift p).2]
  exact (move p.1).2.1.trans (Nat.mul_le_mul_left _ (floor b p))

#print axioms hard
#print axioms pay
#print axioms no_low
#print axioms active_iff
#print axioms floor_price
end Row314
