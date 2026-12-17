import LogicUnity.CrossRepo.ReflectionDiagramUnmaskedOverlap
import LogicUnity.CrossRepo.ReflectionDiagramOrbit
import LogicUnity.CrossRepo.ReflectionCriticalClip
import LogicUnity.CrossRepo.ReflectionDiagramSuitableCore

namespace LogicUnity.CrossRepo.CriticalOrbitRowProfiles
open ReflectionCertificates.DiagramRecursion
open Ordinal Order
open LogicUnity.TrackA.Raw RawBLPWellFormed RawMacroLeaves

abbrev O := Ordinal.{0}

def pin (xs : List O) (i : ℕ) : O := xs[i]?.getD 0

theorem get_pin (xs : List O) {i : ℕ} (h : i < xs.length) :
    xs[i]? = some (pin xs i) := by simp [pin,List.getElem?_eq_getElem h]

theorem pin_lt {xs : List O} (ord : xs.Pairwise (· < ·)) {i j : ℕ}
    (ij : i<j) (jlen : j<xs.length) : pin xs i < pin xs j := by
  have ilen := ij.trans jlen
  simpa [pin,List.getElem?_eq_getElem ilen,List.getElem?_eq_getElem jlen] using
    List.pairwise_iff_getElem.mp ord i j ilen jlen ij

theorem pin_add_le {xs : List O} (ord : xs.Pairwise (· < ·)) (i r : ℕ)
    (within : i+r<xs.length) : pin xs i + (r : O) ≤ pin xs (i+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
      simp only [Nat.cast_succ,←add_assoc]
      apply (add_le_add_left (ih (by omega)) 1).trans
      exact add_one_le_iff.mpr (pin_lt ord (by omega) within)

structure Profile (k r : ℕ) (a : ℕ → O) : Prop where
  inc : ∀ i<k, a i < a (i+1)
  chart : ∃ (e c : O) (f : Map Fact e c true), a (k-1)+(r : O) ≤ e ∧
    (∀ x : Point e, x.val < a 0 → (f.fn x).val = x.val) ∧
    ∀ i, i<k → ∀ h : a i ≤ e, (f.fn ⟨a i,h⟩).val = a (i+1)

theorem Profile.mono {k r : ℕ} {a : ℕ → O} (P : Profile k r a)
    {i j : ℕ} (ij : i≤j) (jk : j≤k) : a i≤a j := by
  induction j,ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (ih (by omega)).trans (P.inc _ (by omega)).le

theorem Profile.lt {k r : ℕ} {a : ℕ → O} (P : Profile k r a)
    {i j : ℕ} (ij : i<j) (jk : j≤k) : a i<a j :=
  (P.mono (show i≤j-1 by omega) (by omega)).trans_lt
    (by simpa [Nat.sub_add_cancel (show 1≤j by omega)] using P.inc (j-1) (by omega))

theorem profile_of_row {xs : List O} {k l r : ℕ}
    (fact : Fact xs l) (high : 2≤l) (kpos : 0<k) (size : xs.length = k*l+r+1) :
    Profile k r (fun i => pin xs (i*l)) := by
  have nonempty : 0<xs.length := by omega
  let c := xs.getLast (List.length_pos_iff.mp nonempty)
  have ends : xs.getLast? = some c := List.getLast?_eq_some_getLast _
  obtain ⟨⟨sorted,_,_⟩,_,a,e,head,cut,_,f,pm⟩ := (fact_iff_candidate ends).mp fact
  have key : (k-1)*l+l=k*l := by
    calc (k-1)*l+l = ((k-1)+1)*l := by simp [Nat.add_mul]
         _ = _ := by rw [Nat.sub_add_cancel (by omega)]
  have cutIndex : xs.length-1-l = (k-1)*l+r := by omega
  have headval : a = pin xs 0 := Option.some.inj
    (head.symm.trans (List.head?_eq_getElem?.trans (get_pin xs nonempty)))
  have capval : e = pin xs ((k-1)*l+r) := by
    rw [cutIndex] at cut
    exact Option.some.inj (cut.symm.trans (get_pin xs (by
      omega)))
  have mode : (l != 1) = true := bne_iff_ne.mpr (by omega)
  revert f pm
  rw [mode]
  intro f pm
  have leProd (i : ℕ) (h : i≤k) : i*l ≤ k*l := Nat.mul_le_mul_right _ h
  refine ⟨fun i hi => pin_lt sorted (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    (by have := leProd (i+1) (by omega); omega),e,c,f,?_ ,?_ ,?_⟩
  · rw [capval]
    exact pin_add_le sorted _ _ (by
      omega)
  · intro x hx
    exact pm.fixed x (by simpa [headval] using hx)
  · intro i hi h
    have e1 : i*l<xs.length := by have := leProd i hi.le; omega
    have e2 : (i+1)*l<xs.length := by have := leProd (i+1) (by omega); omega
    exact pm.row (i*l) ⟨pin xs (i*l),h⟩ (pin xs ((i+1)*l))
      (get_pin xs e1) (by rw [←show (i+1)*l=i*l+l by simp [Nat.add_mul]]; exact get_pin xs e2)

theorem map_add_nat {e c : O} (f : Map Fact e c true) (a : O) (n : ℕ)
    (h : a+(n : O)≤e) :
    (f.fn ⟨a+(n : O),h⟩).val = (f.fn ⟨a,(show a≤a+(n : O) from le_self_add).trans h⟩).val+(n : O) := by
  induction n with
  | zero => simp only [Nat.cast_zero,add_zero] at *
  | succ n ih =>
    have H : (a+(n : O))+1≤e := by simpa [Nat.cast_succ,add_assoc] using h
    have E : a+(n+1 : ℕ)=(a+(n : O))+1 := by simp [Nat.cast_succ,add_assoc]
    have same : (⟨a+(n+1 : ℕ),h⟩ : Point e) = ⟨(a+(n : O))+1,H⟩ := Subtype.ext E
    rw [same,map_succ f H,ih ((lt_add_one _).le.trans H)]
    simp only [Nat.cast_succ,add_assoc]

theorem nat_add_lt_of_limit {a b : O} (h : a<b) (lb : IsSuccLimit b) (n : ℕ) : a+(n : O)<b := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have pre := (isSuccLimit_iff_of_orderBot.mp lb).2
    have lt := isSuccPrelimit_iff_succ_lt.mp pre _ ih
    simpa [succ_eq_add_one,Nat.cast_succ,add_assoc] using lt

theorem Profile.spacing {k r : ℕ} {a : ℕ → O} (P : Profile k r a) (hk : 2≤k) :
    ∀ i<k, ∀ n : ℕ, a i+(n : O)<a (i+1) := by
  obtain ⟨e,c,f,last,fx,move⟩ := P.chart
  have bounds (i : ℕ) (hi : i<k) : a i≤e :=
    (P.mono (show i≤k-1 by omega) (by omega)).trans (le_self_add.trans last)
  intro i
  induction i with
  | zero =>
    intro _ n
    have ae : a 0<e := (P.inc _ (by omega)).trans_le (bounds 1 (by omega))
    have him : (f.fn ⟨a 0,ae.le⟩).val = a 1 := move 0 (by omega) ae.le
    have lim := (CriticalClip.critical_limit ae f fx (him.symm ▸ P.inc 0 (by omega))).2
    exact nat_add_lt_of_limit (P.inc 0 (by omega)) (him ▸ lim) n
  | succ i ih =>
    intro hi n
    have H := ih (by omega) n
    have bd := bounds (i+1) hi
    have step := (Clipping.map_lt f ⟨a i+(n : O),H.le.trans bd⟩ ⟨a (i+1),bd⟩).2 H
    change (f.fn ⟨a i+(n : O),H.le.trans bd⟩).val < (f.fn ⟨a (i+1),bd⟩).val at step
    rwa [map_add_nat,move _ (by omega),move _ hi] at step

def profilePins (a : ℕ → O) (k l r : ℕ) : List O :=
  (List.range (k*l+r+1)).map (fun i => a (i/l)+(i%l : ℕ))

theorem profilePins_get {a : ℕ → O} {k l r i : ℕ} (h : i<k*l+r+1) :
    (profilePins a k l r)[i]? = some (a (i/l)+(i%l : ℕ)) := by
  have h' : i < (profilePins a k l r).length := by simpa [profilePins] using h
  refine List.getElem?_eq_some_iff.mpr ⟨h',?_⟩
  simp [profilePins]

private def castTarget {s t v : O} (g : Map Fact s t true) (h : t=v) : Map Fact s v true := h ▸ g

private theorem castTarget_val {s t v : O} (g : Map Fact s t true) (h : t=v) (x : Point s) :
    ((castTarget g h).fn x).val=(g.fn x).val := by cases h; rfl

theorem row_of_profile {k r : ℕ} {a : ℕ → O} (P : Profile k r a)
    (hk : 2≤k) {l : ℕ} (hl : 2≤l) (hr : r<l) : Fact (profilePins a k l r) l := by
  have lp : 0<l := by omega
  have q (i : ℕ) : i/l*l+i%l=i := by simpa [Nat.mul_comm,add_comm] using Nat.mod_add_div i l
  have mod_lt (i : ℕ) : i%l<l := Nat.mod_lt _ lp
  have qk (i : ℕ) (hi : i<k*l+r+1) : i/l≤k := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul lp).2
    have w : (k+1)*l=k*l+l := by simp [Nat.add_mul]
    change i < (k+1)*l
    rw [w]
    omega
  have qr (j : ℕ) (hj : j<l) (i : ℕ) : (i*l+j)/l=i ∧ (i*l+j)%l=j := by
    rw [Nat.mul_comm i l]
    constructor
    · rw [Nat.mul_add_div lp,Nat.div_eq_of_lt hj,add_zero]
    · rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  let point (i : ℕ) : O := a (i/l)+(i%l : ℕ)
  let last := k*l+r
  let cut := (k-1)*l+r
  have cut_l : cut+l=last := by
    dsimp [cut,last]
    have w : (k-1)*l+l=k*l := by
      calc (k-1)*l+l = ((k-1)+1)*l := by simp [Nat.add_mul]
           _ = _ := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have capIdx : point cut=a (k-1)+r := by
    have z := qr r hr (k-1)
    simp only [point,cut,z.1,z.2]
  have topIdx : point last=a k+r := by
    have z := qr r hr k
    simp only [point,last,z.1,z.2]
  have zeroIdx : point 0=a 0 := by simp [point]
  have order : ∀ i j, i<j → j≤last → point i<point j := by
    intro i j ij jb
    have quotle := Nat.div_le_div_right (c := l) ij.le
    rcases lt_or_eq_of_le quotle with lt | eq
    · have kl : j/l≤k := qk j (by dsimp [last] at jb; omega)
      have gap := P.spacing hk _ (lt.trans_le kl) (i%l)
      exact gap.trans_le ((P.mono (show i/l+1≤j/l by omega) kl).trans le_self_add)
    · have lo : i%l<j%l := by have A := q i; have B := q j; rw [eq] at A; omega
      change a (i/l)+(i%l : ℕ)<a (j/l)+(j%l : ℕ)
      rw [eq]
      exact (isNormal_add_right _).strictMono (by exact_mod_cast lo)
  obtain ⟨e,c,f,slack,fix,moves⟩ := P.chart
  have oncut : point cut≤e := capIdx ▸ slack
  let t : Point e := ⟨point cut,oncut⟩
  let g := Clipping.restrictView f t true
  have atCut : (f.fn t).val = point last := by
    rw [topIdx]
    change (f.fn ⟨point cut,oncut⟩).val = a k+(r : O)
    have eq : t = ⟨a (k-1)+(r : O),slack⟩ := Subtype.ext capIdx
    change (f.fn t).val = _
    rw [eq,map_add_nat,moves _ (by omega),Nat.sub_add_cancel (by omega)]
  have cutlt : point cut<point last := order _ _ (by omega) le_rfl
  let G : Map Fact (point cut) (point last) true := castTarget g atCut
  have G_apply (x : Point (point cut)) : (G.fn x).val = (f.fn ⟨x.val,x.prop.trans oncut⟩).val := by
    exact (castTarget_val g atCut x).trans (Clipping.restrictView_apply f t true x)
  let xs := profilePins a k l r
  have len : xs.length=last+1 := by simp [xs,profilePins,last]
  have get (i : ℕ) (il : i≤last) : xs[i]?=some (point i) := profilePins_get (by
    dsimp [last] at il
    omega)
  have last_eq : xs.getLast?=some (point last) := by
    rw [List.getLast?_eq_getElem?,len,Nat.add_sub_cancel]
    exact get _ le_rfl
  have within : ∀ i ≤ cut, point i ≤ point cut := by
    intro i ineq
    rcases lt_or_eq_of_le ineq with h | rfl
    · exact (order _ _ h (by omega)).le
    · exact le_rfl
  apply (fact_iff_candidate last_eq).2
  have mode : (l != 1) = true := bne_iff_ne.mpr (by omega)
  rw [mode]
  refine ⟨⟨?_,by omega,by omega⟩,by omega,a 0,point cut,?_,?_,cutlt,G,⟨?_,?_,?_⟩⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    have e1 := (List.getElem?_eq_some_iff.mp (get i (by omega))).2
    have e2 := (List.getElem?_eq_some_iff.mp (get j (by omega))).2
    rw [e1,e2]
    exact order i j ij (by omega)
  · rw [List.head?_eq_getElem?,get 0 (by omega),zeroIdx]
  · rw [len,show last+1-1-l=cut by omega,get _ (by omega)]
  · intro x h
    change (G.fn x).val = x.val
    rw [G_apply]
    exact fix _ h
  · intro i x y sx sy
    have iy := (List.getElem?_eq_some_iff.mp sy).1
    have il : i≤cut := by omega
    have xval : x.val=point i := Option.some.inj (sx.symm.trans (get _ (by omega)))
    have yval : y=point (i+l) := Option.some.inj (sy.symm.trans (get _ (by omega)))
    have iquot : i/l<k := by
      apply (Nat.div_lt_iff_lt_mul lp).2
      omega
    have d : (i+l)/l=i/l+1 := Nat.add_div_right _ lp
    have rem : (i+l)%l=i%l := Nat.add_mod_right _ _
    have xin : x = ⟨point i,within _ il⟩ := Subtype.ext xval
    change (G.fn x).val = y
    rw [xin,G_apply,yval]
    change (f.fn ⟨a (i/l)+(i%l : ℕ),(within i il).trans oncut⟩).val =
      a ((i+l)/l)+((i+l)%l : ℕ)
    rw [map_add_nat,moves _ iquot,d,rem]
  · change (G.fn ⟨point cut,show point cut≤point cut from le_rfl⟩).val = point last
    rw [G_apply]
    exact atCut

theorem Profile.lower_spare {k r s : ℕ} {a : ℕ → O} (P : Profile k r a) (hs : s≤r) :
    Profile k s a := by
  obtain ⟨e,c,f,cap,fix,moves⟩ := P.chart
  refine ⟨P.inc,e,c,f,?_ ,fix,moves⟩
  exact ((isNormal_add_right _).monotone (by exact_mod_cast hs)).trans cap

theorem Profile.shorten {k r : ℕ} {a : ℕ → O} (P : Profile k r a) (hk : 2≤k)
    {j : ℕ} (jk : j<k) (s : ℕ) : Profile j s a := by
  obtain ⟨e,c,f,cap,fix,moves⟩ := P.chart
  refine ⟨fun i hi => P.inc _ (hi.trans jk),e,c,f,?_ ,fix,fun i hi h => moves _ (hi.trans jk) h⟩
  have cb : a (k-1)≤e := le_self_add.trans cap
  exact (P.spacing hk (j-1) (by omega) s).le.trans
    ((P.mono (show j-1+1≤k-1 by omega) (by omega)).trans cb)

/-- Exact transfer between any two high widths admitting the same
remainder, preserving all selected orbit anchors. -/
theorem normalize_width {xs : List O} {k l r w : ℕ}
    (f : Fact xs l) (hk : 2≤k) (hl : 2≤l) (hw : 2≤w)
    (size : xs.length=k*l+r+1) (rw : r<w) :
    Fact (profilePins (fun i => pin xs (i*l)) k w r) w :=
  row_of_profile (profile_of_row f hl (by omega) size) hk hw rw

/-- The normalization at unchanged width is pointwise least with the
chosen orbit anchors, not a claim that the anchors themselves are least. -/
theorem normalized_pin_le {xs : List O} {k l r : ℕ}
    (f : Fact xs l) (size : xs.length=k*l+r+1) (i : ℕ) (hi : i<xs.length) :
    pin (profilePins (fun j => pin xs (j*l)) k l r) i ≤ pin xs i := by
  have ix : i<k*l+r+1 := size ▸ hi
  have nget := profilePins_get (a := fun j => pin xs (j*l)) ix
  have eq : i/l*l+i%l=i := by simpa [Nat.mul_comm,add_comm] using Nat.mod_add_div i l
  change ((profilePins (fun j => pin xs (j*l)) k l r)[i]?).getD 0 ≤ pin xs i
  rw [nget]
  change pin xs (i/l*l) + (↑(i%l) : O) ≤ pin xs i
  have h := pin_add_le (fact_shape f).1.1 (i/l*l) (i%l) (by rw [eq]; exact hi)
  rwa [eq] at h

theorem width_exists_iff {k l r w : ℕ} (hk : 2≤k) (hl : 2≤l) (hw : 2≤w)
    (rl : r<l) (rw : r<w) :
    (∃ xs : List O, xs.length=k*l+r+1 ∧ Fact xs l) ↔
     ∃ xs : List O, xs.length=k*w+r+1 ∧ Fact xs w := by
  constructor
  · rintro ⟨xs,len,f⟩
    exact ⟨_,by simp [profilePins],normalize_width f hk hl hw len rw⟩
  · rintro ⟨xs,len,f⟩
    exact ⟨_,by simp [profilePins],normalize_width f hk hw hl len rl⟩

theorem ranked_of_stepTwo_length {P : Pat} (v : Valid P) {xs : List O}
    (len : xs.length=2*P.length+5) (fact : Fact xs 2) : Ranked P := by
  let L := P.length
  let Z := pin xs
  have lt (i j : ℕ) (ij : i<j) (jlen : j≤2*L+4) : Z i<Z j := by
    exact pin_lt (fact_shape fact).1.1 ij (by dsimp [L] at jlen; omega)
  have get (i : ℕ) (il : i≤2*L+4) : xs[i]?=some (Z i) :=
    get_pin xs (by dsimp [L] at il; omega)
  have last : xs.getLast?=some (Z (2*L+4)) := by
    rw [List.getLast?_eq_getElem?,len]
    exact get _ (by dsimp [L]; omega)
  obtain ⟨_,_,a,e,head,cap,_,f,pins⟩ := (fact_iff_candidate last).1 fact
  have az : a=Z 0 := by
    rw [List.head?_eq_getElem?,get _ (by omega)] at head
    exact Option.some.inj head.symm
  have ez : e=Z (2*L+2) := by
    rw [show xs.length-1-2=2*L+2 by dsimp [L]; omega,get _ (by omega)] at cap
    exact Option.some.inj cap.symm
  subst a
  subst e
  let orb : TwoStrideOrbit Z L :=
    { e := Z (2*L+2), c := Z (2*L+4), map := f, ordered := fun i j h hj => lt i j h (by omega),
      bounded := fun i hi => lt i _ (by omega) (by omega), fixed := pins.fixed,
      moves := fun i hi h => pins.row i ⟨Z i,h⟩ (Z (i+2)) (get _ (by omega)) (get _ (by omega)) }
  exact orb.ranked v rfl

/-- Unbounded finite critical depth on possibly unrelated high charts
suffices. Width and spare slots may be discarded. -/
theorem ranked_of_unbounded_depth
    (supply : ∀ k : ℕ, 2≤k → ∃ l r : ℕ, ∃ xs : List O,
      2≤l ∧ xs.length=k*l+r+1 ∧ Fact xs l) :
    ∀ P : Pat, Valid P → Ranked P := by
  intro P v
  let k := P.length+2
  obtain ⟨l,r,xs,hl,len,f⟩ := supply k (by dsimp [k]; omega)
  have pr := profile_of_row f hl (by dsimp [k]; omega) len
  let ys := profilePins (fun i => pin xs (i*l)) k 2 0
  have ylen : ys.length=2*P.length+5 := by simp [ys,profilePins,k]; omega
  have f' : Fact ys 2 := row_of_profile (pr.lower_spare (Nat.zero_le _))
    (by dsimp [k]; omega) (by decide) (by decide)
  exact ranked_of_stepTwo_length v ylen f'

/-- A spare source successor makes the normalized depth-k row visible
below the target cap. Pullback repeats *that same depth* arbitrarily
far down the named finite orbit, allowing new inner pins. -/
theorem excess_repeats_at_orbit {k r : ℕ} {a : ℕ → O} (P : Profile k r a)
    (hk : 2≤k) (rpos : 0<r) {q : O} (qa : q<a 0) :
    ∀ i≤k, RowEndsAbove (2*k) q (a i) := by
  obtain ⟨e,c,f,cap,fix,moves⟩ := P.chart
  have tail : a (k-1)<e := by
    calc
      a (k-1) < a (k-1)+1 := lt_add_one _
      _ ≤ a (k-1)+(r : O) := (isNormal_add_right _).monotone (by exact_mod_cast rpos)
      _ ≤ e := cap
  have room (i : ℕ) (ik : i<k) : a i<e :=
    (P.mono (show i≤k-1 by omega) (by omega)).trans_lt tail
  have qle : q≤e := (qa.trans (room 0 (by omega))).le
  have norm : Fact (profilePins a k 2 0) 2 :=
    row_of_profile (P.lower_spare (Nat.zero_le r)) hk (by decide) (by decide)
  let mid (i : Fin (2*k)) : O := a (i.val/2)+(i.val%2 : ℕ)
  have split : profilePins a k 2 0 = List.ofFn mid ++ [a k] := by
    apply List.ext_getElem
    · simp [profilePins]; omega
    · intro i h1 h2
      by_cases h : i<2*k
      · rw [List.getElem_append_left (by simpa using h),List.getElem_ofFn]
        simp [profilePins,mid]
      · have eq : i=k*2 := by
          simp only [profilePins,List.length_map,List.length_range,Nat.add_zero] at h1
          omega
        subst i
        rw [List.getElem_append_right (by simp; omega)]
        simp [profilePins,mid,Nat.mul_comm]
        exact_mod_cast (Nat.mul_mod_left k 2)
  have start : RowEndsAbove (2*k) q (a k) := by
    refine ⟨mid,fun i => ?_,split ▸ norm⟩
    have below : i.val/2≤k := by
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
      omega
    exact qa.trans_le ((P.mono (Nat.zero_le _) below).trans le_self_add)
  have pull (d : ℕ) (dk : d≤k) : RowEndsAbove (2*k) q (a (k-d)) := by
    induction d with
    | zero => simpa using start
    | succ d ih =>
      let j := k-(d+1)
      have jk : j<k := by dsimp [j]; omega
      let z : Point e := ⟨a j,(room j jk).le⟩
      let Q : Point e := ⟨q,qle⟩
      have J : (f.fn z).val = a (j+1) := moves _ jk _
      have Qq : (f.fn Q).val = q := fix Q qa
      have visible : (f.fn z).val<c :=
        ((Clipping.map_lt f z ⟨e,show e≤e from le_rfl⟩).2 (room j jk)).trans_le
          (f.fn ⟨e,show e≤e from le_rfl⟩).prop
      have eq : j+1=k-d := by dsimp [j]; omega
      apply pullback_unmasked_row f Q z visible
      simpa [Qq,J,eq] using ih (by omega)
  intro i ik
  convert pull (k-i) (by omega) using 2; omega

theorem excess_has_same_depth_at_its_head {xs : List O} {k l r : ℕ}
    (f : Fact xs l) (hk : 2≤k) (hl : 2≤l) (rp : 0<r)
    (len : xs.length=k*l+r+1) :
    ∃ ys : List O, ys.length=2*k+1 ∧ Fact ys 2 ∧ ys.getLast?=xs.head? := by
  let P := profile_of_row f hl (by omega) len
  have q : 0 < pin xs 0 := by
    rcases P.chart with ⟨e,c,g,space,_,moves⟩
    have bound : pin xs (0*l)≤e :=
      (P.mono (show 0≤k-1 by omega) (by omega)).trans (le_self_add.trans space)
    have move := (moves 0 (by omega) bound).symm ▸ P.inc 0 (by omega)
    simpa using positive_first_move g bound move
  obtain ⟨ys,low,row⟩ := excess_repeats_at_orbit P hk rp (q := 0) (by simpa using q) 0 (by omega)
  have h0 : 0<xs.length := by omega
  refine ⟨List.ofFn ys ++ [pin xs 0],by simp,by simpa using row,?_⟩
  rw [List.head?_eq_getElem?,get_pin xs h0]
  simp

end LogicUnity.CrossRepo.CriticalOrbitRowProfiles

#print axioms LogicUnity.CrossRepo.CriticalOrbitRowProfiles.profile_of_row
#print axioms LogicUnity.CrossRepo.CriticalOrbitRowProfiles.Profile.spacing
#print axioms LogicUnity.CrossRepo.CriticalOrbitRowProfiles.row_of_profile
#print axioms LogicUnity.CrossRepo.CriticalOrbitRowProfiles.Profile.shorten
#print axioms LogicUnity.CrossRepo.CriticalOrbitRowProfiles.normalized_pin_le
#print axioms LogicUnity.CrossRepo.CriticalOrbitRowProfiles.width_exists_iff
#print axioms LogicUnity.CrossRepo.CriticalOrbitRowProfiles.ranked_of_unbounded_depth
#print axioms LogicUnity.CrossRepo.CriticalOrbitRowProfiles.excess_repeats_at_orbit
#print axioms LogicUnity.CrossRepo.CriticalOrbitRowProfiles.excess_has_same_depth_at_its_head
