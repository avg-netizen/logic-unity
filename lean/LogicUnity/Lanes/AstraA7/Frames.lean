import LogicUnity.Lanes.AstraA7.Shadow
import LogicUnity.Lanes.AstraA8.FiveFrontier

/-! Reinterpret one and the same pointer word at successively new pairs
of addresses. The old blocks remain in the history. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks)
open RawReplicaSweep


def face (a b c : ℕ) : R := ([0,1,2,3,a,b,c,c+1],4)
def row (a b c i : ℕ) : L → R
  | .root => ([a,b,c,i,i+1],2)
  | .ptr p => ([a,b,c,c+(p-2),i,i+1],3)
  | .pair _ _ => ([a,b,c,i,i+1],2)

def name (c : ℕ) : L → ℕ
  | .ptr p => c+(p-2)
  | _ => c

def rows (a b c : ℕ) : ℕ → Word → Pat
  | _,[] => []
  | i,l::w => row a b c i l :: rows a b c (i+1) w

def cell (a b c : ℕ) (w : Word) := face a b c :: rows a b c (c+1) w

def batch (a b : ℕ) (w : Word) : ℕ → Pat
  | 0 => []
  | k+1 => batch a b w k ++ cell a b (b+1+(w.length+1)*k) w

def run (U : Pat) (a b : ℕ) (w : Word) (k : ℕ) :=
  U++[pt a b]++batch a b w (k+1)

def Plain (w : Word) := ∀ l∈w, l=.root ∨ ∃ p, 3≤p ∧ l=.ptr p

structure Ready (U : Pat) (a b : ℕ) (w : Word) (k : ℕ) : Prop where
  addr : U.length+1=b
  low : 3<a
  lt : a<b
  plain : Plain w
  v : Valid (run U a b w k)
  s : Stable (run U a b w k)

variable {a b c i n k : ℕ} {w : Word} {l : L} {U : Pat}

@[simp] theorem rlen (a b c i : ℕ) (w : Word) : (rows a b c i w).length=w.length := by
  induction w generalizing i <;> simp [rows, *]

@[simp] theorem blen (a b : ℕ) (w : Word) (k : ℕ) :
    (batch a b w k).length=(w.length+1)*k := by
  induction k <;> simp [batch,cell, *,Nat.mul_succ,Nat.add_assoc]

theorem append (a b c i : ℕ) (v w : Word) :
    rows a b c i (v++w)=rows a b c i v++rows a b c (i+v.length) w := by
  induction v generalizing i with
  | nil => simp [rows]
  | cons x v ih => simp [rows,ih,show i+1+v.length=i+(v.length+1) by omega]

private theorem moveRows {f : ℕ→ℕ} {A B N : ℕ} (fa : f a=A) (fb : f b=B)
    (up : ∀ x,b≤x → f x=N+(x-b)) (bc : b<c) (ci : c≤ i) (w : Word) :
    (rows a b c i w).map (mapRow f)=rows A B (N+(c-b)) (N+(i-b)) w := by
  induction w generalizing i with
  | nil => rfl
  | cons l w ih =>
    simp only [rows,List.map_cons,ih (by omega : c≤ i+1)]
    rw [show N+(i+1-b)=N+(i-b)+1 by omega]
    congr 1
    cases l <;> simp [row,mapRow,fa,fb,up _ bc.le,up i (by omega),up (i+1) (by omega),
      show ∀ x, f (c+x)=N+(c+x-b) from fun x=>up _ (by omega)] <;> omega

private theorem moveCell {f : ℕ→ℕ} {A B N : ℕ} (fa : f a=A) (fb : f b=B)
    (fix : ∀ x,x≤3 → f x=x) (up : ∀ x,b≤x → f x=N+(x-b))
    (bc : b<c) (w : Word) : (cell a b c w).map (mapRow f)=cell A B (N+(c-b)) w := by
  rw [cell,List.map_cons,moveRows fa fb up bc (by omega),cell,
    show N+(c+1-b)=N+(c-b)+1 by omega]
  simp [face,mapRow,fix,fa,fb,up _ bc.le,up (c+1) (by omega)]
  omega

theorem batch_copies (ha : 3<a) (lt : a<b) (w : Word) (k : ℕ) :
    copies (b+1) (cell a b (b+1) w) k=batch a b w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [RawTransientClosure.copies,ih,batch]
    let d := (cell a b (b+1) w).length*k
    have len : d=(w.length+1)*k := by simp [d,cell]
    have fix (x) (h : x≤b) : sh (b+1) d x=x := if_pos (by omega)
    have up (x) (h : b+1≤x) : sh (b+1) d x=x+d := if_neg (by omega)
    have tr (j) (hj : b+1≤j) (xs : Word) :
        (rows a b (b+1) j xs).map (mapRow (sh (b+1) d))=rows a b (b+1+d) (j+d) xs := by
      induction xs generalizing j with
      | nil => rfl
      | cons l xs rec =>
        simp only [rows,List.map_cons,rec _ (by omega : b+1≤j+1)]
        rw [show j+1+d=j+d+1 by omega]
        congr 1
        cases l <;> simp [row,mapRow,fix _ lt.le,fix _ le_rfl,up _ le_rfl,up _ hj,
          up (j+1) (by omega),up (b+1+_) (by omega)] <;> omega
    rw [←len]
    change _++(cell a b (b+1) w).map (mapRow (sh (b+1) d))=_
    rw [cell,List.map_cons,tr _ (by omega),cell,show b+1+1+d=b+1+d+1 by omega]
    simp [face,mapRow,fix _ lt.le,fix _ le_rfl,fix 0 (by omega),fix 1 (by omega),
      fix 2 (by omega),fix 3 (by omega),up _ le_rfl,up (b+1+1) (by omega)]
    omega

def action (a b n y x : ℕ) := if x<a then x else if x<b then y else n+(x-b)

theorem image (ha : 3<a) (lt : a<b) (n y : ℕ) (w : Word) (k : ℕ) :
    (pt a b :: batch a b w k).map (mapRow (action a b n y))=
      pt y n :: batch y n w k := by
  let f := action a b n y
  have fix (x) (h : x≤3) : f x=x := if_pos (by omega)
  have up (x) (h : b≤x) : f x=n+(x-b) := by simp [f,action,show ¬x<a by omega,not_lt.mpr h]
  have fa : f a=y := by simp [f,action,lt]
  have fb : f b=n := by simp [up _ le_rfl]
  have head : mapRow f (pt a b)=pt y n := by
    simp [mapRow,pt,fix,fa,fb,up (b+1) (by omega)]
  change (pt a b :: batch a b w k).map (mapRow f)=_
  rw [List.map_cons,head,List.cons.injEq]
  refine ⟨rfl,?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [batch,batch,List.map_append,ih,moveCell fa fb fix up (by omega)]
    rw [show n+(b+1+(w.length+1)*k-b)=n+1+(w.length+1)*k by omega]

private def Clear (a b : ℕ) (X : Pat) :=
  ∀ r∈X, (∀ x∈r.1,x≤a ∨ b≤x) ∧ (suitable r.1=true → b≤gapHi r)

private theorem clear (ha : 3<a) (_lt : a<b) (w : Word) (k : ℕ) :
    Clear a b (pt a b :: batch a b w k) := by
  have aux (c i) (bc : b<c) (ci : c≤ i) (xs : Word) : Clear a b (rows a b c i xs) := by
    induction xs generalizing i with
    | nil => simp [Clear,rows]
    | cons l xs ih =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl|h
      · cases l <;> simp [row,suitable,gapHi] <;> omega
      exact ih _ (by omega) _ h
  have rest : Clear a b (batch a b w k) := by
    induction k with
    | zero => simp [Clear,batch]
    | succ k ih =>
      intro r hr
      rcases List.mem_append.mp hr with h|h
      · exact ih _ h
      rcases List.mem_cons.mp h with rfl|h
      · simp [face,suitable];omega
      exact aux _ _ (by omega) (by omega) w _ h
  intro r hr
  rcases List.mem_cons.mp hr with rfl|h
  · simp [pt,suitable];omega
  exact rest _ h


def source (b : ℕ) (w : Word) (k : ℕ) := b+1+(w.length+1)*k
def before (U : Pat) (a b : ℕ) (w : Word) (l : L) (k : ℕ) :=
  let c := source b (w++[l]) k
  U++[pt a b]++batch a b (w++[l]) k++[face a b c]++rows a b c (c+1) w

private theorem ap_ok (lt : a<b) (_bc : b<c) (l : L) {x : ℕ}
    (bound : x≤c) (dom : x≤a ∨ b≤x) :
    let t := row a b c n l
    apEntry t.1 t.2 x=some (action a b n (name c l) x) := by
  rcases lt_trichotomy x a with e|rfl|e
  · cases l <;> simp [row,apEntry,fromEnd,action,e,not_lt.mpr bound]
  · cases l <;> simp [row,apEntry,fromEnd,action,lt,not_lt.mpr bound,name]
  · have nb : ¬x<b := by omega
    cases l <;> simp [row,apEntry,fromEnd,action,nb,not_lt.mpr e.le,not_lt.mpr bound] <;> omega

private theorem active (h : Ready U a b (w++[l]) k) :
    let c := source b (w++[l]) k
    let Z := before U a b w l k
    let n := c+1+w.length
    let y := name c l
    let P := run U a b (w++[l]) k
    Z.length+1=n ∧ 3<y ∧ y<n ∧ case P=.M ∧
    M P=some (Z++[pt y n]++batch y n (w++[l]) k) := by
  intro c Z n y P
  let t := row a b c n l
  let S := pt a b :: batch a b (w++[l]) k
  have e : P=Z++[t] := by
    unfold P Z run before
    rw [batch]
    simp only [cell,append a b _ _ w [l],List.append_assoc,List.singleton_append,rows]
    rfl
  have vz : Valid (Z++[t]) := e ▸ (show Valid P from h.v)
  have sz : Stable (Z++[t]) := e ▸ (show Stable P from h.s)
  have st := stable_prefix vz sz (List.prefix_append ..)
  have ad := h.addr
  have ha := h.low
  have lt := h.lt
  have bc : b<c := by unfold c source; omega
  have yn : y<n := by
    have inc := (rowAt_last vz).increasing
    change (row a b c n l).1.Pairwise (· < ·) at inc
    unfold y
    cases l <;> simp [row,List.pairwise_cons,name] at inc ⊢ <;> omega
  have large : 3<y := by unfold y; cases l <;> simp [name] <;> omega
  have ln : Z.length+1=n := by
    simp only [Z,before,List.length_append,List.length_singleton,blen,rlen,n,c,source];omega
  have head : 3≤hd t := by unfold t; cases l <;> exact (by omega : 3≤a)
  have lo : cutLo t=b := by unfold t; cases l <;> rfl
  have hi : cutHi t=c := by unfold t; cases l <;> rfl
  have len : S.length=c-b := by simp only [S,List.length_cons,blen,c,source];omega
  have form : Z=U++S++([face a b c]++rows a b c (c+1) w) := by
    simp [Z,before,S,List.append_assoc,c]
  have span : spanRows Z t=S := by
    rw [spanRows,lo,hi,form,show b-1=U.length by omega,List.append_assoc,List.drop_left,
      ←len,List.take_left]
  have sub : U++S<+:Z++[t] := by
    rw [form,List.append_assoc];exact List.prefix_append ..
  have pre : base<+:U++S := List.prefix_of_prefix_length_le vz.starts sub
    (by change 2≤_;rw [List.length_append];omega)
  have bounds := valid_suffix_bounds (vz.prefix pre sub) (U:=U) (B:=S) rfl ad
  have cl : Clear a b S := clear ha lt _ _
  have ok (r) (hr : r∈S) (x) (hx : x∈r.1) :
      apEntry t.1 t.2 x=some (action a b n y x) := by
    have := bounds _ hr _ hx
    exact ap_ok lt bc l (by omega) ((cl _ hr).1 _ hx)
  have fit : Fits t (spanRows Z t) := by
    rw [span]
    exact fun r hr x hx=>⟨_,ok _ hr _ hx⟩
  have cp := copied_of_fits vz head fit
  have m := Five.scheduled vz st cp (by
    intro r hr su mv
    rw [span] at hr
    have u := (cl _ hr).2 su
    have := mv.2
    omega)
  have eq : (spanRows Z t).map (mapRow (act t))=S.map (mapRow (action a b n y)) := by
    rw [span]
    apply List.map_congr_left
    intro r hr
    exact Prod.ext (List.map_congr_left (fun x hx=>act_eq (rowAt_last vz) (ok _ hr _ hx))) rfl
  rw [eq,show S=pt a b :: batch a b (w++[l]) k from rfl,image ha lt] at m
  rw [e]
  exact ⟨ln,large,yn,high_case vz head fit,by simpa only [List.append_assoc,List.singleton_append] using m⟩

def nextU (U : Pat) (a b : ℕ) (w : Word) (l : L) (k : ℕ) :=
  before U a b w l (k+1)
def nextA (b : ℕ) (w : Word) (l : L) (k : ℕ) := name (source b (w++[l]) (k+1)) l
def nextB (b : ℕ) (w : Word) (l : L) (k : ℕ) := source b (w++[l]) (k+1)+1+w.length

theorem jump (h : Ready U a b (w++[l]) (k+1)) :
    let P := run U a b (w++[l]) (k+1)
    let V := nextU U a b w l k
    let x := nextA b w l k
    let y := nextB b w l k
    case P=.M ∧ M P=some (run V x y (w++[l]) k) ∧ Ready V x y (w++[l]) k := by
  obtain ⟨q,r,t,u,m⟩ := active h
  exact ⟨u,m,q,r,t,h.plain,M_valid h.v m,RawStableSweep.M_stabilizes h.v m⟩

theorem land (h : Ready U a b (w++[l]) 0) :
    let P := run U a b (w++[l]) 0
    let Z := run U a b w 0
    case P=.M ∧ M P=some (Z++[pt (name (b+1) l) (Z.length+1)]) := by
  obtain ⟨q,_,_,u,m⟩ := active h
  refine ⟨u,?_⟩
  rw [←q,batch,List.append_nil] at m
  simpa [before,run,source,batch,cell,List.append_assoc] using m

#print axioms rlen
#print axioms blen
#print axioms append
#print axioms batch_copies
#print axioms image
#print axioms jump
#print axioms land
end LogicUnity.Lanes.AstraA7.Resumption.Frames
