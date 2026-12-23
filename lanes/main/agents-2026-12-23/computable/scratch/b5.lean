/-! ### Terms over `Fin n` as terms over `ℕ` -/
namespace TeUp
open Compose Compose.Te
variable {n : ℕ} {π : ℕ → Pat}
theorem up_z {t : Te (Fin n)} : up t = .z ↔ t = .z := by cases t <;> simp [up]
theorem up_inj : ∀ {s t : Te (Fin n)}, up s = up t → s = t
  | .z,.z,_ => rfl
  | .pw a b,.pw c d,h => by rw [up,up] at h; injection h with h k; rw [up_inj h,up_inj k]
  | .ep a b,.ep c d,h => by rw [up,up] at h; injection h with h k; rw [Fin.ext h,up_inj k]
  | .z,.pw _ _,h => by cases h
  | .z,.ep _ _,h => by cases h
  | .pw _ _,.z,h => by cases h
  | .ep _ _,.z,h => by cases h
  | .pw _ _,.ep _ _,h => by cases h
  | .ep _ _,.pw _ _,h => by cases h
theorem up_cons (e r : Te (Fin n)) : up (cons e r) = cons (up e) (up r) := by
  unfold cons
  split
  · rfl
  · rename_i h
    split
    · rename_i f g r' q
      cases e with
      | ep a b => rw [up] at q; injection q with q q'; exact absurd (by rw [up_z.mp q']) (h a)
      | _ => cases q
    · rfl
theorem up_split (t : Te (Fin n)) : split (up t) = (split t).map fun p => (up p.1,up p.2) := by cases t <;> rfl
theorem up_vs : ∀ (t : Te (Fin n)) f, vsEps (up t) f.1 = vsEps t f
  | .z,_ => rfl
  | .pw e _,f => by rw [up,vsEps,vsEps,up_vs e f]
  | .ep g r,f => by rw [up,vsEps,vsEps]; simp only [Fin.lt_def,up_z]
theorem up_cmp : ∀ s t : Te (Fin n), cmp (up s) (up t) = cmp s t
  | .z,.z => rfl
  | .z,.pw _ _ => rfl
  | .z,.ep _ _ => rfl
  | .pw _ _,.z => rfl
  | .ep _ _,.z => rfl
  | .pw a b,.pw c d => by rw [up,up,Te.cmp,Te.cmp,up_cmp a c,up_cmp b d]
  | .pw a b,.ep c d => by rw [up,up,Te.cmp,Te.cmp,up_vs]
  | .ep a b,.pw c d => by rw [up,up,Te.cmp,Te.cmp,up_vs]
  | .ep a b,.ep c d => by rw [up,up,Te.cmp,Te.cmp,up_cmp b d]; simp only [Fin.lt_def]
theorem up_place (e s : Te (Fin n)) : up (place e s) = place (up e) (up s) := by
  unfold place
  rw [up_split]
  cases h : split s with
  | none => exact up_cons _ _
  | some p => simp only [Option.map_some,up_cmp]; split; · rfl
              exact up_cons _ _
theorem up_add : ∀ a b : Te (Fin n), up (add a b) = add (up a) (up b)
  | .z,_ => rfl
  | .pw e r,b => by rw [add,up_place,up_add r b,up,add]
  | .ep f r,b => by rw [add,up_place,up_add r b]; rfl
theorem up_pow (e : Te (Fin n)) : up (pow e) = pow (up e) := up_cons _ _
theorem up_sub : ∀ a d : Te (Fin n), up (sub a d) = sub (up a) (up d)
  | .z,_ => rfl
  | .pw e r,d => by
    rw [Te.sub,up,Te.sub,up_split]
    cases h : split d with
    | none => rfl
    | some p => simp only [Option.map_some,up_cmp]; split; · exact up_sub _ _
                rfl
  | .ep f r,d => by
    rw [Te.sub,up,Te.sub,up_split]
    cases h : split d with
    | none => rfl
    | some p =>
      simp only [Option.map_some,show (Te.ep f.1 Te.z : Te ℕ) = up (.ep f .z) from rfl,up_cmp]; split; · exact up_sub _ _
      rfl
theorem up_lead (t : Te (Fin n)) : up (lead t) = lead (up t) := by
  unfold lead; rw [up_split]; cases split t <;> rfl
theorem up_mulPow (a b : Te (Fin n)) : up (mulPow a b) = mulPow (up a) (up b) := by
  unfold mulPow; simp only [up_z]; split; · rfl
  rw [up_pow,up_add,up_lead]
theorem up_top : ∀ t : Te (Fin n), top (up t) = (top t).map Fin.val
  | .z => rfl
  | .pw e _ => up_top e
  | .ep _ _ => rfl
theorem up_sz : ∀ t : Te (Fin n), sz (up t) = sz t
  | .z => rfl
  | .pw e r => by rw [up,sz,sz,up_sz e,up_sz r]
  | .ep _ r => by rw [up,sz,sz,up_sz r]
theorem up_eT (g : Option (Fin n)) : ∀ k, up (eT g k) = eT (g.map Fin.val) k
  | 0 => by cases g <;> rfl
  | k+1 => by rw [eT,up_add,up_pow,up_eT g k,eT]
theorem up_find (g : Option (Fin n)) (e : Te (Fin n)) : ∀ k m, findN (g.map Fin.val) (up e) k m = findN g e k m
  | 0,_ => rfl
  | k+1,m => by rw [findN,findN,← up_eT,up_cmp,up_find g e k]
theorem up_bot (g : Option (Fin n)) : bot π (g.map Fin.val) = bot (fun m => π m.1) g := by cases g <;> rfl
theorem up_tow (g : Option (Fin n)) : ∀ k, tow π (g.map Fin.val) k = tow (fun m : Fin n => π m.1) g k
  | 0 => up_bot g
  | k+1 => by rw [tow,tow,up_tow g k]
theorem up_pT : ∀ k (t : Te (Fin n)), pT π k (up t) = pT (fun m : Fin n => π m.1) k t
  | 0,_ => rfl
  | k+1,.z => rfl
  | k+1,.ep f r => by rw [up,pT,pT,up_pT k r]; rfl
  | k+1,.pw e r => by
    rw [up,pT,pT]
    simp only [up_top,up_sz,up_find,up_tow,← up_eT,← up_sub,up_pT k]
theorem up_pTape (t : Te (Fin n)) : pTape π (up t) = pTape (fun m : Fin n => π m.1) t := by rw [pTape,pTape,up_sz,up_pT]
theorem up_digs : ∀ t : Te (Fin n), digs π (up t) = digs (fun m : Fin n => π m.1) t
  | .z => rfl
  | .pw e r => by rw [up,digs,digs,up_pTape,up_digs r]
  | .ep f r => by rw [up,digs,digs,up_digs r,← up_pTape]; rfl
theorem up_name (T : ℕ → Pat) (f : ℕ) (t : Te (Fin n)) : nameT T (fun m : Fin n => π m.1) f t = nameT T π f (up t) := by rw [nameT,nameT,up_digs]
theorem up_mulGo (t : Te (Fin n)) : ∀ s, up (mulGo t s) = mulGo (up t) (up s)
  | .z => rfl
  | .pw e r => by rw [mulGo,up_add,up_mulPow,up_mulGo t r,up,mulGo]
  | .ep f r => by rw [mulGo,up_add,up_mulPow,up_mulGo t r]; rfl
theorem up_mulT (t s : Te (Fin n)) : up (mulT t s) = mulT (up t) (up s) := by
  unfold mulT; simp only [up_z]; split; · rfl
  exact up_mulGo t s
theorem up_one : up (one : Te (Fin n)) = one := up_pow _
theorem up_powStep (t e : Te (Fin n)) : up (powStep t e) = powStep (up t) (up e) := by
  unfold powStep; simp only [← up_lead,up_z]
  split; · rfl
  split
  · rw [up_pow,up_pow,up_sub,up_one]
  · rw [up_pow,up_mulPow]
theorem up_powGo (t : Te (Fin n)) : ∀ s, up (powGo t s) = powGo (up t) (up s)
  | .z => up_one
  | .pw e r => by rw [powGo,up_mulT,up_powStep,up_powGo t r,up,powGo]
  | .ep f r => by rw [powGo,up_mulT,up_powStep,up_powGo t r]; rfl
theorem up_opow (t s : Te (Fin n)) : up (opowT t s) = opowT (up t) (up s) := by
  have o : up t = one ↔ t = one := ⟨fun h => up_inj (h.trans up_one.symm),fun h => by rw [h,up_one]⟩
  unfold opowT; simp only [up_z,o]
  split; · exact up_one
  split; · rfl
  split; · exact up_one
  exact up_powGo t s
theorem up_on (o : Op) (s t : Te (Fin n)) : up (o.on s t) = o.on (up s) (up t) := by
  cases o
  exacts [up_pow s,up_mulT s t,up_opow s t]
end TeUp
/-- `Te.norm` with values over `ℕ`. -/
def normN (n : ℕ) : Compose.Te ℕ → Compose.Te ℕ
  | .z => .z
  | .pw e r => Compose.Te.place (normN n e) (normN n r)
  | .ep k r => if k < n then Compose.Te.place (.ep k .z) (normN n r) else normN n r
theorem normN_eq (n : ℕ) : ∀ t, Compose.Te.up (Compose.Te.norm n t) = normN n t
  | .z => rfl
  | .pw e r => by rw [Compose.Te.norm,TeUp.up_place,normN_eq n e,normN_eq n r,normN]
  | .ep k r => by
    rw [Compose.Te.norm,normN]
    split
    · rw [TeUp.up_place,normN_eq n r]; rfl
    · exact normN_eq n r
/-- `tryAt` with terms over `ℕ`. -/
@[rceq] theorem tryAt_eq (T A : ℕ → Pat) (o : Compose.Op) (f : ℕ) (i j : Walk.CutAddr) (c : Compose.Cand) : Compose.tryAt T A o f i j c =
    if Compose.Rising T A f c.1 then
      (Compose.Te.nameT T (fun m => A (c.1.getD m 0)) f (normN c.1.length c.2.1)).bind fun a =>
        (Compose.Te.nameT T (fun m => A (c.1.getD m 0)) f (normN c.1.length c.2.2)).bind fun b =>
          if Walk.cmpE T a i = .eq ∧ Walk.cmpE T b j = .eq then
            Compose.Te.nameT T (fun m => A (c.1.getD m 0)) f (o.on (normN c.1.length c.2.1) (normN c.1.length c.2.2)) else none
    else none := by
  have e : Compose.atomsAt A c.1 = fun m : Fin c.1.length => A (c.1.getD m.1 0) := by
    funext m; rw [Compose.atomsAt,List.getD_eq_getElem _ _ m.2]; rfl
  unfold Compose.tryAt
  simp only [e,TeUp.up_name (π:=fun m => A (c.1.getD m 0)),TeUp.up_on,normN_eq]
