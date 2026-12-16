import WNPlaneSyllableBudget
import WNPlaneSyllablePalette
import WNPlaneSyllablePruning

/-! Linear compression for binary derivations annotated by component
intervals. The only numerical input per edge is conservation of width
and an interval layout on edges of equal width. -/
namespace WNPlane.SyllableTree
open TreeAdjoiningLanguages.HeadFiniteFibers
open SyllableSpans SyllablePruning
variable {N X : Type}
private abbrev DTree := TreeAdjoiningLanguages.HeadFiniteFibers.Tree

def width (t : DTree (Ann N)) := amount weight (tag t).2

def Local (k : ℕ) (t : DTree (Ann N)) : Prop := match t with
  | .leaf a _ _ => a.2.length≤k
  | .fork a l r => a.2.length≤k ∧ width l+width r≤amount weight a.2 ∧
      (width l=amount weight a.2 → Nonempty (Child a.2 (tag l).2)) ∧
      (width r=amount weight a.2 → Nonempty (Child a.2 (tag r).2)) ∧ Local k l ∧ Local k r

inductive Path (w : DTree X→ℕ) : DTree X→List X→Prop
  | here (t) : Path w t [tag t]
  | left {a l r xs} (same : w l=w (.fork a l r)) (sub : Path w l xs) : Path w (.fork a l r) (a::xs)
  | right {a l r xs} (same : w r=w (.fork a l r)) (sub : Path w r xs) : Path w (.fork a l r) (a::xs)

private theorem path_find {w : DTree X→ℕ} {t : DTree X} {xs : List X} (p : Path w t xs)
    {a : X} (h : a∈xs) : ∃ (ctx : List (Frame X)) (s : DTree X),t=fill ctx s ∧ tag s=a := by
  induction p with
  | here t => exact ⟨[],t,rfl,(List.mem_singleton.mp h).symm⟩
  | @left n l r xs eq sub ih =>
    rcases List.mem_cons.mp h with e|e
    · exact ⟨[],_,rfl,e.symm⟩
    · obtain ⟨c,s,h,tag⟩ := ih e; exact ⟨.left n r::c,s,by rw [h]; rfl,tag⟩
  | @right n l r xs eq sub ih =>
    rcases List.mem_cons.mp h with e|e
    · exact ⟨[],_,rfl,e.symm⟩
    · obtain ⟨c,s,h,tag⟩ := ih e; exact ⟨.right n l::c,s,by rw [h]; rfl,tag⟩

theorem simple_inside (p : List (Frame X)) (u : DTree X) (s : Simple (fill p u)) : Simple u := by
  rintro ⟨q,r,v,eq,nz,root⟩
  exact s ⟨p++q,r,v,by rw [fill_append,eq],nz,root⟩

theorem path_nodup {w : DTree X→ℕ} {t : DTree X} {xs : List X} (p : Path w t xs) (simple : Simple t) :
    xs.Nodup := by
  induction p with
  | here t => simp
  | @left a l r xs same sub ih =>
    refine List.nodup_cons.mpr ⟨?_,ih (simple_inside [.left a r] l simple)⟩
    intro h
    obtain ⟨c,u,e,f⟩ := path_find sub h
    exact simple ⟨[],.left a r::c,u,by rw [e]; rfl,by simp,by simpa [fill,Frame.put,tag] using f.symm⟩
  | @right a l r xs same sub ih =>
    refine List.nodup_cons.mpr ⟨?_,ih (simple_inside [.right a l] r simple)⟩
    intro h
    obtain ⟨c,u,e,f⟩ := path_find sub h
    exact simple ⟨[],.right a l::c,u,by rw [e]; rfl,by simp,by simpa [fill,Frame.put,tag] using f.symm⟩

def depth (w : DTree X→ℕ) : DTree X→ℕ
  | .leaf .. => 1
  | t@(.fork _ l r) => max (if w l=w t then depth w l else 0) (if w r=w t then depth w r else 0) + 1

theorem longest (w : DTree X→ℕ) (t : DTree X) : ∃xs,Path w t xs ∧ xs.length=depth w t := by
  induction t with
  | leaf n a b => exact ⟨_,.here _,rfl⟩
  | fork n l r il ir =>
    obtain ⟨xs,px,lx⟩ := il; obtain ⟨ys,py,ly⟩ := ir
    by_cases L : w l=w (.fork n l r) <;> by_cases R : w r=w (.fork n l r)
    · by_cases h : depth w l≤depth w r
      · exact ⟨n::ys,.right R py,by simp [depth,L,R,h,ly]⟩
      · exact ⟨n::xs,.left L px,by simp [depth,L,R,le_of_not_ge h,lx]⟩
    · exact ⟨n::xs,.left L px,by simp [depth,L,R,lx]⟩
    · exact ⟨n::ys,.right R py,by simp [depth,L,R,ly]⟩
    · exact ⟨_,.here _,by simp [depth,L,R]⟩

private theorem local_size {k : ℕ} {t : DTree (Ann N)} (ok : Local k t) : (tag t).2.length≤k := by
  cases t with | leaf => exact ok | fork => exact ok.1

theorem path_control {k : ℕ} {t : DTree (Ann N)} {xs : List (Ann N)} (p : Path width t xs) (ok : Local k t) :
    (∀v∈xs, Below (tag t) v ∧ v.2.length≤k) ∧ xs.Pairwise Below := by
  have self (a : Ann N) : Below a a := ⟨by rfl,fun _ _ h => h⟩
  induction p with
  | here t => exact ⟨fun v h => by obtain rfl := List.mem_singleton.mp h; exact ⟨self _,local_size ok⟩,by simp⟩
  | @left a l r xs same sub ih =>
    obtain ⟨arity,_,left,_,lo,_⟩ := ok
    obtain ⟨entries,pairwise⟩ := ih lo
    have step := child_below (left same).some
    have below (v) (h : v∈xs) : Below a v := below_trans step (entries v h).1
    exact ⟨fun v hv => (List.mem_cons.mp hv).elim (fun e => by subst v; exact ⟨self a,arity⟩) (fun h => ⟨below v h,(entries v h).2⟩),List.pairwise_cons.mpr ⟨below,pairwise⟩⟩
  | @right a l r xs same sub ih =>
    obtain ⟨arity,_,_,right,_,ro⟩ := ok
    obtain ⟨entries,pairwise⟩ := ih ro
    have step := child_below (right same).some
    have below (v) (h : v∈xs) : Below a v := below_trans step (entries v h).1
    exact ⟨fun v hv => (List.mem_cons.mp hv).elim (fun e => by subst v; exact ⟨self a,arity⟩) (fun h => ⟨below v h,(entries v h).2⟩),List.pairwise_cons.mpr ⟨below,pairwise⟩⟩

def cap (names k : ℕ) := (k+1)*(names*wordCap ((2*k)*(2*k)) k)

theorem depth_bound (names : List N) (all : ∀n,n∈names) (k : ℕ) (t : DTree (Ann N)) (ok : Local k t) (simple : Simple t) :
    depth width t≤cap names.length k := by
  obtain ⟨xs,p,e⟩ := longest width t
  obtain ⟨members,below⟩ := path_control p ok
  exact e ▸ path_bound names all k xs (path_nodup p simple) (fun v h => (members v h).2) below

private theorem zero_depth {k : ℕ} {t : DTree (Ann N)} (ok : Local k t) (zero : width t=0) :
    height t=depth width t := by
  induction t with
  | leaf => rfl
  | fork a l r il ir =>
    obtain ⟨_,mass,_,_,lo,ro⟩ := ok
    change amount weight a.2=0 at zero
    have L : width l=0 := by omega
    have R : width r=0 := by omega
    have parent : width (.fork a l r)=0 := zero
    simp [depth,height,parent,L,R,il lo L,ir ro R]

private theorem node_height (t : DTree X) : nodes t<2^height t := by
  induction t with
  | leaf => change 1<(2:ℕ)^1; decide
  | fork a l r il ir =>
    have L := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_max_left (height l) (height r))
    have R := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_max_right (height l) (height r))
    change 1+nodes l+nodes r<2^(max (height l) (height r)+1)
    rw [pow_succ]; omega

theorem conditions (names : List N) (all : ∀n,n∈names) (k : ℕ) (t : DTree (Ann N)) (ok : Local k t) (simple : Simple t) :
    SyllableBudget.Conditions width (depth width) (cap names.length k) (2^cap names.length k) t := by
  have bd := depth_bound names all k t ok simple
  have z (zero : width t=0) : nodes t≤2^cap names.length k := by
    rw [←zero_depth ok zero] at bd
    exact (node_height t).le.trans (Nat.pow_le_pow_right (by decide) bd)
  induction t with
  | leaf => exact ⟨bd,z,trivial⟩
  | fork a l r il ir =>
    obtain ⟨_,mass,_,_,lo,ro⟩ := ok
    have sl := simple_inside [.left a r] l simple
    have sr := simple_inside [.right a l] r simple
    refine ⟨bd,z,mass,?_,?_,?_,?_⟩
    · intro _ e; simp only [depth,ite_eq_left e]; exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
    · intro _ e; simp only [depth,ite_eq_left e]; exact Nat.lt_succ_of_le (Nat.le_max_right _ _)
    · apply il lo sl (depth_bound names all k l lo sl)
      intro h; exact (node_height l).le.trans (Nat.pow_le_pow_right (by decide) ((zero_depth lo h).trans_le (depth_bound names all k l lo sl)))
    · apply ir ro sr (depth_bound names all k r ro sr)
      intro h; exact (node_height r).le.trans (Nat.pow_le_pow_right (by decide) ((zero_depth ro h).trans_le (depth_bound names all k r ro sr)))

theorem linear_bound (names : List N) (all : ∀n,n∈names) (k : ℕ) :
    ∃ C : ℕ,∀ t : DTree (Ann N), Local k t→Simple t→nodes t≤C*(width t+1) := by
  exact ⟨_,fun t ok simple => SyllableBudget.linear_size (conditions names all k t ok simple)⟩

#print axioms linear_bound
end WNPlane.SyllableTree
