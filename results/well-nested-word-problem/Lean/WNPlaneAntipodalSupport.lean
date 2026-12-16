import WNPlaneCyclicRows

/-! At most two active positions can support an equal-power identity
if equal directions in the cyclic word occur only at opposite slots. -/
namespace WNPlane.ShortCoset
open MullerSchupp.ParentCosets (Related InfiniteOrder)
open WellNestedWordProblem.PowerRays (separated)
attribute [local instance] WNPlane.projectInstance
variable {G : Type} [Group G] {m : ℕ}

def OppositeOnly (g : Fin m→G) := ∀i j : Fin m,i<j→Related (g i) (g j)→2*(j.val-i.val)=m

private theorem collision (g : Fin m→G) (l : List (Fin m)) (fail : ¬separated (l.map g)) :
    ∃p i j q,l=p++i::j::q ∧ Related (g i) (g j) := by
  induction l with
  | nil => exact False.elim (fail trivial)
  | cons a l ih =>
    cases l with
    | nil => exact False.elim (fail trivial)
    | cons b t =>
      by_cases h : Related (g a) (g b)
      · exact ⟨[],a,b,t,rfl,h⟩
      · obtain ⟨p,i,j,q,e,r⟩ := ih (fun s => fail ⟨h,s⟩)
        exact ⟨a::p,i,j,q,congrArg (List.cons a) e,r⟩

private theorem nodup_sep {l : List (Fin m)} (g : Fin m→G) (nd : l.Nodup)
    (diff : ∀x∈l,∀y∈l,x≠y→¬Related (g x) (g y)) : (l.map g).Pairwise (fun a b => ¬Related a b) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    refine .cons ?_ (ih nd.of_cons (fun x hx y hy => diff x (by simp [hx]) y (by simp [hy])))
    intro b hb; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact diff _ (by simp) _ (by simp [hx]) (fun h => (List.nodup_cons.mp nd).1 (h ▸ hx))

theorem at_most_two (g : Fin m→G) (op : OppositeOnly g) (no : ∀n,NoShortIdentity G n)
    (l : List (Fin m)) (order : l.Pairwise (·<·)) (live : ∀i∈l,InfiniteOrder (g i))
    (unit : ∀n:ℕ,pure (l.map g) n=1) : l.length≤2 := by
  by_contra! many
  have fail : ¬separated (l.map g) := by
    intro sep
    apply no (l.length+1) (l.map g) (by simp; omega) (by simp) sep _ unit
    intro b hb; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb; exact live _ hj
  obtain ⟨p,i,j,q,rfl,r⟩ := collision g l fail
  obtain ⟨ordp,rest,cross⟩ := List.pairwise_append.mp order
  obtain ⟨after,rest'⟩ := List.pairwise_cons.mp rest
  obtain ⟨later,_⟩ := List.pairwise_cons.mp rest'
  have ij : i<j := after j (by simp)
  have half := op i j ij r
  let mid := q++p
  have outside (t : Fin m) (ht : t∈mid) : t < i ∨ j < t := by
    rcases List.mem_append.mp ht with h|h
    · exact Or.inr (later _ h)
    · exact Or.inl (cross _ h _ (by simp))
  have exclude (b x y : Fin m) (anchor : b=i ∨ b=j)
      (hx : x=b ∨ x∈mid) (hy : y=b ∨ y∈mid) (ne : x≠y) : ¬Related (g x) (g y) := by
    have poss (u : Fin m) (h : u=b ∨ u∈mid) : u.val=b.val ∨ u.val < i.val ∨ j.val<u.val :=
      h.elim (fun e => Or.inl (congrArg Fin.val e)) (fun e => Or.inr (outside _ e))
    have px := poss x hx; have py := poss y hy
    have bx := x.isLt; have by_ := y.isLt; have bj := j.isLt
    have ab : b.val=i.val ∨ b.val=j.val := anchor.imp (congrArg Fin.val) (congrArg Fin.val)
    intro rel
    rcases lt_or_gt_of_ne ne with lt|gt
    · have v := op x y lt rel; change x.val<y.val at lt; omega
    · have v := op y x gt (MullerSchupp.ParentCosets.related_symm rel); change y.val<x.val at gt; omega
  have rot : ((j::mid)++[i]).Perm (p++i::j::q) := by
    simpa [mid,List.append_assoc] using (List.perm_append_comm (l₁:=j::q) (l₂:=p++[i]))
  have nd := rot.nodup_iff.mpr (order.imp (fun {x y} h => ne_of_lt h))
  have left := nodup_sep g (List.nodup_append.mp nd).1 (fun x hx y hy =>
    exclude j x y (Or.inr rfl) (List.mem_cons.mp hx) (List.mem_cons.mp hy))
  have right := nodup_sep g (List.nodup_cons.mp nd).2 (fun x hx y hy =>
    exclude i x y (Or.inl rfl) (by simpa [or_comm] using hx) (by simpa [or_comm] using hy))
  have pos : mid≠[] := by
    intro empty; have sz := congrArg List.length empty
    change (q++p).length=0 at sz
    simp only [List.length_append,List.length_cons] at sz many; omega
  have sep : separated (g j::(mid.map g++[g i])) := by
    apply (sep_chain _).mpr
    cases e : mid with
    | nil => contradiction
    | cons a s =>
      rw [e] at left right
      exact List.isChain_cons_cons.mpr ⟨(List.pairwise_cons.mp left).1 _ (by simp),by simpa using right.isChain⟩
  apply endpoints_distinct (g j) (g i) (mid.map g) (no _) sep _ _ (MullerSchupp.ParentCosets.related_symm r)
  · intro z hz
    have listEq : g j::(mid.map g++[g i])=(((j::mid)++[i]).map g) := by simp
    rw [listEq] at hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact live _ (rot.mem_iff.mp hv)
  · intro n
    let P := pure (p.map g++[g i]) n
    let Q := pure (g j::q.map g) n
    have orig : P*Q=1 := by
      simpa [P,Q,pure_product,List.map_append,mul_assoc] using unit n
    have rev : Q*P=1 := mul_eq_one_comm.mp orig
    simpa [P,Q,pure_product,mid,List.map_append,mul_assoc] using rev

#print axioms at_most_two
end WNPlane.ShortCoset
