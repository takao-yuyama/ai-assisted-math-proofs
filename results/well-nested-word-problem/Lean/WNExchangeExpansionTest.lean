import WNExchangeAllProducts
import WNExchangeExpand

/-! The all-subproducts event supplies every diagonal identity in the one
root that needs expansion. The other signed root occurrences can be left
unchanged as the exterior word. -/
namespace WellNestedWordProblem.Exchange.ExpansionTest
open WellNestedWordProblem.Exchange.AllProducts WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Expand WellNestedWordProblem.Exchange.Minority WellNestedWordProblem.Exchange.Baseline
variable {G T I : Type} [Group G]

omit [Group G] in
theorem choose_sublist {xs ys : List G} (sub : xs.Sublist ys) : ∃ bits, picked ys bits=xs := by
  induction sub with
  | slnil => exact ⟨[],rfl⟩
  | cons a h ih => obtain ⟨bs,eq⟩ := ih; exact ⟨false::bs,eq⟩
  | cons_cons a h ih => obtain ⟨bs,eq⟩ := ih; exact ⟨true::bs,congrArg (a::·) eq⟩

def op (u v : G) (cs : List (G×Bool)) : Op cs.length G where
  u := u
  v := v
  coeff j := cs[j].1
  sign j := cs[j].2

def tailValue (cs : List (G×Bool)) (g : G) := (cs.map (fun q => conjugate q.1 (signed q.2 g))).prod

theorem detach (f : T→G) (pairs : List (T×T)) (c : G) (qs : List (Bool×G))
    (all : test f pairs ((true,c)::qs)) :
    let x₀ := ((select pairs []).map f).prod
    let cs := conjugators x₀ (x₀*c) qs
    ∀ part : List G, part.Sublist (alternatives f 1 pairs) → part.prod*tailValue cs part.prod=1 := by
  intro x₀ cs part sub
  obtain ⟨bs,eq⟩ := choose_sublist sub
  have h := all bs
  simpa [eq,cs,x₀,tailValue,conjugators,signed,conjugate] using h

theorem diagonal_for (cs : List (G×Bool)) (pre row post : List G) (u v : G)
    (u_in : u∈pre) (v_in : v∈post)
    (all : ∀ t : List G, t.Sublist (pre++row++post) → t.prod * tailValue cs t.prod=1) :
    (op u v cs).apply (fun _ => row.prod)=row.prod := by
  have part := (List.singleton_sublist.mpr u_in).append (List.Sublist.refl row) |>.append (List.singleton_sublist.mpr v_in)
  have eq := all (([u]++row)++[v]) part
  simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one] at eq
  apply diagonal
  change u*row.prod*v * ((List.finRange cs.length).map _).prod=1
  have map : (List.finRange cs.length).map (fun j => conjugate cs[j].1 (signed cs[j].2 (u*row.prod*v))) =
        cs.map (fun q => conjugate q.1 (signed q.2 (u*row.prod*v))) := by
    rw [←List.ofFn_eq_map]
    conv_rhs => rw [←List.ofFn_getElem (xs:=cs),List.map_ofFn]
    rfl
  simpa only [op,map,tailValue] using eq

/-- The addressed operators may select different left and right auxiliary
changes at each node. Only the first positive occurrence is expanded. -/
theorem only_first (cs : List (G×Bool)) (pre row post : List G) (tree : Tree cs.length I)
    (u v : List (Fin cs.length)→G) (left : ∀ p, u p∈pre) (right : ∀ p, v p∈post)
    (all : ∀ t : List G, t.Sublist (pre++row++post) → t.prod * tailValue cs t.prod=1) :
    evaluate (fun p => op (u p) (v p) cs) (fun _ => row.prod) tree * tailValue cs row.prod=1 := by
  have fix (p) := diagonal_for cs pre row post (u p) (v p) (left p) (right p) all
  have same (t : Tree cs.length I) (ops : List (Fin cs.length)→ Op cs.length G)
      (fixed : ∀ p, (ops p).apply (fun _ => row.prod) = row.prod) : evaluate ops (fun _ => row.prod) t = row.prod := by
    induction t generalizing ops with
    | leaf => rfl
    | node f ih =>
      change (ops []).apply _ = row.prod
      exact (congrArg (Op.apply (ops [])) (funext (fun j => ih j _ (fun p => fixed (j::p))))).trans (fixed [])
  rw [same _ _ fix]
  exact all row ((List.sublist_append_right pre row).trans (List.sublist_append_left _ post))

#print axioms only_first
end WellNestedWordProblem.Exchange.ExpansionTest
