import WNPlaneActiveDirections
import WNPlanePrefixDirections
import WNPlaneSimultaneousRays

/-! At a branching node of the power-product expansion, one varying child
forces every child to vary. The node value is nonconstant on every infinite
arithmetic progression. This lemma uses the previously proved chart,
direction-separation and shorter-word arguments. -/
namespace WNPlane.ActiveNode
open WellNestedMCFG WellNestedWordProblem.Geometry.Itineraries
open ActiveDirections ShortCoset Transversal WellNestedWordProblem.PowerRays
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.ParentCosets (E Related InfiniteOrder)
attribute [local instance] WNPlane.projectInstance
variable {I G T : Type} [Group G]

def node (x : G) (w : List I) (P : I→ℕ→G) (n : ℕ) :=
  x*(w.map (fun i => P i n)).prod*x⁻¹

private theorem pure_prod (v : List G) (n : ℕ) :
    pure v n=(v.map (fun g => g^n)).prod := by
  induction v with
  | nil => rfl
  | cons g v ih =>
    change MullerSchupp.ParentCosets.pow g n*pure v n=g^n*(v.map (fun g => g^n)).prod
    rw [natPow_project,ih]

theorem active_node {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    {S : Set G} (fin : S.Finite) (gen : Subgroup.closure S=⊤)
    (lines : MullerSchupp.ParentCosets.LocalLines G) {M : ℕ} (no : NoShortIdentity G M)
    (w : List I) (len : w.length<M) (a x : G) (infA : InfiniteOrder a) (angle : E a x)
    (lab base : I→G) (infB : ∀i∈w,InfiniteOrder (lab i)) (old : ∀i∈w,E (lab i) (base i))
    (distinct : (full base lab 1 w).Pairwise (fun u v => ¬Related u v))
    (different : ∀b∈full base lab 1 w,¬Related a b)
    (l : I→List (Atom G Unit)) (inH : ∀i∈w,∀n,E (lab i) (polynomial (l i) n))
    (parent : ∀n,E a (node x w (fun i => polynomial (l i)) n))
    (growA : RelativePolynomial S (commensuratorSubgroup a))
    (growB : ∀i∈w,RelativePolynomial S (commensuratorSubgroup (lab i)))
    (active : I→Bool) (nonempty : ∃i∈w,active i=true)
    (live : ∀i∈w,active i=true→Persistent (polynomial (l i)))
    (dead : ∀i∈w,active i=false→∀n,polynomial (l i) n=base i) :
    (∀i∈w,active i=true) ∧ Persistent (node x w (fun i => polynomial (l i))) := by
  classical
  let P i := polynomial (l i)
  let F := node x w P
  let activeCount := (w.filter active).length
  have cardpos : 0<activeCount := by
    obtain ⟨i,hi,h⟩ := nonempty
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hi,h⟩))
  have candidate (t h : ℕ) (hp : 0<h) :
      ∃ u k : ℕ, 0<k ∧ ∃ v : List G, v.length=activeCount ∧ separated v ∧ (∀b∈v,InfiniteOrder b) ∧
        (∀ b bs,v=b::bs → ¬Related a b) ∧
        ∀s:ℕ,pure v s*F (t+u*h)=F (t+(u+s*k)*h) := by
    obtain ⟨u,k,kp,rays⟩ := simultaneous_polynomials m wp w l (fun i => commensuratorSubgroup (lab i))
      fin gen growB inH t h hp
    let start := t+u*h
    let step := k*h
    let cur i := P i start
    let c (i:I) := if hi:i∈w then (rays i hi).choose else 1
    have spec (i : I) (hi : i∈w) :
        E (lab i) (c i) ∧ ∀s:ℕ,P i (start+s*step)=c i^s*cur i := by
      rw [show c i=(rays i hi).choose by simp [c,hi]]
      exact ⟨(rays i hi).choose_spec.1,(rays i hi).choose_spec.2⟩
    let inc (i:I) := if active i then some (c i) else none
    have activeOf {i : I} {d : G} (e : inc i=some d) : active i=true ∧ c i=d := by
      by_cases yes : active i=true <;> simp [inc,yes] at e
      exact ⟨yes,e⟩
    have fixed (i : I) (hi : i∈w) (e : inc i=none) : cur i=base i := by
      by_cases yes : active i=true
      · simp [inc,yes] at e
      · exact dead i hi (Bool.eq_false_iff.mpr yes) _
    have live' (i : I) (hi : i∈w) (d : G) (e : inc i=some d) : InfiniteOrder d := by
      obtain ⟨yes,rfl⟩ := activeOf e
      exact infinite_increment (live i hi yes) (Nat.mul_pos kp hp) (spec i hi).2
    have match' (i : I) (hi : i∈w) (d : G) (e : inc i=some d) : Related d (lab i) := by
      have eq := (activeOf e).2
      exact MullerSchupp.ParentCosets.related_symm (lines (infB i hi) (eq ▸ (spec i hi).1) (live' i hi d e))
    let v := transported cur inc x w
    have count : v.length=activeCount := by
      rw [show v.length=(w.filter (fun i => (inc i).isSome)).length from length_transported _ _ _ _]
      apply congrArg List.length
      apply List.filter_congr
      intro i _; cases e : active i <;> simp [inc,e]
    refine ⟨u,k,kp,v,count,active_separated base cur lab inc w fixed match' (fun i hi => ⟨inH i hi _,old _ hi⟩) distinct x,
      infinite_transported cur inc x w live',fun b bs eq => first_apart base cur lab inc w x a fixed match' angle different eq,?_⟩
    intro s
    have adj (i:I) (hi:i∈w) : advance cur inc s i=P i (start+s*step) := by
      by_cases yes : active i=true
      · simpa [advance,inc,yes] using ((spec i hi).2 s).symm
      · simp [advance,inc,yes,cur,P,dead i hi (Bool.eq_false_iff.mpr yes)]
    have val := expanded_product cur inc s x w
    rw [show w.map (advance cur inc s)=w.map (fun i => P i (start+s*step)) from List.map_congr_left adj] at val
    rw [show t+(u+s*k)*h=start+s*step by dsimp [start,step]; ring]
    change pure v s*((x*(w.map cur).prod)*x⁻¹)=_ * x⁻¹
    rw [←mul_assoc,pure_prod,val]
  constructor
  · apply List.length_filter_eq_length_iff.mp
    by_contra ne
    have sm : activeCount<w.length := lt_of_le_of_ne (List.length_filter_le _ _) ne
    obtain ⟨u,k,_,v,sz,red,alive,first,ident⟩ := candidate 0 1 (by decide)
    cases v with
    | nil => simp at sz; omega
    | cons b bs =>
      have canon (s : ℕ) : pure (b::bs) s∈commensuratorSubgroup a := by
        have diff := congrArg (·*(F (0+u*1))⁻¹) (ident s)
        rw [mul_inv_cancel_right] at diff
        rw [diff]
        exact (commensuratorSubgroup a).mul_mem (parent _) ((commensuratorSubgroup a).inv_mem (parent _))
      have impossible := no_short_coset m wp fin gen (commensuratorSubgroup a) growA a
        (fun c hc ic => lines infA hc ic) no b bs (by omega) red alive (first _ _ rfl) 0 1 (by decide) 1
      exact impossible (by intro n; simpa using canon n)
  · intro t h hp constant
    obtain ⟨u,k,kp,v,sz,red,alive,_,ident⟩ := candidate t h hp
    apply no v (by omega) (by have := List.length_filter_le active w; omega) red alive
    intro s
    have e := ident s
    change pure v s*node x w P _=node x w P _ at e
    rw [constant,constant] at e
    exact mul_right_cancel (b:=F t) (by simpa using e)

#print axioms active_node
end WNPlane.ActiveNode
