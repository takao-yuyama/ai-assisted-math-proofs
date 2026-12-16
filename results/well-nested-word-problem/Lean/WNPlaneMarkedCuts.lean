import WNPlaneMarkedSkeleton
import WNPlaneMarkedSlices

namespace WNPlane.MarkedTemplate
open WellNestedMCFG Contexts PowerCoding MarkedRepetition WellNestedWordProblem.OrderedBranch Circular
open WellNestedWordProblem.OrderedBranch.Pumping (Witness)
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.ParentCosets (InfiniteOrder)
attribute [local instance] WNPlane.projectInstance
variable {G T N:Type} [Group G]

def lit (t:T) : Atom T := .inl (.inl t)

theorem pin_mem (m:T→ℕ) (t:T) (only:∀s,0 < m s→s=t) (rs:Tuple (T⊕ℕ)) (pos:0<size (tweight m) rs) :
    lit t∈skeleton rs (List.range rs.length) := by
  have leaf (l:List (T⊕ℕ)) (h:0<WellNestedWordProblem.MCFG.value (tweight m) l) : t∈l.filterMap Sum.getLeft? := by
    induction l with
    | nil => exact (Nat.not_lt_zero _ h).elim
    | cons s l ih => cases s with
      | inr i => apply ih; simpa only [WellNestedWordProblem.MCFG.value_cons,tweight,Sum.elim_inr,Nat.zero_add] using h
      | inl s =>
        change 0 < m s+WellNestedWordProblem.MCFG.value (tweight m) l at h
        change t∈s::l.filterMap Sum.getLeft?
        by_cases hs:0 < m s
        · rw [only s hs]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (by omega))
  have h := leaf rs.flatten pos
  rw [←all_literals] at h
  obtain ⟨s,hs,e⟩ := List.mem_filterMap.mp h
  cases s with
  | inl s => cases s with
    | inl x => exact Option.some.inj e ▸ hs
    | inr i => cases e
  | inr i => cases e

private theorem pin_order (p q r:List (Token T)) (ok:((p++Y::(q++X::r)).map tag).Pairwise (·≤·)) : False := by
  rw [List.map_append] at ok
  have tail := (List.pairwise_append.mp ok).2.1
  have bad := (List.pairwise_cons.mp tail).1 (tag (X (T:=T))) (List.mem_map.mpr ⟨_,List.mem_append_right _ List.mem_cons_self,rfl⟩)
  exact (by decide : ¬((2:Fin 4)≤0)) bad

theorem split_pins (w:List (Atom (Token T))) (hx:lit X∈w) (hy:lit Y∈w) (pre post:List (Token T)) (r b:Tuple (Token T))
    (sorted:((pre++w.flatMap (readAt r b)++post).map tag).Pairwise (·≤·)) :
    ∃l s t,w=l++lit X::(s++lit Y::t) := by
  obtain ⟨l,t,e⟩ := List.append_of_mem hx
  rw [e] at hy sorted ⊢
  rcases List.mem_append.mp hy with inL|inT
  · obtain ⟨u,v,le⟩ := List.append_of_mem inL
    rw [le] at sorted
    have fixed (z:Token T) : readAt r b (lit z)=[z] := rfl
    simp only [List.flatMap_append,List.flatMap_cons,fixed,List.append_assoc,List.cons_append,List.nil_append] at sorted
    exact (pin_order (pre++u.flatMap (readAt r b)) (v.flatMap (readAt r b)) (t.flatMap (readAt r b)++post)
      (by simpa only [List.append_assoc] using sorted)).elim
  · have inTail : lit (Y (T:=T))∈t := (List.mem_cons.mp inT).resolve_left (by intro impossible; cases impossible)
    obtain ⟨u,v,h⟩ := List.append_of_mem inTail
    exact ⟨l,u,v,by rw [h]⟩

theorem realization {Γ:Grammar (Token T) N} (wn:Γ.WellNested) {n:N} {O} (br:Branch Γ n O)
    (rs:Tuple (Token T⊕ℕ)) (r:Tuple (Token T)) (l s t:List (Atom (Token T)))
    (cut:skeleton rs (List.range (Γ.arity n))=l++lit X::(s++lit Y::t)) :
    ∃pre post,render O (plug rs r)=pre++X::(s.flatMap (readAt r (Circular.exterior O))++Y::post) := by
  obtain ⟨P,Q,eq⟩ := word wn br rs r
  refine ⟨P++l.flatMap (readAt r (Circular.exterior O)),t.flatMap (readAt r (Circular.exterior O))++Q,?_⟩
  rw [eq,cut]; simp [lit,readAt,block,List.append_assoc]

theorem read_segment (ev:T→G) (a b:G) (p:ℕ) (u:List T) (q:ℕ) (v:List T) (l s r:List (Token T))
    (eq:encode p u q v=l++X::(s++Y::r)) :
    ∃i j:ℕ,read (evalTok ev a b) (X::s)=(a⁻¹)^i*read ev u*b^j := by
  obtain ⟨i,j,part⟩ := PowerCoding.marked_interval p u q l s r v eq
  exact ⟨i,j,by
    have e := eval_encode ev a b i u j []
    rw [part]
    have last : read ev []=(1:G) := rfl
    rw [last,mul_one] at e
    simpa only [encode,List.map_nil,List.append_nil,X,Y,inv_pow] using e⟩

#print axioms split_pins
#print axioms realization
end WNPlane.MarkedTemplate
