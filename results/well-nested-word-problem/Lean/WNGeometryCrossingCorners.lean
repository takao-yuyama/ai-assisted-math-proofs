import WNGeometryCrossingSides

/-! Two crossing cut pairs decompose the continuum into four closed
connected sets. This remains true when the interiors of these four
pieces are disconnected. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type} [TopologicalSpace X]

theorem leaf_piece {A B:Set X} (a:X) (closedA:IsClosed A) (closedB:IsClosed B)
    (glue:A∩B⊆{a}) (aa:a∈A) (whole:IsPreconnected (A∪B)) : IsPreconnected A := by
  classical
  apply isPreconnected_closed_iff.mpr
  intro U V u v cover hu hv
  have argue (U V:Set X) (u:IsClosed U) (v:IsClosed V) (cover:A⊆U∪V)
      (hu:(A∩U).Nonempty) (hv:(A∩V).Nonempty) (pin:a∈U) : (A∩(U∩V)).Nonempty := by
    have cov:A∪B⊆((A∩U)∪B)∪(A∩V) := by
      intro x xab; rcases xab with xa|xb
      · exact (cover xa).elim (fun xu=>Or.inl (Or.inl ⟨xa,xu⟩)) (fun xv=>Or.inr ⟨xa,xv⟩)
      · exact Or.inl (Or.inr xb)
    obtain ⟨x,_,xu,xv⟩:=isPreconnected_closed_iff.mp whole _ _ ((closedA.inter u).union closedB) (closedA.inter v)
      cov (by obtain ⟨x,ha,h⟩:=hu; exact ⟨x,Or.inl ha,Or.inl ⟨ha,h⟩⟩) (by obtain ⟨x,ha,h⟩:=hv; exact ⟨x,Or.inl ha,ha,h⟩)
    refine ⟨x,xv.1,?_,xv.2⟩
    rcases xu with xu|xb
    · exact xu.2
    · have same:x=a := glue ⟨xv.1,xb⟩; exact same ▸ pin
  rcases cover aa with first|second
  · exact argue U V u v cover hu hv first
  · obtain ⟨x,ha,hv,hu⟩:=argue V U v u (by simpa only [union_comm V U] using cover) hv hu second
    exact ⟨x,ha,hu,hv⟩

theorem closed_component {p q u:X} (hu:u∈({p,q}:Set X)ᶜ)
    (both:p∈closure (connectedComponentIn ({p,q}:Set X)ᶜ u) ∧ q∈closure (connectedComponentIn ({p,q}:Set X)ᶜ u)) :
    closure (connectedComponentIn ({p,q}:Set X)ᶜ u)=connectedComponentIn ({p,q}:Set X)ᶜ u ∪ {p,q} := by
  classical
  let Y:=({p,q}:Set X)ᶜ; let A:=connectedComponentIn Y u
  apply Subset.antisymm
  · intro x hx; by_cases inside:x∈({p,q}:Set X)
    · exact Or.inr inside
    · left
      have i:A⊆closure A∩Y := fun _ ha=>⟨subset_closure ha,connectedComponentIn_subset _ _ ha⟩
      exact (isPreconnected_connectedComponentIn.subset_closure i inter_subset_left).subset_connectedComponentIn
        (i (mem_connectedComponentIn hu)) inter_subset_right ⟨hx,inside⟩
  · refine union_subset subset_closure ?_; intro x hx
    rcases hx with rfl|eq
    · exact both.1
    · exact (show x=q from eq) ▸ both.2

def corner (p q a b:X) := closure (connectedComponentIn ({p,q}:Set X)ᶜ a) ∩ closure (connectedComponentIn ({a,b}:Set X)ᶜ p)

theorem connected_corner {p q a b:X} (dis:Disjoint ({a,b}:Set X) {p,q})
    (left:TwoSides p q a b) (right:TwoSides a b p q)
    (endsA:p∈closure (connectedComponentIn ({p,q}:Set X)ᶜ a) ∧ q∈closure (connectedComponentIn ({p,q}:Set X)ᶜ a))
    (endsB:∀u∈({a,b}:Set X)ᶜ,a∈closure (connectedComponentIn ({a,b}:Set X)ᶜ u) ∧ b∈closure (connectedComponentIn ({a,b}:Set X)ᶜ u)) :
    IsConnected (corner p q a b) := by
  classical
  let P:=({p,q}:Set X); let Q:=({a,b}:Set X)
  let A:=connectedComponentIn Pᶜ a
  let B:=connectedComponentIn Qᶜ p; let E:=connectedComponentIn Qᶜ q
  have aQ:a∈Q := by simp [Q]
  have bQ:b∈Q := by simp [Q]
  have aY:a∈Pᶜ := Set.disjoint_left.mp dis aQ
  have bY:b∈Pᶜ := Set.disjoint_left.mp dis bQ
  have pn:p∈Qᶜ := Set.disjoint_left.mp dis.symm (by simp)
  have qn:q∈Qᶜ := Set.disjoint_left.mp dis.symm (by simp)
  have ha:closure A=A∪P := closed_component aY endsA
  have hb:closure B=B∪Q := closed_component pn (endsB _ pn)
  have he:closure E=E∪Q := closed_component qn (endsB _ qn)
  have db:Disjoint B E := Set.disjoint_left.mpr (fun x hu hv=>right.1 ((connectedComponentIn_eq hu).trans (connectedComponentIn_eq hv).symm ▸ mem_connectedComponentIn qn))
  have all:closure B∪closure E=univ := by
    rw [hb,he]; apply eq_univ_of_forall; intro x
    by_cases h:x∈Q
    · exact Or.inl (Or.inr h)
    · have s:x∈B∪E := right.2 ▸ h
      exact s.elim (fun k=>Or.inl (Or.inl k)) (fun k=>Or.inr (Or.inl k))
  have glue:(closure A∩closure B)∩(closure A∩closure E)⊆{a} := by
    intro x m
    have qx:x∈Q := by
      by_contra out
      have bu:x∈closure B:=m.1.2; have eu:x∈closure E:=m.2.2
      rw [hb] at bu; rw [he] at eu; exact Set.disjoint_left.mp db (bu.resolve_right out) (eu.resolve_right out)
    rcases qx with eq|eq
    · exact eq
    · have bad:b∈closure A := (show x=b from eq) ▸ m.1.1
      rw [ha] at bad; exact False.elim (left.1 (bad.resolve_right bY))
  have aA:a∈closure A:=subset_closure (mem_connectedComponentIn aY)
  have aB:a∈closure B:= (endsB _ pn).1
  refine ⟨⟨a,aA,aB⟩,?_⟩
  apply leaf_piece a (isClosed_closure.inter isClosed_closure) (isClosed_closure.inter isClosed_closure) glue ⟨aA,aB⟩
  rw [←inter_union_distrib_left,all,inter_univ]; exact isPreconnected_connectedComponentIn.closure

#print axioms connected_corner
end WellNestedWordProblem.Geometry.RayBoundary
