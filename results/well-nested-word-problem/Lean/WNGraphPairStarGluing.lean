import WNGraphPairStarEquations
namespace WellNestedWordProblem.GraphPair
variable {S I T:Type} [Fintype S]

abbrev Vertices (x:S→ℕ) := Σs,Fin (x s)
abbrev Incidences (x d:S→ℕ) := Σs,Fin (x s) × Fin (d s)

def origin {x d:S→ℕ} (h:Incidences x d) : Vertices x := ⟨h.1,h.2.1⟩

theorem incidence_count (x d:S→ℕ) : Fintype.card (Incidences x d)=total d x := by
  simp [Incidences,total,Fintype.card_sigma]

/-- A matching specifies the directed multigraph: its vertices are
individual copies of stars, its i-edges are outgoing incidences, and
the target of an edge is the origin of its matched incoming incidence. -/
structure Gluing (P:Stars S I T) (x:S→ℕ) where
  matchEdge : ∀i,Incidences x (fun s=>P.outgoing s i) ≃ Incidences x (fun s=>P.incoming s i)

abbrev Edges (P:Stars S I T) (x:S→ℕ) := Σi,Incidences x (fun s=>P.outgoing s i)

def Gluing.src {P:Stars S I T} {x:S→ℕ} (_:Gluing P x) (e:Edges P x) : Vertices x := origin e.2
def Gluing.dst {P:Stars S I T} {x:S→ℕ} (g:Gluing P x) (e:Edges P x) : Vertices x := origin (g.matchEdge e.1 e.2)

theorem equation_iff_gluable (P:Stars S I T) (base:T) (x:S→ℕ) :
    x∈solutions (defect P base) ↔ Nonempty (Gluing P x) ∧
      ∀t,Fintype.card (Incidences x (fun s=>P.turns s t))=total (fun s=>P.turns s base) x := by
  classical
  rw [equations]; simp only [incidence_count]
  constructor
  · rintro ⟨matched,adm⟩
    exact ⟨⟨⟨fun i=>Fintype.equivOfCardEq (by rw [incidence_count,incidence_count,matched i])⟩⟩,adm⟩
  · rintro ⟨⟨m⟩,adm⟩
    exact ⟨fun i=>by simpa only [incidence_count] using Fintype.card_congr (m.matchEdge i),adm⟩

/-- At every particular copy of a star, both incident edge lists
have exactly their prescribed sizes, including loops and parallel edges. -/
def Gluing.outStar {P:Stars S I T} {x:S→ℕ} (g:Gluing P x) (u:Vertices x) (i:I) :
    Fin (P.outgoing u.1 i) ≃ {h:Incidences x (fun s=>P.outgoing s i) // g.src ⟨i,h⟩=u} where
  toFun k := ⟨⟨u.1,u.2,k⟩,by cases u; rfl⟩
  invFun h := by
    obtain ⟨⟨s,j,k⟩,eq⟩ := h
    change (⟨s,j⟩:Vertices x)=u at eq
    subst u; exact k
  left_inv := by cases u; intro k; rfl
  right_inv := by
    rintro ⟨⟨s,j,k⟩,eq⟩
    change (⟨s,j⟩:Vertices x)=u at eq
    subst u; rfl

def Gluing.inStar {P:Stars S I T} {x:S→ℕ} (g:Gluing P x) (u:Vertices x) (i:I) :
    Fin (P.incoming u.1 i) ≃ {h:Incidences x (fun s=>P.outgoing s i) // g.dst ⟨i,h⟩=u} := by
  let m := g.matchEdge i
  let P' : Stars S I T := ⟨P.incoming,P.outgoing,P.turns⟩
  let g' : Gluing P' x := ⟨fun l=>(g.matchEdge l).symm⟩
  apply (g'.outStar u i).trans
  refine {
    toFun := fun h=>⟨m.symm h.val,?_⟩
    invFun := fun h=>⟨m h.val,h.property⟩
    left_inv := fun h=>Subtype.ext (m.apply_symm_apply _)
    right_inv := fun h=>Subtype.ext (m.symm_apply_apply _) }
  change origin (m (m.symm h.val))=u
  rw [m.apply_symm_apply]; exact h.property

/-- A nonempty cone of star counts has a finite gluing that realizes
the greatest rational rank among all gluings of common positive boundary
degree. -/
theorem maximal_gluing (P:Stars S I T) (base:T) (chi:S→ℚ) (covers:∀s:S,∃t,0<P.turns s t)
    (live:∃x∈solutions (defect P base),x≠0) :
    ∃(w:S→ℕ) (_:Gluing P w) (n:ℕ),0<n ∧
      (∀t,Fintype.card (Incidences w (fun s=>P.turns s t))=n) ∧
      ∀(x:S→ℕ) (_:Gluing P x) (d:ℕ),0<d →
        (∀t,Fintype.card (Incidences x (fun s=>P.turns s t))=d) →
        rationalTotal chi x/d≤rationalTotal chi w/n := by
  obtain ⟨w,feas,nz,maximal⟩ := maximal_star_counts P base chi covers live
  obtain ⟨⟨g⟩,deg⟩ := (equation_iff_gluable P base w).mp feas
  refine ⟨w,g,_,degree_pos P base covers feas nz,deg,?_⟩
  intro x h d pos hdeg
  have deq := (incidence_count x (fun s=>P.turns s base)).symm.trans (hdeg base)
  have fx := (equation_iff_gluable P base x).mpr ⟨⟨h⟩,fun t=>(hdeg t).trans deq.symm⟩
  have xn:x≠0 := by rintro rfl; simp [total] at deq; omega
  simpa only [deq] using maximal x fx xn

end WellNestedWordProblem.GraphPair
#print axioms WellNestedWordProblem.GraphPair.maximal_gluing
