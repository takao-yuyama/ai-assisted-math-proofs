import WNGeometryCyclicWallTree

/-! A rich two-sided orbit of compatible almost-invariant cuts gives
an action with no global vertex or unoriented edge fixed. -/
namespace WellNestedWordProblem.Geometry.CyclicWallTree
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry.RayBoundary Set MullerSchupp.NestedWallTree
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G} {f:G→Bool} {h:G}
variable {raw:∀g u:G,Compatible {x:G | f (g*x)=true} {x:G | f (u*x)=true}}
variable (I:Invariant (system f raw)) (m:MullerSchupp.CenterGeometry.Marking ev)
variable (stable:∀k:Int,∀x:G,f (h^k*x)=f x)
variable (small:∀x:G,{v:Schreier.Vertex h | flip f (Schreier.normal m h v) x=true}.Finite)
variable (rich:∀F:Finset (Schreier.Vertex h),∀b:Bool,∃g:G,Schreier.vertex h g∉F ∧ f g=b)

theorem pull_at (a g:G) : pull I a (atWall f g)=atWall f (g*a) := by
  apply (system f raw).ext; intro x
  exact (pull_side I a (atWall f g) x).trans (shift f g a x).symm

include stable in
theorem label_coset {g u:G} (eq:Schreier.vertex h g=Schreier.vertex h u) :
    atWall f g=atWall f u := by
  obtain ⟨k,rfl⟩ := (Schreier.same_coset h _ _).mp eq
  apply Subtype.ext; funext x; simp [atWall,flip,mul_assoc,stable]

include small rich in
theorem finite_fiber (w:Wall f) :
    {v:Schreier.Vertex h | atWall f (Schreier.normal m h v)=w}.Finite := by
  classical
  obtain ⟨_,g,rfl⟩:=w
  obtain ⟨y,_,other⟩ := rich ∅ (!f g)
  let x:=g⁻¹*y
  have mark:flip f g x=true := by simp [flip,x,other]
  apply (small x).subset
  intro v eq; change atWall f (Schreier.normal m h v)=atWall f g at eq
  exact (congrArg (fun z:Wall f=>z.val x) eq).trans mark

include small rich in
theorem finite_labels (ws:List (Wall f)) :
    {v:Schreier.Vertex h | atWall f (Schreier.normal m h v)∈ws}.Finite := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simpa only [List.mem_cons,Set.ofPred_or] using (finite_fiber m small rich w).union ih

include m stable small rich in
theorem no_fixed_vertex :
    ¬∃v:Vertex (system f raw),∀g:G,move I g v=v := by
  classical
  rintro ⟨v,fixed⟩
  obtain ⟨ws,cover⟩:=v.finite
  let w:=atWall f 1
  let b:=!(v.ori w ^^ f 1)
  obtain ⟨g,out,bit⟩ := rich (finite_labels m small rich ws).toFinset b
  have eq:=congrArg (fun t:Vertex (system f raw)=>t.ori w) (fixed g)
  change (v.ori (pull I g w) ^^ flip f 1 g)=v.ori w at eq
  have yes : v.ori (pull I g w)=true := by
    simp only [flip,one_mul,bit,b] at eq
    exact (show ∀a y c:Bool,(a ^^ ((!(y ^^ c)) ^^ c))=y → a=true by decide) _ _ _ eq
  have lim:=cover _ yes
  have pw: pull I g w=atWall f g := by simpa [w] using pull_at I g (1:G)
  rw [pw] at lim; apply out
  apply (finite_labels m small rich ws).mem_toFinset.mpr
  change atWall f (Schreier.normal m h (Schreier.vertex h g))∈ws
  have same : atWall f (Schreier.normal m h (Schreier.vertex h g))=atWall f g := label_coset stable (Schreier.normal_coset m h _)
  rw [same]; exact lim

include m stable small rich in
theorem no_fixed_wall (w:Wall f) : ¬∀g:G,pull I g w=w := by
  classical
  rintro fixed
  obtain ⟨_,a,rfl⟩:=w
  obtain ⟨g,out,_⟩:=rich (finite_fiber m small rich (atWall f a)).toFinset true
  have eq : pull I (a⁻¹*g) (atWall f a)=atWall f a := fixed (a⁻¹*g)
  rw [pull_at] at eq; simp only [mul_inv_cancel_left] at eq
  apply out; apply (finite_fiber m small rich (atWall f a)).mem_toFinset.mpr
  exact (label_coset stable (Schreier.normal_coset m h _)).trans eq

include m stable small rich in
theorem no_fixed_edge {u v:Vertex (system f raw)} (adj:(tree (system f raw)).Adj u v) :
    ¬∀g:G,(move I g u=u ∧ move I g v=v) ∨ (move I g u=v ∧ move I g v=u) := by
  rintro fixed
  obtain ⟨w,e⟩ := (flip_iff (system f raw) u v).mpr adj
  apply no_fixed_wall I m stable small rich w; intro g
  have tr:=moved_flip I g⁻¹ e
  change FlipsAt (system f raw) (move I g⁻¹ u) (move I g⁻¹ v) (pull I (g⁻¹)⁻¹ w) at tr
  rw [inv_inv] at tr
  by_contra bad
  have same:=e.2 _ bad
  rcases fixed g⁻¹ with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b] at tr; exact tr.1 same
  · rw [a,b] at tr; exact tr.1 same.symm

theorem cocompact : MullerSchupp.GroupTree.FiniteOrbits (action I) := by
  apply finite_orbits; refine ⟨[atWall f 1],?_⟩
  rintro ⟨_,g,rfl⟩; refine ⟨atWall f 1,by simp,g⁻¹,?_⟩; change pull I g⁻¹ (atWall f g)=atWall f 1; rw [pull_at,mul_inv_cancel]

#print axioms no_fixed_vertex
#print axioms no_fixed_edge
end WellNestedWordProblem.Geometry.CyclicWallTree
