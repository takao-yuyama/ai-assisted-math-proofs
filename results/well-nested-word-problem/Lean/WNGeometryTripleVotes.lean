import WNGeometryBoundaryTriples
import WNGeometryPoleOrbits

/-! A boundary cut produces actual group walls via the majority side
of a translated triple. For a fixed pair of group vertices, only
finitely many translates of the cyclic wall distinguish their triples. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product Set
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

def Triple.map {X Y:Type} (t:Triple X) (f:X→Y) (inj:Function.Injective f) : Triple Y :=
  ⟨f t.a,f t.b,f t.c,fun e=>t.ab (inj e),fun e=>t.ac (inj e),fun e=>t.bc (inj e)⟩

private theorem Triple.congr {X:Type} (t:Triple X) {f g:X→Prop} (eq:∀x,f x ↔ g x) : t.two f ↔ t.two g :=
  ⟨t.mono (fun x=>(eq x).mp),t.mono (fun x=>(eq x).mpr)⟩

theorem Triple.compatible {X Z:Type} (t:Triple X) (act:Z→X→X) {U V:Set X} (compatible:Compatible U V) :
    Compatible {z:Z | t.two (fun x=>act z x∈U)} {z:Z | t.two (fun x=>act z x∈V)} := by
  classical
  rcases compatible with dis|sub|sub|all
  · left; apply Set.disjoint_left.mpr; intro z h v
    exact (t.not_two _).mpr (t.mono (fun w (inU:act z w∈U)=>fun inV=>Set.disjoint_left.mp dis inU inV) h) v
  · exact Or.inr (Or.inl (fun z h=>t.mono (fun i=>@sub (act z i)) h))
  · exact Or.inr (Or.inr (Or.inl (fun z h=>t.mono (fun i=>@sub (act z i)) h)))
  · right; right; right; apply eq_univ_of_forall; intro z
    by_cases inU:t.two (fun w=>act z w∈U)
    · exact Or.inl inU
    · right; change t.two (fun w=>act z w∈V); apply t.mono _ ((t.not_two _).mp inU)
      intro x missing; exact (show act z x∈U∪V from all ▸ mem_univ _).resolve_left missing

private theorem same_bit {a b:Prop} [Decidable a] [Decidable b] (h:a↔b) : decide a=decide b := by
  by_cases t:a
  · simp [t,h.mp t]
  · have n:¬b := fun b'=>t (h.mpr b')
    simp [t,n]

noncomputable def vote (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (t:Triple (Boundary (wordDistance m) (1:G))) (S:Set (Boundary (wordDistance m) (1:G))) (g:G) : Bool := by
  classical exact decide (t.two (fun w=>(boundaryAction m C hyp g) w∈S))

theorem vote_coset (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) {h:G}
    (S:Set (Boundary (wordDistance m) (1:G))) (stable:∀n:Int,∀w,(boundaryAction m C hyp (h^n)) w∈S ↔ w∈S)
    (t:Triple (Boundary (wordDistance m) (1:G))) {g v:G} (eq:Schreier.vertex h g=Schreier.vertex h v) :
    vote m C hyp t S v=vote m C hyp t S g := by
  classical
  obtain ⟨n,rfl⟩ := (Schreier.same_coset h g v).mp eq
  unfold vote; apply same_bit; apply t.congr
  intro w; rw [map_mul,Homeomorph.mul_apply]; exact stable _ _

theorem finite_votes (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {h:G} (inj:Function.Injective (fun z:Int=>h^z)) {p q:Boundary (wordDistance m) (1:G)}
    (pos:Shadows m (repr p) (fun n=>h^n)) (neg:Shadows m (repr q) (fun n=>h⁻¹^n))
    (S:BoundarySides p q) (s t:Triple (Boundary (wordDistance m) (1:G))) :
    {v:Schreier.Vertex h | vote m C hyp s S.left (Schreier.normal m h v) ≠ vote m C hyp t S.left (Schreier.normal m h v)}.Finite := by
  classical
  let O:=wordDistance m
  have unb:Unbounded m := by intro R; obtain ⟨n,big⟩:=powers_diverge m inj R; exact ⟨h^n,big n le_rfl⟩
  choose σ follows using visual m C hyp unb
  obtain ⟨N,D,compact,inside,deep⟩ := Schreier.compact_directions m C hyp inj pos neg σ (4*C) follows
  obtain ⟨A,one⟩ := triple_direction m C hyp S s σ (4*C) follows compact inside
  obtain ⟨B,two⟩ := triple_direction m C hyp S t σ (4*C) follows compact inside
  apply (Schreier.finite_ball m h (N+A+B)).subset; intro v diff
  by_contra! far
  let x:=Schreier.normal m h v
  change ¬O.d 1 x≤N+A+B at far
  have dx:=deep v (show N≤O.d 1 x by omega)
  have eq: s.two (fun w=>(boundaryAction m C hyp x) w∈S.left) ↔ t.two (fun w=>(boundaryAction m C hyp x) w∈S.left) :=
    (one x (by change A≤O.d 1 x; omega) dx).trans (two x (by change B≤O.d 1 x; omega) dx).symm
  exact diff (same_bit eq)

#print axioms finite_votes
end WellNestedWordProblem.Geometry.RayBoundary
