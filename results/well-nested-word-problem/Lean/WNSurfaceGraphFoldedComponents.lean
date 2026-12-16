import WNSurfaceGraphFoldedInjection
import WNSurfaceGraphRibbonCover
namespace WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.SurfaceGraph.Ribbon
variable {V E T D:Type} {l:E→D} {src dst:E→V}
theorem Folded.component (h:Folded src dst l) (c:Cluster src dst) :
    Folded (nearEnd src dst c) (farEnd src dst c) (l∘Subtype.val) := by
  constructor
  · intro e f h1 h2; exact Subtype.ext (h.outgoing _ _ h1 (congrArg Subtype.val h2))
  · intro e f h1 h2; exact Subtype.ext (h.incoming _ _ h1 (congrArg Subtype.val h2))

theorem component_injective [Finite V] (h:Folded src dst l) (c:Cluster src dst) :
    Function.Injective (embedding (l:=l∘Subtype.val) (localTree src dst c)) :=
  folded_injective (h.component c) _

theorem Folded.double (C:Turns T E) (o:OrientedLinks C) (site:Darts E→V)
    (h:Folded (fun e=>site (.inl e)) (fun e=>site (.inr e)) l) :
    Folded (origin site) (destination C o site) (fun p=>l p.1) := by
  constructor
  · rintro ⟨e,a⟩ ⟨f,b⟩ same eq
    exact Prod.ext (h.outgoing _ _ same (congrArg Prod.fst eq)) (congrArg (fun v:V×Bool=>v.2) eq)
  · rintro ⟨e,a⟩ ⟨f,b⟩ same eq
    have first:e=f:=h.incoming _ _ same (congrArg Prod.fst eq)
    subst f; exact Prod.ext rfl ((transport C o e).injective (congrArg (fun v:V×Bool=>v.2) eq))

#print axioms component_injective
end WellNestedWordProblem.SurfaceGraph.Spanning
