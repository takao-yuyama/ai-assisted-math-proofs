import WNSurfaceGraphMultiPresentation
import WNSurfaceGraphQuadraticObstruction
namespace WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.SurfaceOrientation WellNestedWordProblem.SurfaceMCFG Cayley
variable {X:Type}

def Alternative (F:Rows X) :=
  (∃(B:Type) (_:Finite B),Nonempty (FreeGroup B≃*MultiGroup F)) ∨
  (∃g,0<g ∧ ∃f:SurfaceMCFG.Cayley.Vertex g→*MultiGroup F,Function.Injective f)

theorem transport {Y:Type} {F:Rows X} {N:Rows Y} (e:MultiGroup F≃*MultiGroup N) : Alternative F→Alternative N := by
  rintro (⟨B,h,⟨f⟩⟩|⟨g,h,f,inj⟩)
  · exact Or.inl ⟨B,h,⟨f.trans e⟩⟩
  · exact Or.inr ⟨g,h,e.toMonoidHom.comp f,e.injective.comp inj⟩

theorem erased {L:Type} [Group L] (w:Word X) (trivial:value FreeGroup.of w=1) (a:X→L) : value a w=1 := by
  have h := val_map (FreeGroup.lift a) FreeGroup.of w
  have eq : FreeGroup.lift a∘FreeGroup.of=a := by funext i; simp
  rw [eq,trivial,map_one] at h; exact h

theorem same_ignoring (w:Word X) (F:Rows X) (h:value FreeGroup.of w=1) : Alternative F→Alternative (w::F) :=
  transport (samePresentation F (w::F) (fun a=>⟨fun hF r hr=>by
    rcases List.mem_cons.mp hr with rfl|tail
    · exact erased _ h a
    · exact hF r tail,fun hF r hr=>hF r (List.mem_cons_of_mem _ hr)⟩))

theorem isolated_subgroup (w:Word X) (F:Rows X) (h:Quadratic w) (essential:value FreeGroup.of w≠1)
    (outside:∀r∈F,∀a∈r,¬uses w a.1) :
    ∃g,0<g ∧ ∃f:SurfaceMCFG.Cayley.Vertex g→*MultiGroup (w::F),Function.Injective f := by
  classical
  let A:Set X := {i | uses w i}
  let inside (a:Lit X) (ha:a∈w) : a.1∈A := uses_mem ha
  let u := narrow A w inside
  have copied : rename Subtype.val u=w := broaden A w inside
  have reduced : value FreeGroup.of u≠1 := by
    intro none
    apply essential
    rw [←copied,rename_value]
    exact erased u none _
  let left : PolygonGroup u→*MultiGroup (w::F) := represent u (gen (w::F)∘Subtype.val)
    (by rw [←rename_value,copied]; exact gen_fits _ _ (by simp))
  let assign (i:X) : PolygonGroup u := if hi:i∈A then edge u ⟨i,hi⟩ else 1
  have onA : assign∘Subtype.val=edge u := by funext i; simp [assign,i.property]
  have fits : Fits (w::F) assign := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl|other
    · conv_lhs => rw [←copied,rename_value,onA]
      exact polygon_relation _
    · have nil : value assign r=value (fun _=>1) r := val_eq r (fun i ⟨s,hs⟩=>by
          exact dite_eq_right (outside r other (i,s) hs))
      rw [nil]; have ones (v:Word X) : value (fun _=>(1:PolygonGroup u)) v=1 := by
        induction v with | nil=>rfl | cons b v ih=>simp [lit,signed,ih]
      exact ones r
  let back:=multiHom (w::F) assign fits
  have retract : back.comp left=.id _ := by
    apply PresentedGroup.ext
    intro i
    change back (left (edge u i))=edge u i
    rw [show left (edge u i)=gen (w::F) i.val from congrFun (rep_edge ..) i,
      show back (gen (w::F) i.val)=assign i.val from congrFun (multi_gen (w::F) assign fits) i.val]
    exact congrFun onA i
  have inj : Function.Injective left := Function.LeftInverse.injective (DFunLike.congr_fun retract)
  obtain ⟨g,pos,j,r,sectionEq⟩ := positive_surface u (narrow_quadratic A w inside h) reduced
  exact ⟨g,pos,left.comp j,inj.comp (Function.LeftInverse.injective (DFunLike.congr_fun sectionEq))⟩

theorem isolated_surface (w:Word X) (F:Rows X) (h:Quadratic w) (essential:value FreeGroup.of w≠1)
    (outside:∀r∈F,∀a∈r,¬uses w a.1) : Alternative (w::F) :=
  Or.inr (isolated_subgroup w F h essential outside)

#print axioms isolated_surface
end WellNestedWordProblem.SurfaceGraph.Polygon
