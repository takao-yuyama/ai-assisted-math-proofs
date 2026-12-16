import WNSurfaceGraphSewingWords
import WNSurfaceGraphBased
namespace WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.BassSerre.PathImmersion
variable {I E:Type} {X:I→Type} (D:Datum X E)

inductive Arrow : I→I→Type
  | front (e:E) : Arrow (D.src e) (D.dst e)
  | rear (e:E) : Arrow (D.dst e) (D.src e)

variable (ls:List E) (all:∀e,e∈ls)
abbrev Core := GroupOf D (inTree D.tree) ls
noncomputable def names := generated D (inTree D.tree) ls all
noncomputable def diagram : Diagram I (Core D ls) where
  arc := Arrow D
  localGroup i := (FreeGroup.lift ((names D ls all).vertex i)).range
  jump a := match a with
    | .front e=>(names D ls all).seam e
    | .rear e=>((names D ls all).seam e)⁻¹

noncomputable def reversed : Reverse (diagram D ls all) where
  rev a := match a with
    | .front e=>.rear e
    | .rear e=>.front e
  inverse a := by cases a <;> simp [diagram]

theorem edgePath (e:E) (he:inTree D.tree e) :
    ∃w:Word (diagram D ls all) (D.src e) (D.dst e),w.value=1 := by
  let w:Word (diagram D ls all) (D.src e) (D.dst e):=.step 1 (.front e) (.vertex 1)
  exact ⟨w,by simpa [w,Word.value,diagram] using (names D ls all).trivial e he⟩

theorem reaches (i:I) : ∃w:Word (diagram D ls all) D.tree.tree.root i,w.value=1 := by
  by_cases h:i=D.tree.tree.root
  · subst i; exact ⟨.vertex 1,rfl⟩
  · obtain ⟨prev,one⟩:=reaches (D.tree.tree.parent i)
    let e:=D.tree.bond i h
    have he:inTree D.tree e := ⟨i,h,rfl⟩
    have way:=edgePath D ls all e he
    rcases D.tree.joins i h with d|d
    · change D.src e=D.tree.tree.parent i ∧ D.dst e=i at d
      rw [d.1,d.2] at way
      obtain ⟨w,id⟩:=way; exact ⟨concat prev w,by rw [concat_value,one,id,one_mul]⟩
    · change D.src e=i ∧ D.dst e=D.tree.tree.parent i at d
      rw [d.1,d.2] at way
      obtain ⟨w,id⟩:=way
      exact ⟨concat prev (WellNestedWordProblem.BassSerre.PathImmersion.flip (reversed D ls all) w),by rw [concat_value,flip_value,one,id,inv_one,mul_one]⟩
termination_by D.tree.tree.height i
decreasing_by have low:=D.tree.tree.lower i h; omega

theorem generates : Subgroup.closure (generators (diagram D ls all))=⊤ := by
  refine top_unique ?_
  rw [←PresentedGroup.closure_range_of (Polygon.Relators (rows D (inTree D.tree) ls))]
  apply Subgroup.closure_mono
  rintro _ ⟨⟨i,j⟩|⟨e,out⟩,rfl⟩
  · exact Or.inl ⟨i,FreeGroup.of j,by simp [diagram,names,generated,tag,Polygon.gen]⟩
  · refine Or.inr ⟨_,_,Arrow.front e,?_⟩
    simp [diagram,names,generated,arc,out,Polygon.gen]

attribute [local instance] WNPlane.projectInstance
variable {H U:Type} [Group H] {t:MullerSchupp.GroupTree.Rooted U} {a:MullerSchupp.GroupTree.Action H U t}
theorem immersed (φ:Core D ls→*H) (m:Target (diagram D ls all) a φ) (o:m.site D.tree.tree.root=t.root)
    (vertex:Function.Injective (φ.comp (FreeGroup.lift ((names D ls all).vertex D.tree.tree.root)))) :
    Function.Injective φ := by
  apply presentation_injective m (reversed D ls all) D.tree.tree.root o (reaches D ls all) (generates D ls all)
  intro p one; obtain ⟨x,hx⟩:=p.property
  change FreeGroup.lift _ x=p.val at hx
  have localOne:φ (FreeGroup.lift ((names D ls all).vertex D.tree.tree.root) x)=1 := hx ▸ one
  have same:x=1 := vertex (localOne.trans (map_one _).symm)
  rw [←hx,same,map_one]

#print axioms immersed
end WellNestedWordProblem.SurfaceGraph.Sewing
