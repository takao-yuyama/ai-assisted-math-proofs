import WNSurfaceGraphMultiPresentation
namespace WellNestedWordProblem.SurfaceGraph.Polygon
variable {X Y Z:Type}

theorem combine {u v:Word X} (hu:Quadratic u) (hv:Quadratic v)
    (disjoint:∀a∈u,∀b∈v,a≠b) : Quadratic (u++v) := by
  refine ⟨List.nodup_append.mpr ⟨hu.simple,hv.simple,disjoint⟩,?_⟩
  intro a ha
  rcases List.mem_append.mp ha with x|y
  · exact List.mem_append_left _ (hu.paired a x)
  · exact List.mem_append_right _ (hv.paired a y)

theorem quadratic_rename (f:X→Y) (inj:Function.Injective f) (w:Word X) (h:Quadratic w) : Quadratic (rename f w) := by
  refine ⟨h.simple.map (rename_inj f inj),?_⟩
  intro a ha; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
  exact List.mem_map_of_mem (h.paired s hs)

theorem shuffle (a b c d:List X) : (a++b++c++d).Perm ((a++c)++(b++d)) := by
  simpa [List.append_assoc] using ((List.perm_append_comm (l₁:=b) (l₂:=c)).append_right d).append_left a

theorem shuffle_many (ls:List X) (u v:X→List Y) :
    (ls.flatMap (fun x=>u x++v x)).Perm (ls.flatMap u++ls.flatMap v) := by
  induction ls with
  | nil=>exact .nil
  | cons x ls ih=>
    simp only [List.flatMap_cons]
    refine (List.Perm.append_left _ ih).trans ?_
    simpa [List.append_assoc] using shuffle (u x) (v x) (ls.flatMap u) (ls.flatMap v)

end WellNestedWordProblem.SurfaceGraph.Polygon
