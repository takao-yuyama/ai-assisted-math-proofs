import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralProjection

/-! A cover of the peripheral multicycle supplies every lift of each
marked visit. The lifts record the vertices at which to attach. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H G : PeripheralGraph w}

/-- A degree-d covering of the visits, with their locations in the
two graphs. The indices of the lifts can be chosen at each visit. -/
structure VisitCover (H G : PeripheralGraph w) (d : ℕ) where
  vertexMap : H.V → G.V
  visitMap : H.Visit → G.Visit
  fiber : ∀ t, Fin d ≃ {s : H.Visit // visitMap s = t}
  next : ∀ s, visitMap (H.next s) = G.next (visitMap s)
  site : ∀ s, vertexMap (H.vertex s) = G.vertex (visitMap s)
  phase : ∀ s, G.phase (visitMap s) = H.phase s

namespace VisitCover

variable {d : ℕ} (C : VisitCover H G d)

def visit (s : G.Visit) (i : Fin d) : H.Visit := (C.fiber s i).val

theorem visit_projects (s : G.Visit) (i : Fin d) : C.visitMap (C.visit s i) = s :=
  (C.fiber s i).property

theorem visit_site (s : G.Visit) (i : Fin d) : C.vertexMap (H.vertex (C.visit s i)) = G.vertex s :=
  (C.site _).trans (congrArg G.vertex (C.visit_projects s i))

theorem visit_phase (s : G.Visit) (i : Fin d) : H.phase (C.visit s i) = G.phase s :=
  (C.phase _).symm.trans (congrArg G.phase (C.visit_projects s i))

/-- The lifts of a fixed marked visit are based at distinct vertices. -/
theorem lift_vertex_injective (s : G.Visit) :
    Function.Injective (fun i : Fin d => H.vertex (C.visit s i)) := by
  intro i j same
  have phase := (C.visit_phase s i).trans (C.visit_phase s j).symm
  exact (C.fiber s).injective (Subtype.ext (H.separated same phase))

def collectPhase (t : Tag w) :
    {s : H.Visit // H.phase s = t} ≃ ({s : G.Visit // G.phase s = t} × Fin d) where
  toFun s :=
    (⟨C.visitMap s.val,(C.phase s.val).trans s.property⟩,(C.fiber (C.visitMap s.val)).symm ⟨s.val,rfl⟩)
  invFun q := ⟨C.visit q.1.val q.2,(C.visit_phase q.1.val q.2).trans q.1.property⟩
  left_inv s := by
    apply Subtype.ext
    exact congrArg (fun x : {x : H.Visit // C.visitMap x = C.visitMap s.val} => x.val)
      ((C.fiber (C.visitMap s.val)).apply_symm_apply ⟨s.val,rfl⟩)
  right_inv := by
    rintro ⟨⟨s,hs⟩,i⟩
    let p := C.fiber s i
    have eq : C.visitMap p.val = s := p.property
    have cast : (C.fiber (C.visitMap p.val)).symm ⟨p.val,rfl⟩ = (C.fiber s).symm p := by
      obtain ⟨z,h⟩ := p
      subst s
      rfl
    apply Prod.ext
    · exact Subtype.ext eq
    · exact cast.trans ((C.fiber s).symm_apply_apply i)

include C in
theorem phase_count [Fintype I] (t : Tag w) :
    Nat.card {v : H.V // t ∈ H.used v} = Nat.card {v : G.V // t ∈ G.used v} * d := by
  let e := (Projection.visitVertices H t).symm.trans
    ((C.collectPhase t).trans ((Projection.visitVertices G t).prodCongr (Equiv.refl (Fin d))))
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_fin]

/-- A projection retaining visits is a cover with one sheet. -/
def ofProjection (P : Projection H G) : VisitCover H G 1 where
  vertexMap := P.vertexMap
  visitMap := P.visitMap
  fiber t := {
    toFun := fun _ => ⟨P.visitMap.symm t,P.visitMap.apply_symm_apply t⟩
    invFun := fun _ => 0
    left_inv _ := Subsingleton.elim _ _
    right_inv s := Subtype.ext (P.visitMap.injective
      ((P.visitMap.apply_symm_apply t).trans s.property.symm)) }
  next := P.next
  site := P.vertex
  phase := P.phase

end VisitCover

private theorem copy_end (G : PeripheralGraph w) (d : ℕ) (i : Fin d) (a : Lit G.E') :
    initialEnd (fun e : Fin d × G.E' => (e.1,G.src e.2)) (fun e => (e.1,G.dst e.2))
      ((i,a.1),a.2) = (i,initialEnd G.src G.dst a) := by
  rcases a with ⟨e,b⟩
  cases b <;> rfl

/-- The untouched components of a graft consist of disjoint copies
of their marked graphs. -/
def copies (G : PeripheralGraph w) (d : ℕ) : PeripheralGraph w where
  V := Fin d × G.V
  E' := Fin d × G.E'
  Visit := Fin d × G.Visit
  src e := (e.1,G.src e.2)
  dst e := (e.1,G.dst e.2)
  label e := G.label e.2
  next := (Equiv.refl (Fin d)).prodCongr G.next
  dart s := ((s.1,(G.dart s.2).1),(G.dart s.2).2)
  phase := fun s => G.phase s.2
  step s := by
    change initialEnd _ _ ((s.1,(G.dart s.2).1),(flip (G.dart s.2)).2) =
      initialEnd _ _ ((s.1,(G.dart (G.next s.2)).1),(G.dart (G.next s.2)).2)
    exact ((copy_end G d s.1 (flip (G.dart s.2))).trans
      (congrArg (fun u => (s.1,u)) (G.step s.2))).trans (copy_end G d s.1 (G.dart (G.next s.2))).symm
  phase_next s := G.phase_next s.2
  dart_label s := G.dart_label s.2
  separated := by
    intro s t site phase
    have eq := ((copy_end G d s.1 (G.dart s.2)).symm.trans site).trans
      (copy_end G d t.1 (G.dart t.2))
    apply Prod.ext
    · exact congrArg (fun a : Fin d × G.V => a.1) eq
    · exact G.separated (congrArg (fun a : Fin d × G.V => a.2) eq) phase

theorem copies_vertex (G : PeripheralGraph w) (d : ℕ) (s : (G.copies d).Visit) :
    (G.copies d).vertex s = (s.1,G.vertex s.2) := copy_end G d s.1 (G.dart s.2)

def copiesCover (G : PeripheralGraph w) (d : ℕ) : VisitCover (G.copies d) G d where
  vertexMap := Prod.snd
  visitMap := Prod.snd
  fiber t := {
    toFun := fun i => ⟨(i,t),rfl⟩
    invFun := fun x => x.val.1
    left_inv _ := rfl
    right_inv x := Subtype.ext (Prod.ext rfl x.property.symm) }
  next _ := rfl
  site s := congrArg Prod.snd (G.copies_vertex d s)
  phase _ := rfl

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.VisitCover.lift_vertex_injective
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.VisitCover.phase_count
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.copiesCover
