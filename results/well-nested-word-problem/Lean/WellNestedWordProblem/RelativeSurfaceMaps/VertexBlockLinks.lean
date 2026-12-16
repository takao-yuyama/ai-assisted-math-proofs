import WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock
import WNGraphPairPhysicalCharts

/-! The local Whitehead graphs carried by a vertex block. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead

variable {I E : Type} {w : Multiword I E} (B : VertexBlock w)

noncomputable def linkPhases (v : B.Vertex) : Finset (Tag w) := by
  classical
  exact (B.phases.attach.filter (fun t => B.site t = v)).image Subtype.val

theorem mem_linkPhases {v : B.Vertex} {t : Tag w} :
    t ∈ B.linkPhases v ↔ ∃ h : t ∈ B.phases, B.site ⟨t,h⟩ = v := by
  classical
  unfold linkPhases
  constructor
  · intro inside
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp inside
    exact ⟨p.property,(Finset.mem_filter.mp h).2⟩
  · rintro ⟨h,same⟩
    exact Finset.mem_image.mpr ⟨⟨t,h⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,same⟩,rfl⟩

private noncomputable def liftFlag (v : B.Vertex) (f : Active (B.linkPhases v)) : Active B.phases :=
  ⟨f.val,(B.mem_linkPhases.mp f.property).choose⟩

/-- Restrict to the phases and darts of a single prequotient vertex. -/
noncomputable def link (v : B.Vertex) : LocalPiece (turnGerm (cyclicNext w) (cyclicDir w)) where
  used := B.linkPhases v
  V := {d : B.Dart // B.origin d = v}
  owner f := ⟨B.owner (B.liftFlag v f),
    (B.flag_origin (B.liftFlag v f)).trans (B.mem_linkPhases.mp f.property).choose_spec⟩
  full := by
    intro d
    obtain ⟨f, lands⟩ := B.owner_onto d.val
    have hit : f.val.1 ∈ B.linkPhases v := B.mem_linkPhases.mpr
      ⟨f.property,(B.flag_origin f).symm.trans ((congrArg B.origin lands).trans d.property)⟩
    exact ⟨⟨f.val,hit⟩,Subtype.ext lands⟩
  imageGerm d := B.label d.val
  maps_to f := B.flag_label (B.liftFlag v f)

theorem link_owner (v : B.Vertex) (t : Tag w) (h : t ∈ B.linkPhases v) (b : Bool) :
    ((B.link v).endpoint t h b).val =
      B.owner ⟨(t,b),(B.mem_linkPhases.mp h).choose⟩ := rfl

end WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock

namespace WellNestedWordProblem.GraphPair.LocalPiece

variable {T E : Type} {next : Equiv.Perm T} {dir : T → Direction E}
variable (P Q : Physical (next := next) (dir := dir))

/-- An identification of two physical Whitehead graphs preserving
the two flags at each individual turn. -/
structure TurnEquiv where
  phases : P.used = Q.used
  vertices : P.V ≃ Q.V
  flag : ∀ (t : T) (h : t ∈ P.used) (b : Bool),
    vertices (P.endpoint t h b) = Q.endpoint t (phases ▸ h) b

namespace TurnEquiv

variable {P Q} (C : TurnEquiv P Q)

def symm : TurnEquiv Q P where
  phases := C.phases.symm
  vertices := C.vertices.symm
  flag t h b := by
    apply C.vertices.injective
    rw [Equiv.apply_symm_apply]
    exact (C.flag t (C.phases.symm ▸ h) b).symm

def active : Active P.used ≃ Active Q.used :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun f => by simp [C.phases])

theorem owners (f : Active P.used) : C.vertices (P.owner f) = Q.owner (C.active f) := by
  rcases f with ⟨⟨t,b⟩,h⟩
  exact C.flag t h b

private def componentMap : P.Component → Q.Component :=
  Quot.lift (Q.component ∘ C.vertices) fun _ _ related => by
    obtain ⟨t,h,rfl,rfl⟩ := related
    exact Quot.sound ⟨t,C.phases ▸ h,(C.flag t h true).symm,(C.flag t h false).symm⟩

def components : P.Component ≃ Q.Component where
  toFun := C.componentMap
  invFun := C.symm.componentMap
  left_inv q := Quot.inductionOn q (fun v => congrArg P.component (C.vertices.symm_apply_apply v))
  right_inv q := Quot.inductionOn q (fun v => congrArg Q.component (C.vertices.apply_symm_apply v))

@[simp] theorem components_mk (v : P.V) : C.components (P.component v) = Q.component (C.vertices v) := rfl

include C

theorem uncut (old : P.Uncut) : Q.Uncut := by
  constructor
  · intro t h same
    let keep : t ∈ P.used := C.phases.symm ▸ h
    exact old.distinct t keep (C.vertices.injective
      ((C.flag t keep false).trans (same.trans (C.flag t keep true).symm)))
  · intro v
    obtain ⟨f,g,diff,hf,hg⟩ := old.degree (C.vertices.symm v)
    refine ⟨C.active f,C.active g,fun h => diff (C.active.injective h),?_,?_⟩
    · exact (C.owners f).symm.trans ((congrArg C.vertices hf).trans (C.vertices.apply_symm_apply v))
    · exact (C.owners g).symm.trans ((congrArg C.vertices hg).trans (C.vertices.apply_symm_apply v))
  · intro q color u v uq vq un vn diff
    obtain ⟨q,rfl⟩ := C.vertices.surjective q
    obtain ⟨u,rfl⟩ := C.vertices.surjective u
    obtain ⟨v,rfl⟩ := C.vertices.surjective v
    obtain ⟨t,h,site,left,right,colours⟩ := old.delete q (color ∘ C.vertices) u v
      (C.components.injective uq) (C.components.injective vq)
      (fun eq => un (congrArg C.vertices eq)) (fun eq => vn (congrArg C.vertices eq)) diff
    refine ⟨t,C.phases ▸ h,?_,?_,?_,?_⟩
    · exact (congrArg Q.component (C.flag t h true)).symm.trans (congrArg C.components site)
    · exact fun eq => left (C.vertices.injective ((C.flag t h false).trans eq))
    · exact fun eq => right (C.vertices.injective ((C.flag t h true).trans eq))
    · intro eq
      exact colours ((congrArg color (C.flag t h false)).trans
        (eq.trans (congrArg color (C.flag t h true)).symm))

theorem connected (old : ∀ a b : P.V, P.component a = P.component b) :
    ∀ a b : Q.V, Q.component a = Q.component b := by
  intro a b
  obtain ⟨a,rfl⟩ := C.vertices.surjective a
  obtain ⟨b,rfl⟩ := C.vertices.surjective b
  exact congrArg C.components (old a b)

end TurnEquiv
end WellNestedWordProblem.GraphPair.LocalPiece

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock.link
#print axioms WellNestedWordProblem.GraphPair.LocalPiece.TurnEquiv.uncut
