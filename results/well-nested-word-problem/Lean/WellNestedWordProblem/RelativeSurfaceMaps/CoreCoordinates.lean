import WellNestedWordProblem.RelativeSurfaceMaps.CorePlacedAtlas
import WellNestedWordProblem.RelativeSurfaceMaps.LeaflessCore
import WellNestedWordProblem.RelativeSurfaceMaps.DoubleUse
import WNBassVertexBasis
namespace WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
open WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.Sheets WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
variable {B Y Z I:Type} [DecidableEq B] {H:Subgroup (FreeGroup B)}
namespace Model
variable (M:CoreModel H)

def seats:Seats H M.src M.dst M.label:=⟨M.site,M.injective,M.edge⟩
noncomputable abbrev Coord (t:Choice M.src M.dst):=((MulAut.conj M.offset).toMonoidHom.comp (embedding (l:=M.label) t))
theorem target (t:Choice M.src M.dst) (base:t.tree.root=M.tree.tree.root):(Coord M t).range=H:=by
  rw [Coord,MonoidHom.range_comp,loop_group,base,←loop_group M.src M.dst M.label M.tree];exact M.image

noncomputable def basis (t:Choice M.src M.dst) (base:t.tree.root=M.tree.tree.root):FreeGroup (NonTree t)≃*H:=
  let injective:=((MulAut.conj M.offset).injective.comp (folded_injective M.folded t))
  (MonoidHom.ofInjective (f:=Coord M t) injective).trans (MulEquiv.subgroupCongr (target M t base))

private theorem basis_val (t:Choice M.src M.dst) (base:t.tree.root=M.tree.tree.root) (x:FreeGroup (NonTree t)):
    (basis M t base x:FreeGroup B)=Coord M t x:=rfl

private theorem value_eq {E:Type} (w:Word E):value FreeGroup.of w=eval w:=by
  have eq:lit FreeGroup.of=WellNestedWordProblem.GraphPair.Whitehead.letter (E:=E):=by funext d;rcases d with ⟨e,b⟩;cases b <;>rfl
  change (w.map (lit FreeGroup.of)).prod=(w.map WellNestedWordProblem.GraphPair.Whitehead.letter).prod
  rw [eq]

/-- The image of a contracted closed trace is the corresponding
conjugated subgroup element in the tree basis. -/
theorem marked_closed_trace (t : Choice M.src M.dst)
    (base : t.tree.root = M.tree.tree.root) (u : M.V) (p : Word M.E)
    (path : Trace M.src M.dst u p u) (turn : FreeGroup B) (rim : H)
    (site : M.site u = atSheet H turn)
    (reads : (rim : FreeGroup B) = turn * FreeGroup.mk (rename M.label p) * turn⁻¹) :
    ∃ c : H, basis M t base (eval (contract t p)) = c * rim * c⁻¹ := by
  let g := gauge t (spelling (l := M.label)) u
  let d := M.offset * g
  have walk := GraphRoutes.path_site M.site M.edge (GraphRoutes.gauge_path M.src M.dst M.label t u)
  rw [base, M.base_site, advance_at] at walk
  have sheet : atSheet H d = atSheet H turn := walk.trans site
  let c : H := ⟨d * turn⁻¹, (same H).mp sheet.symm⟩
  have spellingValue : value (spelling (l := M.label)) p = FreeGroup.mk (rename M.label p) := by
    rw [mk_eval, ← value_eq, rename_value]
    rfl
  let φ := embedding (l := M.label) t
  have evals : φ (eval (contract t p)) = g * FreeGroup.mk (rename M.label p) * g⁻¹ := by
    rw [← spellingValue, ← trace_eval M.src M.dst t _ path, ← value_eq, ← val_map]
    apply congrArg (fun f => value f (contract t p))
    funext j
    exact FreeGroup.lift_apply_of ..
  refine ⟨c, Subtype.ext ?_⟩
  rw [basis_val]
  change M.offset * φ (eval (contract t p)) * M.offset⁻¹ =
    (d * turn⁻¹) * (rim : FreeGroup B) * (d * turn⁻¹)⁻¹
  rw [evals, reads]
  dsimp [d]
  group

theorem peripheral_coordinates (R:Roots H Z I) (T:Tracks R (seats M))
    (t:Choice M.src M.dst) (base:t.tree.root=M.tree.tree.root) (i:I):
    ∃c:H,basis M t base (eval (contract t (T.paths i)))=c*R.shift i*c⁻¹:=by
  apply marked_closed_trace M t base (T.start i) (T.paths i) (T.loop i) (R.base i) (R.shift i) (T.placed i)
  rw [T.spelled, ← FreeGroup.pow_mk]
  exact R.reads i

theorem transfer [DecidableEq Y] (R:Roots H Z I) (T:Tracks R (seats M)) (u:H≃*FreeGroup Y)
    (irr:¬HasFreeSplitting (fun i=>(u (R.shift i)).toWord)) (t:Choice M.src M.dst) (base:t.tree.root=M.tree.tree.root):
    ¬HasFreeSplitting (fun i=>contract t (T.paths i)):=by
  rintro ⟨A,D,ag,dg,na,nd,f,each⟩
  let b:=basis M t base
  let ψ:=b.symm.trans f
  apply irr
  refine ⟨A,D,ag,dg,na,nd,u.symm.trans ψ,fun i=>?_⟩
  obtain ⟨c,how⟩:=peripheral_coordinates M R T t base i
  obtain ⟨h,el⟩:=each i
  let word:=eval (contract t (T.paths i))
  have power:f word=ψ c*ψ (R.shift i)*(ψ c)⁻¹:=by
    calc
      _=ψ (b word):=by simp [ψ]
      _=_:=by change _= _ at how;rw [show b word=c*R.shift i*c⁻¹ from how,map_mul,map_mul,map_inv]
  refine ⟨(ψ c)⁻¹*h,?_⟩
  have plain:(u.symm.trans ψ) (eval (u (R.shift i)).toWord)=ψ (R.shift i):=by rw [←mk_eval,FreeGroup.mk_toWord];simp
  rw [plain]
  have eq:((ψ c)⁻¹*h)⁻¹*ψ (R.shift i)*((ψ c)⁻¹*h)=h⁻¹*f word*h:=by rw [power];group
  rw [eq];exact el
#print axioms transfer
end Model
end WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
