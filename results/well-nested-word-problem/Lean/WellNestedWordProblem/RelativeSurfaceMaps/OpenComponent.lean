import WellNestedWordProblem.RelativeSurfaceMaps.MarkedStars
import WellNestedWordProblem.RelativeSurfaceMaps.OpenPeripheralMap
import WellNestedWordProblem.RelativeSurfaceMaps.SewingDefect
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Partial
open WellNestedWordProblem.SurfaceOrientation WellNestedWordProblem.SurfaceMCFG Cayley
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.BassSerre MullerSchupp.GroupTree WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
open WellNestedWordProblem.BassSerre.PathImmersion WellNestedWordProblem.BassSerre.PathImmersion.Peripheral WellNestedWordProblem.RelativeSurfaceMaps.Relative
attribute [local instance] WNPlane.projectInstance
variable {I E K C H U L:Type} {X J:I→Type} [Group H] {t:Rooted U} {a:Action H U t}
variable (B:BoundarySystem a X J C) (p:(E×Bool)⊕K≃(i:I)×J i)
variable (T:Choice (source (wired p)) (target (wired p))) (S:Welding B p) (ls:List E) (all:∀e,e∈ls)
variable (mark:L→C) (port:K→L) (loc:∀k,B.land (openPort p k)=mark (port k))
variable (target:L→H) (depth:L→ℕ) (positive:∀j,0<depth j)
variable (fixed:∀j,a.act (target j) (B.mid (mark j))=B.mid (mark j)) (units:∀j,B.elem (mark j)=(target j)^depth j)
local notation "D" => shape p B.w T
local notation "d" => values B p T S

theorem injective:Function.Injective (φ B p T S ls all):=by
  apply (developed B p T S).faithful
  change Function.Injective (FreeGroup.lift (localMap B T.tree.root))
  rw [local_lift];exact B.faithful _

include S all loc positive fixed units in
noncomputable def essential:Hom target (rawRim B p T ls):=by
  apply Peripheral.toRelative (treeMap B p T S ls all) (leaves B p T S ls all) (injective B p T S ls all) _
    target (B.mid∘mark) fixed port (depth∘port) (fun k=>positive (port k))
    (fun k=>B.flag (openPort p k)) (circleTurn B p T S)
  · intro k;change peak B p T S k=a.act _ (B.mid (mark (port k)))
    rw [←loc]
  · intro k
    have h:=visual B p T S ls all k
    rw [loc,units] at h
    cases e:B.flag (openPort p k) <;> simpa [e,Polygon.signed,Function.comp_def,inv_pow] using h
  · intro i j x
    obtain ⟨w,eq⟩:=between (reversed D ls all) T.tree.root (reaches D ls all) (generates D ls all) (openPort p i).1 (openPort p j).1 x
    obtain ⟨q,h⟩:=expand D ls all w
    exact ⟨q,h.trans eq⟩

include S in
theorem seam_live (e:E):¬IsOfFinOrder (value ((generated D (inTree T) ls all).vertex ((D).src e)) ((D).front e)):=by
  intro finite
  have h:IsOfFinOrder (φ B p T S ls all (first D ls all e)):=map_finite (φ B p T S ls all) finite
  have actual:=framed_first D ls all d e
  change φ B p T S ls all (first D ls all e)=_*value (localMap B ((D).src e)) ((D).front e)*_ at actual
  rw [read_left B p T S] at actual
  let c:=frame D d (.inl ((D).src e))*base B p true e
  have eq:φ B p T S ls all (first D ls all e)=MulAut.conj c (rim B p e):=by rw [actual,MulAut.conj_apply];dsimp only [c];group
  rw [eq] at h
  have f:=map_finite (MulAut.conj c).symm.toMonoidHom h
  change IsOfFinOrder ((MulAut.conj c).symm ((MulAut.conj c) (rim B p e))) at f
  rw [MulEquiv.symm_apply_apply] at f
  exact B.live (B.land (halfPort p e true)) f

include T S all loc positive fixed units in
/-- An actual immersed, partially sewn boundary system in a group
excluding closed surface subgroups gives a single essential quadratic
chart with exactly the sum of the Euler defects of its vertex pieces. -/
theorem component_chart [Fintype E] [Fintype I] [∀i,Fintype (X i)] [Fintype K] [Nonempty K]
    (none:Polygon.Open.Excludes H) (no:ls.Nodup):
    ∃q:QuadraticChart target K, (Nat.card q.X:ℤ)-1=∑i,((Nat.card (X i):ℤ)-1) ∧
      q.map.port=port ∧ q.map.degree=depth∘port:=by
  classical
  let dest:=essential B p T S ls all mark port loc target depth positive fixed units
  let labels:List K:=Finset.univ.toList
  have bound:Polygon.Open.Excludes (Core D ls):=fun g pos f inj=>none g pos ((φ B p T S ls all).comp f) ((injective B p T S ls all).comp inj)
  obtain ⟨q,size,ports,degrees⟩:=sewing_defect B.w p B.once (spells p B.w T) ls no all labels (Finset.nodup_toList _) (by simp [labels]) bound (seam_live B p T S ls all) dest
  exact ⟨q,size,ports,degrees⟩
#print axioms component_chart
end WellNestedWordProblem.SurfaceGraph.Sewing.Partial
