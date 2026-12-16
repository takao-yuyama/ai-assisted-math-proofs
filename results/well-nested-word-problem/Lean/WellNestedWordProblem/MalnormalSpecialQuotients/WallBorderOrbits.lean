import WellNestedWordProblem.MalnormalSpecialQuotients.CutChambers
import WellNestedWordProblem.MalnormalSpecialQuotients.ElevationConvex
import WellNestedWordProblem.MalnormalSpecialQuotients.ElevationSeparation

/-! A single lifted oriented wall has a cocompact border under
its own stabilizer. The finite pool of walls meeting a fixed
ball is read directly from the orientations in the next ball. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.WallChambers
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Hull
attribute [local instance] Electric.Combing.toGroup
noncomputable section
variable {G:Type} [GroupLaw G] {seeds:List (Set G)} (o:V seeds)
def orientedStab (U:Set G):Subgroup G where
  carrier:={g|shifted g U=U}
  one_mem':=shift_one U
  mul_mem' {a b} ha hb:=by change shifted (a*b) U=U;rw [←shift_shift,show shifted b U=U from hb,show shifted a U=U from ha]
  inv_mem' {a} ha:=by
    change shifted a⁻¹ U=U
    calc shifted a⁻¹ U=shifted a⁻¹ (shifted a U):=congrArg (shifted a⁻¹) (Eq.symm ha)
         _=U:=shift_inv_shift a U

theorem shifted_choice (g:G) (U:Set G) (v:V seeds):shifted g U∈(translateChoice g v).chosen ↔ U∈v.chosen:=by
  change shifted g⁻¹ (shifted g U)∈v.chosen ↔ _;rw [shift_inv_shift]

theorem moved_border (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o))
    (U:Set G) (g:G) {x:Region o} (hx:x∈border o U):regionMove o conn g x∈border o (shifted g U):=by
  obtain ⟨y,adj,diff⟩:=hx
  exact ⟨regionMove o conn g y,translate_edge g adj,fun agree=>diff ((shifted_choice g U x.val).symm.trans (agree.trans (shifted_choice g U y.val)))⟩

theorem near_wall_pool (proper:∀r,(ball o r).Finite) (R:Nat):
    ∃W:Finset (Set G),∀U,∀x:Region o,x∈border o U→(dualGraph seeds).dist o x.val≤R→U∈W:=by
  classical
  let within:=ball o (R+1)
  letI : Fintype within:=(proper (R+1)).fintype
  let v (i:within):Region o:=⟨i.val,i.property.1⟩
  let differences (i:within):=code o Set.univ (v i)
  let W:=Finset.univ.biUnion differences
  refine ⟨W,?_⟩
  rintro U x ⟨y,adj,diff⟩ small
  have ysmall: (dualGraph seeds).dist o y.val≤R+1:=by
    have tri:=adj.reachable.dist_triangle_right o
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr adj] at tri;omega
  let f:within:=⟨x.val,x.property,by omega⟩
  let g:within:=⟨y.val,y.property,ysmall⟩
  have here (i:within) (neq:¬(U∈o.chosen ↔ U∈i.val.chosen)):U∈W:=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,(in_code o Set.univ (v i) U).mpr ⟨Set.mem_univ _,neq⟩⟩
  by_cases a:U∈o.chosen ↔ U∈x.val.chosen
  · exact here g (fun h=>diff (a.symm.trans h))
  · exact here f a

theorem border_orbit (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o))
    (F:Finset (V seeds)) (cover:∀v,(dualGraph seeds).Reachable o v→∃g:G,translateChoice g v∈F)
    (proper:∀r,(ball o r).Finite) (U:Set G):
    ∃R:Nat,∀v∈border o U,∃h:orientedStab U,(dualGraph seeds).dist v.val (translateChoice h.val o)≤R:=by
  classical
  let X:=dualGraph seeds
  let A:=F.sup (fun x=>X.dist o x)
  obtain ⟨walls,hit⟩:=near_wall_pool o proper A
  let rep (T:Set G):G:=if h:∃g:G,shifted g U=T then h.choose else 1
  let B:=walls.sup (fun T=>X.dist o (translateChoice (rep T) o))
  refine ⟨A+B,?_⟩
  intro v hv
  obtain ⟨g,hg⟩:=cover v.val v.property
  let T:=shifted g U
  let r:=rep T
  let x:=regionMove o conn g v
  have small:X.dist o x.val≤A:=Finset.le_sup (f:=fun x=>X.dist o x) hg
  have member:=hit T x (moved_border o conn U g hv) small
  have exists_:∃g:G,shifted g U=T:=⟨g,rfl⟩
  have eq:shifted r U=T:=by simp only [r,rep,dite_eq_left exists_,exists_.choose_spec]
  have stabil:g⁻¹*r∈orientedStab U:=by change shifted (g⁻¹*r) U=U;rw [←shift_shift,eq];exact shift_inv_shift g U
  have hi:X.dist o (translateChoice r o)≤B:=Finset.le_sup (f:=fun T=>X.dist o (translateChoice (rep T) o)) member
  have tr:=x.property.symm.dist_triangle_left (translateChoice r o)
  rw [X.dist_comm (u:=x.val) (v:=o)] at tr
  have back:=translated_distance g⁻¹ (x.property.symm.trans (conn r))
  change X.dist (translateChoice g⁻¹ (translateChoice g v.val)) (translateChoice g⁻¹ (translateChoice r o))=X.dist x.val (translateChoice r o) at back
  rw [translateChoice_mul,inv_mul_cancel,translateChoice_one,translateChoice_mul] at back
  exact ⟨⟨_,stabil⟩,back.le.trans (tr.trans (Nat.add_le_add small hi))⟩

#print axioms border_orbit
end
end WellNestedWordProblem.MalnormalSpecialQuotients.WallChambers
