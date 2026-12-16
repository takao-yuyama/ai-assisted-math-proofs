import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWallUnitSteps
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCubeUniqueness

/-! Adjacent vertices of a black carrier span a common square in
its lifted face order, with the same wall coordinate on both faces. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} [Fintype L] [Finite V]
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotWallVertexSquares : DecidableEq (Hyperplane X) := Classical.decEq _

omit [Fintype L] [Finite V] in
private theorem axis_of_start_cast {b : L} {p v q : Sheets X}
    (h : p = v) (e : (cover X).edge b p q) : axisOf (h ▸ e : (cover X).edge b v q) = axisOf e := by
  subst v
  rfl

omit [Fintype L] in
/-- The corner of the lifted face is the prescribed sheet over the
physical carrier origin. -/
theorem wall_origin_eq_development (u : WallSite (D := D) (t := t) o a)
    (x : sites X o) (read : coordinate u.val.val = x.val) :
    wallOrigin u = (proj X o x,CutLocal.sheet X o x) :=
  path_end_unique (cover X) (coordinate_path u.val.val) (read.symm ▸ CutLocal.lifted X o x)

/-- A unit link step between two canonical vertices is realized by
an actual common lifted square with the designated cutting axis. -/
theorem wall_vertices_positive_square (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (b : EdgeCarrierLabel (D := D) (t := t) o a)
    (x y : sites X o) (hx : x ∈ edgeCarrier o a b) (hy : y ∈ edgeCarrier o a b)
    (k : L) (read : y.val = x.val*gen E k)
    (u v : WallSite (D := D) (t := t) o a)
    (hu : WallVertex u) (hv : WallVertex v)
    (ux : coordinate u.val.val = x.val) (vy : coordinate v.val.val = y.val) :
    ∃ step : (cover X).edge k (proj X o x,CutLocal.sheet X o x) (proj X o y,CutLocal.sheet X o y),
      ∃ S : WallSite (D := D) (t := t) o a,
        u ≤ S ∧ v ≤ S ∧ S.val.val.face.axes = {a,axisOf step} ∧ coordinate S.val.val = x.val := by
  obtain ⟨step,off,comm⟩ := wall_origin_positive_edge b x y hx hy k read
  obtain ⟨r,ax,axis,_,_,_,_⟩ := lower_wall_line sy ir u
  let source := (proj X o x,CutLocal.sheet X o x)
  let target := (proj X o y,CutLocal.sheet X o y)
  have where_u : wallOrigin u = source := wall_origin_eq_development u x ux
  let edge : (cover X).edge (color X a) source r := where_u ▸ ax
  have keep : axisOf edge = a := (axis_of_start_cast where_u ax).trans axis
  have allowed : axisOf edge ∉ D :=
    fun h => Finset.disjoint_left.mp u.val.property.1 u.property (keep ▸ h)
  have in_phase (j : Hyperplane X) (hj : j ∈ D) : source.2 j = t j :=
    CutLocal.in_phase X o (D : Set (Hyperplane X)) t b.val.1 hx.1 j hj
  have commute : E (color X a) k := comm.elim id (sy _ _)
  obtain ⟨q,upper,other⟩ := ((cover X).corners (color X a) k commute).pp edge step
  obtain ⟨f,g,shape_f,shape_g,read_f,read_g,S,first,second,axes,at_S⟩ :=
    parallel_wall_upper sy ir commute edge step upper other allowed off (CutLocal.lifted X o x) in_phase
  let relabel (w : WallSite (D := D) (t := t) o (axisOf edge)) : WallSite (D := D) (t := t) o a :=
    ⟨w.val,(congrArg (fun h : Hyperplane X => h ∈ w.val.val.face.axes) keep).mp w.property⟩
  have f_eq : relabel f = u := wall_vertices_eq sy ir ⟨source,r,edge,shape_f⟩ hu (read_f.trans ux.symm)
  have g_eq : relabel g = v := wall_vertices_eq sy ir ⟨target,q,other,shape_g⟩ hv (read_g.trans (vy.trans read).symm)
  have low : relabel f ≤ relabel S := first
  have high : relabel g ≤ relabel S := second
  rw [f_eq] at low
  rw [g_eq] at high
  refine ⟨step,relabel S,low,high,?_,at_S⟩
  exact axes.trans (congrArg (fun h : Hyperplane X => {h,axisOf step}) keep)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.wall_vertices_positive_square
