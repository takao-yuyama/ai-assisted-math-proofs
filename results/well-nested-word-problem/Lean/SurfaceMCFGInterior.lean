import SurfaceMCFGLink
import SurfaceMCFGHoles

/-! On a filled finite primal vertex set, finite face chains whose boundary
uses only internal edges have support on faces entirely surrounded by that set.
The local link calculation transports heights on the exterior. -/
namespace WellNestedWordProblem.SurfaceMCFG.Patches
open WellNestedWordProblem.SurfaceMCFG.Cayley
open WellNestedWordProblem.SurfaceMCFG.Cells

def WholeFace (k : List (Vertex g)) (f : Vertex g) :=
  ∀e b,f=coface e b→(primal g).Internal k e

noncomputable def wholeFaces (k : List (Vertex g)) := open Classical in
  ((dual g).ends ((primal g).inside k)).filter (fun f => decide (WholeFace k f))

theorem mem_whole {g : Nat} (pos : 0<g) (k : List (Vertex g)) (f : Vertex g) :
    f∈wholeFaces k ↔ WholeFace k f := by
  classical
  constructor
  · intro h; exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro full
    refine List.mem_filter.mpr ⟨?_,decide_eq_true full⟩
    let a : Letter g := .a ⟨0,pos⟩ true
    have used : ∃y,y∈walk f (relator g) := by
      cases r : relator g with
      | nil => have h := rel_full a; rw [r] at h; cases h
      | cons s w => exact ⟨_,List.mem_cons_self⟩
    obtain ⟨⟨e,b⟩,h⟩ := used
    have corner := (oriented_incidence f e b).mp h
    exact ((dual g).mem_ends ..).mpr ⟨e,((primal g).mem_inside ..).mpr (full _ b corner),b,corner⟩

theorem whole_nodup (k : List (Vertex g)) : (wholeFaces k).Nodup := List.Pairwise.filter _ (unique_nodup _)

theorem whole_stars (pos : 0<g) (k : List (Vertex g)) : (dual g).star (wholeFaces k) ⊆ (primal g).inside k := by
  intro e he
  have one (b : Bool) (mem : coface e b∈wholeFaces k) := (mem_whole pos k _).mp mem e b rfl
  exact ((primal g).mem_inside ..).mpr ((((dual g).mem_star ..).mp he).elim (one true) (one false))

theorem height_outside (pos : 0<g) (k : List (Vertex g)) (exposed : (primal g).Exposed k) (c : Chain g)
    (closed : ∀e,¬(primal g).Internal k e→evaluation c (delta e)=0) (f : Vertex g) (out : f∉wholeFaces k) :
    heightAt c f=0 := by
  classical
  let H := heightAt c
  let s : Letter g := .a ⟨0,pos⟩ true
  let value := fun v => flag H v s
  have constant (v : Vertex g) (outer : v∉k) : ConstantAt H v := by
    intro e touches
    have bad : ¬(primal g).Internal k e := by
      intro he
      rcases touches with this | this
      · exact outer (List.mem_singleton.mp this ▸ he.1)
      · exact outer (List.mem_singleton.mp this ▸ he.2)
    have z := closed e bad
    rw [chain_coordinate] at z
    change heightAt c _=heightAt c _
    omega
  have move (e : Edge g) (both : (primal g).Outside k e) :
      value ((primal g).atEnd e true)=value ((primal g).atEnd e false) :=
    (at_vertex _ (constant _ both.1) s e true true rfl).trans (at_vertex _ (constant _ both.2) s e false true rfl).symm
  have val0 (v : Vertex g) (hv : v∉k) : value v=0 := by
    let far := (primal g).ends ((dual g).star (support c))
    obtain ⟨z,away,path⟩ := exposed v hv far
    rw [path.invariant value move]
    let a := pointArc z s
    change heightAt c (coface a.1 true)=0
    apply no_height
    intro has
    have edge : a.1∈(dual g).star (support c) := ((dual g).mem_star ..).mpr (Or.inl has)
    exact away (((primal g).mem_ends ..).mpr ⟨a.1,edge,a.2,(arc_start z s).symm⟩)
  apply Classical.byContradiction
  intro nz
  apply out
  apply (mem_whole pos ..).mpr
  intro e b he
  have inside (q : Bool) : (primal g).atEnd e q∈k := by
    apply Classical.byContradiction
    intro outer
    have v := at_vertex _ (constant _ outer) s e q b rfl
    exact nz ((congrArg H he).trans (v.symm.trans (val0 _ outer)))
  exact ⟨inside true,inside false⟩

end WellNestedWordProblem.SurfaceMCFG.Patches
