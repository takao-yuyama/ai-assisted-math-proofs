import WNSurfaceGraphImmersedObstruction
namespace WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.BassSerre WellNestedWordProblem.SurfaceOrientation WellNestedWordProblem.SurfaceMCFG Cayley
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {I E H U T:Type} {X:I→Type} [Group H] {ev:T→H} {t:Rooted U}
variable (D:Datum X E) (ls:List E) (all:∀e,e∈ls) (d:Based D H)

def rimAt : {v w:I}→Arrow D v w→FreeGroup (X v)
  | _,_,.front e=>value FreeGroup.of (D.front e)
  | _,_,.rear e=>value FreeGroup.of (D.back e)
def moveAt : {v w:I}→Arrow D v w→H
  | _,_,.front e=>d.seam e
  | _,_,.rear e=>(d.seam e)⁻¹
noncomputable def realize : Core D ls→*H := extend (wordModel D _ ls all) d

theorem realize_name (i:I) (j:X i) : realize D ls all d ((names D ls all).vertex i j)=d.vertex i j :=
  congrArg (fun z:Based D H=>z.vertex i j) (extension (wordModel D _ ls all) d)
theorem realize_seam (e:E) : realize D ls all d ((names D ls all).seam e)=d.seam e :=
  congrArg (fun z:Based D H=>z.seam e) (extension (wordModel D _ ls all) d)

theorem realize_local (i:I) : (realize D ls all d).comp (FreeGroup.lift ((names D ls all).vertex i))=FreeGroup.lift (d.vertex i) := by
  apply FreeGroup.ext_hom
  intro j; simp [realize_name]
theorem realize_jump {u v:I} (e:Arrow D u v) : realize D ls all d ((diagram D ls all).jump e)=moveAt D d e := by
  cases e with
  | front e=>exact realize_seam .. 
  | rear e=>simpa only [diagram,map_inv,moveAt] using congrArg Inv.inv (realize_seam D ls all d e)

theorem local_rim {v w:I} (e:Arrow D v w) : FreeGroup.lift ((names D ls all).vertex v) (rimAt D e)=peripheral D ls all e := by
  cases e <;> change FreeGroup.lift _ (Polygon.value FreeGroup.of _)=Polygon.value _ _ <;> rw [←val_map] <;> congr 1 <;> funext x <;> simp

variable (a:Action H U t) (site:I→U)
def around {v:I} (e:Out D v) := a.act (moveAt D d e.snd) (site e.fst)

include all in
/-- All the no-fold and stabilizer tests can be made in the genuine
free vertex groups and the ambient target tree. -/
theorem exclude_vertex_test [Fintype E] [Finite (Vert X)] (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (no:ls.Nodup) (oneEdge:E) (quad:Quadratic (vertexWords D ls))
    (live:∀e,¬IsOfFinOrder (value (d.vertex (D.src e)) (D.front e)))
    (root:site D.tree.tree.root=t.root) (faithful:Function.Injective (FreeGroup.lift (d.vertex D.tree.tree.root)))
    (fixed:∀v (x:FreeGroup (X v)),a.act (FreeGroup.lift (d.vertex v) x) (site v)=site v)
    (adj:∀{v w:I} (e:Arrow D v w),t.Adj (site v) (a.act (moveAt D d e) (site w)))
    (stars:∀{v:I} (u w:Out D v) (x:FreeGroup (X v)),
      a.act (FreeGroup.lift (d.vertex v) x) (around D d a site u)=around D d a site w →
        u=w ∧ x∈Subgroup.zpowers (rimAt D w.snd)) : False := by
  let φ:=realize D ls all d
  have hom (v:I) (x:FreeGroup (X v)) : φ (FreeGroup.lift ((names D ls all).vertex v) x)=FreeGroup.lift (d.vertex v) x :=
    DFunLike.congr_fun (realize_local D ls all d v) x
  have close {v:I} (u:Out D v) : near D ls all a φ site u=around D d a site u := by
    rw [near,around]; exact congrArg (fun k=>a.act k (site _)) (realize_jump D ls all d u.snd)
  apply excluded_immersion D ls no all a φ site m wp oneEdge quad _ root _ _ _ _
  · intro e; rw [←val_map]
    have on:φ∘(names D ls all).vertex (D.src e)=d.vertex _ := funext (realize_name D ls all d _)
    rw [on]; exact live e
  · rw [realize_local]; exact faithful
  · intro v k; obtain ⟨x,h⟩:=k.property; rw [←h,hom]; exact fixed v x
  · intro v w e; rw [realize_jump]; exact adj e
  · intro v u w k hit
    obtain ⟨x,h⟩:=k.property
    change FreeGroup.lift _ x=k.val at h
    rw [←h,hom,close,close] at hit
    obtain ⟨eq,n,z⟩:=stars u w x hit
    refine ⟨eq,n,?_⟩
    rw [←h,←z,map_zpow,local_rim]

#print axioms exclude_vertex_test
end WellNestedWordProblem.SurfaceGraph.Sewing
