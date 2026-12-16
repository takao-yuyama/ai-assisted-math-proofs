import WNSurfaceGraphQuadraticForm
namespace WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.SurfaceOrientation
open WellNestedWordProblem.SurfaceMCFG Cayley
variable {I G:Type} [Group G]

def assigned (p:Pairs I) (f:I→G) : Fin p.length→G×G := fun i=>(f (p.get i).1,f (p.get i).2)
theorem sample (p:Pairs I) (f:I→G) : List.ofFn (assigned p f)=p.map (fun s=>(f s.1,f s.2)) := by
  apply List.ext_getElem (by simp)
  intro i l r; simp [assigned]

noncomputable def paint [DecidableEq I] (p:Pairs I) : (Fin p.length→G×G)→I→G :=
  match p with
  | [] => fun _ _=>1
  | (a,b)::q => fun z=>put a b (paint q (fun i=>z i.succ)) (z 0)

theorem painted [DecidableEq I] (p:Pairs I) (simple:(keys p).Nodup) (z:Fin p.length→G×G) :
    assigned p (paint p z)=z := by
  induction p with
  | nil => funext i; exact i.elim0
  | cons s p ih =>
    obtain ⟨a,b⟩ := s
    change (a::b::keys p).Nodup at simple
    simp only [List.nodup_cons,List.mem_cons,not_or] at simple
    funext i; refine Fin.cases ?_ (fun j=>?_) i
    · change (put a b _ _ a,put a b _ _ b)=_
      rw [put_a,put_b _ _ simple.1.1]
    · have in_p : p.get j∈p := List.get_mem .. 
      have key1 : (p.get j).1∈keys p := List.mem_flatMap.mpr ⟨_,in_p,by simp⟩
      have key2 : (p.get j).2∈keys p := List.mem_flatMap.mpr ⟨_,in_p,by simp⟩
      change (put a b _ _ (p.get j).1,put a b _ _ (p.get j).2)=_
      rw [put_other (a:=a) (b:=b) (i:=(p.get j).1) (fun e=>simple.1.2 (e ▸ key1)) (fun e=>simple.2.1 (e ▸ key1)),put_other (a:=a) (b:=b) (i:=(p.get j).2) (fun e=>simple.1.2 (e ▸ key2)) (fun e=>simple.2.1 (e ▸ key2))]
      exact congrFun (ih simple.2.2 (fun i=>z i.succ)) j

def relations (w:Word I) : Set (FreeGroup I) := {value FreeGroup.of w}
abbrev PolygonGroup (w:Word I) := PresentedGroup (relations w)
def edge (w:Word I) : I→PolygonGroup w := PresentedGroup.of

theorem polygon_relation (w:Word I) : value (edge w) w=1 := by
  have h := val_map (PresentedGroup.mk (relations w)) FreeGroup.of w
  exact h.trans (PresentedGroup.one_of_mem (Set.mem_singleton _))

noncomputable def represent (w:Word I) (f:I→G) (valid:value f w=1) : PolygonGroup w→*G :=
  PresentedGroup.toGroup (f:=f) (fun r hr=>by
    obtain rfl := Set.mem_singleton_iff.mp hr
    rw [←val_map]
    have e : (FreeGroup.lift f)∘FreeGroup.of=f := by funext i; simp
    rw [e]; exact valid)
theorem rep_edge (w:Word I) (f:I→G) (valid:value f w=1) : (represent w f valid)∘edge w=f :=
  funext (fun _=>PresentedGroup.toGroup.of ..)

noncomputable def embedHandles {w:Word I} (n:Normal w) : SurfaceMCFG.Cayley.Vertex n.pairs.length→*PolygonGroup w :=
  orientHom (assigned n.pairs (n.change.sub (edge w))) (by rw [sample]; exact (n.correct (edge w)).symm.trans (polygon_relation w))

theorem handles_retract {w:Word I} (n:Normal w) :
    ∃r:PolygonGroup w→*SurfaceMCFG.Cayley.Vertex n.pairs.length,r.comp (embedHandles n)=MonoidHom.id _ := by
  classical
  let z (i:Fin n.pairs.length) : SurfaceMCFG.Cayley.Vertex n.pairs.length×SurfaceMCFG.Cayley.Vertex n.pairs.length := (SurfaceMCFG.Cayley.standard (.inl i),SurfaceMCFG.Cayley.standard (.inr i))
  let f := paint n.pairs z
  let j := n.change.sub.symm f
  have target : value j w=1 := by
    rw [n.correct,show n.change.sub j=f from n.change.sub.apply_symm_apply _]
    change clashes (n.pairs.map _)=1
    rw [←sample,painted _ n.simple z]
    exact standard_rel _
  let r := represent w j target
  have agrees : r∘n.change.sub (edge w)=f := by
    rw [←n.change.natural,show r∘edge w=j from rep_edge ..]
    exact n.change.sub.apply_symm_apply _
  have on (i:Fin n.pairs.length) :
      (r ((n.change.sub (edge w)) (n.pairs.get i).1),r ((n.change.sub (edge w)) (n.pairs.get i).2))=z i := by
    change assigned n.pairs (r∘n.change.sub (edge w)) i=_
    rw [agrees]; exact congrFun (painted _ n.simple z) i
  refine ⟨r,ext_standard (fun s=>?_)⟩
  change r (orientHom _ _ (SurfaceMCFG.Cayley.standard s))=SurfaceMCFG.Cayley.standard s
  rw [orient_value]
  cases s with
  | inl i => exact congrArg Prod.fst (on i)
  | inr i => exact congrArg Prod.snd (on i)

theorem handles_injective {w:Word I} (n:Normal w) : Function.Injective (embedHandles n) := by
  obtain ⟨r,h⟩ := handles_retract n
  exact Function.LeftInverse.injective (DFunLike.congr_fun h)

#print axioms handles_injective
end WellNestedWordProblem.SurfaceGraph.Polygon
