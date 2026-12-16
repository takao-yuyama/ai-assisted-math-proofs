import WNSurfaceOrientationWords

namespace WellNestedWordProblem.SurfaceOrientation
open WellNestedWordProblem.SurfaceMCFG Cayley
open MullerSchupp.GroupComparisons (GroupLaw)
variable {G H:Type} [Group G] [Group H]

scoped instance instGroupVertex_wNSurfaceOrientationPresentation (k:ℕ) : Group (SurfaceMCFG.Cayley.Vertex k) := WNPlane.mathGroup _
attribute [local instance] WNPlane.projectInstance

def standardPairs (k:ℕ) : List (SurfaceMCFG.Cayley.Vertex k×SurfaceMCFG.Cayley.Vertex k) :=
  List.ofFn (fun i:Fin k=>(SurfaceMCFG.Cayley.standard (.inl i),SurfaceMCFG.Cayley.standard (.inr i)))

private theorem native_prod (ls:List G) : SurfaceMCFG.Cayley.prodG ls=ls.prod := by
  induction ls with | nil=>rfl | cons x xs ih=> exact congrArg (x*·) ih

def pairGenerators (w:Fin k→G×G) : SurfaceMCFG.Cayley.Axis k→G
  | .inl i => (w i).1
  | .inr i => (w i).2

theorem reads (w:Fin k→G×G) : MullerSchupp.GrammarDifferences.read (SurfaceMCFG.Cayley.signedGen (pairGenerators w)) (relator k)=clashes (List.ofFn w) := by
  rw [SurfaceMCFG.Cayley.read_rel,SurfaceMCFG.Cayley.grpBlocks,native_prod,clashes,List.ofFn_eq_map,List.map_map]
  rfl

theorem standard_rel (k:ℕ) : clashes (standardPairs k)=1 := by
  have e := (SurfaceMCFG.Cayley.word_read (relator k)).symm.trans (SurfaceMCFG.Cayley.relator_one k)
  have gen : pairGenerators (fun i:Fin k=>(SurfaceMCFG.Cayley.standard (.inl i),SurfaceMCFG.Cayley.standard (.inr i)))=@SurfaceMCFG.Cayley.standard k := by funext i; cases i <;> rfl
  change clashes (List.ofFn _)=_
  rw [←reads,gen]
  exact e

noncomputable def orientHom (w:Fin k→G×G) (rel:clashes (List.ofFn w)=1) : SurfaceMCFG.Cayley.Vertex k→*G :=
  let f := SurfaceMCFG.Cayley.presentedHom (pairGenerators w) ((reads w).trans rel)
  ⟨⟨f.map,f.unit⟩,f.mult⟩

theorem orient_value (w:Fin k→G×G) (rel:clashes (List.ofFn w)=1) (i:SurfaceMCFG.Cayley.Axis k) :
    orientHom w rel (SurfaceMCFG.Cayley.standard i)=pairGenerators w i := SurfaceMCFG.Cayley.presented_on_standard (pairGenerators w) ((reads w).trans rel) i 

theorem ext_standard {p q:SurfaceMCFG.Cayley.Vertex k→*G} (eq:∀i:SurfaceMCFG.Cayley.Axis k,p (SurfaceMCFG.Cayley.standard i)=q (SurfaceMCFG.Cayley.standard i)) : p=q := by
  apply MonoidHom.ext
  intro x
  obtain ⟨ls,rfl⟩ := Quotient.exists_rep x
  change p (SurfaceMCFG.Cayley.vertex ls)=q (SurfaceMCFG.Cayley.vertex ls)
  induction ls with
  | nil => exact p.map_one.trans q.map_one.symm
  | cons s ls ih =>
    have one : p (SurfaceMCFG.Cayley.vertex [s])=q (SurfaceMCFG.Cayley.vertex [s]) := by
      rw [SurfaceMCFG.Cayley.vertex_letter,SurfaceMCFG.Cayley.signedGen]
      split
      · exact eq _
      · exact (map_inv p _).trans ((congrArg Inv.inv (eq _)).trans (map_inv q _).symm)
    change p (SurfaceMCFG.Cayley.vertex [s]*SurfaceMCFG.Cayley.vertex ls)=q (SurfaceMCFG.Cayley.vertex [s]*SurfaceMCFG.Cayley.vertex ls)
    rw [map_mul,map_mul,one,ih]

def squares (x:Option (Fin k)→G) := x none^2 * (List.ofFn (fun i:Fin k=>x (some i)^2)).prod

def rels (k:ℕ) : Set (FreeGroup (Option (Fin k))) := {squares FreeGroup.of}
abbrev Square (k:ℕ) := PresentedGroup (rels k)
def side (k:ℕ) : Option (Fin k)→Square k := PresentedGroup.of

theorem map_squares (f:G→*H) (x:Option (Fin k)→G) : f (squares x)=squares (f∘x) := by
  simp [squares,map_list_prod,List.map_ofFn,Function.comp_def]

theorem squares_side (k:ℕ) : squares (side k)=1 :=
  (map_squares (PresentedGroup.mk (rels k)) FreeGroup.of).symm.trans
    (PresentedGroup.one_of_mem (Set.mem_singleton _))

noncomputable def squareHom (x:Option (Fin k)→G) (rel:squares x=1) : Square k→*G :=
  PresentedGroup.toGroup (f:=x) (fun w hw=>by
    obtain rfl := Set.mem_singleton_iff.mp hw
    rw [map_squares]; simpa [Function.comp_def] using rel)

theorem square_value (x:Option (Fin k)→G) (rel:squares x=1) (i:Option (Fin k)) :
    squareHom x rel (side k i)=x i := PresentedGroup.toGroup.of ..

#print axioms squares_side
#print axioms orientHom
end WellNestedWordProblem.SurfaceOrientation
