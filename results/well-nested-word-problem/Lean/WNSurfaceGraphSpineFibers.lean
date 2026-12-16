import WNSurfaceGraphContractSpine
import WNSurfaceGraphMultiPresentation
namespace WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.SurfaceGraph.Schreier
variable {E J P H:Type} [Group H]
variable (W:J→Word E) (owner:E→P) (site:J→P)
variable (locality:∀j a,a∈W j → owner a.1=site j)

def onPiece (p:P) (j:{j:J // site j=p}) : Word {e:E // owner e=p} :=
  narrow {e|owner e=p} (W j.val) (fun a h=>(locality j.val a h).trans j.property)

theorem onPiece_value (p:P) (f:E→H) (j:{j:J // site j=p}) :
    value (f∘Subtype.val) (onPiece W owner site locality p j)=value f (W j.val) := by
  rw [←rename_value]; exact congrArg (value f) (broaden _ _ _)

theorem onPiece_complete (once:Function.Bijective (letterAt W)) (p:P) :
    Function.Bijective (letterAt (onPiece W owner site locality p)) := by
  let K:={e:E // owner e=p}
  let U:={j:J // site j=p}
  let Z:=onPiece W owner site locality p
  let project (b:Lit K):Lit E:=(b.1.val,b.2)
  have word (j:U) : (Z j).map project=W j.val := broaden .. 
  have size (j:U) : (Z j).length=(W j.val).length := by simpa using congrArg List.length (word j)
  have get (j:U) (i:Fin (Z j).length) : project ((Z j).get i)=(W j.val).get (Fin.cast (size j) i) := by
    have map : project ((Z j).get i)=((Z j).map project).get (Fin.cast (by simp) i) := by simp
    exact map.trans (by simp [word])
  constructor
  · rintro ⟨j,i⟩ ⟨k,z⟩ eq
    have full:(⟨j.val,Fin.cast (size j) i⟩:Occ W)=⟨k.val,Fin.cast (size k) z⟩ :=
      once.injective ((get j i).symm.trans ((congrArg project eq).trans (get k z)))
    obtain rfl:j=k:=Subtype.ext (congrArg Sigma.fst full)
    have key:=eq_of_heq (Sigma.mk.inj full).2
    have eq':i=z:=Fin.ext (congrArg (fun k:Fin (W j.val).length=>k.val) key)
    cases eq'; rfl
  · intro b
    obtain ⟨⟨j,i⟩,got⟩:=once.surjective (project b)
    change (W j).get i=project b at got
    have local_:site j=p := (locality j _ (List.get_mem _ i)).symm.trans ((congrArg (fun z:Lit E=>owner z.1) got).trans b.1.property)
    let u:U:=⟨j,local_⟩
    let k:=Fin.cast (size u).symm i
    have lifted:project ((Z u).get k)=project b := (get u k).trans got
    exact ⟨⟨u,k⟩,Prod.ext (Subtype.ext (congrArg Prod.fst lifted)) (congrArg (fun z:Lit E=>z.2) lifted)⟩

#print axioms onPiece_complete
end WellNestedWordProblem.SurfaceGraph.Polygon
