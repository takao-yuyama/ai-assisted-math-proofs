import WNSurfaceGraphTwistedLift
namespace WellNestedWordProblem.SurfaceGraph.Crosscap
open WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Polygon
variable {r b:ℕ}

theorem paint_append {X:Type} (π:FreeGroup X→*Side) (q:Side) (u v:Word X) :
    paint π q (u++v)=paint π q u++paint π (after π q u) v := by simp [paint,walk_append]

theorem closed_pieces {X J:Type} (π:FreeGroup X→*Side) (U:J→Word X) (zs:List J)
    (loops:∀j,π (value FreeGroup.of (U j))=1) :
    paint π 1 (zs.flatMap U)=zs.flatMap (fun j=>paint π 1 (U j)) ∧ π (value FreeGroup.of (zs.flatMap U))=1 := by
  induction zs with
  | nil=>simp [paint,walk]
  | cons j zs ih=>simp [paint_append,after,loops,ih.1,ih.2]

def capPair (i:Fin r) : Word (Name r b) := [(.inl i,true),(.inl i,false)]

theorem painted_cap (i:Fin r) : paint (orientation r b) 1 (cap i)=capPair i := by
  simp [paint,walk,after,cap,capPair,color,physical,orientation,chars,lit,signed,twist]
  exact ⟨rfl,by decide⟩

def pattern (r b:ℕ) : Faces b→Word (Name r b)
  | .inl j=>[(.inr j,false)]
  | .inr _=>(List.ofFn (capPair (r:=r) (b:=b))).flatten++List.ofFn (fun j:Fin b=>(.inr j,true))

theorem painted (r b:ℕ) (j:Faces b) : paint (orientation r b) 1 (rims r b j)=pattern r b j := by
  rcases j with j|p
  · simp [paint,walk,after,rims,pattern,color,physical,orientation,chars,lit,signed,twist]
  · cases p; change paint _ _ (last r b)=_
    let R:=List.ofFn (id:Fin r→Fin r)
    let B:=List.ofFn (id:Fin b→Fin b)
    let one (j:Fin b) : Word (Name r b) := [(.inr j,true)]
    have caps := closed_pieces (orientation r b) (cap (r:=r) (b:=b)) R (fun i=>by
      simp [cap,lit,signed,orientation,chars]; rfl)
    have sides := closed_pieces (orientation r b) one B (fun j=>by
      simp [one,lit,signed,orientation,chars]; rfl)
    have shape : R.flatMap (cap (b:=b))=(List.ofFn (cap (r:=r) (b:=b))).flatten := by simp [R,List.flatMap_def,List.map_ofFn]
    have rim : B.flatMap one=List.ofFn (fun j:Fin b=>((.inr j:Name r b),true)) := by
      change B.flatMap (fun j=>[((.inr j:Name r b),true)])=_
      have all (xs:List (Fin b)) : xs.flatMap (fun j=>[((.inr j:Name r b),true)])=xs.map (fun j=>(.inr j,true)) := by
        induction xs with | nil=>rfl | cons x xs ih=>simp [ih]
      simp [all,B,List.map_ofFn]
    have same (j:Fin b) : paint (orientation r b) 1 (one j)=one j := by
      simp [one,paint,walk,after,physical,color,orientation,chars,lit,signed,twist]; rfl
    rw [last,←shape,←rim,paint_append,caps.1,after,caps.2,inv_one,one_mul,sides.1]
    simp only [painted_cap,same,rim]
    simp [R,pattern,List.flatMap_def,List.map_ofFn]

end WellNestedWordProblem.SurfaceGraph.Crosscap
