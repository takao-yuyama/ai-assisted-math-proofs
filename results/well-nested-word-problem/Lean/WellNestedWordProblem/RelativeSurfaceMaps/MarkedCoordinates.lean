import WellNestedWordProblem.RelativeSurfaceMaps.PartialDevelopment
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Partial
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.BassSerre MullerSchupp.GroupTree WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
attribute [local instance] WNPlane.projectInstance
variable {I E K C H U:Type} {X J:I→Type} [Group H] {t:Rooted U} {a:Action H U t}
variable (B:BoundarySystem a X J C) (p:(E×Bool)⊕K≃(i:I)×J i)
variable (T:Choice (source (wired p)) (target (wired p))) (S:Welding B p)
variable (ls:List E) (all:∀e,e∈ls)
local notation "D" => shape p B.w T
local notation "d" => values B p T S
noncomputable abbrev φ:=basedHom D ls all d
noncomputable abbrev place:=siteAt D d a (whereAt B p)
noncomputable abbrev treeMap:=(developed B p T S).chart ls all
noncomputable abbrev rawRim (k:K):Core D ls:=value (gen (rows D (inTree T) ls)) (Sewing.Open.markedWord B.w p (inTree T) k)
abbrev wordAt (k:K):=value FreeGroup.of (B.w (openPort p k).1 (openPort p k).2)
noncomputable abbrev circleTurn (k:K):H:=frame D d (.inl (openPort p k).1)*B.frame (openPort p k)
noncomputable abbrev peak (k:K):U:=a.act (circleTurn B p T S k) (B.mid (B.land (openPort p k)))

theorem local_eq (k:K):rawRim B p T ls k=FreeGroup.lift ((names D ls all).vertex (openPort p k).1) (wordAt B p k):=by
  let w:=B.w (openPort p k).1 (openPort p k).2
  let f:=(names D ls all).vertex (openPort p k).1
  change value (gen _) (rename Sum.inl (rename (Sigma.mk (openPort p k).1) w))=FreeGroup.lift f (value FreeGroup.of w)
  rw [rename_value,rename_value,←val_map]
  have eq:FreeGroup.lift f∘FreeGroup.of=f:=by funext i;simp
  rw [eq];rfl

theorem visual (k:K):φ B p T S ls all (rawRim B p T ls k)=circleTurn B p T S k*
    signed (B.flag (openPort p k)) (B.elem (B.land (openPort p k)))*(circleTurn B p T S k)⁻¹:=by
  rw [local_eq B p T ls all,framed_vertex]
  change _*FreeGroup.lift (localMap B _) (wordAt B p k)*_=_
  rw [local_lift,show B.f _ (wordAt B p k)=_ from B.reads (openPort p k)]
  dsimp only [circleTurn];group

theorem peak_at (k:K):peak B p T S k=a.act (frame D d (.inl (openPort p k).1)) (neighbor B (openPort p k)):=act_mul ..

theorem peak_adj (k:K):t.Adj ((treeMap B p T S ls all).site (.inl (openPort p k).1)) (peak B p T S k):=by
  have h:=a.edge (circleTurn B p T S k) (B.adj (openPort p k))
  change t.Adj (a.act (frame D d (.inl (openPort p k).1)) (B.site _)) (peak B p T S k)
  simpa only [circleTurn,peak,←act_mul,mul_assoc,inv_mul_cancel,mul_inv_cancel,mul_one] using h

theorem peak_fixed (k:K):a.act (φ B p T S ls all (rawRim B p T ls k)) (peak B p T S k)=peak B p T S k:=by
  let j:=openPort p k
  have fix:B.elem (B.land j)∈WNPlane.FreeFactors.Fix a (B.mid (B.land j)):=B.stays _
  have sg:signed (B.flag j) (B.elem (B.land j))∈WNPlane.FreeFactors.Fix a (B.mid (B.land j)):=by
    cases e:B.flag j <;> simp [signed,e,fix]
  change a.act (signed (B.flag j) (B.elem (B.land j))) (B.mid (B.land j))=B.mid (B.land j) at sg
  rw [visual]
  simpa only [peak,←act_mul,mul_assoc,inv_mul_cancel,mul_one,j] using congrArg (a.act (circleTurn B p T S k)) sg
#print axioms visual
#print axioms peak_fixed
end WellNestedWordProblem.SurfaceGraph.Sewing.Partial
