import WNSurfaceGraphMaximumPowers
namespace WellNestedWordProblem.GraphPair.Whitehead.Maximum
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Ribbon WellNestedWordProblem.SurfaceGraph.Polygon Function
variable {I E:Type} [Fintype I] [Fintype E] {w:Multiword I E} (M:Realization w)

def targetSlots (j:I) (b:Bool) : Fiber (port (w:=w)) (j,b) ≃ Fin (w j).length where
  toFun q:=by obtain ⟨⟨⟨k,i⟩,t⟩,e⟩:=q; obtain rfl:k=j:=congrArg Prod.fst e; exact i
  invFun i:=⟨rowAt w j b i,rfl⟩
  left_inv q:=by obtain ⟨⟨⟨k,i⟩,t⟩,e⟩:=q; obtain rfl:k=j:=congrArg Prod.fst e; obtain rfl:t=b:=congrArg Prod.snd e; rfl
  right_inv _:=rfl

def above (t:Tag w×Bool) : Fiber (down M) t ≃ (system w).ordinary.Occupied M.count t.1 where
  toFun q:=by obtain ⟨⟨⟨v,u⟩,b⟩,e⟩:=q; exact (congrArg Prod.fst e) ▸ u
  invFun u:=⟨(⟨t.1,u⟩,t.2),rfl⟩
  left_inv q:=by obtain ⟨v,s⟩:=t; obtain ⟨⟨⟨j,u⟩,b⟩,e⟩:=q; obtain rfl:j=v:=congrArg Prod.fst e; obtain rfl:b=s:=congrArg Prod.snd e; rfl
  right_inv _:=rfl

theorem constant_tag (q:Points M) : port (down M q)=facePort M (classOf (upper M) q) := by
  obtain ⟨⟨c,i⟩,rfl⟩:=(tick_bijective (upper M)).surjective q
  rw [tick_class]
  change port (down M ((upper M)^[i.val] (base (upper M) c)))=_
  have action : ∀(k:ℕ) (p:Points M),port (down M ((upper M)^[k] p))=port (down M p) := by
    intro k; induction k with
    | zero=>intro p; rfl
    | succ k ih=>intro p; rw [iterate_succ_apply,ih,overstep]; rcases down M p with ⟨⟨j,i⟩,b⟩; cases b <;> rfl
  exact action .. 

/-- The sum of the degrees of the upstairs boundary cycles over each
specified downstairs peripheral, *in each orientation separately*, is
exactly the degree of the admissible maximal source. -/
theorem sheets_per_port (inhabited:∀i:I,(w i)≠[]) (j:I) (b:Bool) :
    let _:=Fintype.ofFinite (Faces M)
    WellNestedWordProblem.SurfaceGraph.Seam.total (facePort M) (multiplicity M) (j,b)=M.degree := by
  apply total_degrees (upper M) (down M) port M.degree (fun t=>(Nat.card_congr (above M t)).trans (M.sheets t.1))
    (multiplicity M) (fun p:I×Bool=>(w p.1).length) _ _ (constant_tag M) (fun c=>(degree_spec M c).2)
  · intro p; exact List.length_pos_iff.mpr (inhabited _)
  · intro p; simpa using Nat.card_congr (targetSlots (w:=w) p.1 p.2)

#print axioms sheets_per_port
end WellNestedWordProblem.GraphPair.Whitehead.Maximum
