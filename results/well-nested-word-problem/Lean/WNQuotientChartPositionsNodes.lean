import WNQuotientChartPositionsLayout

namespace WellNestedWordProblem.Quotient.ChartPositions
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.LiteralSlots
variable {N T:Type} {G:Grammar T N}

mutual
def nodes (addr:Address) : Tree G→List (Address×Piece G)
  | .node p cs => (addr,p)::nodesList addr 0 cs
def nodesList (addr:Address) (i:ℕ) : List (Tree G)→List (Address×Piece G)
  | [] => []
  | t::ts => nodes (i::addr) t++nodesList addr (i+1) ts
end

structure Catalog (addr:Address) (t:Tree G) : Prop where
  pieces_eq : (nodes addr t).map Prod.snd=pieces t
  inventory_eq : (nodes addr t).flatMap (fun v=>allRuns v.1 v.2)=inventory addr t
  suffix : ∀v∈nodes addr t,∃pre:Address,v.1=pre++addr
  unique : ((nodes addr t).map Prod.fst).Nodup

private structure ForestCatalogue (addr:Address) (i:ℕ) (ts:List (Tree G)) : Prop where
  pieces_eq : (nodesList addr i ts).map Prod.snd=forest ts
  inventory_eq : (nodesList addr i ts).flatMap (fun v=>allRuns v.1 v.2)=inventoryList addr i ts
  suffix : ∀v∈nodesList addr i ts,∃j≥i,∃pre:Address,v.1=pre++j::addr
  unique : ((nodesList addr i ts).map Prod.fst).Nodup

private theorem forestCatalogue (addr:Address) (i:ℕ) (ts:List (Tree G))
    (lower:∀t∈ts,∀j,Catalog (j::addr) t) : ForestCatalogue addr i ts := by
  induction ts generalizing i with
  | nil => exact ⟨rfl,rfl,(fun _ h=>by cases h),List.nodup_nil⟩
  | cons t ts ih =>
    have a := lower t (by simp) i
    have b := ih (i+1) (fun u hu=>lower u (by simp [hu]))
    constructor
    · simp only [nodesList,List.map_append,a.pieces_eq,b.pieces_eq,forest]
    · simp only [nodesList,List.flatMap_append,a.inventory_eq,b.inventory_eq,inventoryList]
    · intro v hv
      rcases List.mem_append.mp hv with l|r
      · obtain ⟨s,eq⟩ := a.suffix v l; exact ⟨i,le_rfl,s,eq⟩
      · obtain ⟨j,le,s,eq⟩ := b.suffix v r; exact ⟨j,by omega,s,eq⟩
    · rw [nodesList,List.map_append,List.nodup_append]
      refine ⟨a.unique,b.unique,?_⟩
      rintro _ hx _ hy rfl
      obtain ⟨v,vh,rfl⟩ := List.mem_map.mp hx
      obtain ⟨w,wh,eq⟩ := List.mem_map.mp hy
      obtain ⟨s,se⟩ := a.suffix v vh
      obtain ⟨j,le,u,ue⟩ := b.suffix w wh
      rw [ue,se] at eq
      have both : (u++[j])++addr=(s++[i])++addr := by simpa [List.append_assoc] using eq
      have same := List.append_cancel_right both
      have last := congrArg List.getLast? same
      simp at last
      omega

theorem catalog (addr:Address) (t:Tree G) : Catalog addr t := by
  match t with
  | .node p cs =>
    have children := forestCatalogue addr 0 cs (fun x mem j => catalog (j::addr) x)
    constructor
    · exact congrArg (p::·) children.pieces_eq
    · exact congrArg (allRuns addr p++·) children.inventory_eq
    · intro v h
      rcases List.mem_cons.mp h with rfl|tail
      · exact ⟨[],rfl⟩
      · obtain ⟨j,_,s,eq⟩ := children.suffix v tail
        exact ⟨s++[j],by simpa [List.append_assoc] using eq⟩
    · apply List.nodup_cons.mpr
      refine ⟨?_,children.unique⟩
      intro h
      obtain ⟨v,member,eq⟩ := List.mem_map.mp h
      obtain ⟨j,_,s,suff⟩ := children.suffix v member
      rw [suff] at eq
      have length := congrArg List.length eq
      simp at length; omega
termination_by sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem mem; simp_wf; omega

#print axioms catalog
end WellNestedWordProblem.Quotient.ChartPositions
