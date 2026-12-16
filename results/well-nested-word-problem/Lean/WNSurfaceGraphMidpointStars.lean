import WNSurfaceGraphMidpoints
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.PathImmersion MullerSchupp.GroupTree WellNestedWordProblem.SurfaceGraph.Polygon
attribute [local instance] WNPlane.projectInstance
variable {I E H U:Type} {X:I→Type} [Group H] {t:Rooted U}
variable (D:Datum X E) (ls:List E) (all:∀e,e∈ls) (a:Action H U t) (φ:Core D ls→*H) (loc:I⊕E→U)

abbrev Socket (v:I⊕E) := (w:I⊕E) × Half D v w
noncomputable def nbr {v:I⊕E} (s:Socket D v) := a.act (φ ((graph D ls all).jump s.snd)) (loc s.fst)
def AtStars (v:I⊕E) := ∀(x y:Socket D v) (k:(graph D ls all).localGroup v),
  a.act (φ (k:Core D ls)) (nbr D ls all a φ loc x)=nbr D ls all a φ loc y →
    x=y ∧ (k:Core D ls)∈Subgroup.zpowers (rim D ls all y.snd)

noncomputable def target
    (fixed:∀v (k:(graph D ls all).localGroup v),a.act (φ (k:Core D ls)) (loc v)=loc v)
    (adj:∀{v w:I⊕E} (e:Half D v w),t.Adj (loc v) (a.act (φ ((graph D ls all).jump e)) (loc w)))
    (stars:∀v,AtStars D ls all a φ loc v) : Target (graph D ls all) a φ where
  site:=loc
  fixed:=fixed
  adjacency:=adj
  fold:=by
    intro u v w e k f hit
    let opp:=rev D e
    have same:a.act (φ (k:Core D ls)) (nbr D ls all a φ loc ⟨w,f⟩)=nbr D ls all a φ loc ⟨u,opp⟩ := by
      have back:=congrArg (a.act (φ ((graph D ls all).jump e))⁻¹) hit
      change _=a.act (φ ((graph D ls all).jump (rev D e))) (loc u)
      rw [show (graph D ls all).jump (rev D e)=_ from (reversible D ls all).inverse e,map_inv]
      simpa only [map_mul,←act_mul,inv_mul_cancel_left,nbr,mul_assoc] using back
    obtain ⟨ends,belongs⟩:=stars v _ _ k same
    obtain rfl:w=u:=congrArg Sigma.fst ends
    obtain rfl:f=opp:=eq_of_heq (Sigma.mk.inj ends).2
    exact ⟨rfl,transport_back D ls all e k belongs⟩

theorem mid_neighbors (fixes:∀v (k:(diagram D ls all).localGroup v),a.act (φ (k:Core D ls)) (loc (.inl v))=loc (.inl v))
    (e:E) (k:(graph D ls all).localGroup (.inr e)) :
    a.act (φ (k:Core D ls)) (loc (.inl (D.src e)))=loc (.inl (D.src e)) ∧
    a.act (φ (k:Core D ls)) (a.act (φ (seam D ls all e)) (loc (.inl (D.dst e))))=
      a.act (φ (seam D ls all e)) (loc (.inl (D.dst e))) := by
  have left:k.val∈(diagram D ls all).localGroup (D.src e) :=
    (Subgroup.zpowers_le.mpr (side_member D ls all (Arrow.front e))) k.property
  have right:(seam D ls all e)⁻¹*k.val*seam D ls all e∈(diagram D ls all).localGroup (D.dst e) :=
    absorbs D ls all (Arrow.rear e) k k.property
  refine ⟨fixes _ ⟨_,left⟩,?_⟩
  have found:=congrArg (a.act (φ (seam D ls all e))) (fixes _ ⟨_,right⟩)
  simpa only [Subtype.coe_mk,map_mul,map_inv,←act_mul,mul_inv_cancel_left,mul_assoc] using found

/-- At the midpoint of a seam there are two distinct target germs.
All cyclic midpoint coefficients fix both destinations. -/
theorem mid_stars (fixes:∀v (k:(diagram D ls all).localGroup v),a.act (φ (k:Core D ls)) (loc (.inl v))=loc (.inl v))
    (e:E) (distinct:loc (.inl (D.src e))≠a.act (φ (seam D ls all e)) (loc (.inl (D.dst e)))) :
    AtStars D ls all a φ loc (.inr e) := by
  intro x y k eq
  obtain ⟨left,right⟩:=mid_neighbors D ls all a φ loc fixes e k
  rcases x with ⟨v,x⟩
  rcases y with ⟨w,y⟩
  cases x <;> cases y
  · exact ⟨rfl,k.property⟩
  · exact (distinct (left.symm.trans (by simpa [nbr,graph,act_one] using eq))).elim
  · exact (distinct (right.symm.trans (by simpa [nbr,graph,act_one] using eq)).symm).elim
  · exact ⟨rfl,k.property⟩

#print axioms mid_stars
end WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
