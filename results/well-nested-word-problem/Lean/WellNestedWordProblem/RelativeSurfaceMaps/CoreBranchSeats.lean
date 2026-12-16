import WellNestedWordProblem.RelativeSurfaceMaps.CorePhysicalTicks
import WellNestedWordProblem.RelativeSurfaceMaps.CoreValence
import WellNestedWordProblem.RelativeSurfaceMaps.CoreBranching
namespace WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.GraphPair.Whitehead.Sheets WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
variable {V E B Z I:Type} [DecidableEq B] {H:Subgroup (FreeGroup B)} {src dst:E→V} {label:E→B}
variable {R:Roots H Z I} {S:Seats H src dst label} (T:Tracks R S)
namespace Tracks
def SpelledEdge (S:Seats H src dst label) (x y:FreeGroup B):Prop:=
  ∃a:Lit E,S.site (initialEnd src dst a)=atSheet H x ∧ x*FreeGroup.mk [(label a.1,a.2)]=y

theorem backwards {x y:FreeGroup B} (h:SpelledEdge S x y):SpelledEdge S y x:=by
  obtain ⟨a,site,eq⟩:=h
  have end_:=S.read_edge a
  rw [site,advance_at,eq] at end_
  refine ⟨WellNestedWordProblem.SurfaceGraph.Polygon.flip a,end_.symm,?_⟩
  have inverse:FreeGroup.mk [(label (WellNestedWordProblem.SurfaceGraph.Polygon.flip a).1,(WellNestedWordProblem.SurfaceGraph.Polygon.flip a).2)]=(FreeGroup.mk [(label a.1,a.2)])⁻¹:=by rw [FreeGroup.inv_mk];rfl
  rw [inverse,←eq,mul_inv_cancel_right]

theorem translated {x y:FreeGroup B} (g:H) (h:SpelledEdge S x y):SpelledEdge S ((g:FreeGroup B)*x) ((g:FreeGroup B)*y):=by
  obtain ⟨a,site,read⟩:=h
  exact ⟨a,(translate H g x) ▸ site,by rw [mul_assoc,read]⟩

include T in
theorem physical_edge (i:I) (z:ℤ):SpelledEdge S ((R.line i).at_ z) ((R.line i).at_ (z+1)):=by
  let n:=R.elevations.span i
  let r:=z%(n:ℤ)
  let q:=z/(n:ℤ)
  have positive:=R.elevations.positive i
  have non:0≤r:=Int.emod_nonneg _ (by exact_mod_cast positive.ne')
  have lim:r<n:=Int.emod_lt_of_pos _ (by exact_mod_cast positive)
  let k:Fin n:=⟨r.toNat,by omega⟩
  have cast:(k.val:ℤ)=r:=Int.toNat_of_nonneg non
  have rep:(k.val:ℤ)+q*n=z:=by rw [cast];simpa only [q,r,mul_comm (z/(n:ℤ))] using Int.emod_add_mul_ediv z n
  have next:(k.val:ℤ)+1+q*n=z+1:=by omega
  have forward:SpelledEdge S ((R.line i).at_ k.val) ((R.line i).at_ (k.val+1)):=by
    exact ⟨T.literal i k,(T.edge_site i k).symm,by rw [(R.line i).move,T.edge_step i k]⟩
  have all:=translated (R.shift i^q) forward
  have moved:SpelledEdge S ((R.line i).at_ ((k.val:ℤ)+q*n)) ((R.line i).at_ ((k.val:ℤ)+1+q*n)):=by
    change SpelledEdge S ((R.elevations.line i).at_ _) ((R.elevations.line i).at_ _)
    rw [R.elevations.travel,R.elevations.travel];exact all
  rw [rep,next] at moved;exact moved

include T in
theorem occurrence {x y:FreeGroup B} (h:R.elevations.Occurs x y):SpelledEdge S x y:=by
  obtain ⟨p,k,g,h,sign⟩:=h
  subst x
  have neighbor (u v:ℤ) (near:u+1=v ∨ v+1=u):SpelledEdge S ((R.elevations.line p.1).at_ u) ((R.elevations.line p.1).at_ v):=by
    rcases near with eq|eq
    · rw [←eq];exact T.physical_edge p.1 u
    · rw [←eq];exact backwards (T.physical_edge p.1 v)
  rcases sign with h|h <;>subst y <;>apply translated <;>rw [Elevations.viewed,Track.location,Track.location] <;>apply neighbor <;>cases p.2.2 <;>simp [Track.orient] <;>omega

include T in
theorem branch_seat [Fintype E] (x:FreeGroup B) (br:R.elevations.Branch x):
    ∃v:V,3≤degree src dst v ∧ S.site v=atSheet H x:=by
  classical
  obtain ⟨u,v,w,au,av,aw,nuv,nuw,nvw⟩:=br
  obtain ⟨p,sp,rp⟩:=T.occurrence au
  obtain ⟨q,sq,rq⟩:=T.occurrence av
  obtain ⟨r,sr,rr⟩:=T.occurrence aw
  let a:Germ src dst (initialEnd src dst p):=⟨p,rfl⟩
  let b:Germ src dst (initialEnd src dst p):=⟨q,S.inj (sq.trans sp.symm)⟩
  let c:Germ src dst (initialEnd src dst p):=⟨r,S.inj (sr.trans sp.symm)⟩
  have xy {d f:Lit E} {y z:FreeGroup B} (l:x*FreeGroup.mk [(label d.1,d.2)]=y) (h:x*FreeGroup.mk [(label f.1,f.2)]=z)
      (ne:y≠z):d≠f:=by rintro rfl;exact ne (l.symm.trans h)
  have ab:a≠b:=fun e=>xy rp rq nuv (congrArg Subtype.val e)
  have ac:a≠c:=fun e=>xy rp rr nuw (congrArg Subtype.val e)
  have bc:b≠c:=fun e=>xy rq rr nvw (congrArg Subtype.val e)
  have count:({a,b,c}:Finset _).card=3:=by simp [ab,ac,bc]
  have bound:=Finset.card_le_univ ({a,b,c}:Finset _)
  refine ⟨initialEnd src dst p,?_,sp⟩
  simpa only [degree,Nat.card_eq_fintype_card,←count] using bound

#print axioms branch_seat
end Tracks
end WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
