import WNGeometryRestrictedCrossing

/-! A conjugate axis crossing a cut cannot commute with any nonzero
power of the cutting element. Translating the crossing axis by powers
preserving the sides yields further crossing lifts of the same direction. -/
namespace WellNestedWordProblem.Geometry.CyclicWallTree
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary MullerSchupp.NestedWallTree Set WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "X" => Boundary (wordDistance m) (1:G)
local notation "α" => boundaryAction m C hyp

theorem fixed_power_poles {p q:X} {c:G} (ci:Function.Injective (fun i:Int=>c^i))
    (cp:Shadows m (repr p) (fun n=>c^n)) (cq:Shadows m (repr q) (fun n=>c⁻¹^n))
    (k:Nat) (kn:0<k) (z:X) (fix:α (c^k) z=z):z∈({p,q}:Set X):=by
  classical
  let _ : T2Space X:=hausdorff_boundary m C hyp
  by_contra outside
  have zp:p≠z:=fun e=>outside (by simp [e])
  have zq:q≠z:=fun e=>outside (by simp [e])
  obtain ⟨N,conv⟩:=north_south m C hyp p q ci cp cq {z}ᶜ {z}ᶜ
    isClosed_singleton.isOpen_compl zp isClosed_singleton.isOpen_compl zq
  have periodic (n:Nat):α (c^(k*n)) z=z:=by
    rw [pow_mul]
    induction n with
    | zero => simp
    | succ n ih => simpa only [pow_succ,map_mul,Homeomorph.mul_apply,fix] using ih
  have hz:=conv (k*N) (by nlinarith) z (fun h=>h rfl)
  exact hz (periodic N)

theorem crossing_powers_apart {p q r s:X} {c d:G} (ci:Function.Injective (fun i:Int=>c^i))
    (cp:Shadows m (repr p) (fun n=>c^n)) (cq:Shadows m (repr q) (fun n=>c⁻¹^n))
    (di:Function.Injective (fun i:Int=>d^i)) (dr:Shadows m (repr r) (fun n=>d^n))
    (ds:Shadows m (repr s) (fun n=>d⁻¹^n))
    (S:BoundarySides p q) (a:G) (cross:Straddles S (α a '' ({r,s}:Set X))) :
    ∀k:Nat,0<k → ¬Commute (c^k) (a*d*a⁻¹) := by
  intro k kn agreed
  let u:=a⁻¹*c^k*a
  have uc:Commute u d:=by
    change u*d=d*u
    calc u*d=a⁻¹*(c^k*(a*d*a⁻¹))*a:=by dsimp [u]; group
         _=a⁻¹*((a*d*a⁻¹)*c^k)*a:=by rw [agreed.eq]
         _=d*u:=by dsimp [u]; group
  have ii:Function.Injective (fun z:Int=>d⁻¹^z):=by intro i j e; exact di (by simpa using e)
  have rp:α u r=r:=(fixes_power_iff m C hyp di dr u).mpr ⟨1,by decide,by simpa using uc.eq⟩
  have sp:α u s=s:=(fixes_power_iff m C hyp ii ds u).mpr ⟨1,by decide,by simpa using uc.inv_right.eq⟩
  obtain ⟨_,⟨z,hz,rfl⟩,inSide⟩:=cross.1
  have hold:α u z=z:=by rcases (show z=r ∨ z=s from hz) with rfl|rfl <;> assumption
  have at_z:α (c^k) (α a z)=α a z:=by
    have eq:c^k*a=a*u:=by dsimp [u]; group
    rw [←Homeomorph.mul_apply,←map_mul,eq,map_mul,Homeomorph.mul_apply,hold]
  have away:α a z∈({p,q}:Set X)ᶜ:=S.cover ▸ (show α a z∈S.left∪S.right from Or.inl inSide)
  exact away (fixed_power_poles m C hyp ci cp cq k kn _ at_z)

theorem powers_keep_crossing {p q:X} {c:G} (ci:Function.Injective (fun i:Int=>c^i))
    (cp:Shadows m (repr p) (fun n=>c^n)) (cq:Shadows m (repr q) (fun n=>c⁻¹^n))
    (S:BoundarySides p q) (st:∀k:Int,∀x,α (c^k) x∈S.left ↔ x∈S.left)
    (Z:Set X) (a:G) (cross:Straddles S (α a '' Z)) (j:Nat) :
    Straddles S (α (c^j*a) '' Z) := by
  have ii:Function.Injective (fun z:Int=>c⁻¹^z):=by intro i j e; exact ci (by simpa using e)
  have keepP:α (c^j) p=p:=(fixes_power_iff m C hyp ci cp _).mpr ⟨1,by decide,by simpa using ((Commute.refl c).pow_left j).eq⟩
  have keepQ:α (c^j) q=q:=(fixes_power_iff m C hyp ii cq _).mpr ⟨1,by decide,by simpa using ((Commute.refl c).pow_left j).inv_right.eq⟩
  have keepL (x:X):α (c^j) x∈S.left ↔ x∈S.left:=by simpa using st (j:Int) x
  constructor
  · obtain ⟨_,⟨z,hz,rfl⟩,hit⟩:=cross.1
    exact ⟨_,⟨z,hz,rfl⟩,by simpa only [map_mul,Homeomorph.mul_apply] using (keepL _).mpr hit⟩
  · obtain ⟨_,⟨z,hz,rfl⟩,hit⟩:=cross.2
    have away:α a z∈({p,q}:Set X)ᶜ:= S.cover ▸ (show α a z∈S.left∪S.right from Or.inr hit)
    have away':α (c^j) (α a z)∈({p,q}:Set X)ᶜ:=by
      rintro (e|e)
      · exact away (Or.inl ((α (c^j)).injective (e.trans keepP.symm)))
      · exact away (Or.inr ((α (c^j)).injective (e.trans keepQ.symm)))
    rw [←S.cover] at away'
    have inR:=away'.resolve_left (fun x=>Set.disjoint_left.mp S.disjoint ((keepL _).mp x) hit)
    exact ⟨_,⟨z,hz,rfl⟩,by simpa only [map_mul,Homeomorph.mul_apply] using inR⟩

#print axioms crossing_powers_apart
#print axioms powers_keep_crossing
end WellNestedWordProblem.Geometry.CyclicWallTree
