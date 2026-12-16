import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalPaths
import Mathlib.GroupTheory.GroupAction.Quotient

/-! A quotient by label-preserving automorphisms is again a
cubical local isometry. Every labelled path in the quotient lifts
from an arbitrarily chosen representative of its initial vertex. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
open Function
variable {V L K:Type} [Group K] [MulAction K V] {R S:V→V→Prop} {E:L→L→Prop}

abbrev Orbit (K V:Type) [Group K] [MulAction K V] := MulAction.orbitRel.Quotient K V
def point (K:Type) [Group K] [MulAction K V] (x:V) : Orbit K V := Quotient.mk _ x
def Equivariant (K:Type) [Group K] [MulAction K V] (R:V→V→Prop) := ∀g:K,∀{x y},R x y→R (g•x) (g•y)
def quotientEdge (K:Type) [Group K] [MulAction K V] (R:V→V→Prop) (a b:Orbit K V) :=
  ∃x y:V,point K x=a ∧ point K y=b ∧ R x y

theorem orbit_move (k:K) (x:V) : point K (k•x)=point K x := Quotient.sound ⟨k,rfl⟩

theorem edge_lift (mv:Equivariant K R) (x:V) {v:Orbit K V} (e:quotientEdge K R (point K x) v) :
    ∃y:V,point K y=v ∧ R x y := by
  obtain ⟨a,b,ha,hb,adj⟩:=e
  obtain ⟨k,hk⟩:=Quotient.exact ha
  have eq:k•x=a:=hk
  exact ⟨k⁻¹•b,(orbit_move k⁻¹ b).trans hb,by simpa only [←eq,inv_smul_smul] using mv k⁻¹ adj⟩

theorem quotient_reverse (K:Type) [Group K] [MulAction K V] (R:V→V→Prop) :
    quotientEdge K (swap R)=swap (quotientEdge K R) := by
  funext a b
  apply propext
  constructor <;> rintro ⟨x,y,hx,hy,e⟩ <;> exact ⟨y,x,hy,hx,e⟩

theorem quotient_corners (rm:Equivariant K R) (sm:Equivariant K S) (cs:Corners R S) :
    Corners (quotientEdge K R) (quotientEdge K S) := by
  intro x y z ey ez
  obtain ⟨a,rfl⟩:=Quotient.mk_surjective x
  obtain ⟨b,hb,ab⟩:=edge_lift rm a ey
  obtain ⟨c,hc,ac⟩:=edge_lift sm a ez
  obtain ⟨d,bd,cd⟩:=cs ab ac
  exact ⟨point K d,⟨b,d,hb,rfl,bd⟩,⟨c,d,hc,rfl,cd⟩⟩

def quotientLocal (X:Local E V) (mv:∀a,Equivariant K (X.edge a)) : Local E (Orbit K V) where
  edge:=fun a=>quotientEdge K (X.edge a)
  injective_edges a:=by
    have next_ (R:V→V→Prop) (m:Equivariant K R) (unique:∀{x y z},R x y→R x z→y=z)
        {x y z:Orbit K V} (a:quotientEdge K R x y) (b:quotientEdge K R x z) : y=z:=by
      obtain ⟨v,rfl⟩:=Quotient.mk_surjective x
      obtain ⟨u,hu,vu⟩:=edge_lift m v a
      obtain ⟨w,hw,vw⟩:=edge_lift m v b
      exact hu.symm.trans ((congrArg (point K) (unique vu vw)).trans hw)
    refine ⟨next_ _ (mv a) (X.injective_edges a).next,?_⟩
    intro x y z e d
    exact next_ (swap (X.edge a)) (fun g {_ _} h=>mv a g h) (X.injective_edges a).prev
      (by rwa [quotient_reverse]) (by rwa [quotient_reverse])
  corners a b edge:=by
    let h:=X.corners a b edge
    refine ⟨quotient_corners (mv a) (mv b) h.pp,?_,?_,?_⟩
    · rw [←quotient_reverse]
      exact quotient_corners (R:=swap (X.edge a)) (fun g {_ _} e=>mv a g e) (mv b) h.np
    · rw [←quotient_reverse]
      exact quotient_corners (S:=swap (X.edge b)) (mv a) (fun g {_ _} e=>mv b g e) h.pn
    · rw [←quotient_reverse,←quotient_reverse]
      exact quotient_corners (R:=swap (X.edge a)) (S:=swap (X.edge b)) (fun g {_ _} e=>mv a g e) (fun g {_ _} e=>mv b g e) h.nn

theorem path_project {X:Local E V} (mv:∀a,Equivariant K (X.edge a)) {x y:V} {g:Artin E} (p:Path X x g y) :
    Path (quotientLocal X mv) (point K x) g (point K y) := by
  induction p with
  | nil => exact .nil _
  | plus a _ e ih => exact ih.plus a ⟨_,_,rfl,rfl,e⟩
  | minus a _ e ih => exact ih.minus a ⟨_,_,rfl,rfl,e⟩

theorem path_lift {X:Local E V} (mv:∀a,Equivariant K (X.edge a)) {u v:Orbit K V} {g:Artin E}
    (p:Path (quotientLocal X mv) u g v) (x:V) (hx:point K x=u) :
    ∃y:V,point K y=v ∧ Path X x g y := by
  induction p with
  | nil => exact ⟨x,hx,.nil x⟩
  | plus a _ e ih =>
    obtain ⟨y,hy,p⟩:=ih
    obtain ⟨z,hz,adj⟩:=edge_lift (mv a) y (hy ▸ e)
    exact ⟨z,hz,p.plus a adj⟩
  | @minus u v k a _ e ih =>
    obtain ⟨y,hy,p⟩:=ih
    have rev:quotientEdge K (swap (X.edge a)) (point K y) v:=by rw [quotient_reverse,hy]; exact e
    obtain ⟨z,hz,adj⟩:=edge_lift (R:=swap (X.edge a)) (fun g {_ _} e=>mv a g e) y rev
    exact ⟨z,hz,p.minus a adj⟩

#print axioms path_lift
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

