import WNSurfaceGraphBoundaryFusion
import Mathlib.GroupTheory.OrderOfElement
namespace WellNestedWordProblem.SurfaceGraph.Polygon
variable {G H K:Type} [Group H] [Group K]

/-- A sequence of specified boundary classes with a marked product. -/
def Attains (r:G→H→Prop) : List G→H→Prop
  | [],x=>x=1
  | s::p,x=>∃u v,r s u ∧ Attains r p v ∧ x=u*v

theorem attains_single (r:G→H→Prop) (s:G) (x:H) : Attains r [s] x ↔ r s x := by
  constructor
  · rintro ⟨u,v,h,t,e⟩; change v=1 at t; rw [e,t,mul_one]; exact h
  · intro h; exact ⟨x,1,h,rfl,(mul_one _).symm⟩

theorem attains_append (r:G→H→Prop) (p q:List G) (x:H) :
    Attains r (p++q) x ↔ ∃a b,Attains r p a ∧ Attains r q b ∧ x=a*b := by
  induction p generalizing x with
  | nil=>
    constructor
    · intro h; exact ⟨1,x,rfl,h,(one_mul _).symm⟩
    · rintro ⟨a,b,h,k,e⟩; change a=1 at h; rw [e,h,one_mul]; exact k
  | cons s p ih=>
    constructor
    · rintro ⟨u,v,hu,hv,e⟩; obtain ⟨a,b,ha,hb,k⟩:=(ih v).mp hv
      exact ⟨u*a,b,⟨u,a,hu,ha,rfl⟩,hb,by rw [e,k,mul_assoc]⟩
    · rintro ⟨a,b,⟨u,v,hu,hv,e⟩,hb,k⟩
      exact ⟨u,v*b,hu,(ih _).mpr ⟨v,b,hv,hb,rfl⟩,by rw [k,e,mul_assoc]⟩

theorem attains_hom (r:G→H→Prop) (t:G→K→Prop) (f:H→*K)
    (ok:∀s u,r s u→t s (f u)) (p:List G) {x:H} (h:Attains r p x) : Attains t p (f x) := by
  induction p generalizing x with
  | nil=>change x=1 at h; exact h ▸ f.map_one
  | cons s p ih=>obtain ⟨u,v,hu,hv,rfl⟩:=h; exact ⟨f u,f v,ok _ _ hu,ih hv,f.map_mul ..⟩

theorem attains_conjugate (r:G→H→Prop) (ok:∀s u v,r s v→Conjugate u v → r s u)
    (p:List G) {x y:H} (h:Attains r p y) (e:Conjugate x y) : Attains r p x := by
  obtain ⟨k,rfl⟩:=e
  exact attains_hom r r (MulAut.conj k).toMonoidHom (fun s u h=>ok s _ _ h ⟨k,rfl⟩) p h

def Graded (d:G→ℕ) (g:G) (x:H) := orderOf x=d g

theorem graded_conjugate (d:G→ℕ) (s:G) {x y:H} (hy:Graded d s y) (eq:Conjugate x y) : Graded d s x := by
  obtain ⟨k,rfl⟩:=eq
  exact (MulAut.conj k).orderOf_eq y |>.trans hy

theorem graded_embedding (d:G→ℕ) (f:H→*K) (inj:Function.Injective f) (s:G) (u:H)
    (h:Graded d s u) : Graded d s (f u) := (orderOf_injective f inj u).trans h

theorem ambient_conjugate [Group G] (s x y:G) (h:Conjugate y s) (e:Conjugate x y) : Conjugate x s :=
  conjugate_trans e h

theorem conjugate_symm {x y:H} (h:Conjugate x y) : Conjugate y x := by
  obtain ⟨s,rfl⟩:=h; exact ⟨s⁻¹,by group⟩

#print axioms attains_append
end WellNestedWordProblem.SurfaceGraph.Polygon
