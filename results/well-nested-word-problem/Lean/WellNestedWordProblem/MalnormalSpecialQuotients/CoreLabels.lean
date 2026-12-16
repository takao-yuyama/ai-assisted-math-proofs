import WellNestedWordProblem.MalnormalSpecialQuotients.LocalOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.SpecialCovers

/-! Vertex coordinates in the right-angled Artin group compute every
labelled path. In a connected invariant core the loop group of the
quotient is exactly the acting subgroup. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {V L K:Type} [Group K] [MulAction K V] {E:L→L→Prop}

theorem path_develop (X:Local E V) (dev:V→Artin E)
    (step:∀a,∀{x y},X.edge a x y→dev y=dev x*gen E a)
    {x y:V} {g:Artin E} (p:Path X x g y) : dev y=dev x*g := by
  induction p with
  | nil => simp
  | plus a _ e ih => rw [step a e,ih,mul_assoc]
  | minus a _ e ih => rw [←mul_assoc,←ih,step a e,mul_inv_cancel_right]

theorem loops_eq_image (X:Local E V) (mv:∀a,Equivariant K (X.edge a)) (o:V)
    (f:K→*Artin E) (dev:V→Artin E) (base:dev o=1)
    (step:∀a,∀{x y},X.edge a x y→dev y=dev x*gen E a)
    (at_orbit:∀k:K,dev (k•o)=f k) (conn:∀k:K,∃g,Path X o g (k•o)) :
    loops (quotientLocal X mv) (point K o)=f.range := by
  ext g
  constructor
  · intro member
    obtain ⟨y,hy,p⟩:=path_lift mv (show Path _ _ g _ from member) o rfl
    obtain ⟨k,hk⟩:=Quotient.exact hy
    have eq:k•o=y:=hk
    refine ⟨k,?_⟩
    simpa only [←eq,at_orbit,base,one_mul] using path_develop X dev step p
  · rintro ⟨k,rfl⟩
    obtain ⟨g,p⟩:=conn k
    have eq:f k=g:=by simpa only [at_orbit,base,one_mul] using path_develop X dev step p
    rw [eq]
    have pp:=path_project mv p
    rw [orbit_move] at pp
    exact pp

theorem core_image_separable [Finite L] [Finite (Orbit K V)]
    (X:Local E V) (mv:∀a,Equivariant K (X.edge a)) (o:V)
    (f:K→*Artin E) (dev:V→Artin E) (base:dev o=1)
    (step:∀a,∀{x y},X.edge a x y→dev y=dev x*gen E a)
    (at_orbit:∀k:K,dev (k•o)=f k) (conn:∀k:K,∃g,Path X o g (k•o)) :
    WellNestedWordProblem.MalnormalSpecialQuotients.Separates f.range := by
  rw [←loops_eq_image X mv o f dev base step at_orbit conn]
  exact WellNestedWordProblem.MalnormalSpecialQuotients.local_loops_separable _ _

#print axioms core_image_separable
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

