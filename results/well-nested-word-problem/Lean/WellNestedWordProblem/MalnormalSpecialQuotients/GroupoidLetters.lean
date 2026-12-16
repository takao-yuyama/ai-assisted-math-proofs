import WellNestedWordProblem.MalnormalSpecialQuotients.GroupoidFrames
import WellNestedWordProblem.MalnormalSpecialQuotients.TerminalFreeCover

/-! Encode the arrows of each connected red component by based
loops and independent endpoint letters. Quotienting the based
loops by any normal subgroup still gives a functor. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Frames
open CategoryTheory
noncomputable section
variable {C I G:Type} [Groupoid.{0} C] [Group G] (root:I→C) (read:∀i,End (root i)→*G) (phase:C→G)

def letter {i j:I} (same:i=j) {x y:C} (p:root i⟶x) (q:root j⟶y) (f:x⟶y) : G:=by
  subst j
  exact phase y * read i (p ≫ f ≫ Groupoid.inv q) * (phase x)⁻¹

theorem letter_one {i:I} {x:C} (p:root i⟶x) : letter root read phase rfl p p (𝟙 x)=1:=by
  change phase x * read i (p ≫ 𝟙 x ≫ Groupoid.inv p) * (phase x)⁻¹=1
  rw [Category.id_comp,Groupoid.comp_inv]
  change phase x*read i 1*(phase x)⁻¹=1
  rw [(read i).map_one,mul_one,mul_inv_cancel]

theorem letter_comp {i j k:I} (s:i=j) (t:j=k) {x y z:C} (p:root i⟶x) (q:root j⟶y) (r:root k⟶z)
    (f:x⟶y) (g:y⟶z) : letter root read phase (s.trans t) p r (f≫g)=
      letter root read phase t q r g*letter root read phase s p q f := by
  subst j; subst k
  let u:End (root i):=p≫f≫Groupoid.inv q
  let v:End (root i):=q≫g≫Groupoid.inv r
  have eq: End.of (p ≫ (f ≫ g) ≫ Groupoid.inv r)=v*u := by
    change _=(p≫f≫Groupoid.inv q)≫q≫g≫Groupoid.inv r
    simp
  change phase z * read i (p ≫ (f≫g) ≫ Groupoid.inv r) * (phase x)⁻¹=
    (phase z*read i (q≫g≫Groupoid.inv r)*(phase y)⁻¹)*(phase y*read i (p≫f≫Groupoid.inv q)*(phase x)⁻¹)
  change phase z*read i (End.of (p≫(f≫g)≫Groupoid.inv r))*(phase x)⁻¹=
    (phase z*read i v*(phase y)⁻¹)*(phase y*read i u*(phase x)⁻¹)
  rw [eq,map_mul]; group

variable (read':∀i:Component C,End (origin i)→*G)

def diagram : C⥤SingleObj G where
  obj _:=SingleObj.star _
  map {x y} f:=letter origin read' phase (same f) (path x) (path y) f
  map_id _:=letter_one ..
  map_comp f g:=letter_comp _ _ _ (same f) (same g) _ _ _ f g

variable {K:Type} [Group K] (T:C⥤SingleObj K) (decode:G→*K)

theorem recovers {i j:I} (e:i=j) {x y:C} (p:root i⟶x) (q:root j⟶y) (f:x⟶y)
    (at_loop:∀i (g:End (root i)),decode (read i g)=T.map g)
    (at_x:decode (phase x)=T.map p) (at_y:decode (phase y)=T.map q):
    decode (letter root read phase e p q f)=T.map f := by
  subst j
  change decode (phase y*read i (p≫f≫Groupoid.inv q)*(phase x)⁻¹)=_
  rw [map_mul,map_mul,map_inv,at_loop,at_x,at_y,T.map_comp,T.map_comp]
  have cancel: (T.map (Groupoid.inv q):K)=(T.map q)⁻¹:=by
    apply eq_inv_of_mul_eq_one_left
    change T.map q ≫ T.map (Groupoid.inv q)=𝟙 _
    rw [←T.map_comp,Groupoid.comp_inv,T.map_id]
  change T.map q*(T.map (Groupoid.inv q)*T.map f*T.map p)*(T.map p)⁻¹=T.map f
  rw [cancel]; group

theorem kills_normal (N:(i:Component C)→Subgroup (End (origin i))) [∀i,(N i).Normal]
    (killed:∀i, N i≤(read' i).ker) (j:Component C) {g:End (origin j)} (hg:g∈N j) :
    (diagram phase read').map g=1 := by
  have eq:component (origin j)=j:=Quotient.out_eq j
  let x:=origin j
  have pred (k:Component C) (same_:k=j) (p:origin k⟶origin j) :
      read' k (p≫g≫Groupoid.inv p)=1 := by
    subst k
    apply killed j
    let z:End (origin j):=p
    have mem:z⁻¹*g*z∈N j:=by
      simpa only [inv_inv] using (inferInstance:(N j).Normal).conj_mem g hg z⁻¹
    exact mem
  change phase x*read' (component x) (path x≫g≫Groupoid.inv (path x))*(phase x)⁻¹=1
  rw [pred (component x) eq (path x)]
  simp

#print axioms diagram
#print axioms recovers
end
end WellNestedWordProblem.MalnormalSpecialQuotients.Frames

