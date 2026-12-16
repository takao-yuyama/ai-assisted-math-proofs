import WellNestedWordProblem.MalnormalSpecialQuotients.ChamberVanKampen

/-! The universal covering face order. A lift records a base
face together with an actual based morphism in its edge-path
groupoid. Face incidence remembers the lift of that morphism. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
noncomputable section
variable {C K:Type} [Preorder C] [Group K]

structure Site (o:FreeGroupoid C) where
  face:C
  route:o⟶FreeGroupoid.mk face

variable {o:FreeGroupoid C}

def joins (u v:Site o) : Prop:=∃h:u.face≤v.face,u.route ≫ FreeGroupoid.homMk (homOfLE h)=v.route

instance instPreorderSite : Preorder (Site o) where
  le:=joins
  le_refl u:=⟨le_rfl,by change u.route ≫ (FreeGroupoid.of C).map (𝟙 _)=_; rw [(FreeGroupoid.of C).map_id,Category.comp_id]⟩
  le_trans _ _ _:=by
    rintro ⟨h,eq⟩ ⟨k,ok⟩
    exact ⟨h.trans k,by rw [←ok,←eq,Category.assoc]; exact congrArg _ ((FreeGroupoid.of C).map_comp (homOfLE h) (homOfLE k))⟩

def start {x:C} (p:o⟶FreeGroupoid.mk x):Site o:=⟨x,p⟩
def next {x y:C} (p:o⟶FreeGroupoid.mk x) (h:x≤y):Site o:=⟨y,p≫FreeGroupoid.homMk (homOfLE h)⟩
theorem forward {x y:C} (p:o⟶FreeGroupoid.mk x) (h:x≤y):start p≤next p h:=⟨h,rfl⟩

def voltage (r:Reading (Site o) K) {x y:C} (p:o⟶FreeGroupoid.mk x) (h:x≤y):K:=r.read (forward p h)

theorem zero (r:Reading (Site o) K) {x:C} (p:o⟶FreeGroupoid.mk x):voltage r p le_rfl=1 := by
  have eq:p≫FreeGroupoid.homMk (homOfLE (le_refl x))=p:=by change p≫(FreeGroupoid.of C).map (𝟙 x)=_; rw [(FreeGroupoid.of C).map_id,Category.comp_id]
  unfold voltage
  change r.read (x:=⟨x,p⟩) (y:=⟨x,p≫FreeGroupoid.homMk (homOfLE (le_refl x))⟩) _=1
  simp only [eq]
  exact r.one _

theorem add (r:Reading (Site o) K) {x y z:C} (p:o⟶FreeGroupoid.mk x) (h:x≤y) (k:y≤z) :
    voltage r p (h.trans k)=voltage r (p≫FreeGroupoid.homMk (homOfLE h)) k*voltage r p h := by
  have eq:p≫FreeGroupoid.homMk (homOfLE (h.trans k))=(p≫FreeGroupoid.homMk (homOfLE h))≫FreeGroupoid.homMk (homOfLE k):=by
    rw [Category.assoc]
    exact congrArg _ ((FreeGroupoid.of C).map_comp (homOfLE h) (homOfLE k))
  have rel:=r.mul (forward p h) (forward (p≫FreeGroupoid.homMk (homOfLE h)) k)
  unfold voltage
  change r.read (x:=⟨x,p⟩) (y:=⟨z,p≫FreeGroupoid.homMk (homOfLE (h.trans k))⟩) _=_
  simp only [eq]
  exact rel

/-- The groupoid of small sets and bijections, allowing infinite fibers. -/
structure Fiber where
  carrier:Type

instance instGroupoidFiber : Groupoid.{0} Fiber where
  Hom x y:=x.carrier≃y.carrier
  id _:=Equiv.refl _
  comp f g:=f.trans g
  id_comp _:=Equiv.ext (fun _=>rfl)
  comp_id _:=Equiv.ext (fun _=>rfl)
  assoc _ _ _:=Equiv.ext (fun _=>rfl)
  inv f:=f.symm
  inv_comp f:=Equiv.ext f.apply_symm_apply
  comp_inv f:=Equiv.ext f.symm_apply_apply

def points (o:FreeGroupoid C) (K:Type) (x:C):Fiber:=⟨(o⟶FreeGroupoid.mk x)×K⟩

def onStep (r:Reading (Site o) K) {x y:C} (h:x≤y): (points o K x).carrier ≃ (points o K y).carrier := by
  let v:=FreeGroupoid.homMk (homOfLE h)
  let f (z:(o⟶FreeGroupoid.mk x)×K):=(z.1≫v,voltage r z.1 h*z.2)
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨p,k⟩ ⟨q,l⟩ eq
    have pq:p=q:=(cancel_mono v).mp (congrArg Prod.fst eq)
    subst q
    exact Prod.ext rfl (mul_left_cancel (congrArg Prod.snd eq))
  · rintro ⟨p,k⟩
    let q:=p≫Groupoid.inv v
    exact ⟨(q,(voltage r q h)⁻¹*k),Prod.ext (by simp [q,f]) (by simp [f])⟩

def action (r:Reading (Site o) K):C⥤Fiber where
  obj:=points o K
  map h:=onStep r (leOfHom h)
  map_id x:=by
    apply Equiv.ext
    rintro ⟨p,k⟩
    apply Prod.ext
    · change p≫(FreeGroupoid.of C).map (𝟙 _)=p; rw [(FreeGroupoid.of C).map_id,Category.comp_id]
    · change voltage r p le_rfl*k=k; rw [zero,one_mul]
  map_comp {x y z} f g:=by
    apply Equiv.ext
    rintro ⟨p,k⟩
    apply Prod.ext
    · change p≫(FreeGroupoid.of C).map (f≫g)=(p≫(FreeGroupoid.of C).map f)≫(FreeGroupoid.of C).map g
      rw [Functor.map_comp,Category.assoc]
    · change voltage r p ((leOfHom f).trans (leOfHom g))*k=voltage r (p≫FreeGroupoid.homMk f) (leOfHom g)*(voltage r p (leOfHom f)*k)
      rw [add r p (leOfHom f) (leOfHom g),mul_assoc]
      rw [show homOfLE (leOfHom f)=f from Subsingleton.elim ..]

#print axioms action
end
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

