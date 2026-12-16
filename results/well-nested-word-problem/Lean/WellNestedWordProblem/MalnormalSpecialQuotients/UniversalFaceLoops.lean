import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalFaceCover

/-! A group-valued reading upstairs is the difference of a
single-valued potential. Consequently the based edge-path group
of the universal cover is trivial. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
noncomputable section
variable {C K:Type} [Preorder C] [Group K] {o:FreeGroupoid C} (r:Reading (Site o) K)

def along {x y:FreeGroupoid C} (p:x⟶y) : ((o⟶x)×K) ≃ ((o⟶y)×K) := (FreeGroupoid.lift (action r)).map p

theorem along_comp {x y z:FreeGroupoid C} (f:x⟶y) (g:y⟶z) (v:(o⟶x)×K) :
    along r (f≫g) v=along r g (along r f v):=
  congrArg (fun e:((o⟶x)×K)≃((o⟶z)×K)=>e v) ((FreeGroupoid.lift (action r)).map_comp f g)

theorem along_id (x:FreeGroupoid C) (v:(o⟶x)×K) : along r (𝟙 x) v=v :=
  congrArg (fun e:((o⟶x)×K)≃_=>e v) ((FreeGroupoid.lift (action r)).map_id x)

theorem along_step {x y:C} (h:x≤y) (v:(o⟶FreeGroupoid.mk x)×K) :
    along r (FreeGroupoid.homMk (homOfLE h)) v=(v.1≫FreeGroupoid.homMk (homOfLE h),voltage r v.1 h*v.2) :=
  congrArg (fun e:((o⟶FreeGroupoid.mk x)×K)≃_=>e v) (FreeGroupoid.lift_map_homMk (action r) (homOfLE h))

theorem along_fst {x y:FreeGroupoid C} (p:x⟶y) : ∀v:(o⟶x)×K,(along r p v).1=v.1≫p := by
  induction p using FreeGroupoid.hom_rec with
  | homMk f=>intro v; exact congrArg Prod.fst (along_step r (leOfHom f) v)
  | comp f g ih jh=>intro v; rw [along_comp,jh,ih,Category.assoc]
  | @inv x y f ih=>
    intro v
    let z:=along r (inv f) v
    have recover:along r f z=v:=by rw [show along r f z=along r (inv f≫f) v from (along_comp r _ _ _).symm,IsIso.inv_hom_id,along_id]
    have e:z.1≫f=v.1:=(ih z).symm.trans (congrArg Prod.fst recover)
    change z.1=v.1≫inv f
    rw [←e,Category.assoc,IsIso.hom_inv_id,Category.comp_id]

def potential (v:Site o):K:=(along r v.route (𝟙 o,1)).2

theorem on_join {u v:Site o} (h:u≤v) : r.read h=potential r v*(potential r u)⁻¹ := by
  obtain ⟨x,p⟩:=u
  obtain ⟨y,q⟩:=v
  obtain ⟨h,e⟩:=h
  change x≤y at h
  change p≫FreeGroupoid.homMk (homOfLE h)=q at e
  subst q
  have xval:(along r p (𝟙 o,1)).1=p:=by rw [along_fst,Category.id_comp]
  change voltage r p h=(along r (p≫FreeGroupoid.homMk (homOfLE h)) (𝟙 o,1)).2*(potential r ⟨x,p⟩)⁻¹
  rw [along_comp,along_step]
  change voltage r p h=voltage r (along r p (𝟙 o,1)).1 h*potential r ⟨x,p⟩*(potential r ⟨x,p⟩)⁻¹
  rw [xval,mul_inv_cancel_right]

theorem upstairs_loops (u:FreeGroupoid (Site o)) : Subsingleton (End u) := by
  let T:=Frames.transport u
  let r:=readOf T
  let f (x:FreeGroupoid (Site o)):=potential r x.as.as
  let G:=SingleObj.differenceFunctor f
  have test {x y:FreeGroupoid (Site o)} (p:x⟶y):(T.map p:End u)=G.map p:=by
    apply Attachments.all_arrows T G _ p
    intro a b h
    exact on_join r (leOfHom h)
  have one (p:End u):p=1:=by
    have e:=test p
    change Frames.value u p=f u*(f u)⁻¹ at e
    rw [Frames.value_loop,mul_inv_cancel] at e; exact e
  exact ⟨fun a b=>(one a).trans (one b).symm⟩

#print axioms upstairs_loops
end
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

