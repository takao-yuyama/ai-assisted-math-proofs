import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalFaceCover
import Mathlib.Algebra.Group.Subgroup.Ker

/-! Restricting the ambient universal face cover to a part
detects the kernel of its actual fundamental-group map. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
noncomputable section
variable {C:Type} [Preorder C] (P:C→Prop) (o:FreeGroupoid C)
abbrev Slice:Type:={v:Site o//P v.face}

def projected (v:Slice P o):{x//P x}:=⟨v.val.face,v.property⟩
theorem projected_monotone:Monotone (projected P o):=fun _ _ h=>h.choose

def forgetSlice:FreeGroupoid (Slice P o)⥤FreeGroupoid {x//P x}:=
  FreeGroupoid.map (projected_monotone P o).functor

def pointAt (x:FreeGroupoid {x//P x}) (r:o⟶(fromPart P).obj x):Slice P o:=
  ⟨⟨x.as.as.val,r⟩,x.as.as.property⟩
abbrev basedAt (x:FreeGroupoid {x//P x}) (r:o⟶(fromPart P).obj x):=FreeGroupoid.mk (pointAt P o x r)

theorem lift_path {x y:FreeGroupoid {x//P x}} (p:x⟶y):
    ∀(r:o⟶(fromPart P).obj x) (s:o⟶(fromPart P).obj y),r≫(fromPart P).map p=s →
      ∃z:basedAt P o x r⟶basedAt P o y s,(forgetSlice P o).map z=p:=by
  induction p using FreeGroupoid.hom_rec with
  | @homMk x y f=>
    intro r s eq
    let F: {x//P x}⥤C:=(show Monotone (fun x:{x//P x}=>x.val) from fun _ _ h=>h).functor
    have ef:F.map f=homOfLE (show x.val≤y.val from leOfHom f):=Subsingleton.elim ..
    have gen:(fromPart P).map (FreeGroupoid.homMk f)=FreeGroupoid.homMk (homOfLE (show x.val≤y.val from leOfHom f)):=
      (FreeGroupoid.map_map_homMk F f).trans (congrArg (fun g:x.val⟶y.val=>FreeGroupoid.homMk g) ef)
    have h:pointAt P o (FreeGroupoid.mk x) r≤pointAt P o (FreeGroupoid.mk y) s:=
      ⟨leOfHom f,(congrArg (fun z:(FreeGroupoid.mk x.val⟶FreeGroupoid.mk y.val)=>r≫z) gen.symm).trans eq⟩
    refine ⟨FreeGroupoid.homMk (homOfLE h),?_⟩
    exact FreeGroupoid.map_map_homMk _ _
  | @comp x y z f g ih jh=>
    intro r s eq
    obtain ⟨a,ha⟩:=ih r (r≫(fromPart P).map f) rfl
    obtain ⟨b,hb⟩:=jh (r≫(fromPart P).map f) s (by rw [Category.assoc,←Functor.map_comp]; exact eq)
    exact ⟨a≫b,((forgetSlice P o).map_comp a b).trans (congrArg₂ (fun (f:x⟶y) (g:y⟶z)=>f≫g) ha hb)⟩
  | @inv x y p ih=>
    intro r s eq
    have rev:s≫(fromPart P).map p=r:=by rw [←eq,Functor.map_inv,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
    obtain ⟨a,ha⟩:=ih s r rev
    exact ⟨inv a,((forgetSlice P o).map_inv a).trans (congrArg (fun f:x⟶y=>inv f) ha)⟩

theorem faithful_at (x:FreeGroupoid {x//P x}) (r:o⟶(fromPart P).obj x)
    (simple:Subsingleton (End (basedAt P o x r))):Function.Injective ((fromPart P).mapEnd x):=by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro p hp
  have equal:(fromPart P).map p=𝟙 _:=hp
  obtain ⟨a,ea⟩:=lift_path P o p r r (by rw [equal,Category.comp_id])
  have trivial:a=𝟙 _:=simple.elim .. 
  change p=1
  exact ea.symm.trans ((congrArg (fun z:End (basedAt P o x r)=>(forgetSlice P o).map z) trivial).trans ((forgetSlice P o).map_id _))

#print axioms lift_path
#print axioms faithful_at
end
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

