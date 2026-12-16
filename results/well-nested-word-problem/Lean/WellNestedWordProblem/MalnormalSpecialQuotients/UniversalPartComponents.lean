import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalFaceRestriction
import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalCutPotential
import Mathlib.Logic.Relation

/-! Components of a lifted part are detected exactly by
downstairs paths with the stipulated ambient voltage. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
noncomputable section
variable {C:Type} [Preorder C] (P:C→Prop) (o:FreeGroupoid C)

def related (a b:Slice P o):Prop:=∃p:FreeGroupoid.mk (projected P o a)⟶FreeGroupoid.mk (projected P o b),
  a.val.route≫(fromPart P).map p=b.val.route

theorem related_step {a b:Slice P o} (h:a≤b):related P o a b:=by
  obtain ⟨f,eq⟩:=h
  let F:{x//P x}⥤C:=(show Monotone (fun x:{x//P x}=>x.val) from fun _ _ h=>h).functor
  let k:projected P o a⟶projected P o b:=homOfLE f
  have ef:F.map k=homOfLE f:=Subsingleton.elim ..
  have gen:(fromPart P).map (FreeGroupoid.homMk k)=FreeGroupoid.homMk (homOfLE f):=
    (FreeGroupoid.map_map_homMk F k).trans (congrArg (fun g:a.val.face⟶b.val.face=>FreeGroupoid.homMk g) ef)
  exact ⟨FreeGroupoid.homMk k,(congrArg (fun g=>a.val.route≫g) gen).trans eq⟩

theorem related_refl (a:Slice P o):related P o a a:=by
  let x:=FreeGroupoid.mk (projected P o a)
  let r:o⟶(fromPart P).obj x:=a.val.route
  exact ⟨𝟙 _,(congrArg (fun g=>r≫g) ((fromPart P).map_id x)).trans (Category.comp_id r)⟩

theorem related_symm {a b:Slice P o} (h:related P o a b):related P o b a:=by
  obtain ⟨p,e⟩:=h
  let x:=FreeGroupoid.mk (projected P o a)
  let y:=FreeGroupoid.mk (projected P o b)
  let r:o⟶(fromPart P).obj x:=a.val.route
  let s:o⟶(fromPart P).obj y:=b.val.route
  have eq:r≫(fromPart P).map p=s:=e
  refine ⟨inv p,?_⟩
  change s≫(fromPart P).map (inv p)=r
  rw [←eq,Functor.map_inv,Category.assoc,IsIso.hom_inv_id,Category.comp_id]

theorem related_trans {a b c:Slice P o} (h:related P o a b) (k:related P o b c):related P o a c:=by
  obtain ⟨p,e⟩:=h
  obtain ⟨q,f⟩:=k
  exact ⟨p≫q,((congrArg (fun v=>a.val.route≫v) ((fromPart P).map_comp p q)).trans
    (Category.assoc a.val.route _ _).symm).trans ((congrArg (fun v=>v≫(fromPart P).map q) e).trans f)⟩

def inPart (v:Slice P o):Components (fun u:Site o=>P u.face):=Quot.mk _ v

theorem component_of_arrow {A:Type} [Preorder A] {x y:FreeGroupoid A} (p:x⟶y):
    Quot.mk (fun a b:A=>a≤b) x.as.as=Quot.mk _ y.as.as:=by
  induction p using FreeGroupoid.hom_rec with
  | homMk f=>exact Quot.sound (leOfHom f)
  | comp _ _ a b=>exact a.trans b
  | inv _ ih=>exact ih.symm

theorem component_iff {a b:Slice P o}:inPart P o a=inPart P o b ↔ related P o a b:=by
  constructor
  · intro eq
    have e:=Quot.eqvGen_exact eq
    clear eq
    induction e with
    | rel _ _ h=>exact related_step P o h
    | refl x=>exact related_refl P o x
    | symm _ _ _ ih=>exact related_symm P o ih
    | trans _ _ _ _ _ ih jh=>exact related_trans P o ih jh
  · rintro ⟨p,h⟩
    obtain ⟨z,_⟩:=lift_path P o p a.val.route b.val.route h
    exact component_of_arrow (A:=Slice P o) z

#print axioms component_iff
end
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

