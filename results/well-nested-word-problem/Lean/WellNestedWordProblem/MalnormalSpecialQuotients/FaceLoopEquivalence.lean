import WellNestedWordProblem.MalnormalSpecialQuotients.FaceLoopLabels
import WellNestedWordProblem.MalnormalSpecialQuotients.FaceWordRecovery

/-! Barycentric face paths of the black double-dot cover identify
its actual based subgroup in the original Artin group. Multiplying
the endpoint corrections along a face path cancels all interior
corners. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube
noncomputable section
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory
variable {L V K:Type} [Group K] {E:L→L→Prop} {X:Local E V}
variable (sy:∀a b,E a b→E b a) (ir:∀a,¬E a a) (T:FreeGroupoid (Cube X)⥤SingleObj K)

def cornerValue (A:FreeGroupoid (Cube X)):K:=T.map (A.as.as.toCube ∅ (Finset.empty_subset _))

theorem equal_starts {p q:Sheets X} (e:p=q) {C:Cube X} (u:Face (vertex p) C) (v:Face (vertex q) C):
    (T.map (incidence u):K)=T.map (incidence v):=by subst q; rfl

theorem face_track {A B:Cube X} (f:Face A B):
    ∃w:SquarePaths.EdgeGroup (cover X),
      Path (SquarePaths.universal (cover X)) (B.corner ∅,1) (word (incidence f)) (A.corner ∅,w) ∧
      evaluate sy ir T w=(cornerValue T (FreeGroupoid.mk B))⁻¹*T.map (incidence f)*cornerValue T (FreeGroupoid.mk A) := by
  obtain ⟨w,p,eq⟩:=tracked_cube sy ir T B (offset f) (offset_sub f)
  have same:=corner_offset f
  have compare:(T.map (B.toCube (offset f) (offset_sub f)):K)=T.map (incidence f)*cornerValue T (FreeGroupoid.mk A) := by
    let src:=A.vertex_face (s:=∅) (Finset.empty_subset _)
    have e:=equal_starts T same.symm (B.vertex_face (offset_sub f)) (src.trans f)
    exact e.trans ((congrArg T.map (incidence_trans src f)).trans (T.map_comp _ _))
  refine ⟨w,?_,?_⟩
  · rw [word_face,same]; exact p
  · rw [eq,compare,mul_assoc]; rfl

theorem track {x y:FreeGroupoid (Cube X)} (p:x⟶y) :
    ∃w:SquarePaths.EdgeGroup (cover X),
      Path (SquarePaths.universal (cover X)) (y.as.as.corner ∅,1) (word p) (x.as.as.corner ∅,w) ∧
      evaluate sy ir T w=(cornerValue T y)⁻¹*T.map p*cornerValue T x := by
  induction p using FreeGroupoid.hom_rec with
  | homMk f=>exact face_track sy ir T (leOfHom f)
  | @comp x y z f g if_ ig=>
    obtain ⟨v,hv,ev⟩:=ig
    obtain ⟨w,hw,ew⟩:=if_
    have tr:=SquarePaths.translated (cover X) hw v
    simp only [mul_one] at tr
    refine ⟨v*w,?_,?_⟩
    · rw [word_comp]; exact hv.append tr
    · rw [map_mul,ev,ew,T.map_comp]
      change _=_*(_*_ : K)*_
      group
  | @inv x y f ih=>
    obtain ⟨w,path,ew⟩:=ih
    have tr:=SquarePaths.translated (cover X) path.reverse w⁻¹
    simp only [inv_mul_cancel,mul_one] at tr
    refine ⟨w⁻¹,?_,?_⟩
    · rw [←Groupoid.inv_eq_inv,word_inv]; exact tr
    · rw [map_inv,ew,←Groupoid.inv_eq_inv,Attachments.read_inv]; group

include sy ir in
theorem labelMap_injective [Finite L] [Finite V] (o:Sheets X):Function.Injective (labelMap o) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro p hp
  have old:word p=1:=congrArg Subtype.val hp
  let T:=Frames.transport (Foot o)
  obtain ⟨w,path,ev⟩:=track sy ir T p
  rw [old] at path
  have zero_:w=1:=congrArg Prod.snd (SquarePaths.unique (cover X) path (Path.nil _))
  have e:(cornerValue T (Foot o))⁻¹*T.map p*cornerValue T (Foot o)=1:=ev.symm.trans (zero_ ▸ map_one _)
  change p=1
  change (cornerValue T (Foot o))⁻¹*Frames.value (Foot o) p*cornerValue T (Foot o)=1 at e
  rw [Frames.value_loop] at e
  let c:=cornerValue T (Foot o)
  calc
    p = c*(c⁻¹*p*c)*c⁻¹ := by group
    _ = 1 := by rw [show c⁻¹*p*c=1 from e,mul_one,mul_inv_cancel]

def actualLoopEquiv [Finite L] [Finite V] (o:Sheets X):End (Foot o)≃*loops (cover X) o :=
  MulEquiv.ofBijective (labelMap o) ⟨labelMap_injective sy ir o,labelMap_surjective o⟩

#print axioms actualLoopEquiv
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

