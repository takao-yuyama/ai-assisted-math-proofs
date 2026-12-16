import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalPaths
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! Lift the completed finite action to vertices carrying a group
label. The label records the path in the original cubical local
isometry assigned to the traversed edges. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {L V:Type} {E:L→L→Prop} (X:Local E V) [Finite V]

noncomputable def stepWeight (a:L) (x:V) : Artin E := gen E a^displacement (X.injective_edges a) x

noncomputable def lifted (a:L) : Equiv.Perm (V×Artin E) where
  toFun p:=(rotation (X.injective_edges a) p.1,p.2*stepWeight X a p.1)
  invFun p:=((rotation (X.injective_edges a)).symm p.1,p.2*(stepWeight X a ((rotation (X.injective_edges a)).symm p.1))⁻¹)
  left_inv p:=by simp
  right_inv p:=by simp

theorem lifted_commute {a b:L} (edge:E a b) : Commute (lifted X a) (lifted X b) := by
  apply Equiv.ext
  rintro ⟨x,s⟩
  apply Prod.ext
  · exact congrArg (fun f:Equiv.Perm V=>f x) (rotations_commute (X.injective_edges a) (X.injective_edges b) (X.corners a b edge)).eq
  · change s*stepWeight X b x*stepWeight X a (rotation (X.injective_edges b) x)=s*stepWeight X a x*stepWeight X b (rotation (X.injective_edges a) x)
    have ab:=X.corners a b edge
    simp only [stepWeight,displacement_independent _ _ ab,displacement_independent _ _ ab.symm,mul_assoc]
    exact congrArg (s*·) ((gen_commute edge).zpow_zpow _ _).eq.symm

noncomputable def liftedHom : Artin E→*Equiv.Perm (V×Artin E) :=
  artinLift (fun a=>(lifted X a)⁻¹) (fun _ _ h=>(lifted_commute X h).inv_inv)

noncomputable def travel (g:Artin E) (p:V×Artin E) : V×Artin E := (liftedHom X g).symm p

theorem travel_one (p:V×Artin E) : travel X 1 p=p := by rw [travel,map_one]; rfl

theorem travel_mul (g h:Artin E) (p:V×Artin E) : travel X (g*h) p=travel X h (travel X g p) := by
  rw [travel,map_mul]
  rfl

theorem travel_inverse (g:Artin E) (p:V×Artin E) : travel X g⁻¹ (travel X g p)=p := by
  rw [←travel_mul,mul_inv_cancel,travel_one]

theorem travel_gen (a:L) (p:V×Artin E) : travel X (gen E a) p=lifted X a p := by
  unfold travel liftedHom
  rw [artinLift_gen]
  rfl

theorem travel_inv_gen (a:L) (p:V×Artin E) : travel X (gen E a)⁻¹ p=(lifted X a).symm p := by
  unfold travel liftedHom
  rw [map_inv,artinLift_gen,inv_inv]

def Tracks (g:Artin E) : Prop :=
  ∀x:V,∃y:V,∃c:Artin E,Path X x c y ∧ actionHom X g y=x ∧ ∀s,travel X g (x,s)=(y,s*c)

private theorem tracks_mul {g h:Artin E} (a:Tracks X g) (b:Tracks X h) : Tracks X (g*h) := by
  intro x
  obtain ⟨y,c,p,eq,e⟩:=a x
  obtain ⟨z,d,q,f,v⟩:=b y
  exact ⟨z,c*d,p.append q,by rw [map_mul,Equiv.Perm.mul_apply,f,eq],fun s=>by rw [travel_mul,e,v,mul_assoc]⟩

theorem all_tracks (g:Artin E) : Tracks X g := by
  have plus (a:L) : Tracks X (gen E a) := by
    intro x
    refine ⟨_,_,displacement_path X a x,?_,fun s=>travel_gen X a (x,s)⟩
    rw [action_gen]
    exact Equiv.symm_apply_apply _ _
  have minus (a:L) : Tracks X (gen E a)⁻¹ := by
    intro x
    let y:=(rotation (X.injective_edges a)).symm x
    have eq:rotation (X.injective_edges a) y=x:=Equiv.apply_symm_apply _ _
    have p:Path X y (stepWeight X a y) x:=eq ▸ displacement_path X a y
    refine ⟨y,_,p.reverse,?_,fun s=>travel_inv_gen X a (x,s)⟩
    rw [map_inv,action_gen,inv_inv,eq]
  have mem : g∈Subgroup.closure (Set.range (gen E)) := by rw [show Subgroup.closure (Set.range (gen E))=⊤ from PresentedGroup.closure_range_of _]; trivial
  refine Subgroup.closure_induction_right (p:=fun z _=>Tracks X z) ?_ ?_ ?_ mem
  · exact fun x=>⟨x,1,.nil x,by simp,fun s=>by rw [travel_one,mul_one]⟩
  · rintro z _ _ ⟨a,rfl⟩ hz; exact tracks_mul X hz (plus a)
  · rintro z _ _ ⟨a,rfl⟩ hz; exact tracks_mul X hz (minus a)

#print axioms all_tracks
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

