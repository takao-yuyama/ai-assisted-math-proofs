import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalRetraction
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSubgraphs

/-! The canonical completion of a finite cubical local map commutes
with restriction to any subset of labels. Consequently every
accepted path whose group element uses only the selected labels
has a representative in the local map using only those labels. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.LabelRestriction
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Artin
variable {L V:Type} {E:L→L→Prop} (D:L→Prop)

abbrev graph (E:L→L→Prop) (D:L→Prop) (a b:{x:L // D x}) := E a.val b.val

def sublocal (X:Local E V) : Local (graph E D) V where
  edge a:=X.edge a.val
  injective_edges a:=X.injective_edges a.val
  corners a b e:=X.corners a.val b.val e

def inclusion (E:L→L→Prop) (D:L→Prop) : Artin (graph E D)→*Artin E :=
  reindex Subtype.val (fun _ _ e=>e)

@[simp] theorem inclusion_gen (a:{x:L // D x}) : inclusion E D (gen _ a)=gen E a.val :=
  reindex_gen (E:=graph E D) (F:=E) Subtype.val (fun _ _ e=>e) a

noncomputable def projection (E:L→L→Prop) (D:L→Prop) : Artin E→*Artin (graph E D) := by
  classical
  apply artinLift (fun a=>if h:D a then gen (graph E D) ⟨a,h⟩ else 1)
  intro a b e
  by_cases da:D a <;> by_cases db:D b <;> simp only [da,db,dif_pos,dif_neg]
  · exact gen_commute (E:=graph E D) e
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.refl _

theorem projection_inclusion (g:Artin (graph E D)) : projection E D (inclusion E D g)=g := by
  classical
  have eq:(projection E D).comp (inclusion E D)=MonoidHom.id _:=by
    apply hom_ext
    intro a
    simp only [MonoidHom.comp_apply,inclusion_gen,MonoidHom.id_apply]
    unfold projection
    rw [artinLift_gen,dif_pos a.property]
  exact DFunLike.congr_fun eq g

theorem injective : Function.Injective (inclusion E D) := Function.LeftInverse.injective (projection_inclusion D)

theorem range_eq : (inclusion E D).range=inducedSubgroup E D := by
  apply le_antisymm
  · rintro g ⟨h,rfl⟩
    apply PresentedGroup.generated_by (relators (graph E D)) ((inducedSubgroup E D).comap (inclusion E D)) _ h
    intro a
    exact Subgroup.subset_closure ⟨a.val,a.property,(inclusion_gen D a).symm⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,ok,rfl⟩
    exact ⟨gen _ ⟨a,ok⟩,inclusion_gen D _⟩

def pairMap (p:V×Artin (graph E D)) : V×Artin E := (p.1,inclusion E D p.2)

theorem natural [Finite V] (X:Local E V) (g:Artin (graph E D)) (p:V×Artin (graph E D)) :
    pairMap D (travel (sublocal D X) g p)=travel X (inclusion E D g) (pairMap D p) := by
  let Y:=sublocal D X
  have plus (a:{x:L // D x}) (p:V×Artin (graph E D)) :
      pairMap D (travel Y (gen _ a) p)=travel X (inclusion E D (gen _ a)) (pairMap D p) := by
    rw [travel_gen,inclusion_gen,travel_gen]
    change (_,inclusion E D (p.2*gen _ a^_))=(_,inclusion E D p.2*gen E a.val^_)
    simp only [map_mul,map_zpow,inclusion_gen]
    rfl
  have neg (a:{x:L // D x}) (p:V×Artin (graph E D)) :
      pairMap D (travel Y (gen _ a)⁻¹ p)=travel X (inclusion E D (gen _ a)⁻¹) (pairMap D p) := by
    rw [travel_inv_gen,map_inv,inclusion_gen,travel_inv_gen]
    change (_,inclusion E D (p.2*(gen _ a^_)⁻¹))=(_,inclusion E D p.2*(gen E a.val^_)⁻¹)
    simp only [map_mul,map_inv,map_zpow,inclusion_gen]
    rfl
  have mem:g∈Subgroup.closure (Set.range (gen (graph E D))):=by rw [show Subgroup.closure (Set.range (gen (graph E D)))=⊤ from PresentedGroup.closure_range_of _]; trivial
  induction mem using Subgroup.closure_induction_right generalizing p with
  | one => simp only [map_one,travel_one]
  | mul_right _ _ _ h ih =>
    obtain ⟨a,rfl⟩:=h
    rw [travel_mul,map_mul,travel_mul,←ih,plus]
  | mul_inv_cancel _ _ _ h ih =>
    obtain ⟨a,rfl⟩:=h
    rw [travel_mul,map_mul,travel_mul,←ih,neg]

theorem restrict_path [Finite V] (X:Local E V) {x y:V} {g:Artin (graph E D)}
    (p:Path X x (inclusion E D g) y) : Path (sublocal D X) x g y := by
  obtain ⟨z,c,walk,_,value⟩:=all_tracks (sublocal D X) g x
  have eq:=natural D X g (x,1)
  rw [value,one_mul] at eq
  change (z,inclusion E D c)=travel X (inclusion E D g) (x,inclusion E D 1) at eq
  rw [map_one,original_travel X p,one_mul] at eq
  have dest:z=y:=congrArg Prod.fst eq
  have label:c=g:=injective D (congrArg Prod.snd eq)
  exact label ▸ dest ▸ walk

theorem extend_path (X:Local E V) {x y:V} {g:Artin (graph E D)}
    (p:Path (sublocal D X) x g y) : Path X x (inclusion E D g) y := by
  induction p with
  | nil => simpa using Path.nil _
  | plus a _ e ih => simpa only [map_mul,inclusion_gen] using ih.plus a.val e
  | minus a _ e ih => simpa only [map_mul,map_inv,inclusion_gen] using ih.minus a.val e

theorem loops_eq [Finite V] (X:Local E V) (o:V) :
    (loops (sublocal D X) o).map (inclusion E D)=loops X o ⊓ inducedSubgroup E D := by
  ext g
  constructor
  · rintro ⟨a,h,rfl⟩
    exact ⟨extend_path D X h,range_eq D ▸ (show inclusion E D a∈(inclusion E D).range from ⟨a,rfl⟩)⟩
  · rintro ⟨accepted,mem⟩
    obtain ⟨a,rfl⟩:=(range_eq D).symm ▸ mem
    exact ⟨a,restrict_path D X accepted,rfl⟩

#print axioms loops_eq
end WellNestedWordProblem.MalnormalSpecialQuotients.LabelRestriction

