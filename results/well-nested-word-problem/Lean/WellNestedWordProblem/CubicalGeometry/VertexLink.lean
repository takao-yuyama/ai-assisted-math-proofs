import WellNestedWordProblem.CubicalGeometry.DualSquareCell
import WellNestedWordProblem.CubicalGeometry.LinkOrbitCliques

/-! Finite cliques in an actual vertex link span cubes. All indicated
wall flips can be performed at once, because coherence of an
orientation is a pairwise condition. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open Classical
attribute [local instance] Electric.Combing.toGroup
variable {G : Type} [GroupLaw G] {seeds : List (Set G)}

def Direction (v : Vertices seeds) := {y : Vertices seeds // (dualGraph seeds).Adj v.val y.val}

def linkGraph (v : Vertices seeds) : SimpleGraph (Direction v) where
  Adj a b := a≠b ∧ ∃d : Vertices seeds,v≠d ∧ (dualGraph seeds).Adj a.val.val d.val ∧ (dualGraph seeds).Adj b.val.val d.val
  symm := ⟨fun _ _ ⟨ne,d,h,a,b⟩ => ⟨ne.symm,d,h,b,a⟩⟩
  loopless := ⟨fun _ a => a.1 rfl⟩

noncomputable def side {v : Vertices seeds} (d : Direction v) : Set G := d.property.choose

theorem side_diff {v : Vertices seeds} (d : Direction v) :
    v.val.chosen\d.val.val.chosen=(↑({side d} : Finset (Set G)) : Set (Set G)) := by simpa [side] using d.property.choose_spec.1

theorem side_at {v : Vertices seeds} (d : Direction v) : side d∈v.val.chosen ∧ side d∉d.val.val.chosen := by
  change side d∈v.val.chosen\d.val.val.chosen
  rw [side_diff]; simp

theorem side_inj {v : Vertices seeds} : Function.Injective (side (v:=v)) := by
  intro a b eq
  exact Subtype.ext (Subtype.ext (difference_injective _ _ _ {side a} (side_diff a) (eq ▸ side_diff b)))

private theorem build_orientation (v : Orientation seeds) (S : Finset (Set G)) (source : ∀U∈S,U∈v.chosen)
    (single : ∀U∈S,∃b : Orientation seeds,∀W,W∈b.chosen ↔ flipChoice v {U} W)
    (cross : ∀U∈S,∀V∈S,U≠V → ∃x,x∈Uᶜ ∧ x∈Vᶜ) :
    ∃b : Orientation seeds,∀W,W∈b.chosen ↔ flipChoice v S W := by
  classical
  have new_ (U : Set G) (s : Uᶜ∈S) : U ∈ orbits seeds := by
    simpa using closed_compl seeds (v.contained (source _ s))
  have mixed (W U : Set G) (old : W∈v.chosen) (keep : W∉S) (flip : Uᶜ∈S) : ∃x,x∈W ∧ x∈U := by
    obtain ⟨b,sel⟩ := single _ flip
    have w : W∈b.chosen := (sel W).mpr (Or.inl ⟨old,by simpa using (fun eq : W=Uᶜ => keep (eq ▸ flip))⟩)
    have u : U∈b.chosen := (sel U).mpr (Or.inr (Finset.mem_singleton_self _))
    exact b.coherent W w U u
  let b : Orientation seeds := {
    chosen := {U | flipChoice v S U}
    contained := by rintro U (⟨old,_⟩|flipped); exact v.contained old; exact new_ U flipped
    opposite := by
      intro U wall
      change flipChoice v S Uᶜ ↔ ¬flipChoice v S U
      have left (h : U∈S) := source _ h
      have right (h : Uᶜ∈S) := (v.opposite U wall).mp (source _ h)
      simp only [flipChoice,compl_compl,v.opposite U wall]
      tauto
    coherent := by
      rintro U (⟨old,keep⟩|u) W (⟨old',keep'⟩|w)
      · exact v.coherent U old W old'
      · exact mixed U W old keep w
      · obtain ⟨x,a,b⟩ := mixed W U old' keep' u; exact ⟨x,b,a⟩
      · by_cases eq : Uᶜ=Wᶜ
        · have same : U=W := by simpa using congrArg Compl.compl eq
          subst W
          obtain ⟨b,sel⟩ := single _ u
          have yes := (sel U).mpr (Or.inr (Finset.mem_singleton_self _))
          exact b.coherent _ yes _ yes
        · simpa using cross _ u _ w eq }
  exact ⟨b,fun _ => Iff.rfl⟩

theorem clique_cube_full_chart (v : Vertices seeds) (S : Finset (Direction v))
    (clique : ∀a∈S,∀b∈S,a≠b→(linkGraph v).Adj a b) :
    ∃c : Finset (Orientation seeds),IsDualCube c ∧ v.val∈c ∧ (∀d∈S,d.val.val∈c) ∧
      (∀y : Direction v,y.val.val∈c → y∈S) ∧
      (∀J⊆S.image side,∃y∈c,∀W,W∈y.chosen ↔ flipChoice v.val J W) ∧
      ∀y∈c,∃J⊆S.image side,∀W,W∈y.chosen ↔ flipChoice v.val J W := by
  classical
  let F := S.image side
  have src (U) (h : U∈F) : U∈v.val.chosen := by
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp h; exact (side_at d).1
  have realize (J : Finset (Set G)) (sub : J⊆F) : ∃b : Orientation seeds,∀W,W∈b.chosen ↔ flipChoice v.val J W := by
    apply build_orientation _ _ (fun U h => src U (sub h))
    · intro U h
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp (sub h)
      exact ⟨d.val.val,choices_from_difference _ _ _ (side_diff d)⟩
    · intro U hu W hw ne
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (sub hu)
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (sub hw)
      have ab : a≠b := fun eq => ne (congrArg side eq)
      obtain ⟨_,end_,away,first,last⟩ := clique a ha b hb ab
      have quad := actual_square a.property first b.property last (fun eq => ab (Subtype.ext eq)) away
      have atA := (a.val.val.opposite (side a) (v.val.contained (side_at a).1)).mpr (side_at a).2
      have atB := (b.val.val.opposite (side b) (v.val.contained (side_at b).1)).mpr (side_at b).2
      apply cube_pair quad ⟨a.val.val,by simp,atA⟩ ⟨b.val.val,by simp,atB⟩
      intro e
      have opposites : (side a)ᶜ=side b := by simpa using e
      exact (v.val.opposite _ (v.val.contained (side_at a).1)).mp (opposites ▸ (side_at b).1) (side_at a).1
  let face (x : F.powerset) : Orientation seeds := (realize x.val (Finset.mem_powerset.mp x.property)).choose
  let c := F.powerset.attach.image face
  have rule (x : F.powerset) := (realize x.val (Finset.mem_powerset.mp x.property)).choose_spec
  have get (J) (sub : J⊆F) : ∃b∈c,∀W,W∈b.chosen ↔ flipChoice v.val J W := by
    let x : F.powerset := ⟨J,Finset.mem_powerset.mpr sub⟩
    exact ⟨face x,Finset.mem_image.mpr ⟨x,Finset.mem_attach _ _,rfl⟩,rule x⟩
  have all_ (y : Orientation seeds) (mem : y∈c) : ∃J⊆F,∀W,W∈y.chosen ↔ flipChoice v.val J W := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp mem
    exact ⟨x.val,Finset.mem_powerset.mp x.property,rule x⟩
  have same (a b : Orientation seeds) (h : ∀W,W∈a.chosen↔W∈b.chosen) : a=b := Orientation.ext_chosen (Set.ext h)
  obtain ⟨base,hbase,e⟩ := get ∅ (Finset.empty_subset _)
  have unit : base=v.val := same _ _ (fun W => by simpa [flipChoice] using e W)
  have vmem := unit ▸ hbase
  refine ⟨c,⟨v.val,vmem,F,src,get,all_⟩,vmem,?_,?_,get,all_⟩
  · intro d hd
    obtain ⟨r,hr,which⟩ := get {side d} (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem side hd))
    have eq := same r d.val.val (fun W => (which W).trans (choices_from_difference _ _ _ (side_diff d) W).symm)
    exact eq ▸ hr
  · intro y hy
    obtain ⟨J,sub,rule'⟩ := all_ y.val.val hy
    have mem : side y∈J := by
      by_contra absent
      exact (side_at y).2 ((rule' _).mpr (Or.inl ⟨(side_at y).1,absent⟩))
    obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp (sub mem)
    exact side_inj eq ▸ hd

theorem clique_cube_chart (v : Vertices seeds) (S : Finset (Direction v))
    (clique : ∀a∈S,∀b∈S,a≠b→(linkGraph v).Adj a b) :
    ∃c : Finset (Orientation seeds),IsDualCube c ∧ v.val∈c ∧ (∀d∈S,d.val.val∈c) ∧
      (∀y : Direction v,y.val.val∈c → y∈S) ∧
      ∀y∈c,∃J⊆S.image side,∀W,W∈y.chosen ↔ flipChoice v.val J W := by
  obtain ⟨c,cube,base,present,only_,_,all_⟩ := clique_cube_full_chart v S clique
  exact ⟨c,cube,base,present,only_,all_⟩

theorem clique_cube (v : Vertices seeds) (S : Finset (Direction v))
    (clique : ∀a∈S,∀b∈S,a≠b→(linkGraph v).Adj a b) :
    ∃c : Finset (Orientation seeds),IsDualCube c ∧ v.val∈c ∧ (∀d∈S,d.val.val∈c) ∧
      ∀y : Direction v,y.val.val∈c → y∈S := by
  obtain ⟨c,cube,base,faces,only_,_⟩:=clique_cube_chart v S clique
  exact ⟨c,cube,base,faces,only_⟩

#print axioms clique_cube
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
