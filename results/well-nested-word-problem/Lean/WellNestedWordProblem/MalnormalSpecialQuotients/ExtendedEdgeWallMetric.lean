import WellNestedWordProblem.MalnormalSpecialQuotients.CommonEdgeCutBank

/-! Exact edge traces give injections of the edge wall system into the
two vertex systems. In particular, proper separation passes to the
full edge group from its original finite-index wall system. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {H G I W T : Type} [GroupLaw H] [GroupLaw G]
variable (E₀ : Subgroup H) [MulAction E₀ W]
variable (rep : I→W) (side : W→E₀→Bool)
variable (ρ : H→E₀) (natural : ∀ (h : E₀) w x,side (h • w) (h*x)=side w x)
variable (reads : ∀ (h : E₀) x,ρ (h.val*x)=h*ρ x)

abbrev extendedEdgeWallGroup (i : I) : Subgroup H :=
  (MulAction.stabilizer E₀ (rep i)).map E₀.subtype

include natural reads in
theorem extended_edge_cut_is_invariant (i : I) (g : H)
    (hg : g∈extendedEdgeWallGroup E₀ rep i) (x : H) : side (rep i) (ρ (g*x))=side (rep i) (ρ x) := by
  obtain ⟨h,fix,rfl⟩ := hg
  have same : h • rep i=rep i := fix
  change side (rep i) (ρ (h.val*x))=side (rep i) (ρ x)
  rw [reads]
  simpa only [same] using natural h (rep i) (ρ x)

def extendedEdgeWallSide :
    CosetWall (extendedEdgeWallGroup E₀ rep)→H→Bool :=
  letI := groupPointAction H
  cosetWallSide (extendedEdgeWallGroup E₀ rep) (fun i=>side (rep i) ∘ ρ)
    (extended_edge_cut_is_invariant E₀ rep side ρ natural reads)

theorem extended_edge_wall_side_natural (g : H) :
    letI := cosetWallAction (extendedEdgeWallGroup E₀ rep)
    ∀ w x,extendedEdgeWallSide E₀ rep side ρ natural reads (g • w) (g*x)=
      extendedEdgeWallSide E₀ rep side ρ natural reads w x := by
  let _ := groupPointAction H
  exact coset_wall_side_equivariant _ _ _ g

theorem extended_edge_wall_sees_both_sides
    (exactRead : ∀ h : E₀,ρ h.val=h)
    (nonconstant : ∀ i,∃ x y,side (rep i) x≠side (rep i) y)
    (w : CosetWall (extendedEdgeWallGroup E₀ rep)) :
    ∃ x y,extendedEdgeWallSide E₀ rep side ρ natural reads w x≠
      extendedEdgeWallSide E₀ rep side ρ natural reads w y := by
  obtain ⟨i,q⟩ := w
  obtain ⟨g,rfl⟩ := Quotient.mk_surjective q
  obtain ⟨x,y,apart⟩ := nonconstant i
  refine ⟨g*x.val,g*y.val,?_⟩
  change side (rep i) (ρ (g⁻¹*(g*x.val)))≠side (rep i) (ρ (g⁻¹*(g*y.val)))
  rw [inv_mul_cancel_left,inv_mul_cancel_left,exactRead,exactRead]
  exact apart

variable {ev : T→G} {m : Marking ev}
variable (bank : MarkedCutBank m I) (f : H→*G)
variable (trace : ∀ i,(bank.stabilizing i).comap f=extendedEdgeWallGroup E₀ rep i)
variable (agrees : ∀ i x,bank.sign i (f x)=side (rep i) (ρ x))

include agrees trace in
theorem extended_edge_wall_reads_at_vertex
    (w : CosetWall (extendedEdgeWallGroup E₀ rep)) (x : H) :
    letI := groupPointAction G
    cosetWallSide bank.stabilizing bank.sign bank.stable
      (cosetWallEmbedding f (extendedEdgeWallGroup E₀ rep) bank.stabilizing trace w) (f x)=
        extendedEdgeWallSide E₀ rep side ρ natural reads w x := by
  let _ := groupPointAction G
  let _ := groupPointAction H
  exact coset_wall_embedding_reads_common_sides f (extendedEdgeWallGroup E₀ rep) bank.stabilizing trace
    (fun i=>side (rep i) ∘ ρ) bank.sign
    (extended_edge_cut_is_invariant E₀ rep side ρ natural reads) bank.stable f (fun g x=>f.map_mul g x) agrees w x

include agrees trace in
theorem extended_edge_wall_separation_finite [Finite I] (x y : H) :
    (physicalSeparators (extendedEdgeWallSide E₀ rep side ρ natural reads) x y).Finite := by
  let _ := groupPointAction G
  let map := cosetWallEmbedding f (extendedEdgeWallGroup E₀ rep) bank.stabilizing trace
  apply ((bank.locally_finite (f x) (f y)).preimage map.injective.injOn).subset
  intro w separates
  show cosetWallSide bank.stabilizing bank.sign bank.stable (map w) (f x)≠
    cosetWallSide bank.stabilizing bank.sign bank.stable (map w) (f y)
  rw [extended_edge_wall_reads_at_vertex E₀ rep side ρ natural reads bank f trace agrees,
    extended_edge_wall_reads_at_vertex E₀ rep side ρ natural reads bank f trace agrees]
  exact separates

include natural reads in
private theorem extended_edge_wall_side_on_original_subgroup
    (exactRead : ∀ h : E₀,ρ h.val=h)
    (w : CosetWall (fun i=>MulAction.stabilizer E₀ (rep i))) (x : E₀) :
    let includeWalls := cosetWallEmbedding E₀.subtype
      (fun i=>MulAction.stabilizer E₀ (rep i)) (extendedEdgeWallGroup E₀ rep)
      (fun _=>Subgroup.comap_map_eq_self_of_injective E₀.subtype_injective _)
    extendedEdgeWallSide E₀ rep side ρ natural reads (includeWalls w) x.val=
      side (cosetWallOfOrbitBank rep w) x := by
  let _ := groupPointAction H
  let _ := groupPointAction E₀
  have traceSub (i : I) : (extendedEdgeWallGroup E₀ rep i).comap E₀.subtype=MulAction.stabilizer E₀ (rep i) :=
    Subgroup.comap_map_eq_self_of_injective E₀.subtype_injective _
  let image := cosetWallEmbedding E₀.subtype _ (extendedEdgeWallGroup E₀ rep) traceSub
  let oldStable (i : I) (h : E₀) (fix : h∈MulAction.stabilizer E₀ (rep i)) (x : E₀) :
      side (rep i) (h • x)=side (rep i) x := by
    have move : h • rep i=rep i := fix
    change side (rep i) (h*x)=side (rep i) x
    simpa only [move] using natural h (rep i) x
  have right := coset_wall_embedding_reads_common_sides E₀.subtype _ (extendedEdgeWallGroup E₀ rep) traceSub
    (fun i=>side (rep i)) (fun i=>side (rep i) ∘ ρ) oldStable
    (extended_edge_cut_is_invariant E₀ rep side ρ natural reads)
    Subtype.val (fun _ _=>rfl) (fun i x=>congrArg (side (rep i)) (exactRead x)) w x
  exact right.trans (coset_wall_sign_of_orbit_bank rep side natural w x)

include agrees trace in
theorem extended_edge_wall_separation_proper [Finite I] [E₀.FiniteIndex]
    (exactRead : ∀ h : E₀,ρ h.val=h)
    (orbits : orbitBank (⊤ : Subgroup E₀) rep=Set.univ)
    (distinct : ∀ i j (g : E₀),g • rep i=rep j → i=j)
    (proper : ∀ r,{h : E₀ | (physicalSeparators side 1 h).ncard≤r}.Finite) :
    ∀ r,{h : H | (physicalSeparators (extendedEdgeWallSide E₀ rep side ρ natural reads) 1 h).ncard≤r}.Finite := by
  let _ := cosetWallAction (extendedEdgeWallGroup E₀ rep)
  let read := extendedEdgeWallSide E₀ rep side ρ natural reads
  have finite := extended_edge_wall_separation_finite E₀ rep side ρ natural reads bank f trace agrees
  let p := Equiv.ofBijective (cosetWallOfOrbitBank (G:=E₀) rep)
    (coset_wall_of_distinct_orbit_bank_bijective rep orbits distinct)
  have traceSub (i : I) : (extendedEdgeWallGroup E₀ rep i).comap E₀.subtype=MulAction.stabilizer E₀ (rep i) :=
    Subgroup.comap_map_eq_self_of_injective E₀.subtype_injective _
  let image := cosetWallEmbedding E₀.subtype _ (extendedEdgeWallGroup E₀ rep) traceSub
  apply finite_index_ambient_wall_separation_proper E₀ read
    (extended_edge_wall_side_natural E₀ rep side ρ natural reads) finite
  intro r
  apply (proper r).subset
  intro h bound
  let map := image ∘ p.symm
  have inj : Function.Injective map := image.injective.comp p.symm.injective
  have incl : map '' physicalSeparators side 1 h ⊆physicalSeparators read 1 h.val := by
    rintro _ ⟨w,sep,rfl⟩
    have a := extended_edge_wall_side_on_original_subgroup E₀ rep side ρ natural reads exactRead (p.symm w) 1
    have b := extended_edge_wall_side_on_original_subgroup E₀ rep side ρ natural reads exactRead (p.symm w) h
    change read (map w) 1=side (p (p.symm w)) 1 at a
    change read (map w) h.val=side (p (p.symm w)) h at b
    change read (map w) 1≠read (map w) h.val
    rw [a,b,p.apply_symm_apply]
    exact sep
  have count := Set.ncard_le_ncard incl (finite 1 h.val)
  rw [Set.ncard_image_of_injective _ inj] at count
  exact count.trans bound

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.extended_edge_wall_separation_proper
