import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPeripheralModel
import WellNestedWordProblem.MalnormalSpecialQuotients.BasedWallOrbitEmbedding
import WellNestedWordProblem.MalnormalSpecialQuotients.PreparedWallProjectionCover
import WellNestedWordProblem.MalnormalSpecialQuotients.ActionCoverWallTracks

/-! The protected physical carrier has an actual preferred local
model in the finite action cover. Exact deck and wall orbits imply
vertex and hyperplane injectivity of that model. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open scoped Pointwise
attribute [local instance] deckWallAction
noncomputable section

variable {L V : Type} [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V)
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTPreferredBasedCarrierModel : MulAction (loops X o) (sites X o) := Development.deck X o

abbrev basedDeck (J : Subgroup (Artin E)) := J.comap (loops X o).subtype
abbrev preferredBoundary (J : Subgroup (Artin E)) (A : Set (sites X o)) :=
  MulAction.stabilizer (loops X o) A⊓basedDeck X o J

abbrev basedModel (J : Subgroup (Artin E)) := actionCover X (Artin E⧸J)

theorem base_coset_stabilizer (J : Subgroup (Artin E)) :
    MulAction.stabilizer (Artin E) (cosetSheetBase J)=J := by
  ext g
  rw [MulAction.mem_stabilizer_iff]
  change ((g*1 : Artin E) : Artin E⧸J)=QuotientGroup.mk 1 ↔ g∈J
  rw [mul_one,QuotientGroup.eq]
  simp

structure PreferredBasedCarrierModel (J : Subgroup (Artin E)) (A : Set (sites X o)) where
  model : Peripheral (basedModel X J)
  finite : Finite model.W
  base : model.W
  pointed : model.vertex base=(o,cosetSheetBase J)
  loops_eq : loops model.Y base=(preferredBoundary X o J A).map (loops X o).subtype
  vertex_injective : Function.Injective model.vertex
  wall_injective : Function.Injective (mapWall model)
  supported : ∀ (a : L) {u v : model.W} (ed : model.Y.edge a u v),
    wall (basedModel X J) a (model.map_edge a ed)∈actionCarrierWalls X o (cosetSheetBase J) A
  lifts : ∀ v : model.W, ∃ x∈A, model.vertex v=actionPoint X o (cosetSheetBase J) x ∧
    ∀ g∈loops model.Y v, ∃ y∈A, y.val=x.val*g

structure PreferredCarrierCoordinates {J : Subgroup (Artin E)} {A : Set (sites X o)}
    (P : PreferredBasedCarrierModel X o J A) (root : baseSite X o∈A) where
  site : A→P.model.W
  onto : Function.Surjective site
  based : site ⟨baseSite X o,root⟩=P.base
  projection : ∀ x : A, P.model.vertex (site x)=actionPoint X o (cosetSheetBase J) x.val
  fibers : ∀ x y : A, site x=site y ↔ ∃ k∈preferredBoundary X o J A, k • y.val=x.val
  edges : ∀ (a : L) (u v : P.model.W), P.model.Y.edge a u v ↔
    ∃ x y : A, site x=u ∧ site y=v ∧ y.val.val=x.val.val*gen E a

theorem preferred_based_model_with_coordinates
    {J : Subgroup (Artin E)} [J.FiniteIndex] (ir : ∀ a, ¬E a a)
    (A : Set (sites X o)) (cv : Convex (metric X o) A) (root : baseSite X o∈A)
    (bank : HasOrbitBank (MulAction.stabilizer (loops X o) A) A)
    (safe : ∀ g∈basedDeck X o J, ∀ x∈A, ∀ y∈A, (metric X o).d x (g • y)≤1 → g • A=A)
    (exactWalls : ∀ (a : L) (u v : DevelopedEdge X o a), u.initial∈A → u.terminal∈A → v.initial∈A →
      u.actionWall (cosetSheetBase J)=v.actionWall (cosetSheetBase J) →
      ∃ k∈preferredBoundary X o J A, k • u.physicalWall=v.physicalWall) :
    ∃ P : PreferredBasedCarrierModel X o J A, Nonempty (PreferredCarrierCoordinates X o P root) := by
  classical
  let K := basedDeck X o J
  let H := preferredBoundary X o J A
  let J' := H.map (loops X o).subtype
  let s := cosetSheetBase J
  let X' := basedModel X J
  let o' := (o,s)
  let Y : Set (Artin E) := Subtype.val '' A
  let _ : K.FiniteIndex := inferInstanceAs (J.comap (loops X o).subtype).FiniteIndex
  have sub : J'≤loops X' o' := by
    rw [show loops X' o'=loops X o⊓J by
      rw [show X'=actionCover X (Artin E⧸J) from rfl,show o'=(o,s) from rfl,
        action_cover_loops,base_coset_stabilizer J]]
    rintro _ ⟨h,hh,rfl⟩
    exact ⟨h.property,hh.2⟩
  have Yconv : ArtinHull.Convex Y := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ t between
    let x : sites X o := ⟨t,metric_convex X o u.property v.property between⟩
    exact ⟨x,cv u hu v hv x between,rfl⟩
  have one : (1 : Artin E)∈Y := ⟨baseSite X o,root,rfl⟩
  have within : Y⊆sites X' o' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,Canonical.cover_path (reaches X o x) s⟩
  have stable (h : J') (y : Artin E) (hy : y∈Y) : h.val*y∈Y := by
    obtain ⟨g,hg,read⟩ := h.property
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨g • x,(show g • A=A from hg.1) ▸ Set.smul_mem_smul_set hx,
      congrArg (· * x.val) read⟩
  have samples := restrict_orbit_bank_group (MulAction.stabilizer (loops X o) A) K A bank
  obtain ⟨I,fI,u,read⟩ := samples
  let _ : Finite I := fI
  let _ : Fintype I := Fintype.ofFinite I
  let pool := (Finset.univ : Finset I).image (fun i => (u i).val)
  have compact (x : Y) : ∃ h : J', h.val*x.val∈pool := by
    obtain ⟨z,hz,readZ⟩ := x.property
    obtain ⟨i,g,move⟩ := read.symm ▸ hz
    refine ⟨⟨g.val.val⁻¹,⟨g.val⁻¹,H.inv_mem g.property,rfl⟩⟩,
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩⟩
    have eq : g.val.val*(u i).val=z.val := congrArg Subtype.val move
    change (u i).val=g.val.val⁻¹*x.val
    rw [←readZ,←eq,inv_mul_cancel_left]
  obtain ⟨P,fin,p,pBase,pLoop,_,q,surj,projection,fibres,qBase,edges,paths,reach⟩ :=
    finite_model_with_development_and_edges X' o' ir J' sub Y Yconv one within stable pool compact
  have choose_site (v : Y) : ∃ x∈A, x.val=v.val := v.property
  choose x inA coords using choose_site
  have readPoint (v : Y) : P.vertex (q v)=actionPoint X o s (x v) := by
    rw [projection]
    apply proj_of_path X'
    change Path (actionCover X (Artin E⧸J)) (o,s) v.val
      (proj X o (x v),(x v).val⁻¹ • s)
    rw [←coords v]
    exact Canonical.cover_path (reaches X o (x v)) s
  have liftEdge (a : L) (u v : Y) (ed : v.val=u.val*gen E a) :
      ∃ d : DevelopedEdge X o a, d.initial=x u ∧ d.terminal=x v := by
    have advance : (x v).val=(x u).val*gen E a := by simpa only [coords] using ed
    exact ⟨⟨x u,x v,advance,projects_edge X o a (x u) (x v) advance⟩,rfl,rfl⟩
  have reads_wall (a : L) {u v : P.W} (ed : P.Y.edge a u v) :
      ∃ i j : Y, q i=u ∧ q j=v ∧ ∃ d : DevelopedEdge X o a, d.initial=x i ∧
        d.terminal=x j ∧ d.actionWall s=wall X' a (P.map_edge a ed) := by
    obtain ⟨i,j,hi,hj,eq⟩ := (edges a u v).mp ed
    obtain ⟨d,start,finish⟩ := liftEdge a i j eq
    refine ⟨i,j,hi,hj,d,start,finish,?_⟩
    apply actionWall_of_edge_projection X o s d (P.map_edge a ed)
    · rw [start,←readPoint,hi]
    · rw [finish,←readPoint,hj]
  have vinj : Function.Injective P.vertex := by
    intro u v same
    obtain ⟨i,rfl⟩ := surj u
    obtain ⟨j,rfl⟩ := surj v
    rw [readPoint,readPoint] at same
    obtain ⟨k,hk,move⟩ := (coset_action_point_eq X o J (x i) (x j)).mp same
    have fixed : k • A=A :=
      safe k hk _ (inA i) _ (inA j) (by rw [move,(metric X o).refl]; exact Nat.zero_le _)
    have eq := congrArg (fun z : sites X o => z.val) move
    change k.val*(x j).val=(x i).val at eq
    rw [coords j,coords i] at eq
    exact (fibres i j).mpr ⟨⟨k.val,⟨k,⟨fixed,hk⟩,rfl⟩⟩,eq⟩
  have winj : Function.Injective (mapWall P) := by
    intro u v equality
    induction u using Quot.inductionOn
    induction v using Quot.inductionOn
    rename_i left right
    obtain ⟨⟨a,u,u'⟩,e⟩ := left
    obtain ⟨⟨b,v,v'⟩,f⟩ := right
    have colourEq : a=b := congrArg (DoubleDot.color X') equality
    subst b
    change wall X' a (P.map_edge a e)=wall X' a (P.map_edge a f) at equality
    obtain ⟨i,i',qi,qi',d,ds,dt,dw⟩ := reads_wall a e
    obtain ⟨j,j',qj,qj',d',ds',dt',dw'⟩ := reads_wall a f
    obtain ⟨k,hk,move⟩ := exactWalls a d d' (ds.symm ▸ inA i) (dt.symm ▸ inA i')
      (ds'.symm ▸ inA j) (dw.trans (equality.trans dw'.symm))
    let h : J' := ⟨k.val,⟨k,hk,rfl⟩⟩
    let z : Y := ⟨h.val*i.val,stable h _ i.property⟩
    have qz : q z=u := ((fibres z i).mpr ⟨h,rfl⟩).trans qi
    have moved : (QuotientGroup.mk z.val : Index E a)=QuotientGroup.mk j.val := by
      have equal := move
      rw [show d.physicalWall=(⟨a,QuotientGroup.mk i.val⟩ : PhysicalWall E) by
        change (⟨a,QuotientGroup.mk d.initial.val⟩ : PhysicalWall E)=_
        rw [ds,coords],
        show d'.physicalWall=(⟨a,QuotientGroup.mk j.val⟩ : PhysicalWall E) by
        change (⟨a,QuotientGroup.mk d'.initial.val⟩ : PhysicalWall E)=_
        rw [ds',coords]] at equal
      exact eq_of_heq (Sigma.mk.inj_iff.mp equal).2
    have path := reach z j
    rw [qz,qj] at path
    have mem : z.val⁻¹*j.val∈Artin.inducedSubgroup E (DoubleDot.link E a) := QuotientGroup.eq.mp moved
    obtain ⟨t,readT⟩ := (show z.val⁻¹*j.val∈(LabelRestriction.inclusion E (DoubleDot.link E a)).range from
      (LabelRestriction.range_eq (DoubleDot.link E a)).symm ▸ mem)
    exact (same_wall P.Y a e f).mpr ⟨t,LabelRestriction.restrict_path (DoubleDot.link E a) P.Y (readT.symm ▸ path)⟩
  have support (a : L) {u v : P.W} (ed : P.Y.edge a u v) :
      wall X' a (P.map_edge a ed)∈actionCarrierWalls X o s A := by
    obtain ⟨i,j,_,_,d,start,finish,eq⟩ := reads_wall a ed
    exact ⟨a,d,start.symm ▸ inA i,finish.symm ▸ inA j,eq⟩
  have lifts (v : P.W) :
      ∃ x∈A, P.vertex v=actionPoint X o s x ∧ ∀ g∈loops P.Y v, ∃ y∈A, y.val=x.val*g := by
    obtain ⟨i,rfl⟩ := surj v
    refine ⟨x i,inA i,readPoint i,?_⟩
    intro g hg
    obtain ⟨j,_,where_⟩ := paths i (q i) g hg
    exact ⟨x j,inA j,by simpa only [coords] using where_⟩
  let M : PreferredBasedCarrierModel X o J A :=
    ⟨P,fin,p,pBase,pLoop,vinj,winj,support,lifts⟩
  let into (v : A) : Y := ⟨v.val.val,v.val,v.property,rfl⟩
  let out (y : Y) : A := ⟨x y,inA y⟩
  have read (y : Y) : into (out y)=y := Subtype.ext (coords y)
  refine ⟨M,⟨q ∘ into,?_,qBase,?_,?_,?_⟩⟩
  · intro v
    obtain ⟨y,rfl⟩ := surj v
    exact ⟨out y,congrArg q (read y)⟩
  · intro v
    have same : x (into v)=v.val := Subtype.ext (coords (into v))
    exact same ▸ readPoint (into v)
  · intro u v
    change q (into u)=q (into v) ↔ ∃ k∈H, k • v.val=u.val
    rw [fibres]
    constructor
    · rintro ⟨g,eq⟩
      obtain ⟨k,hk,readG⟩ := g.property
      refine ⟨k,hk,Subtype.ext ?_⟩
      change k.val*v.val.val=u.val.val
      have value : k.val=g.val := readG
      rwa [value]
    · rintro ⟨k,hk,eq⟩
      refine ⟨⟨k.val,⟨k,hk,rfl⟩⟩,?_⟩
      exact congrArg Subtype.val eq
  · intro a u v
    change P.Y.edge a u v ↔ ∃ x y : A, q (into x)=u ∧ q (into y)=v ∧ y.val.val=x.val.val*gen E a
    rw [edges]
    constructor
    · rintro ⟨i,j,hi,hj,eq⟩
      refine ⟨out i,out j,(congrArg q (read i)).trans hi,(congrArg q (read j)).trans hj,?_⟩
      change (x j).val=(x i).val*gen E a
      rwa [coords,coords]
    · rintro ⟨x,y,hx,hy,eq⟩
      exact ⟨into x,into y,hx,hy,eq⟩

theorem preferred_based_model_of_exact_wall_orbits
    {J : Subgroup (Artin E)} [J.FiniteIndex] (ir : ∀ a, ¬E a a)
    (A : Set (sites X o)) (cv : Convex (metric X o) A) (root : baseSite X o∈A)
    (bank : HasOrbitBank (MulAction.stabilizer (loops X o) A) A)
    (safe : ∀ g∈basedDeck X o J, ∀ x∈A, ∀ y∈A, (metric X o).d x (g • y)≤1 → g • A=A)
    (exactWalls : ∀ (a : L) (u v : DevelopedEdge X o a), u.initial∈A → u.terminal∈A → v.initial∈A →
      u.actionWall (cosetSheetBase J)=v.actionWall (cosetSheetBase J) →
      ∃ k∈preferredBoundary X o J A, k • u.physicalWall=v.physicalWall) :
    Nonempty (PreferredBasedCarrierModel X o J A) := by
  obtain ⟨P,_⟩ := preferred_based_model_with_coordinates X o ir A cv root bank safe exactWalls
  exact ⟨P⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.preferred_based_model_of_exact_wall_orbits
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.preferred_based_model_with_coordinates
