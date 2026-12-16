import WNGeometryBoundaryHulls
import WNGeometryNorthSouth

/-! An attracting boundary point with two local sides and a repelling
point determine a cut pair. Trapping neighbourhoods supply a compact
fundamental annulus, whose connected hull would force both sides of
the puncture to meet the same connected positive tail. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set Topology
variable {X:Type} [TopologicalSpace X]

private def Attracts (F:Nat→X≃ₜX) (p q:X) :=
  ∀U V:Set X,IsOpen U → p∈U → IsOpen V → q∈V → ∃N:Nat,∀n,N≤n → ∀x,x∉V → F n x∈U

private theorem shell_cover [T1Space X] (F:Nat→X≃ₜX) {p q:X}
    (zero:∀x,F 0 x=x) (add:∀m n x,F (m+n) x=F m (F n x)) (ns:Attracts F p q)
    {P:Set X} (qOut:q∉closure P) (s:Nat) (positive:0<s) {x:X} (xP:x∈P) (ne:x≠p) :
    ∃n:Nat,∃b∈closure P \ F s '' P,F (n*s) b=x := by
  classical
  have eventually : ∃n:Nat,x∉F (n*s) '' P := by
    obtain ⟨N,far⟩ := ns {x}ᶜ (closure P)ᶜ isClosed_singleton.isOpen_compl (fun eq=>ne eq.symm)
      isClosed_closure.isOpen_compl qOut
    refine ⟨N,?_⟩; rintro ⟨y,original,h⟩
    exact far (N*s) (Nat.le_mul_of_pos_right _ positive) y (not_not.mpr (subset_closure original)) h
  let k := Nat.find eventually
  have missing : x∉F (k*s) '' P := Nat.find_spec eventually
  cases eq:k with
  | zero =>
    rw [eq,Nat.zero_mul] at missing
    exact False.elim (missing ⟨x,xP,zero x⟩)
  | succ n =>
    have before : x∈F (n*s) '' P := by
      by_contra no
      exact Nat.find_min eventually (show n<k by omega) no
    obtain ⟨b,bP,hit⟩ := before
    refine ⟨n,b,⟨subset_closure bP,?_⟩,hit⟩
    rintro ⟨y,yP,hy⟩
    apply missing
    refine ⟨y,yP,?_⟩; rw [eq,Nat.succ_mul,add,hy,hit]

theorem pole_pair_disconnected [CompactSpace X] [T2Space X] [LocallyConnectedSpace X]
    (F:Nat→X≃ₜX) {p q:X} (ne:p≠q) (zero:∀x,F 0 x=x) (add:∀m n x,F (m+n) x=F m (F n x))
    (fix:∀n,F n p=p)
    (ns:∀U V:Set X,IsOpen U → p∈U → IsOpen V → q∈V → ∃N:Nat,∀n,N≤n → ∀x,x∉V → F n x∈U)
    (split:SplitNeighborhood p) : ¬IsPreconnected ({p,q}:Set X)ᶜ := by
  classical
  intro joined
  let Y := ({p,q}:Set X)ᶜ
  have openY : IsOpen Y := ((Set.finite_singleton q).insert p).isClosed.isOpen_compl
  obtain ⟨W,U,V,wOpen,pW,uOpen,vOpen,dis,sides,pU,pV⟩ := split
  obtain ⟨A,neigh,closed,avoid⟩ := exists_mem_nhds_isClosed_subset
    (isClosed_singleton.isOpen_compl.mem_nhds (show p∈({q}:Set X)ᶜ from ne))
  let P := interior A
  have opP : IsOpen P := isOpen_interior
  have pP : p∈P := mem_interior_iff_mem_nhds.mpr neigh
  have away : q∉closure P := fun h=>avoid (closure_minimal interior_subset closed h) rfl
  obtain ⟨N,far⟩ := ns P (closure P)ᶜ opP pP isClosed_closure.isOpen_compl away
  let s := N+1
  have pos : 0<s := Nat.zero_lt_succ _
  have trap : F s '' closure P⊆P := by
    rintro _ ⟨z,h,rfl⟩; exact far s (Nat.le_succ _) z (not_not.mpr h)
  let shell := closure P \ F s '' P
  have compactShell : IsCompact shell := (isClosed_closure.sdiff ((F s).isOpenMap _ opP)).isCompact
  have within : shell⊆Y := by
    intro z hz
    have np : z≠p := by rintro rfl; exact hz.2 ⟨z,pP,fix s⟩
    have nq : z≠q := by rintro rfl; exact away hz.1
    simpa [Y] using And.intro np nq
  have further : F s '' shell⊆Y := by
    rintro _ ⟨z,hz,rfl⟩
    have np : F s z≠p := fun e=>hz.2 ((F s).injective (e.trans (fix s).symm) ▸ ⟨p,pP,fix s⟩)
    have nq : F s z≠q := fun e=>away (e ▸ subset_closure (trap ⟨z,hz.1,rfl⟩))
    simpa [Y] using And.intro np nq
  obtain ⟨u,uP,uU⟩ := mem_closure_iff.mp pU P opP pP
  have diff : u≠p := by rintro rfl; exact (Set.disjoint_left.mp (dis.closure_right uOpen) uU) pV
  obtain ⟨_,z,zB,_⟩ := shell_cover F zero add ns away s pos uP diff
  obtain ⟨L,compact,conn,contains,inside⟩ := compact_connected_hull openY ⟨⟨z,within zB⟩,joined⟩
    (compactShell.union (compactShell.image (F s).continuous)) (union_subset within further)
  let full : shell ∪ F s '' shell⊆L := contains.trans interior_subset
  have avoidsQ : q∈Lᶜ := fun h=>(inside h) (by simp)
  obtain ⟨J,late⟩ := ns W Lᶜ wOpen pW compact.isClosed.isOpen_compl avoidsQ
  let piece (n:Nat) := F ((J+n)*s) '' L
  let tail := ⋃n,piece n
  have tailSide : tail⊆U∪V := by
    rintro w ⟨_,⟨n,rfl⟩,y,hy,rfl⟩
    apply sides
    refine ⟨late _ ((Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ pos)) y (not_not.mpr hy),?_⟩
    intro eq
    have same : y=p := (F _).injective ((show F ((J+n)*s) y=p from eq).trans (fix _).symm)
    exact inside hy (by simp [same])
  have chain : IsPreconnected tail := by
    apply IsPreconnected.iUnion_of_chain (s:=piece)
    · intro n; exact conn.isPreconnected.image _ (F _).continuous.continuousOn
    · intro n
      refine ⟨F ((J+(n+1))*s) z,?_,⟨z,full (Or.inl zB),rfl⟩⟩
      refine ⟨F s z,full (Or.inr ⟨z,zB,rfl⟩),?_⟩
      rw [show (J+(n+1))*s=(J+n)*s+s by rw [←Nat.succ_add_eq_add_succ,Nat.succ_add,Nat.succ_mul]]
      exact (add ((J+n)*s) s z).symm
  have around : F (J*s) '' P \ {p} ⊆ tail := by
    rintro _ ⟨⟨y,yp,rfl⟩,other⟩
    have diff:y≠p := fun e=>other (e ▸ fix _)
    obtain ⟨n,b,member,eq⟩ := shell_cover F zero add ns away s pos yp diff
    apply mem_iUnion.mpr; refine ⟨n,b,full (Or.inl member),?_⟩
    rw [Nat.add_mul,add,eq]
  have op : IsOpen (F (J*s) '' P) := (F _).isOpenMap _ opP
  have meet : p∈F (J*s) '' P := ⟨p,pP,fix _⟩
  obtain ⟨l,lin,lu⟩ := mem_closure_iff.mp pU _ op meet
  obtain ⟨r,rin,rv⟩ := mem_closure_iff.mp pV _ op meet
  have lp:l≠p := by rintro rfl; exact (Set.disjoint_left.mp (dis.closure_right uOpen) lu) pV
  have rp:r≠p := by rintro rfl; exact (Set.disjoint_left.mp (dis.symm.closure_right vOpen) rv) pU
  have side := chain.subset_left_of_subset_union uOpen vOpen dis tailSide ⟨l,around ⟨lin,lp⟩,lu⟩
  exact Set.disjoint_left.mp dis (side (around ⟨rin,rp⟩)) rv

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.ElectricAdmissible
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {axes:Axes G J I}

/-- The two ends of one actual cyclic subgroup separate the ordinary
boundary after removal of just those two points. -/
theorem directional_cut_pair (m:Marking ev) (P:Presentation axes) (sound:SoundReps axes P)
    (big:Powers.BigPowers axes.gen) (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=GroupLaw.one})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    [Infinite G] (ends:OneEnded ev) [LocallyConnectedSpace (Boundary (wordDistance m) (1:G))] :
    ∃(c:G) (j:J) (s:Bool) (p q:Boundary (wordDistance m) (1:G)),
       let g:=axisGenerator c (axes.gen (axes.base j)) s
       p≠q ∧ Function.Injective (fun z:Int=>g^z) ∧
       Shadows m (repr p) (fun n=>g^n) ∧ Shadows m (repr q) (fun n=>g⁻¹^n) ∧ ¬IsPreconnected ({p,q}:Set _)ᶜ := by
  obtain ⟨C,hyp,p,c,j,s,inj,positive,fix,split⟩ := directional_frontier m P sound big wp law ends
  let g:=axisGenerator c (axes.gen (axes.base j)) s
  obtain ⟨q,different,negative⟩ := opposite_endpoint m C hyp p inj positive
  let X := Boundary (wordDistance m) (1:G)
  let _ : CompactSpace X := compact_boundary m C hyp
  let _ : T2Space X := hausdorff_boundary m C hyp
  let F (n:Nat) := boundaryAction m C hyp (g^n)
  have add (u v:Nat) (z:X) : F (u+v) z=F u (F v z) := by dsimp only [F]; rw [pow_add,map_mul]; rfl
  have zero (z:X) : F 0 z=z := by simp [F]
  have fixed (n:Nat) : F n p=p := by
    induction n with
    | zero => exact zero _
    | succ n ih => rw [add n 1,show F 1 p=p by simpa [F] using fix,ih]
  refine ⟨c,j,s,p,q,different.symm,inj,positive,negative,?_⟩
  exact pole_pair_disconnected F different.symm zero add fixed
    (fun U V ou up ov vq=>north_south m C hyp p q inj positive negative U V ou up ov vq) split

theorem marked_cut_pair (m:Marking ev) (P:Presentation axes) (sound:SoundReps axes P)
    (big:Powers.BigPowers axes.gen) (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=GroupLaw.one})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    [Infinite G] (ends:OneEnded ev) [LocallyConnectedSpace (Boundary (wordDistance m) (1:G))] :
    ∃(g:G) (p q:Boundary (wordDistance m) (1:G)),p≠q ∧ Function.Injective (fun z:Int=>g^z) ∧
       Shadows m (repr p) (fun n=>g^n) ∧ Shadows m (repr q) (fun n=>g⁻¹^n) ∧ ¬IsPreconnected ({p,q}:Set _)ᶜ := by
  obtain ⟨c,j,s,p,q,ne,inj,pos,neg,cut⟩:=directional_cut_pair m P sound big wp law ends
  exact ⟨axisGenerator c (axes.gen (axes.base j)) s,p,q,ne,inj,pos,neg,cut⟩

#print axioms directional_cut_pair
#print axioms marked_cut_pair
#print axioms pole_pair_disconnected
end WellNestedWordProblem.Geometry.RayBoundary
