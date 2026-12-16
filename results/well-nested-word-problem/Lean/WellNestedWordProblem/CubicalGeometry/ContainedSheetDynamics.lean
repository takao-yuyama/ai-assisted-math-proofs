import WellNestedWordProblem.CubicalGeometry.AmbientChamberPartition
import WellNestedWordProblem.MalnormalSpecialQuotients.TreeCoverAction

/-! The chamber tree action is cocompact when every lift has
at most one fresh edge. A bit constant on old chambers and
changed on new edges rules out edge inversions. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

open SimpleGraph Relation WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
noncomputable section

variable {V U : Type}
local notation "X" => (V×U)

theorem sheet_region_of_member (r : X→X→Prop) (inverse : ∀ {x y},r x y → r y x)
    (c : SheetRegions r) {x : X} (member : x∈c.val) :
    sheetRegion r x=c := by
  obtain ⟨o,read⟩ := c.property
  have path : ReflTransGen r o x := by
    change x∈reachedSites r o
    rwa [read]
  exact Subtype.ext ((reached_sites_eq_of_reach r (fun {_ _}=>inverse) path).symm.trans read)

theorem contained_edge_is_fresh {r next fresh : X→X→Prop}
    (inverse : ∀ {x y},r x y → r y x)
    (sym : ∀ {x y},next x y → next y x)
    (split : ∀ {x y},next x y → r x y ∨ fresh x y)
    {S : Set X} {a b : ContainedSheetRegions r S}
    (edge : (containedSheetGraph r next (fun {_ _}=>sym) S).Adj a b) :
    ∃ x∈a.val.val,∃ y∈b.val.val,fresh x y := by
  obtain ⟨ne,x,hx,y,hy,link⟩ := edge
  rcases split link with old|new
  · have e := reached_sites_eq_of_reach r (fun {_ _}=>inverse) (ReflTransGen.single old)
    have same : a.val.val=b.val.val :=
      (congrArg (fun c=>c.val) (sheet_region_of_member r (fun {_ _}=>inverse) a.val hx)).symm.trans
        (e.trans (congrArg (fun c=>c.val) (sheet_region_of_member r (fun {_ _}=>inverse) b.val hy)))
    exact (ne (Subtype.ext (Subtype.ext same))).elim
  · exact ⟨x,hx,y,hy,new⟩

theorem contained_chamber_without_inversions {A : Type} [Group A] [MulAction A (V×U)]
    {r next fresh : X→X→Prop}
    (inverse : ∀ {x y},r x y → r y x) (sym : ∀ {x y},next x y → next y x)
    (split : ∀ {x y},next x y → r x y ∨ fresh x y)
    (moves : ∀ (g : A) {x y},r x y → r (g • x) (g • y))
    (bit : X→Bool) (invariant : ∀ (g : A) x,bit (g • x)=bit x)
    (same : ∀ {x y},r x y → bit x=bit y)
    (flip : ∀ {x y},fresh x y → bit x≠bit y) (S : Set X) :
    letI := containedSheetRegionAction r (fun g {_ _}=>moves g) S
    WithoutInversions (MulAction.stabilizer A S) (containedSheetGraph r next (fun {_ _}=>sym) S) := by
  let _ := containedSheetRegionAction r (fun g {_ _}=>moves g) S
  intro g a b adj sends _
  obtain ⟨x,hx,y,hy,edge⟩ := contained_edge_is_fresh (fun {_ _}=>inverse) (fun {_ _}=>sym) (fun {_ _}=>split) adj
  have acted : g.val • x∈(g • a).val.val := Set.smul_mem_smul_set hx
  have other : g.val • x∈b.val.val := sends ▸ acted
  have path : ReflTransGen r (g.val • x) y := by
    have eq := congrArg (fun c=>c.val) (sheet_region_of_member r (fun {_ _}=>inverse) b.val other)
    change y∈reachedSites r (g.val • x)
    rw [show reachedSites r (g.val • x)=b.val.val from eq]
    exact hy
  have bit_ {x y : X} (w : ReflTransGen r x y) : bit x=bit y := by
    induction w with
    | refl => rfl
    | tail _ e ih => exact ih.trans (same e)
  exact (flip edge) ((invariant g.val x).symm.trans (bit_ path))

theorem contained_chamber_action_cocompact {A : Type} [Group A] [MulAction A (V×U)]
    {r next fresh : X→X→Prop}
    (inverse : ∀ {x y},r x y → r y x) (sym : ∀ {x y},next x y → next y x)
    (sub : ∀ {x y},r x y → next x y) (split : ∀ {x y},next x y → r x y ∨ fresh x y)
    (oldMoves : ∀ (g : A) {x y},r x y → r (g • x) (g • y))
    (newMoves : ∀ (g : A) {x y},next x y → next (g • x) (g • y))
    (freshMoves : ∀ (g : A) {x y},fresh x y → fresh (g • x) (g • y))
    (unique : ∀ {x y z},fresh x y → fresh x z → y=z)
    (bank : HasOrbitBank (⊤ : Subgroup A) (Set.univ : Set X)) (o : X) :
    let S := reachedSites next o
    letI := containedSheetRegionAction r (fun g {_ _}=>oldMoves g) S
    Cocompact (A:=MulAction.stabilizer A S) (containedSheetGraph r next (fun {_ _}=>sym) S) := by
  classical
  intro S
  let C := MulAction.stabilizer A S
  let _ := containedSheetRegionAction r (fun g {_ _}=>oldMoves g) S
  let R := ContainedSheetRegions r S
  let T := containedSheetGraph r next (fun {_ _}=>sym) S
  have lift {x y : X} (path : ReflTransGen r x y) : ReflTransGen next x y := by
    induction path with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (sub e)
  let loc (x : S) : R := ⟨sheetRegion r x.val,fun y h=>
    (show ReflTransGen next o x.val from x.property).trans (lift h)⟩
  have localBank := reached_sites_has_stabilizer_orbit_bank next bank (fun g {_ _}=>newMoves g)
    (fun {_ _}=>sym) o
  obtain ⟨I,finite,rep,complete⟩ := localBank
  let _ : Finite I := finite
  let _ := Fintype.ofFinite I
  have atO (i : I) : rep i∈S := by
    change rep i∈reachedSites next o
    rw [←complete]
    exact ⟨i,(1:C),one_smul A (rep i)⟩
  let repR (i : I) : R := loc ⟨rep i,atO i⟩
  have landed (a : R) (x : X) (hx : x∈a.val.val) (i : I) (g : C) (hit : g.val • rep i=x) :
      g⁻¹ • a=repR i := by
    apply Subtype.ext
    apply Subtype.ext
    change g.val⁻¹ • a.val.val=reachedSites r (rep i)
    have atRep : sheetRegion r x=a.val := sheet_region_of_member r (fun {_ _}=>inverse) a.val hx
    have read : reachedSites r x=a.val.val := congrArg (fun z=>z.val) atRep
    have move := reached_sites_move r (fun g {_ _}=>oldMoves g) g.val⁻¹ x
    rw [read,←hit,inv_smul_smul] at move
    exact move.symm
  have atHit (a : R) (x : X) (atA : x∈a.val.val) : ∃ i,∃ g : C,g.val • rep i=x := by
    have hx : x∈reachedSites next o := a.property atA
    change x∈orbitBank (MulAction.stabilizer A (reachedSites next o)) rep
    rwa [complete]
  refine ⟨⟨Finset.univ.image repR,?_⟩,?_⟩
  · intro a
    obtain ⟨x,reads⟩ := a.val.property
    have hx : x∈a.val.val := reads ▸ (show x∈reachedSites r x from ReflTransGen.refl)
    obtain ⟨i,g,hit⟩ := atHit a x hx
    exact ⟨g⁻¹,Finset.mem_image.mpr ⟨i,Finset.mem_univ _, (landed a x hx i g hit).symm⟩⟩
  · let oR : R := loc ⟨o,ReflTransGen.refl⟩
    let pairs (i : I) : R×R := if h : ∃ y : S,fresh (rep i) y.val then
      (repR i,loc h.choose) else (oR,oR)
    refine ⟨Finset.univ.image pairs,?_⟩
    intro a b edge
    obtain ⟨x,hx,y,hy,joins⟩ :=
      contained_edge_is_fresh (fun {_ _}=>inverse) (fun {_ _}=>sym) (fun {_ _}=>split) edge
    obtain ⟨i,g,atX⟩ := atHit a x hx
    have v : g.val⁻¹ • x=rep i := by rw [←atX,inv_smul_smul]
    have stays : g.val⁻¹ • y∈S := by
      have found : g.val⁻¹ • y∈g.val⁻¹ • S := Set.smul_mem_smul_set (b.property hy)
      rw [show g.val⁻¹ • S=S from (g⁻¹ : C).property] at found
      exact found
    let y' : S := ⟨g.val⁻¹ • y,stays⟩
    have crossing : fresh (rep i) y'.val := by
      have after := freshMoves g.val⁻¹ joins
      rwa [v] at after
    have there : ∃ y : S,fresh (rep i) y.val := ⟨y',crossing⟩
    have pairRead : pairs i=(repR i,loc y') := by
      change (if h : ∃ y : S,fresh (rep i) y.val then (repR i,loc h.choose) else (oR,oR))=_
      rw [dite_eq_left there,show there.choose=y' from Subtype.ext (unique there.choose_spec crossing)]
    refine ⟨g⁻¹,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩⟩
    rw [pairRead,landed a x hx i g atX]
    refine congrArg (fun c : R=>(repR i,c)) ?_
    apply Subtype.ext
    apply Subtype.ext
    have refB : reachedSites r y=b.val.val :=
      congrArg (fun c=>c.val) (sheet_region_of_member r (fun {_ _}=>inverse) b.val hy)
    change reachedSites r (g.val⁻¹ • y)=g.val⁻¹ • b.val.val
    rw [reached_sites_move r (fun g {_ _}=>oldMoves g),refB]

end
end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.contained_chamber_without_inversions
#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.contained_chamber_action_cocompact
