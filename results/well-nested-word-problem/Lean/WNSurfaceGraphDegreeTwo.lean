import WNSurfaceGraphRibbonFlags
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.SetTheory.Cardinal.NatCard
namespace WellNestedWordProblem.SurfaceGraph.Ribbon
variable {E T D:Type} [Finite T] [Finite D]

abbrev GermFiber (endpt:T×Bool→D) (d:D) := {p:T×Bool // endpt p=d}

/-- A finite incidence graph which is two-regular at its germs admits
an orientation, even with loops and parallel turns. -/
theorem orient_regular (endpt:T×Bool→D) (two:∀d,Nat.card (GermFiber endpt d)=2) :
    ∃choice:T→Bool,Function.Bijective (fun t=>endpt (t,choice t)) ∧
      Function.Bijective (fun t=>endpt (t,!(choice t))) := by
  classical
  let _:=Fintype.ofFinite T
  let _:=Fintype.ofFinite D
  have label (d:D) : Nonempty (GermFiber endpt d≃Bool) := Finite.card_eq.mp (by simpa using two d)
  let k (d:D):GermFiber endpt d≃Bool:=(label d).some
  let coding:(T×Bool)≃D×Bool:= (Equiv.sigmaFiberEquiv endpt).symm.trans
    ((Equiv.sigmaCongrRight k).trans (Equiv.sigmaEquivProd _ _))
  have head (p:T×Bool) : (coding p).1=endpt p := rfl
  have sizes : Fintype.card T=Fintype.card D := by
    have h:=Fintype.card_congr coding; simp [Fintype.card_prod] at h; omega
  let choices (t:T) : Finset D:=Finset.univ.image (fun b:Bool=>endpt (t,b))
  have hall (s:Finset T) : s.card≤(s.biUnion choices).card := by
    let cell:=s.biUnion choices
    let embed (x:s×Bool) : cell×Bool :=
      (⟨(coding (x.1.val,x.2)).1,Finset.mem_biUnion.mpr ⟨x.1.val,x.1.property,Finset.mem_image.mpr ⟨x.2,Finset.mem_univ _,rfl⟩⟩⟩,
       (coding (x.1.val,x.2)).2)
    have inj:Function.Injective embed := by
      intro x y h
      have eq:coding (x.1.val,x.2)=coding (y.1.val,y.2) := Prod.ext (congrArg (fun q:cell×Bool=>q.1.val) h) (congrArg (fun a:cell×Bool=>a.2) h)
      have p:=coding.injective eq; exact Prod.ext (Subtype.ext (congrArg Prod.fst p)) (congrArg (fun a:T×Bool=>a.2) p)
    have le:=Fintype.card_le_of_injective embed inj
    change s.card≤cell.card
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at le; omega
  obtain ⟨f,injective,used⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  have hit (t:T) : ∃b,endpt (t,b)=f t := by obtain ⟨b,_,h⟩:=Finset.mem_image.mp (used t); exact ⟨b,h⟩
  choose pick agree using hit
  have also:Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨injective,sizes⟩
  have first:Function.Bijective (fun t=>endpt (t,pick t)) := funext agree ▸ also
  refine ⟨pick,first,(Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,sizes⟩⟩
  intro d
  obtain ⟨t,ht⟩:=first.surjective d
  let old:GermFiber endpt d:=⟨(t,pick t),ht⟩
  let other: GermFiber endpt d := (k d).symm (!(k d old))
  have distinct:other≠old := by
    intro eq
    have z:=congrArg (k d) eq
    change (k d) ((k d).symm (!(k d old)))=_ at z
    rw [Equiv.apply_symm_apply] at z; cases b:k d old <;> simp [b] at z
  obtain ⟨⟨r,b⟩,h⟩:=other
  by_cases selected:b=pick r
  · have eq:r=t:=first.injective (by simpa [selected] using h.trans ht.symm)
    exact (distinct (Subtype.ext (Prod.ext eq (selected.trans (congrArg pick eq))))).elim
  · have neg:b=!(pick r) := by cases b <;> cases z:pick r <;> simp_all
    exact ⟨r,by change endpt (r,!(pick r))=d; rw [←neg]; exact h⟩

noncomputable def degreeTwo [Finite E] (C:Turns T E)
    (two:∀d:Darts E,Nat.card (GermFiber (fun p:T×Bool=>C.dart p.1 p.2) d)=2) : OrientedLinks C := by
  let data:=orient_regular (fun p:T×Bool=>C.dart p.1 p.2) two
  exact ⟨data.choose,data.choose_spec.1,data.choose_spec.2⟩

#print axioms orient_regular
end WellNestedWordProblem.SurfaceGraph.Ribbon
