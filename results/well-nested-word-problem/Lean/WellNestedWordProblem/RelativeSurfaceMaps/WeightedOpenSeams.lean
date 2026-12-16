import WellNestedWordProblem.RelativeSurfaceMaps.OpenSeams
import WellNestedWordProblem.RelativeSurfaceMaps.PartialDevelopment
namespace WellNestedWordProblem.RelativeSurfaceMaps.OpenSeam.Weighted
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Seam WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.RelativeSurfaceMaps.Rotation
variable {P C A:Type} [Finite P] [Finite A] (site:P→C) (onto:Function.Surjective site)
variable (marked:C→Prop) (tag:A→P)
variable (balanced:∀p q:P,site p=site q→Nat.card (Fiber tag p)=Nat.card (Fiber tag q))
noncomputable def liftTurn:Equiv.Perm A:=by
  classical
  let shift:=next site
  let moved (p:P):Fiber tag p≃Fiber tag (shift p):=Classical.choice (Finite.card_eq.mp
    (balanced _ _ (site_next site p).symm))
  let e:=Equiv.sigmaFiberEquiv tag
  exact e.symm.trans ((Equiv.sigmaCongr shift moved).trans e)

theorem rotates (x:A):tag (liftTurn site tag balanced x)=next site (tag x):=
  ((Equiv.sigmaCongr (next site) (fun p=>Classical.choice (Finite.card_eq.mp (balanced p _ (site_next site p).symm))))
    ((Equiv.sigmaFiberEquiv tag).symm x)).2.property

abbrev Weld:={x:A // ¬Reserved site onto marked (tag x)}
abbrev Open:={x:A // Reserved site onto marked (tag x)}

noncomputable def split:Weld site onto marked tag ×Bool⊕Open site onto marked tag ×Bool≃A×Bool:=by
  classical
  let f:Weld site onto marked tag⊕Open site onto marked tag≃A:=(Equiv.sumComm ..).trans (Equiv.sumCompl (fun x=>Reserved site onto marked (tag x)))
  exact (Equiv.sumProdDistrib _ _ _).symm.trans (f.prodCongr (Equiv.refl _))

noncomputable def pattern (s:A→Bool):Weld site onto marked tag×Bool⊕Open site onto marked tag×Bool≃A×Bool:=
  (split site onto marked tag).trans (pairing (liftTurn site tag balanced) s)

theorem true_side (s:A→Bool) (e:Weld site onto marked tag):
    pattern site onto marked tag balanced s (.inl (e,true))=(e.val,s e.val):=rfl

theorem false_side (s:A→Bool) (e:Weld site onto marked tag):
    pattern site onto marked tag balanced s (.inl (e,false))=
      (liftTurn site tag balanced e.val,!(s (liftTurn site tag balanced e.val))):=rfl

theorem open_site (s:A→Bool) (e:Open site onto marked tag) (b:Bool):
    site (tag (pattern site onto marked tag balanced s (.inr (e,b))).1)=site (tag e.val):=by
  cases b with
  | true=>rfl
  | false=>change site (tag (liftTurn site tag balanced e.val))=_;rw [rotates site tag balanced,site_next site]

theorem moves_tag (many:∀c,¬marked c→Nontrivial (Fiber site c)) (e:Weld site onto marked tag):
    tag (liftTurn site tag balanced e.val)≠tag e.val:=by
  rw [rotates site tag balanced]; exact weld_moves site onto marked many ⟨tag e.val,e.property⟩

variable {I H U:Type} {X J:I→Type} {t:MullerSchupp.GroupTree.Rooted U} [Group H]
attribute [local instance] WNPlane.projectInstance
variable {g:MullerSchupp.GroupTree.Action H U t} (B:BoundarySystem g X J C)
variable [Finite ((i:I)×J i)] (ports:((i:I)×J i)→P)
variable (balance:∀p q:P,site p=site q→Nat.card (Fiber ports p)=Nat.card (Fiber ports q))
noncomputable abbrev match_:=(pattern site onto marked ports balance B.flag).trans (pieces (J:=J))

theorem welding (many:∀c,¬marked c→Nontrivial (Fiber site c)) (location:∀z,B.land z=site (ports z))
    (separated:∀i j,B.land i=B.land j→ports i≠ports j→B.approach i≠B.approach j):
    Partial.Welding B.double (match_ site onto marked B ports balance):=by
  constructor
  · intro e
    change B.land (liftTurn site ports balance e.val)=B.land e.val
    rw [location,location,rotates site ports balance,site_next site]
  · intro e b
    cases b
    · change ((!(B.flag (liftTurn site ports balance e.val)))==B.flag (liftTurn site ports balance e.val))=false
      cases B.flag (liftTurn site ports balance e.val) <;>rfl
    · change (B.flag e.val==B.flag e.val)=true;simp
  · intro e
    change B.approach e.val≠B.approach (liftTurn site ports balance e.val)
    apply separated
    · rw [location,location,rotates site ports balance,site_next site]
    · exact (moves_tag site onto marked ports balance many e).symm
#print axioms welding
end WellNestedWordProblem.RelativeSurfaceMaps.OpenSeam.Weighted
