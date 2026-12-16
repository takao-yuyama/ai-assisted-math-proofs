import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinChamberSeparation

/-! The parity of a developed site is the actual parity of its
path in the double-dot covering model. It is constant in each
cut component on every selected coordinate. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.CutLocal
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section
variable {L V:Type} {E:L→L→Prop} [Finite V] (X:Local E V) (o:V)

def sheet (v:sites X o):Mask X:=(DoubleDot.lift X (reaches X o v) 0).choose
theorem lifted (v:sites X o):Path (cover X) (o,0) (v.val) (proj X o v,sheet X o v):=(DoubleDot.lift X (reaches X o v) 0).choose_spec

theorem between_sheet (x y:sites X o):Path (cover X) (proj X o x,sheet X o x) (x.val⁻¹*y.val) (proj X o y,sheet X o y):=
  (lifted X o x).reverse.append (lifted X o y)

variable [Finite L]

theorem constant_sheet (C:Set (Hyperplane X)) {x y:sites X o} (path:same X C o x y):
    ∀h∈C,sheet X o x h=sheet X o y h:=by
  classical
  have avoids {u v:V} {g:Artin E} (p:Path (cut X C) u g v) (s:Mask X):
      ∃t,Path (cover X) (u,s) g (v,t) ∧ ∀h∈C,s h=t h:=by
    induction p with
    | nil=>exact ⟨s,.nil _,fun _ _=>rfl⟩
    | plus a w e ih=>
      obtain ⟨t,q,agree⟩:=ih
      obtain ⟨e,ne⟩:=e
      let h:=wall X a e
      refine ⟨t+unit X h,q.plus a ⟨e,rfl⟩,?_⟩
      intro j hj
      have diff:j≠h:=fun eq=>ne (show h∈C from eq ▸ hj)
      simpa [unit,diff] using agree j hj
    | minus a w e ih=>
      obtain ⟨t,q,agree⟩:=ih
      obtain ⟨e,ne⟩:=e
      let h:=wall X a e
      refine ⟨t+unit X h,q.minus a ⟨e,(toggle_inverse X).mp rfl⟩,?_⟩
      intro j hj
      have diff:j≠h:=fun eq=>ne (show h∈C from eq ▸ hj)
      simpa [unit,diff] using agree j hj
  obtain ⟨t,route,fix⟩:=avoids path (sheet X o x)
  have eq:(proj X o y,t)=(proj X o y,sheet X o y):=(actionHom (cover X) _).injective
    ((path_action _ route).trans (path_action _ (between_sheet X o x y)).symm)
  simpa only [show t=sheet X o y from congrArg Prod.snd eq] using fix

def relation (C:Set (Hyperplane X)):Setoid (sites X o) where
  r:=same X C o
  iseqv:=⟨same_refl X C o,fun h=>same_symm X C o h,fun h k=>same_trans X C o h k⟩

abbrev Component (C:Set (Hyperplane X)):=Quotient (relation X o C)
def label (C:Set (Hyperplane X)) (v:sites X o):Component X o C:=Quotient.mk _ v
def block (C:Set (Hyperplane X)) (k:Component X o C):Set (sites X o):={v|label X o C v=k}
def live (C:Set (Hyperplane X)) (t:Mask X):= {k:Component X o C//∃v∈block X o C k,∀h∈C,sheet X o v h=t h}

theorem in_phase (C:Set (Hyperplane X)) (t:Mask X) (k:live X o C t) {v:sites X o} (in_:v∈block X o C k.val):
    ∀h∈C,sheet X o v h=t h:=by
  obtain ⟨w,hw,ok⟩:=k.property
  have eq:label X o C v=label X o C w:=in_.trans hw.symm
  have same_:same X C o v w:=Quotient.exact eq
  exact fun h hc=>(constant_sheet X o C same_ h hc).trans (ok h hc)

omit [Finite L] in
theorem block_convex (C:Set (Hyperplane X)) (k:Component X o C) {x y:sites X o} (hx:x∈block X o C k) (hy:y∈block X o C k)
    (z:sites X o) (bt:ArtinHull.interval E x.val z.val y.val):z∈block X o C k:=by
  have s:same X C o x y:=Quotient.exact (hx.trans hy.symm)
  obtain ⟨u,eq,p⟩:=conv_component X C o (x:=x) ⟨x,rfl,same_refl X C o x⟩ ⟨y,rfl,s⟩ z.val bt
  have sameSite:u=z:=Subtype.ext eq
  exact (show label X o C z=label X o C x from (Quotient.sound (sameSite ▸ p)).symm).trans hx

variable [Fintype L]
theorem all_chambers (ir:∀a,¬E a a) (R:Nat):
    ∃N:FiniteIndexNormalSubgroup (Artin E),
      let Y:=ArtinWall.finiteCover X (QuotientGroup.mk' N.toSubgroup)
      let b:V×(Artin E⧸N.toSubgroup):=(o,1)
      ∀(C:Set (Hyperplane Y)) (t:Mask Y) (k j:live Y b C t),k≠j→
      ∀x∈block Y b C k.val,∀y∈block Y b C j.val,R<dist E x.val y.val:=by
  obtain ⟨N,h⟩:=separated_components X o ir R
  refine ⟨N,?_⟩
  dsimp only
  intro C t k j ne x hx y hy
  by_contra! close
  have conn:=h C x y _ _ (between_sheet _ _ x y)
    (fun a ha=>(in_phase _ _ C t k hx a ha).trans (in_phase _ _ C t j hy a ha).symm) close
  have eq:label _ _ C x=label _ _ C y:=Quotient.sound conn
  exact ne (Subtype.ext ((hx.symm.trans eq).trans hy))

#print axioms all_chambers
end
end WellNestedWordProblem.MalnormalSpecialQuotients.CutLocal
