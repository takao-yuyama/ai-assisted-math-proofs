import WellNestedWordProblem.RelativeSurfaceMaps.BoundaryRotation

namespace WellNestedWordProblem.RelativeSurfaceMaps.OpenSeam
open WellNestedWordProblem.SurfaceGraph.Seam WellNestedWordProblem.RelativeSurfaceMaps.Rotation
variable {C J:Type} [Finite J] (site:J→C) (onto:Function.Surjective site)
variable (marked:C→Prop)

noncomputable def anchor (c:C):J:=(first site onto c).val

theorem site_anchor (c:C):site (anchor site onto c)=c:=(first site onto c).property

def Reserved (j:J):Prop:=marked (site j) ∧ j=anchor site onto (site j)

abbrev Weld:={j:J // ¬Reserved site onto marked j}
abbrev Mark:={c:C // marked c}

noncomputable def source:Weld site onto marked⊕Mark marked→J
  | .inl w=>w.val
  | .inr c=>anchor site onto c.val

noncomputable def sockets:Weld site onto marked⊕Mark marked≃J where
  toFun:=source site onto marked
  invFun:=by
    classical
    intro j
    exact if h:Reserved site onto marked j then .inr ⟨site j,h.1⟩ else .inl ⟨j,h⟩
  left_inv q:=by
    classical
    cases q with
    | inl w=>simp [source,w.property]
    | inr c=>
      have h:Reserved site onto marked (anchor site onto c.val):=by
        unfold Reserved; rw [site_anchor site onto c.val]; exact ⟨c.property,rfl⟩
      simp [source,h,site_anchor]
  right_inv j:=by
    classical
    split_ifs with h
    · exact h.2.symm
    · rfl

noncomputable def next:Equiv.Perm J:=
  (Equiv.sigmaFiberEquiv site).symm.trans
    ((Equiv.sigmaCongrRight (turn site)).trans (Equiv.sigmaFiberEquiv site))

theorem site_next (j:J):site (next site j)=site j:=(turn site (site j) ⟨j,rfl⟩).property

theorem weld_moves (branch:∀c,¬marked c→Nontrivial (Fiber site c))
    (w:Weld site onto marked):next site w.val≠w.val:=by
  classical
  let p:Fiber site (site w.val):=⟨w.val,rfl⟩
  intro eq
  have fixp:turn site (site w.val) p=p:=Subtype.ext eq
  by_cases h:marked (site w.val)
  · apply changes site onto (site w.val) p _ fixp
    exact fun same=>w.property ⟨h,congrArg Subtype.val same⟩
  · let _:=branch _ h
    exact moves site _ p fixp

/-- On the two oriented copies of all the surfaces, this equivalence
identifies both ends of every gluing and the two circles left exposed at
each marked cylinder. -/
noncomputable def attach (sign:J→Bool):(Weld site onto marked⊕Mark marked)×Bool≃J×Bool:=
  ((sockets site onto marked).prodCongr (Equiv.refl Bool)).trans (pairing (next site) sign)

theorem locations (sign:J→Bool) (q:Weld site onto marked⊕Mark marked) (s:Bool):
    site ((attach site onto marked sign (q,s)).1)=site (source site onto marked q):=by
  cases s
  · exact site_next site _
  · rfl

theorem glued_distinct (branch:∀c,¬marked c→Nontrivial (Fiber site c))
    (sign:J→Bool) (w:Weld site onto marked):
    (attach site onto marked sign (.inl w,false)).1≠(attach site onto marked sign (.inl w,true)).1:=
  weld_moves site onto marked branch w

theorem exposed (sign:J→Bool) (c:Mark marked) (s:Bool):
    site (attach site onto marked sign (.inr c,s)).1=c.val:=
  (locations site onto marked sign (.inr c) s).trans (site_anchor site onto c.val)

#print axioms glued_distinct
#print axioms exposed
end WellNestedWordProblem.RelativeSurfaceMaps.OpenSeam
