import WellNestedWordProblem.MalnormalSpecialQuotients.CompletionConvexPreimages
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinMetricSquares
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinConvexSquareIntegration
import WellNestedWordProblem.CubicalGeometry.MarkedCutPotential

/-! Pulling a convex carrier back by canonical retraction yields
a square-compatible cut about each chosen component. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.CubicalGeometry.SquarePaths
noncomputable section

variable {L V : Type} [Finite V] [Fintype L] {E : L→L→Prop}
variable (X : Local E V) (p : V×Artin E) (D : Set (Artin E))
variable (ir : ∀ a, ¬E a a) (cv : ArtinHull.Convex D)

abbrev landsIn (g : Artin E) : Prop := (travel X g p).2∈D

include ir cv in
theorem completion_preimage_contains_opposite_corner (a b : L) (s t : Bool) (comm : E a b)
    {x y z w : Artin E}
    (xy : y=x*letter E (a,s)) (xz : z=x*letter E (b,t)) (yw : w=y*letter E (b,t))
    (hy : landsIn X p D y) (hz : landsIn X p D z) : landsIn X p D w := by
  have interval := completion_track_corner X ir p x a b s t comm
  rw [←xy,←xz,←yw] at interval
  exact cv _ hy _ hz _ interval

omit [Fintype L] in
private theorem reverse_read {g h : Artin E} (a : L) (s : Bool) (r : h=g*letter E (a,s)) :
    g=h*letter E (a,!s) := by
  rw [r,signed_inv,mul_inv_cancel_right]

include ir cv in
theorem completion_preimage_square_diagonals (symm : ∀ a b, E a b → E b a)
    {a b c d : Artin E} (ab : Step E a b) (bd : Step E b d) (ac : Step E a c) (cd : Step E c d)
    (ne : a≠d) (mid : b≠c) :
    (landsIn X p D a → landsIn X p D d → landsIn X p D b ∧ landsIn X p D c) ∧
    (landsIn X p D b → landsIn X p D c → landsIn X p D a ∧ landsIn X p D d) := by
  obtain ⟨⟨j,s⟩,⟨k,t⟩,link,jb,kc,bd',cd'⟩ := metric_square_letters E ab bd ac cd ne mid
  have comm : E j k := link.elim id (symm _ _)
  have flip : E k j := symm _ _ comm
  have ab' := reverse_read j s jb
  have ac' := reverse_read k t kc
  have db' := reverse_read k t bd'
  have dc' := reverse_read j s cd'
  constructor
  · intro aIn dIn
    exact ⟨completion_preimage_contains_opposite_corner X p D ir cv k j (!t) s flip ac' cd' jb aIn dIn,
      completion_preimage_contains_opposite_corner X p D ir cv j k (!s) t comm ab' bd' kc aIn dIn⟩
  · intro bIn cIn
    exact ⟨completion_preimage_contains_opposite_corner X p D ir cv k j (!t) (!s) flip db' dc' ab' bIn cIn,
      completion_preimage_contains_opposite_corner X p D ir cv j k s t comm jb kc bd' bIn cIn⟩

private theorem exists_tracks_above_step {ir : ∀ a, ¬E a a} {cv : ArtinHull.Convex D}
    {x y : TrackPreimage X p D} (edge : Step E x.val y.val) :
    ∃ c, Path (trackPreimageLocal X p D ir cv) x c y := by
  obtain ⟨⟨a,s⟩,step⟩ := edge
  cases s
  · exact ⟨_,Path.backward a (reverse_read a false step)⟩
  · exact ⟨_,Path.forward a step⟩

theorem track_component_stable_along_inside_edge (r : TrackPreimage X p D)
    {x y : Artin E} (e : Step E x y) (xIn : landsIn X p D x) (yIn : landsIn X p D y) :
    x∈trackComponent X p D ir cv r ↔ y∈trackComponent X p D ir cv r := by
  constructor
  · rintro ⟨v,rfl,g,path⟩
    let w : TrackPreimage X p D := ⟨y,yIn⟩
    obtain ⟨h,more⟩ := exists_tracks_above_step X p D (x:=v) (y:=w) (ir:=ir) (cv:=cv) e
    exact ⟨w,rfl,_,path.append more⟩
  · rintro ⟨w,rfl,g,path⟩
    let v : TrackPreimage X p D := ⟨x,xIn⟩
    obtain ⟨h,more⟩ := exists_tracks_above_step X p D (x:=w) (y:=v) (ir:=ir) (cv:=cv) (step_symm E e)
    exact ⟨v,rfl,_,path.append more⟩

theorem completion_component_cut_charge {A : Type} [Group A] (symm : ∀ a b, E a b → E b a)
    (r : TrackPreimage X p D) (S : Set (Artin E)) (cvS : ArtinHull.Convex S) (root : S)
    (side : S→A)
    (agrees : ∀ {x y : S}, Step E x.val y.val → ¬landsIn X p D x.val → ¬landsIn X p D y.val → side x=side y) :
    Closed (ArtinHull.convexGrading S cvS root)
      (cutCharge (fun v : S => landsIn X p D v.val) (fun v => v.val∈trackComponent X p D ir cv r) side) := by
  apply marked_cut_charge_closed
  · rintro _ ⟨v,eq,_,_⟩
    exact eq ▸ v.property
  · exact fun {x y} e hx hy => track_component_stable_along_inside_edge X p D ir cv r e hx hy
  · exact fun {x y} e hx hy => agrees e hx hy
  · intro a b c d ab bd ac cd ne ne'
    exact completion_preimage_square_diagonals X p D ir cv symm ab bd ac cd
      (fun h => ne' (Subtype.ext h)) (fun h => ne (Subtype.ext h))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.completion_component_cut_charge
