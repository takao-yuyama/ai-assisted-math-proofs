import WellNestedWordProblem.MalnormalSpecialQuotients.CompletionProjectedCorners
import WellNestedWordProblem.MalnormalSpecialQuotients.CoreLabels

/-! Each connected component of the inverse image of a convex
Artin carrier under canonical retraction is convex. The inverse
image closes up the other corner of every square, so shortest
Artin representatives lift without any subdivision choices. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Development
noncomputable section

variable {L V : Type} [Finite V] [Fintype L] {E : L→L→Prop}
variable (X : Local E V) (p : V×Artin E) (D : Set (Artin E))

abbrev TrackPreimage := {g : Artin E // (travel X g p).2∈D}

def trackEdge (s : Bool) (a : L) (x y : TrackPreimage X p D) : Prop :=
  y.val=x.val*letter E (a,s)

omit [Fintype L] in
theorem track_edge_reverse (a : L) : trackEdge X p D false a=Function.swap (trackEdge X p D true a) := by
  funext x y
  apply propext
  change y.val=x.val*(gen E a)⁻¹ ↔ x.val=y.val*gen E a
  exact ⟨fun h => by rw [h,inv_mul_cancel_right],fun h => by rw [h,mul_inv_cancel_right]⟩

theorem track_preimage_corner (ir : ∀ a, ¬E a a) (cv : ArtinHull.Convex D)
    (a b : L) (s t : Bool) (comm : E a b) :
    Corners (trackEdge X p D s a) (trackEdge X p D t b) := by
  rintro x y z xy xz
  change y.val=x.val*letter E (a,s) at xy
  change z.val=x.val*letter E (b,t) at xz
  have together : (travel X (x.val*letter E (a,s)*letter E (b,t)) p).2∈D :=
    cv _ (xy ▸ y.property) _ (xz ▸ z.property) _ (completion_track_corner X ir p x.val a b s t comm)
  refine ⟨⟨x.val*letter E (a,s)*letter E (b,t),together⟩,?_,?_⟩
  · change x.val*letter E (a,s)*letter E (b,t)=y.val*letter E (b,t)
    rw [xy]
  · change x.val*letter E (a,s)*letter E (b,t)=z.val*letter E (a,s)
    rw [xz,mul_assoc,mul_assoc,(commutes E a s t b (.inl comm)).eq]

def trackPreimageLocal (ir : ∀ a, ¬E a a) (cv : ArtinHull.Convex D) :
    Local E (TrackPreimage X p D) where
  edge := trackEdge X p D true
  injective_edges _ :=
    ⟨fun h k => Subtype.ext (h.trans k.symm),fun h k => Subtype.ext (mul_right_cancel (h.symm.trans k))⟩
  corners a b comm :=
    ⟨track_preimage_corner X p D ir cv a b true true comm,
      track_edge_reverse X p D a ▸ track_preimage_corner X p D ir cv a b false true comm,
      track_edge_reverse X p D b ▸ track_preimage_corner X p D ir cv a b true false comm,
      track_edge_reverse X p D b ▸ track_edge_reverse X p D a ▸ track_preimage_corner X p D ir cv a b false false comm⟩

variable (ir : ∀ a, ¬E a a) (cv : ArtinHull.Convex D)

def trackComponent (r : TrackPreimage X p D) : Set (Artin E) :=
  {g | ∃ v : TrackPreimage X p D, v.val=g ∧ ∃ h, Path (trackPreimageLocal X p D ir cv) r h v}

theorem track_component_convex (r : TrackPreimage X p D) :
    ArtinHull.Convex (trackComponent X p D ir cv r) := by
  let Z := trackPreimageLocal X p D ir cv
  have value {x y : TrackPreimage X p D} {g : Artin E} (path : Path Z x g y) :
      y.val=x.val*g := path_develop Z Subtype.val (fun _ {_ _} e => e) path
  rintro _ ⟨x,rfl,g,hg⟩ _ ⟨y,rfl,h,hh⟩ z distEq
  have basePath : Path Z x (g⁻¹*h) y := hg.reverse.append hh
  have native : g⁻¹*h=x.val⁻¹*y.val := by rw [value basePath,inv_mul_cancel_left]
  obtain ⟨u,readU,minU,lenU⟩ := geodesic_word E x.val z
  obtain ⟨v,readV,minV,lenV⟩ := geodesic_word E z y.val
  have comp : eval E (u++v)=g⁻¹*h := by
    rw [app_eval,readU,readV,native]
    group
  have len : (u++v).length=size E (g⁻¹*h) := by
    rw [List.length_append,lenU,lenV,native]
    exact distEq
  have shortest : Minimal E (u++v) := by
    intro w ew
    rw [len,←comp,←ew]
    exact size_le E w
  obtain ⟨w,reads,start⟩ := spell Z basePath
  obtain ⟨m,path,_⟩ := reads_split Z u v (any_shortest Z start shortest (comp.trans reads.symm))
  have eq := value (path_of_reads Z path)
  rw [readU,mul_inv_cancel_left] at eq
  exact ⟨m,eq,_,hg.append (path_of_reads Z path)⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.track_component_convex
