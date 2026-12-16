import WellNestedWordProblem.MalnormalSpecialQuotients.SignedPreferredTangentChart
import WellNestedWordProblem.MalnormalSpecialQuotients.PairedPathReadings
import WellNestedWordProblem.MalnormalSpecialQuotients.PreferredCarrierCoordinateCharts

/-! The same developed carrier path gives a word in each preferred
boundary. Its two readings have the actual endpoint displacements
and agree after sending the signs and the wall labels into one group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {L M U V Z : Type} [Finite U] [Finite V] [Group Z]
variable {E : L → L → Prop} {F : M → M → Prop}
variable {X : Local E U} {Y : Local F V} {o : U} {p : V}
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTDevelopedSignedBoundaryReadings : MulAction (loops X o) (sites X o) := Development.deck X o
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTDevelopedSignedBoundaryReadings_1 : MulAction (loops Y p) (sites Y p) := Development.deck Y p
variable {K : Subgroup (Artin E)} {J : Subgroup (Artin F)}
variable {S : Set (sites X o)} {T : Set (sites Y p)}
variable {P : PreferredBasedCarrierModel X o K S} {Q : PreferredBasedCarrierModel Y p J T}
variable {rootX : baseSite X o∈S} {rootY : baseSite Y p∈T}
variable (C : PreferredCarrierCoordinates X o P rootX) (D : PreferredCarrierCoordinates Y p Q rootY)
variable (φ : Artin (adj P.model.Y) →* Z) (ψ : Artin (adj Q.model.Y) →* Z)

theorem signed_carrier_path_reads_compatible_displacements
    (ir : ∀ a, ¬E a a) (cv : Convex (metric X o) S)
    (chart : S → T)
    (tangent : CarrierTangent X o S → CarrierTangent Y p T)
    (positive : CarrierTangent X o S → Bool)
    (origins : ∀ d,chart (tangentInitial X o d)=
      if positive d then tangentInitial Y p (tangent d) else tangentTerminal Y p (tangent d))
    (ends : ∀ d,chart (tangentTerminal X o d)=
      if positive d then tangentTerminal Y p (tangent d) else tangentInitial Y p (tangent d))
    (reads : ∀ d, φ (gen (adj P.model.Y) (preferredTangentWall P C d))=
      ψ (letter (adj Q.model.Y) (preferredTangentWall Q D (tangent d),positive d)))
    (x y : S) :
    ∃ u v, Path (refined P.model.Y) (C.site x) u (C.site y) ∧
      Path (refined Q.model.Y) (D.site (chart x)) v (D.site (chart y)) ∧
      labelHom P.model.Y u=x.val.val⁻¹*y.val.val ∧
      labelHom Q.model.Y v=(chart x).val.val⁻¹*(chart y).val.val ∧ φ u=ψ v := by
  let A : Set (Artin E) := Subtype.val '' S
  have convex : ArtinHull.Convex A := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ t between
    let z : sites X o := ⟨t,metric_convex X o u.property v.property between⟩
    exact ⟨z,cv u hu v hv z between,rfl⟩
  let H := ArtinHull.local_ A convex ir
  have lift (a : A) : ∃ s : S,s.val.val=a.val := by
    obtain ⟨z,hz,hit⟩ := a.property
    exact ⟨⟨z,hz⟩,hit⟩
  choose s coords using lift
  let l (a : A) := C.site (s a)
  let r (a : A) := D.site (chart (s a))
  let h (a : A) := (chart (s a)).val.val
  let LX := refined P.model.Y
  let LY := refined Q.model.Y
  have align {a : L} {u v : A} (ed : H.edge a u v) :
      ∃ c d, Path LX (l u) c (l v) ∧ Path LY (r u) d (r v) ∧
        labelHom P.model.Y c=gen E a ∧ h v=h u*labelHom Q.model.Y d ∧ φ c=ψ d := by
    have step : (s v).val.val=(s u).val.val*gen E a := by rw [coords,coords]; exact ed
    let e : DevelopedEdge X o a := ⟨(s u).val,(s v).val,step,projects_edge X o a _ _ step⟩
    let z : CarrierTangent X o S := ⟨a,e,(s u).property,(s v).property⟩
    let t := tangent z
    let a' := preferredTangentWall P C z
    let b' := preferredTangentWall Q D t
    have left : LX.edge a' (l u) (l v) :=
      refines P.model.Y a (preferredTangentEdge P C z)
    have right : LY.edge b' (D.site (tangentInitial Y p t)) (D.site (tangentTerminal Y p t)) :=
      refines Q.model.Y t.1 (preferredTangentEdge Q D t)
    have move : (tangentTerminal Y p t).val.val=(tangentInitial Y p t).val.val*gen F t.1 := t.2.val.advance
    have initial : chart (s u)=_ := origins z
    have terminal : chart (s v)=_ := ends z
    have bound := reads z
    refine ⟨gen _ a',letter _ (b',positive z),Path.forward _ left,?_,labelHom_gen ..,?_,bound⟩
    · change Path LY (D.site (chart (s u))) _ (D.site (chart (s v)))
      rw [initial,terminal]
      cases bit : positive z
      · exact Path.backward b' right
      · exact Path.forward b' right
    · change (chart (s v)).val.val=(chart (s u)).val.val*labelHom Q.model.Y (letter _ (b',positive z))
      rw [initial,terminal]
      cases bit : positive z
      · change (tangentInitial Y p t).val.val=
          (tangentTerminal Y p t).val.val*labelHom Q.model.Y ((gen _ b')⁻¹)
        have colour_eq : DoubleDot.color Q.model.Y b'=t.1 := rfl
        rw [map_inv,labelHom_gen,colour_eq,move,mul_inv_cancel_right]
      · exact move
  let u : A := ⟨x.val.val,x.val,x.property,rfl⟩
  let v : A := ⟨y.val.val,y.val,y.property,rfl⟩
  obtain ⟨a,route⟩ := ArtinHull.connected A convex ir u v
  obtain ⟨c,d,left,right,readL,readR,match_⟩ := reading_two_projected_paths H LX LY l r h
    (labelHom P.model.Y) (labelHom Q.model.Y) φ ψ align route
  have path := path_develop H Subtype.val (fun _ {_ _} e=>e) route
  have equal : a=x.val.val⁻¹*y.val.val := by
    change a=u.val⁻¹*v.val
    rw [path,inv_mul_cancel_left]
  have x_ : s u=x := Subtype.ext (Subtype.ext (coords u))
  have y_ : s v=y := Subtype.ext (Subtype.ext (coords v))
  change Path LX (C.site (s u)) _ (C.site (s v)) at left
  change Path LY (D.site (chart (s u))) _ (D.site (chart (s v))) at right
  change (chart (s v)).val.val=(chart (s u)).val.val*labelHom Q.model.Y d at readR
  rw [x_,y_] at left right readR
  exact ⟨c,d,left,right,readL.trans equal,by rw [readR,inv_mul_cancel_left],match_⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.signed_carrier_path_reads_compatible_displacements
