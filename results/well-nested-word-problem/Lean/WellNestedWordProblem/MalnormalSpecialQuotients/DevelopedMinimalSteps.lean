import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteWallContactLifting
import WellNestedWordProblem.MalnormalSpecialQuotients.LongWallSpans
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWallUnitSteps

/-! Read a signed step of a minimal word as an actual positive
developed edge, with both endpoints in the convex carrier. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
noncomputable section

variable {L V : Type} [Finite V] {E : L → L → Prop} (X : Local E V) (o : V)

private theorem prefix_distances (x : Artin E) (p s : Word L) (short : Minimal E (p++s)) :
    dist E x (x*eval E p)=p.length ∧
      dist E (x*eval E p) (x*eval E (p++s))=s.length ∧
      dist E x (x*eval E (p++s))=(p++s).length := by
  have mp : Minimal E p := minimal_subword E [] p s short
  have ms : Minimal E s := by
    apply minimal_subword E p s []
    rwa [List.append_nil]
  constructor
  · change size E (x⁻¹*(x*eval E p))=p.length
    rw [inv_mul_cancel_left,size_eq E p mp]
  constructor
  · change size E ((x*eval E p)⁻¹*(x*eval E (p++s)))=s.length
    rw [app_eval,←mul_assoc x,inv_mul_cancel_left,size_eq E s ms]
  · change size E (x⁻¹*(x*eval E (p++s)))=(p++s).length
    rw [inv_mul_cancel_left,size_eq E _ short]

omit [Finite V] in
/-- A prefix of a minimal word stays in the specified convex carrier. -/
theorem minimal_prefix_in_convex_carrier (A : Set (sites X o)) (convex : Convex (metric X o) A)
    (x y : sites X o) (hx : x∈A) (hy : y∈A) (u v : Word L)
    (read : x.val*eval E (u++v)=y.val) (short : Minimal E (u++v)) :
    ∃ z : sites X o, z∈A ∧ z.val=x.val*eval E u ∧ (metric X o).d x z=u.length := by
  have d := prefix_distances x.val u v short
  rw [read,List.length_append] at d
  have between : dist E x.val (x.val*eval E u)+dist E (x.val*eval E u) y.val=dist E x.val y.val := by
    rw [d.1,d.2.1,d.2.2]
  let z : sites X o := ⟨_,metric_convex X o x.property y.property between⟩
  exact ⟨z,convex x hx y hy z between,rfl,d.1⟩

/-- The signed step at a specified factorization of a minimal
word has an actual developed positive edge in the carrier. -/
theorem developed_edge_of_minimal_step (A : Set (sites X o)) (convex : Convex (metric X o) A)
    (x y : sites X o) (hx : x∈A) (hy : y∈A) (w : Word L)
    (read : x.val*eval E w=y.val) (short : Minimal E w) (a : L) (s : Bool) (p r : Word L)
    (split : w=p++(a,s)::r) :
    ∃ d : DevelopedEdge X o a, d.initial∈A ∧ d.terminal∈A ∧
      d.initial.val=origin E a (x.val*eval E p) s ∧ (metric X o).d x d.initial≤w.length := by
  have make (u v : Word L) (eq : w=u++v) :
      ∃ z : sites X o, z∈A ∧ z.val=x.val*eval E u ∧ (metric X o).d x z=u.length := by
    exact minimal_prefix_in_convex_carrier X o A convex x y hx hy u v (eq ▸ read) (eq ▸ short)
  obtain ⟨u,hu,at_u,d_u⟩ := make p ((a,s)::r) split
  have join : w=(p++[(a,s)])++r := by simpa only [List.append_assoc,List.singleton_append] using split
  obtain ⟨v,hv,at_v,d_v⟩ := make (p++[(a,s)]) r join
  have piece : v.val=u.val*letter E (a,s) := by rw [at_u,at_v,app_eval,cons_eval,nil_eval,mul_one,mul_assoc]
  have step (b : L) (z t : sites X o) (go : t.val=z.val*gen E b) : X.edge b (proj X o z) (proj X o t) := by
    apply Development.positive_edge_of_path X b
    have route := (reaches X o z).reverse.append (reaches X o t)
    rwa [go,inv_mul_cancel_left] at route
  cases s with
  | true =>
    have forward : v.val=u.val*gen E a := piece
    refine ⟨⟨u,v,forward,step a u v forward⟩,hu,hv,at_u,?_⟩
    rw [d_u,split,List.length_append]
    omega
  | false =>
    have backward : u.val=v.val*gen E a := by
      change v.val=u.val*(gen E a)⁻¹ at piece
      rw [piece,inv_mul_cancel_right]
    refine ⟨⟨v,u,backward,step a v u backward⟩,hv,hu,?_,?_⟩
    · change v.val=(x.val*eval E p)*(gen E a)⁻¹
      rw [←at_u]
      exact piece
    · rw [d_v,join]
      simp only [List.length_append]
      omega

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.developed_edge_of_minimal_step
