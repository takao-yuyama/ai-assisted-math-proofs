import WNGeometrySlimFourPoint
import WNGeometryOrdinary

/-! Ordinary four-point hyperbolicity from the electric metric with
virtually cyclic peripherals: all polygon integrals are evaluated on
actual ordinary signed spellings of the geodesic arcs. -/
namespace WellNestedWordProblem.Geometry.OrdinaryHyperbolicity
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking dist)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.Geometry.OrdinaryIntegral (integral signed)
open WellNestedWordProblem.Geometry.Electric.Combing (ordinaryWord)
variable {G T J I : Type} [GroupLaw G] {ev : T→G}
attribute [local instance] Electric.Combing.toGroup

theorem geodesic (m : Marking ev) : Geodesic (wordDistance m) := by
  intro x y
  obtain ⟨w,eq,len⟩ := m.shortest (x⁻¹*y)
  have short : w.length=m.norm.len (read ev w) := by rw [eq,len]
  let a : Arc (wordDistance m) := {
    n := w.length
    v i := x*read ev (w.take i)
    iso i j ij jn := by
      change dist m.norm (GroupLaw.mul x (read ev (w.take i))) (GroupLaw.mul x (read ev (w.take j)))=j-i
      rw [MullerSchupp.CenterGeometry.dist_translate]
      exact MullerSchupp.CenterGeometry.segment_exact m w short ij jn }
  refine ⟨a,?_,?_,len⟩
  · change x * (1:G)=x
    exact mul_one x
  · change x * read ev (w.take w.length)=y
    rw [List.take_length,eq]; group

theorem edge (m : Marking ev) (x y:G) (h : (wordDistance m).d x y=1) :
    ∃ t:T,x*ev t=y := by
  obtain ⟨w,eq,len⟩ := m.shortest (x⁻¹*y)
  have l : w.length=1 := len.trans h
  obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp l
  change GroupLaw.mul (ev t) GroupLaw.one=x⁻¹*y at eq
  rw [GroupLaw.mul_one] at eq
  refine ⟨t,?_⟩
  rw [eq]; group

private theorem generator_length (m : Marking ev) (x:G) (t : T × Bool) :
    (wordDistance m).d x (x*signed ev t)≤1 := by
  change dist m.norm x (GroupLaw.mul x (signed ev t))≤1
  rw [MullerSchupp.CenterGeometry.dist_offset]
  rcases t with ⟨t,b⟩
  have h := m.read_le [t]
  change m.norm.len (GroupLaw.mul (ev t) GroupLaw.one)≤1 at h
  rw [GroupLaw.mul_one] at h
  cases b
  · change m.norm.len (GroupLaw.inv (ev t))≤1; rw [m.norm.inverse]; exact h
  · exact h

theorem edge_lipschitz (m : Marking ev) (f : G→Int) (h : Lipschitz (wordDistance m) f) :
    OrdinaryIntegral.EdgeLipschitz ev f := by
  intro x t
  exact (h x _).trans (by exact_mod_cast generator_length m x t)

private theorem ordinary_append (w v : List (T × Bool)) :
    ordinaryWord (w++v)=ordinaryWord w*ordinaryWord v := by simp [ordinaryWord]

private def Spells (ev : T→G) (f g : G→Int) (x y:G) (n : Nat) (c : Int) :=
  ∃ w : List (T × Bool),w.length=n ∧ x*FreeGroup.lift ev (ordinaryWord w)=y ∧
    integral ev f g (ordinaryWord w) x=c

private theorem Spells.join {f g : G→Int} {x y z:G} {n k : Nat} {c d : Int}
    (p : Spells ev f g x y n c) (q : Spells ev f g y z k d) : Spells ev f g x z (n+k) (c+d) := by
  obtain ⟨u,hu,eu,iu⟩ := p
  obtain ⟨v,hv,ev',iv⟩ := q
  exact ⟨u++v,by simp [hu,hv],by rwa [ordinary_append,map_mul,←mul_assoc,eu],
    by rw [ordinary_append,OrdinaryIntegral.integral_mul,eu,iu,iv]⟩

private theorem spell_arc (m : Marking ev) (f g : G→Int) (a : Arc (wordDistance m)) :
    Spells ev f g a.first a.last a.n (charge a f g) := by
  have upto (n:Nat) (hn:n≤a.n) : Spells ev f g a.first (a.v n) n (traversal a f g n) := by
    induction n with
    | zero => exact ⟨[],rfl,by simp [ordinaryWord,Arc.first],by simp [ordinaryWord,traversal]⟩
    | succ n ih =>
      have atEdge : (wordDistance m).d (a.v n) (a.v (n+1))=1 := by rw [a.iso n (n+1) (by omega) hn]; omega
      obtain ⟨t,eq⟩ := edge m _ _ atEdge
      have one : Spells ev f g (a.v n) (a.v (n+1)) 1
          (OrdinaryIntegral.cochain f g (a.v n) (a.v (n+1))) := by
        refine ⟨[(t,true)],rfl,?_,?_⟩
        · simpa [ordinaryWord] using eq
        · have h := OrdinaryIntegral.integral_signed ev f g (t,true) (a.v n)
          simpa [signed,ordinaryWord,eq] using h
      exact (ih (by omega)).join one
  exact upto a.n (Nat.le_refl _)

private theorem polygon (m : Marking ev) (N : Int) (non : 0≤N)
    (bound : ∀ f g, OrdinaryIntegral.EdgeLipschitz ev f → OrdinaryIntegral.EdgeLipschitz ev g →
      ∀ w x, FreeGroup.lift ev (ordinaryWord w)=1 → |integral ev f g (ordinaryWord w) x|≤N*w.length) :
    PolygonEstimate (wordDistance m) N.toNat := by
  intro f g hf hg a u b v c w au ub bv vc cw wa
  have ha := spell_arc m f g a
  have hu := spell_arc m f g u
  have hb := spell_arc m f g b
  have hv := spell_arc m f g v
  have hc := spell_arc m f g c
  have hw := spell_arc m f g w
  rw [←au] at hu; rw [←ub] at hb; rw [←bv] at hv
  rw [←vc] at hc; rw [←cw,wa] at hw
  obtain ⟨loop,len,endp,chg⟩ := (((((ha.join hu).join hb).join hv).join hc).join hw)
  have null : FreeGroup.lift ev (ordinaryWord loop)=1 := mul_left_cancel (endp.trans (mul_one a.first).symm)
  have q := bound f g (edge_lipschitz m f hf) (edge_lipschitz m g hg) loop a.first null
  rw [chg,len] at q
  simpa [Int.toNat_of_nonneg non] using q

open WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Relative in
/-- In particular this discharges the ordinary-hyperbolicity step for the
actual virtually cyclic family from its electric four-point inequality,
finite forbidden-tag balls, and the previously obtained big-powers condition. -/
theorem four_point (m : Marking ev) {A : Axes G J I} (P : Presentation A)
    (big : Powers.BigPowers A.gen) (embedded : HyperbolicallyEmbedded m P) :
    ∃ C : Nat,Rips.FourPoint (wordDistance m) C := by
  obtain ⟨rels,L,valid,fill⟩ := Combing.ordinary_linear_dehn m P big embedded
  obtain ⟨K,non,uniform⟩ := OrdinaryIntegral.linear_integral ev rels L valid (fun w h => (fill w).mp h)
  exact ⟨_,four_point_of_integral (geodesic m) _ (polygon m K non uniform)⟩

open WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.Itineraries in
/-- Section 8, starting with a well-nested grammar and its marked-endpoint law.
The two graphs in the conclusion have their original, distinct word metrics. -/
theorem marked_grammar_geometry (m : Marking ev) {A : Axes G J I} (P : Presentation A)
    (sound : SoundReps A P) (big : Powers.BigPowers A.gen)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=GroupLaw.one})
    {a b k K : Nat} (law : MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K) :
    (∃ B, Bottleneck (graph m P).Adj (metric m P) B) ∧
      HyperbolicallyEmbedded m P ∧ ∃ C, Rips.FourPoint (wordDistance m) C := by
  obtain ⟨blocked,embedded⟩ := marked_grammar_electric_geometry m P sound big wp law
  exact ⟨blocked,embedded,OrdinaryHyperbolicity.four_point m P big embedded⟩

#print axioms four_point
#print axioms marked_grammar_geometry
end WellNestedWordProblem.Geometry.OrdinaryHyperbolicity
