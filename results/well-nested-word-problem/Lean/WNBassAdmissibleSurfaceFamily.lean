import WNBassEssentialSurfaceMap
import WNSurfaceGraphAdmissibleCovers
namespace WellNestedWordProblem.RelativeSurfaceMaps
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam
open WellNestedMCFG TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.GrammarDifferences
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] (A:BassSerre.CyclicVertex.CylinderAtlas G) {ev:T→G}
structure Family where
  component:A.Old→Type
  [finite:∀l,Fintype (component l)]
  chart:∀l,component l→Chart A l
  sheets:A.Old→ℕ
  positive:∀l,0<sheets l
  admissible:∀l i,total (fun j:(p:component l)×(chart l p).J=>(chart l j.1).port j.2)
    (fun j=>(chart l j.1).degree j.2) i=sheets l
attribute [instance] Family.finite
variable {A} (F:Family A)
abbrev Family.P := (l:A.Old)×F.component l
abbrev Family.B (p:F.P):=(F.chart p.1 p.2).J
abbrev Family.X (p:F.P):=(F.chart p.1 p.2).X
abbrev Family.W (p:F.P):=(F.chart p.1 p.2).w
abbrev Family.R (p:F.P) (j:F.B p):=value FreeGroup.of (F.W p j)
noncomputable def Family.circle (p:F.P) (j:F.B p):=A.target p.1 ((F.chart p.1 p.2).port j)
noncomputable def Family.d (p:F.P) (j:F.B p):=A.weight p.1 ((F.chart p.1 p.2).port j)*(F.chart p.1 p.2).degree j
theorem Family.attach (p:F.P) (j:F.B p):Ratio.Same ((F.chart p.1 p.2).toGroup (F.R p j)) ((A.base (F.circle p j):G)^F.d p j):=by
  obtain ⟨s,h⟩:=(F.chart p.1 p.2).frame j 0
  cases s
  · exact Or.inr (isConj_iff.mpr ⟨_,h.symm⟩).symm
  · exact Or.inl (isConj_iff.mpr ⟨_,h.symm⟩).symm
structure Covers where
  K:BassSerre.CyclicVertex.Residues.Circles A.side→ℕ
  positive:∀c,0<K c
  divides:∀p j,F.d p j∣K (F.circle p j)
  packet:(p:F.P)→Packet (F.R p) (fun j=>K (F.circle p j)/F.d p j)
theorem Family.synchronized (m:Marking ev) (wp:IsWellNestedMCFL {w|read ev w=1}):Nonempty (Covers F):=by
  obtain ⟨K,pos,div,sub⟩:=Degree.weighted_charts m wp (fun c=>(A.base c:G)) A.infinite F.X F.B F.W
    (fun p=>(F.chart p.1 p.2).once) (fun p=>(F.chart p.1 p.2).toGroup∘FreeGroup.of)
    (fun j=>F.circle j.1 j.2) (fun j=>F.d j.1 j.2)
    (fun j=>Nat.mul_pos (A.positive _ _) ((F.chart _ _).positive _)) (fun j=>by rw [val_map]; exact F.attach j.1 j.2)
  have packet (p:F.P):Nonempty (Packet (F.R p) (fun j=>K (F.circle p j)/F.d p j)):=by
    obtain ⟨N,h,k,maps⟩:=sub p
    let _:=h
    let _:=k
    exact quotient_packet N (fun j k=>by simpa only [one_mul,inv_one,mul_one] using maps j 1 k)
  exact ⟨⟨K,pos,fun p j=>(div ⟨p,j⟩).1,fun p=>(packet p).some⟩⟩
#print axioms Family.synchronized
end WellNestedWordProblem.RelativeSurfaceMaps
