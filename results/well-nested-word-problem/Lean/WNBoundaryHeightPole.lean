import WNBoundaryEscapeCenters
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex Filter
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

noncomputable abbrev SampleFilter := Ultrafilter.of (atTop:Filter Nat)

theorem choose_bounded_coordinate (m:Marking ev) (v:Nat→G) (R:Nat)
    (bound:∀ᶠ n in SampleFilter,(wordDistance m).d 1 (v n)≤R) :
    ∃g:G,∀ᶠ n in SampleFilter,v n=g := by
  classical
  let F := (MullerSchupp.Treewidth.finiteBall m 1 R).toFinset
  have mem : ∀ᶠ n in SampleFilter,∃w∈(F:Set G),v n=w := bound.mono (fun n hn=>
    ⟨_,List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 (v n) R hn),rfl⟩)
  obtain ⟨g,_,stable⟩ := (Ultrafilter.eventually_exists_mem_iff F.finite_toSet).mp mem
  exact ⟨g,stable⟩

def HeightLimit {X:Type} (D:Distance X) (o:X) (c:Nat→X) (b:X→Int) :=
  ∀g,∀ᶠ n in SampleFilter,(D.d (c n) g:Int)-D.d (c n) o=b g

/-- The geodesic limit of escaping centers gives a pole, with height
decreasing at speed one. A ray that has already separated from it has a
uniformly ascending tail. -/
theorem height_pole (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (c:Nat→G) (esc:∀n,n≤(wordDistance m).d 1 (c n)) (b:G→Int) (limit:HeightLimit (wordDistance m) 1 c b) :
    ∃r:Ray (wordDistance m) (1:G),(∀i,b (r.pt i)=-(i:Int)) ∧
      ∀(s:Ray (wordDistance m) (1:G)) (t j:Nat),t≤j → 2*C<(wordDistance m).d (r.pt t) (s.pt t) →
        (j:Int)-2*t<b (s.pt j) := by
  classical
  let O := wordDistance m
  choose a starts ends lens using (fun n=>OrdinaryHyperbolicity.geodesic m (1:G) (c n))
  have late (i:Nat) : ∀ᶠ n in SampleFilter,i≤(a n).n :=
    ((eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)).mono
      (fun n h=>h.trans ((lens n).symm ▸ esc n))
  have coord (i:Nat) : ∃g:G,∀ᶠ n in SampleFilter,(a n).v i=g := by
    apply choose_bounded_coordinate m _ i
    filter_upwards [late i] with n hn
    have f := (a n).from_first i hn; rw [starts n] at f; exact f.le
  choose v stable using coord
  have init : v 0=1 := by obtain ⟨n,e⟩ := (stable 0).exists; exact e.symm.trans (starts n)
  have iso (i j:Nat) (h:i≤j) : O.d (v i) (v j)=j-i := by
    obtain ⟨n,hi,hj,room⟩ := ((stable i).and ((stable j).and (late j))).exists
    rw [←hi,←hj]; exact (a n).iso i j h room
  let r:Ray O (1:G) := ⟨v,init,iso⟩
  refine ⟨r,?_,?_⟩
  · intro i
    obtain ⟨n,hv,hb,room⟩ := ((stable i).and ((limit (v i)).and (late i))).exists
    have e := (a n).to_last i room
    rw [ends n,hv,lens n] at e
    rw [O.symm (c n) (v i),O.symm (c n) 1] at hb
    have far := lens n ▸ room
    change O.d (v i) (c n)=O.d 1 (c n)-i at e
    change i≤O.d 1 (c n) at far
    change b (v i)=-(i:Int); omega
  · intro s t j tj apart
    obtain ⟨n,hv,hb,room⟩ := ((stable t).and ((limit (s.pt j)).and (late t))).exists
    by_contra! small
    have early : 2*t+O.d (a n).last (s.seg j).last≤(a n).n+(s.seg j).n := by
      change 2*t+O.d (a n).last (s.pt j)≤(a n).n+j
      rw [ends n,lens n,O.symm (1:G) (c n)]
      change (O.d (c n) (s.pt j):Int)-O.d (c n) 1=b (s.pt j) at hb
      omega
    have e := fellow hyp (a n) (s.seg j) ((starts n).trans s.start.symm) t room tj early
    rw [hv] at e; exact (Nat.not_lt_of_ge e) apart

end WellNestedWordProblem.Geometry.RayBoundary
#print axioms WellNestedWordProblem.Geometry.RayBoundary.height_pole
