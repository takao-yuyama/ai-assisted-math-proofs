import WNBoundaryDetourSamples

namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Filter Set
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

/-- Integer normalized distances converge coordinatewise along one
ultrafilter, so every finite list of coordinates stabilizes together. -/
theorem height_limit {X:Type} (D:Distance X) (o:X) (c:Nat→X) :
    ∃b:X→Int,∀g:X,∀ᶠ n in Ultrafilter.of (atTop:Filter Nat),
      (D.d (c n) g:Int)-D.d (c n) o=b g := by
  classical
  apply Classical.axiomOfChoice (r:=fun g (v:Int)=>∀ᶠ n in Ultrafilter.of (atTop:Filter Nat),
    (D.d (c n) g:Int)-D.d (c n) o=v)
  intro g
  let R:Int := D.d o g
  let F := Finset.Icc (-R) R
  have mem : ∀ᶠ n in Ultrafilter.of (atTop:Filter Nat),
      ∃z∈(F:Set Int),(D.d (c n) g:Int)-D.d (c n) o=z := by
    apply Filter.Eventually.of_forall
    intro n
    refine ⟨_,Finset.mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
    · have h := D.triangle (c n) g o
      rw [D.symm g o] at h; dsimp [R]; omega
    · have h := D.triangle (c n) o g
      dsimp [R]; omega
  obtain ⟨z,_,stable⟩ := (Ultrafilter.eventually_exists_mem_iff F.finite_toSet).mp mem
  exact ⟨z,stable⟩

theorem heights_of_samples (m:Marking ev) (A:Nat) (z:G) (c:Nat→G)
    (bad:∀n,(wordDistance m).d (c n) 1=(wordDistance m).d (c n) z ∧
      ¬BoundedAnnularPath (wordDistance m) (c n) 1 z A n) :
    ∃b:G→Int, b 1=0 ∧ b z=0 ∧
      (∀g:G,∀ᶠ n in Ultrafilter.of (atTop:Filter Nat),
        ((wordDistance m).d (c n) g:Int)-(wordDistance m).d (c n) 1=b g) ∧
      (∀u v:G,b u-b v≤((wordDistance m).d u v:Int)) ∧
      ¬∃(w:Nat→G) (k:Nat),w 0=1 ∧ w k=z ∧ (∀j≤k,-(A:Int)≤b (w j)) ∧
        ∀j<k,(wordDistance m).d (w j) (w (j+1))≤1 := by
  classical
  let O := wordDistance m
  let U := Ultrafilter.of (atTop:Filter Nat)
  obtain ⟨b,stable⟩ := height_limit O (1:G) c
  have zero : b 1=0 := by obtain ⟨n,e⟩ := (stable 1).exists; simpa using e.symm
  have other : b z=0 := by
    obtain ⟨n,e⟩ := (stable z).exists
    change (O.d (c n) z:Int)-O.d (c n) 1=b z at e
    have eq : O.d (c n) 1=O.d (c n) z := (bad n).1
    rw [eq,sub_self] at e; exact e.symm
  refine ⟨b,zero,other,stable,?_,?_⟩
  · intro u v
    obtain ⟨n,hu,hv⟩ := ((stable u).and (stable v)).exists
    have bound := O.triangle (c n) v u
    rw [O.symm v u] at bound
    change b u-b v≤(O.d u v:Int); omega
  · rintro ⟨w,k,first,last,safe,step⟩
    have allCoords : ∀ᶠ n in U,∀j:Fin (k+1),
        (O.d (c n) (w j):Int)-O.d (c n) 1=b (w j) :=
      Filter.eventually_all.mpr (fun j=>stable (w j))
    have late : ∀ᶠ n in U,k≤n := (eventually_ge_atTop k).filter_mono (Ultrafilter.of_le _)
    obtain ⟨n,kn,simul⟩ := (late.and allCoords).exists
    apply (bad n).2
    refine ⟨w,k,first,last,kn,?_,step⟩
    intro j hj
    have e := simul ⟨j,by omega⟩; have h := safe j hj
    change (O.d (c n) (w j):Int)-O.d (c n) 1=b (w j) at e
    change O.d (c n) 1≤O.d (c n) (w j)+A; omega

/-- A failure of uniform annular detours gives a single integer-valued
limit and two points of height zero separated in its superlevel graph. -/
theorem separating_height (m:Marking ev) (A:Nat) (fails:¬AnnularPaths (wordDistance m) 1 A) :
    ∃(z:G) (c:Nat→G) (b:G→Int), b 1=0 ∧ b z=0 ∧
      (∀g:G,∀ᶠ n in Ultrafilter.of (atTop:Filter Nat),
        ((wordDistance m).d (c n) g:Int)-(wordDistance m).d (c n) 1=b g) ∧
      (∀u v:G,b u-b v≤((wordDistance m).d u v:Int)) ∧
      ¬∃(w:Nat→G) (k:Nat),w 0=1 ∧ w k=z ∧ (∀j≤k,-(A:Int)≤b (w j)) ∧
        ∀j<k,(wordDistance m).d (w j) (w (j+1))≤1 := by
  obtain ⟨z,c,bad⟩ := bad_annuli m A fails
  exact ⟨z,c,heights_of_samples m A z c bad⟩

end WellNestedWordProblem.Geometry.RayBoundary
#print axioms WellNestedWordProblem.Geometry.RayBoundary.separating_height
