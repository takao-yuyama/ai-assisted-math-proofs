import WNGeometryConjugatePeripheral

/-! Every finite-radius ball in the electric Cayley graph is covered by
finitely many right cosets of a single quasiconvex virtually free subgroup. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries
attribute [local instance] Electric.Combing.toGroup
variable {G T J I : Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

private theorem cover_list (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (tasks:List (G×J))
    (H:Subgroup G) {R:Nat} (qc:IsQuasiconvex m H R) (fre:FreeSub H) :
    ∃V:Subgroup G,H≤V ∧ (∃N,IsQuasiconvex m V N) ∧ FreeSub V ∧
      ∃rs:List G,∀ cj∈tasks,∀p∈peripheralSubgroup P cj.2,∃r∈rs,cj.1*p*r⁻¹∈V := by
  induction tasks generalizing H R with
  | nil => exact ⟨H,le_refl _,⟨R,qc⟩,fre,[],by simp⟩
  | cons q tasks ih =>
    obtain ⟨U,hu,⟨Q,qu⟩,fu,us,first⟩ := cover_peripheral m P sound big embedded C hyp H qc fre q.1 q.2
    obtain ⟨V,uv,vq,fv,vs,tail⟩ := ih U qu fu
    refine ⟨V,hu.trans uv,vq,fv,us++vs,?_⟩
    intro cj h p hp
    rcases List.mem_cons.mp h with rfl|h
    · obtain ⟨r,hr,inU⟩ := first p hp; exact ⟨r,List.mem_append_left _ hr,uv inU⟩
    · obtain ⟨r,hr,inV⟩ := tail cj h p hp; exact ⟨r,List.mem_append_right _ hr,inV⟩

private theorem one_subgroup (m:Marking ev) : IsQuasiconvex m ⊥ 0 := by
  intro a a0 a1 i hi
  change a.first=1 at a0
  change a.last=1 at a1
  have len := a.endpoints
  rw [a0,a1,(wordDistance m).refl] at len
  have zero : i=0 := by omega
  subst i
  exact ⟨1,(⊥:Subgroup G).one_mem,by change (wordDistance m).d a.first 1≤0; rw [a0,(wordDistance m).refl]⟩

theorem electric_ball_cover (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (radius:Nat) :
    ∃H:Subgroup G,(∃R,IsQuasiconvex m H R) ∧ FreeSub H ∧
      ∃rs:List G,∀x,(metric m P).d 1 x≤radius → ∃r∈rs,x*r⁻¹∈H := by
  classical
  let label := Electric.value (A:=A) ev
  have words (n:Nat) : ∃H:Subgroup G,(∃R,IsQuasiconvex m H R) ∧ FreeSub H ∧
      ∃rs:List G,∀w:List (Tagged T A),w.length≤n → ∃r∈rs,read label w*r⁻¹∈H := by
    induction n with
    | zero =>
      let H : Subgroup G := ⊥
      refine ⟨H,⟨0,one_subgroup m⟩,WNPlane.virtually_free_of_vc H,[1],?_⟩
      intro w size
      have empty := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp size)
      exact ⟨1,by simp,by rw [empty]; change (1:G)*1⁻¹∈H; simp⟩
    | succ n ih =>
      obtain ⟨H,⟨R,qc⟩,fre,rs,old⟩ := ih
      let tasks := rs.flatMap fun c=>P.tags.map (fun j=>(c,j))
      obtain ⟨V,sub,qv,fv,inner,cover⟩ := cover_list m P sound big embedded C hyp tasks H qc fre
      let ordinary := rs.flatMap fun c=>m.letters.map (fun t=>c*ev t)
      let next := 1::(ordinary++inner)
      refine ⟨V,qv,fv,next,?_⟩
      intro w size
      by_cases empty : w=[]
      · exact ⟨1,by simp [next],by rw [empty]; change (1:G)*1⁻¹∈V; simp⟩
      let a := w.getLast empty
      have last : w=w.dropLast++[a] := (List.dropLast_append_getLast empty).symm
      have prev : w.dropLast.length≤n := by simp [List.length_dropLast]; omega
      obtain ⟨c,hc,oldC⟩ := old _ prev
      let x := read label w.dropLast
      have xv : x*c⁻¹∈V := sub oldC
      have ordinaryStep (t:T) : ∃r∈next,(x*ev t)*r⁻¹∈V := by
        have mem : c*ev t∈ordinary := List.mem_flatMap.mpr ⟨c,hc,List.mem_map_of_mem (m.all t)⟩
        exact ⟨c*ev t,List.mem_cons_of_mem 1 (List.mem_append_left _ mem),by simpa [mul_assoc] using xv⟩
      have product : read label w=x*label a := by
        conv_lhs => rw [last,MullerSchupp.GrammarDifferences.read_append]
        change x*(label a*1)=x*label a
        rw [mul_one]
      rw [product]
      cases a with
      | ordinary t => exact ordinaryStep t
      | inverseOrdinary t => obtain ⟨s,e⟩ := m.symmetric t; simpa [label,Electric.value,e] using ordinaryStep s
      | peripheral j g h =>
        have mem : (c,j)∈tasks := List.mem_flatMap.mpr ⟨c,hc,List.mem_map_of_mem (P.allTags j)⟩
        obtain ⟨r,hr,e⟩ := cover _ mem g h
        exact ⟨r,List.mem_cons_of_mem 1 (List.mem_append_right _ hr),by simpa [label,Electric.value,mul_assoc] using V.mul_mem xv e⟩
  obtain ⟨H,qh,fh,rs,cover⟩ := words radius
  refine ⟨H,qh,fh,rs,?_⟩
  intro x bound
  obtain ⟨w,len,eq⟩ := shortest_tagged m P 1 x
  have val : read label w=x := by change 1*read label w=x at eq; simpa using eq
  simpa [val] using cover w (len ▸ bound)

#print axioms electric_ball_cover
end WellNestedWordProblem.Geometry.Quasiconvex
