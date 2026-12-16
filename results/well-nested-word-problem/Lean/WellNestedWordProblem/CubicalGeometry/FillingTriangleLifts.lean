import WellNestedWordProblem.CubicalGeometry.FillingArcWords

/-! A based lift of each individual vertex of all three oriented
sides of a relative quotient triangle at the same time. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev:T→G} {m : Marking ev} {P : I→Subgroup G}

def Covers {A : Type} [GroupLaw A] {D : Distance A} (f : G→A) (X : TaggedArc m P) (a : Arc D) : Prop :=
  X.path.n=a.n ∧ ∀i≤a.n,f (X.path.v i)=a.v i

theorem triangle_lift [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q)
    (am : ∀i j (r:G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom:Subgroup G) → i=j ∧ r∈P i) :
    ∃d : Nat,∀{A : Type} [GroupLaw A] {N : (i:I)→Subgroup (P i)},(∀i,(N i).Normal) → Deep m N d →
    ∀(π : G→*A),π.ker=Subgroup.normalClosure (relations P N) →
    ∀(v : Marking (Subtype.val : generators m P π→A)) (a b c : Arc (wordDistance v)),
      a.last=b.first → b.last=c.first → c.last=a.first →
      ∃X Y Z : TaggedArc m P,X.path.last=Y.path.first ∧ Y.path.last=Z.path.first ∧ Z.path.last=X.path.first ∧
      Covers (fun z => a.first*π z) X a ∧ Covers (fun z => a.first*π z) Y b ∧ Covers (fun z => a.first*π z) Z c := by
  classical
  obtain ⟨D,lift_⟩ := lift_projected C Q hyp qc am
  refine ⟨D*9,?_⟩
  intro A _ N normal deep π kernel v a b c ab bc ca
  let F (z:G) := a.first*π z
  obtain ⟨s1,l1,e1,p1⟩ := arc_word v a
  obtain ⟨s2,l2,e2,p2⟩ := arc_word v b
  obtain ⟨s3,l3,e3,p3⟩ := arc_word v c
  let S := [s1,s2,s3]
  have tight (r : List (generators m P π)) (mem : r∈S) : v.norm.len (r.map Subtype.val).prod=r.length := by
    simp only [S,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · rw [e1,l1]; exact a.endpoints
    · rw [e2,l2]; exact b.endpoints
    · rw [e3,l3]; exact c.endpoints
  have closed : (S.flatten.map Subtype.val).prod=1 := by
    simp only [S,List.flatten_cons,List.flatten_nil,List.append_nil,List.map_append,List.prod_append,e1,e2,e3,ab,bc,ca]
    group
  obtain ⟨W,done_,match_,small⟩ := lift_ normal π kernel v S deep tight closed
  obtain ⟨u,r,rfl,q1,tail⟩ := List.map_eq_cons_iff.mp match_
  obtain ⟨w,r,rfl,q2,tail⟩ := List.map_eq_cons_iff.mp tail
  obtain ⟨t,r,rfl,q3,tail⟩ := List.map_eq_cons_iff.mp tail
  obtain rfl : r=[] := List.map_eq_nil_iff.mp tail
  change projected π u=s1.map Subtype.val at q1
  change projected π w=s2.map Subtype.val at q2
  change projected π t=s3.map Subtype.val at q3
  have line (z : List (Letter P)) (s : List (generators m P π)) (hz : z∈[u,w,t]) (hs : s∈S)
      (match_ : projected π z=s.map Subtype.val) : Straight m z :=
    straight_lift π v z (fun e he => small _ (List.mem_flatten.mpr ⟨z,hz,he⟩)) (by simpa only [match_,List.length_map] using tight s hs)
  have su := line u s1 (by simp) (by simp [S]) q1
  have sw := line w s2 (by simp) (by simp [S]) q2
  have st := line t s3 (by simp) (by simp [S]) q3
  let L := read u
  let R := L*read w
  have cyc : R*read t=1 := by simpa [R,L,mul_assoc] using done_
  have sub (z : List (Letter P)) (r : List (generators m P π)) (q : projected π z=r.map Subtype.val) :
      π (read z)=(r.map Subtype.val).prod := (projected_prod π z).symm.trans (congrArg List.prod q)
  have fl : F L=b.first := by simp only [F,L,sub _ _ q1,e1,←ab]; group
  have fr : F R=c.first := by simp only [F,R,L,map_mul,sub _ _ q1,sub _ _ q2,e1,e2,ab,←bc]; group
  have covers (x : G) (z : List (Letter P)) (h : Straight m z) (p : Arc (wordDistance v))
      (r : List (generators m P π)) (q : projected π z=r.map Subtype.val) (size : r.length=p.n)
      (start : F x=p.first) (walk : ∀i≤p.n,p.first*(((r.map Subtype.val).take i).prod)=p.v i) :
      Covers F (spelled x z h) p := by
    refine ⟨(by simpa [projected] using congrArg List.length q : z.length=r.length).trans size,?_⟩
    intro i hi
    change a.first*π (x*read (z.take i))=_
    have pref : projected π (z.take i)=(r.map Subtype.val).take i := by simpa only [projected,List.map_take] using congrArg (List.take i) q
    rw [map_mul,←mul_assoc,←projected_prod,pref]
    change F x*_=p.v i
    rw [start]; exact walk i hi
  exact ⟨spelled 1 u su,spelled L w sw,spelled R t st,by simp [L],by simp [R],by simp [cyc],
    covers _ _ _ a _ q1 l1 (by simp [F]) p1,covers _ _ _ b _ q2 l2 fl p2,covers _ _ _ c _ q3 l3 fr p3⟩

#print axioms triangle_lift
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
