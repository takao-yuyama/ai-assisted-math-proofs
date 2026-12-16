import WNGeometrySubgroupGrammar

/-! Joining the two ends of an ambient geodesic approximation by a word
inside a smaller subgroup. A triangle in a group-valued grammar parse
locates a point of the smaller subgroup near each geodesic vertex. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.AmalgamGrammar
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

def gaps (p:Nat→G) (n:Nat) := (List.range n).map (fun j=> (p j)⁻¹*p (j+1))

theorem gaps_len (p:Nat→G) (n:Nat) : (gaps p n).length=n := by simp [gaps]

theorem gaps_value (p:Nat→G) (n:Nat) : value id (gaps p n)=(p 0)⁻¹*p n := by
  induction n with
  | zero => simp [gaps]
  | succ n ih =>
    have cat : gaps p (n+1)=gaps p n++[(p n)⁻¹*p (n+1)] := by simp [gaps,List.range_succ]
    rw [cat,value_append,value_single,ih]; simp [mul_assoc]

theorem prefix_gaps (p:Nat→G) (n j:Nat) (hj:j≤n) (w:List G) :
    prefixAt (p 0) (gaps p n++w) j=p j := by
  change p 0*value id ((gaps p n++w).take j)=p j
  rw [List.take_append_of_le_length (by rwa [gaps_len])]
  have cut : (gaps p n).take j=gaps p j := by simp [gaps,←List.map_take,List.take_range,Nat.min_eq_left hj]
  rw [cut,gaps_value]; group

theorem polygon_near (m:Marking ev) (K:Subgroup G) (P:Nat) (S:List G)
    (a:Arc (wordDistance m)) (p:Nat→G) (near:∀j≤a.n,(wordDistance m).d (a.v j) (p j)≤P)
    (w:List G) (tail:∀g∈w,g∈K) (endK:p a.n∈K) (tree:Tiled id S (gaps p a.n++w)) :
    ∀i≤a.n,∃h∈K,(wordDistance m).d (a.v i) h≤3*P+2*(S.map m.norm.len).sum := by
  let O := wordDistance m
  let B := (S.map m.norm.len).sum
  let all := gaps p a.n++w
  let q (i) := prefixAt (p 0) all i
  have regular (j) (hj:j≤a.n) : q j=p j := prefix_gaps p a.n j hj w
  have last (j) (hj:a.n≤j) : q j∈K := by
    have suf : all.take j = gaps p a.n ++ w.take (j-a.n) := by
      have bound : (gaps p a.n).length≤j := by simpa [gaps_len] using hj
      simp only [all,List.take_append,List.take_of_length_le bound,gaps_len]
    have mem : value id (w.take (j-a.n))∈K := by
      change ((w.take (j-a.n)).map id).prod∈K
      apply Subgroup.list_prod_mem
      intro g hg
      exact tail _ (List.mem_of_mem_take (by simpa using hg))
    change p 0*value id (all.take j)∈K
    rw [suf,value_append,gaps_value]
    simpa [mul_assoc] using K.mul_mem endK mem
  have d := bounded_intervals m S (p 0) tree all [] [] (by simp [all])
  change MullerSchupp.Triangulation.Intervals (fun i j=>O.d (q i) (q j)≤B) 0 ([].append all).length at d
  intro i hi
  obtain ⟨x,y,z,_,xi,iy,yn,nz,zw,xy,yz,xz⟩ := d.tripod (fun j=>by rw [O.refl]; omega) (Nat.zero_le i) hi (by simp [all,gaps_len])
  rw [regular x (by omega),regular y yn] at xy
  rw [regular x (by omega)] at xz
  have len := a.iso x y (by omega) yn
  have left := near x (by omega)
  have right := near y yn
  have t := O.triangle (a.v x) (p x) (p y)
  have u := O.triangle (a.v x) (p y) (a.v y)
  rw [O.symm (p y) (a.v y)] at u
  change O.d (a.v x) (a.v y)=y-x at len
  change O.d (a.v x) (p x)≤P at left
  change O.d (a.v y) (p y)≤P at right
  have nearX := a.iso x i xi hi
  change O.d (a.v x) (a.v i)=i-x at nearX
  have go := O.triangle (a.v i) (a.v x) (p x)
  rw [O.symm (a.v i) (a.v x)] at go
  have endp := O.triangle (a.v i) (p x) (q z)
  exact ⟨q z,last z nz,by change O.d (a.v i) (q z)≤3*P+2*B; omega⟩

#print axioms polygon_near
end WellNestedWordProblem.Geometry.Quasiconvex
