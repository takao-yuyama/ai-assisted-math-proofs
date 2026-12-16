import WellNestedWordProblem.RelativeSurfaceMaps.CyclicIndices
import WNSurfaceGraphCoveredFreeStars
import WellNestedWordProblem.RelativeSurfaceMaps.DirectionMass
namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam WellNestedWordProblem.BassSerre MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {I J P C H U:Type} {X Y:I→Type} [Group H] {t:Rooted U}

/-- Coordinates for a relative graph of surfaces before clearing
cyclic edge indices. At a marked cylinder the direction set may be a
singleton. Multiple circles over the same edge orbit retain their
individual degrees and their stars in the source vertex group. -/
structure Pieces (a:Action H U t) (X Y:I→Type) (P C:Type) where
  word:∀i,Y i→Word (X i)
  once:∀i,Function.Bijective (letterAt (word i))
  vertexMap:∀i,FreeGroup (X i)→*H
  injective:∀i,Function.Injective (vertexMap i)
  node:I→U
  fix:∀i x,a.act (vertexMap i x) (node i)=node i
  root:C→H
  unbounded:∀c,¬IsOfFinOrder (root c)
  center:C→U
  fixed:∀c,a.act (root c) (center c)=center c
  circle:P→C
  index:P→ℕ
  ipos:∀p,0 < index p
  port:((i:I)×Y i)→P
  deg:((i:I)×Y i)→ℕ
  positive:∀j,0<deg j
  point:Directions index→U
  adj:∀q,t.Adj (point q) (center (circle q.1))
  different:∀p q,circle p.1=circle q.1→p≠q→point p≠point q
  frame:∀j,Fin (index (port j))→H
  sign:((i:I)×Y i)→Bool
  reads:∀j k,vertexMap j.1 (value FreeGroup.of (word j.1 j.2))=
    frame j k*signed (sign j) ((root (circle (port j)))^(index (port j)*deg j))*(frame j k)⁻¹
  approach:∀j k,a.act (frame j k)⁻¹ (node j.1)=point ⟨port j,k⟩
  neighbor:∀i,Y i→U
  lands:∀j k,a.act (frame j k) (center (circle (port j)))=neighbor j.1 j.2
  stars:∀i j k x,a.act (vertexMap i x) (neighbor i j)=neighbor i k→
    j=k ∧ x∈Subgroup.zpowers (value FreeGroup.of (word i k))

variable {a:Action H U t} (A:Pieces a X Y P C)
abbrev APort:=(i:I)×Y i
abbrev Pieces.PieceWord (j:APort (Y:=Y)):=value FreeGroup.of (A.word j.1 j.2)
def Pieces.amount (j:APort (Y:=Y)):=A.index (A.port j)*A.deg j

structure Periods where
  Q:I→Type
  [grp:∀i,Group (Q i)]
  [finite:∀i,Fintype (Q i)]
  quotient:∀i,FreeGroup (X i)→*Q i
  onto:∀i,Function.Surjective (quotient i)
  K:C→ℕ
  positive:∀c,0<K c
  clock:∀j:APort (Y:=Y),orderOf (quotient j.1 (A.PieceWord j))*A.amount j=K (A.circle (A.port j))
attribute [instance] Periods.grp Periods.finite

/-- A single quotient of the ambient free group clears all cyclic
indices simultaneously. Each vertex uses the image of its own group
in that quotient. -/
theorem synchronized [Fintype I] [∀i,Fintype (Y i)] [Fintype C] {E:Type} [Fintype E] [DecidableEq E]
    (basis:H≃*FreeGroup E):Nonempty (Periods A):=by
  classical
  let D:=∏j:APort (Y:=Y),A.amount j
  let _:NeZero D:=⟨(Finset.prod_pos (fun j _=>Nat.mul_pos (A.ipos _) (A.positive _))).ne'⟩
  have non (c:C):basis (A.root c)≠1:=by
    intro eq
    exact A.unbounded c (by rw [show A.root c=1 from basis.injective (eq.trans basis.map_one.symm)];exact IsOfFinOrder.one)
  obtain ⟨T,ft,f,h⟩:=CyclicCover.finite_permutation_cover (fun c=>basis (A.root c)) non D
  let π:=f.comp basis.toMonoidHom
  let m (i:I):=π.comp (A.vertexMap i)
  let K (c:C):=orderOf (π (A.root c))
  have clock (j:APort (Y:=Y)):orderOf ((m j.1).rangeRestrict (A.PieceWord j))*A.amount j=K (A.circle (A.port j)):=by
    let c:=A.circle (A.port j)
    let k:Fin (A.index (A.port j)):=⟨0,A.ipos _⟩
    let g:=π (A.root c)
    let z:=π (A.frame j k)
    let v:=signed (A.sign j) (g^A.amount j)
    have eq:m j.1 (A.PieceWord j)=MulAut.conj z v:=by
      change π (A.vertexMap j.1 (A.PieceWord j))=_
      rw [A.reads j k,map_mul,map_mul,map_inv,←signed_map,map_pow]
      rfl
    have ord:orderOf (m j.1 (A.PieceWord j))=orderOf (g^A.amount j):=by
      rw [eq,MulEquiv.orderOf_eq]
      cases b:A.sign j <;> simp [v,b,signed]
    have dvd:A.amount j∣orderOf g:=(Finset.dvd_prod_of_mem (fun i=>A.amount i) (Finset.mem_univ j)).trans (h c)
    rw [Subgroup.orderOf_mk]
    change orderOf (m j.1 (A.PieceWord j))*A.amount j=orderOf g
    have amountPos:0<A.amount j:=Nat.mul_pos (A.ipos _) (A.positive _)
    rw [ord,orderOf_pow_of_dvd amountPos.ne' dvd]
    exact Nat.div_mul_cancel dvd
  exact ⟨⟨fun i=>(m i).range,fun i=>(m i).rangeRestrict,fun i=>(m i).rangeRestrict_surjective,K,fun _=>orderOf_pos _,clock⟩⟩
#print axioms synchronized
end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas
