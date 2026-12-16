import WellNestedWordProblem.MalnormalSpecialQuotients.AlternatingCombination

/-! No reduced alternating circuit exists in the incidence diagram
of convex carriers with separated black members and bounded
peripheral overlap. The chosen paths are repeated before the
linear lower bound is applied. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
variable {V A B:Type} {D:Distance V} {C Q M:Nat}
def meet (X Y:Set V):Prop:=(X∩Y).Nonempty
structure Arrangement (D:Distance V) (A B:Type) (C Q M:Nat) where
  black:A→Set V
  red:B→Set V
  black_convex:∀a,SetConvex D (black a) Q
  red_convex:∀b,SetConvex D (red b) Q
  red_inside:∀b (p:Arc D),p.first∈red b→p.last∈red b→∀i≤p.n,p.v i∈red b
  separated:∀a b,a≠b→∀x∈black a,∀y∈black b,2*allowance C Q M+3*C < D.d x y
  overlaps:∀a b,a≠b→OverlapBound D (red a) (red b) (Q+4*C) M

variable (data:Arrangement D A B C Q M)
def cycleIndex (k:Nat) (positive:0<k) (i:Nat):Fin k:=⟨i%k,Nat.mod_lt _ positive⟩
def next {k:Nat} (i:Fin k):Fin k:=cycleIndex k (Nat.zero_lt_of_lt i.isLt) (i.val+1)
theorem periodic_step {k:Nat} (positive:0<k) (i:Nat):next (cycleIndex k positive i)=cycleIndex k positive (i+1):=by
  apply Fin.ext
  change (i%k+1)%k=(i+1)%k
  exact Nat.mod_add_mod _ _ _

theorem no_reduced_circuit (geo:Geodesic D) (hyp:Rips.FourPoint D C)
    (k:Nat) (positive:0<k) (bl:Fin k→A) (red:Fin k→B)
    (one:∀i,meet (data.black (bl i)) (data.red (red i)))
    (two:∀i,meet (data.black (bl (next i))) (data.red (red i)))
    (bl_distinct:∀i,bl i≠bl (next i)) (red_distinct:∀i,red i≠red (next i)):False:=by
  classical
  choose x hx using one
  choose y hy using two
  choose arc a0 a1 an using fun i=>geo (x i) (y i)
  let idx:=cycleIndex k positive
  let n:=k*((arc (idx 0)).n+1)+1
  have step (i):next (idx i)=idx (i+1):=periodic_step positive i
  let corridor:Corridor D C Q M n:={
    black:=fun i=>data.black (bl (idx i))
    red:=fun i=>data.red (red (idx i))
    cross:=fun i=>arc (idx i)
    black_convex:=fun i _=>data.black_convex _
    red_convex:=fun i _=>data.red_convex _
    inside:=fun i _=>data.red_inside _ _ ((a0 _).symm ▸ (hx (idx i)).2) ((a1 _).symm ▸ (hy (idx i)).2)
    start:=fun i _=>(a0 _).symm ▸ (hx (idx i)).1
    finish:=fun i _=>by rw [a1,←step];exact (hy (idx i)).1
    separated:=fun i _=>data.separated _ _ (step i ▸ bl_distinct (idx i))
    overlap:=fun i _=>data.overlaps _ _ (step i ▸ red_distinct (idx i)) }
  have back:idx (n-1)=idx 0:=by
    apply Fin.ext
    change (k*((arc (idx 0)).n+1)+1-1)%k=0%k
    simp
  have growth:=no_long_return corridor geo hyp (arc (idx 0)) rfl (congrArg arc back) (by dsimp [n];omega)
  have lower:1*((arc (idx 0)).n+1)≤k*((arc (idx 0)).n+1):=Nat.mul_le_mul_right _ positive
  dsimp only [n] at growth
  omega

#print axioms no_reduced_circuit
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

