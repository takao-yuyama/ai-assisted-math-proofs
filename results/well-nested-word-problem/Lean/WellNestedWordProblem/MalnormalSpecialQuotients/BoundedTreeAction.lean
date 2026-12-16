import WNPlaneRootedTreeAction
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! A type-preserving group acting on a tree has a common fixed
vertex as soon as one orbit is bounded. The orbit may be infinite
and the tree need not be locally finite. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeCenter
open SimpleGraph
noncomputable section
variable {G V:Type} [Group G] [MulAction G V] (X:SimpleGraph V)
def radii (S:Set V) (x:V):Set Nat:={n|∃y∈S,X.dist y x=n}
def radius (S:Set V) (x:V):Nat:=sSup (radii X S x)
variable {S:Set V} (bounded:∀x,BddAbove (radii X S x)) (nonempty:S.Nonempty)
include bounded nonempty in
theorem attained (x:V):∃y∈S,X.dist y x=radius X S x:=by
  obtain ⟨y,hy⟩:=nonempty
  have present:(radii X S x).Nonempty:=⟨_,y,hy,rfl⟩
  exact Nat.sSup_mem present (bounded x)
include bounded in
theorem at_most {x y:V} (hy:y∈S):X.dist y x≤radius X S x:=le_csSup (bounded x) ⟨y,hy,rfl⟩

include bounded nonempty in
theorem strict_middle (tree:X.IsTree) {a m b:V} (am:X.Adj m a) (bm:X.Adj m b) (diff:a≠b):
    radius X S m<max (radius X S a) (radius X S b):=by
  obtain ⟨y,hy,e⟩:=attained X bounded nonempty m
  have da:=at_most X bounded (x:=a) hy
  have db:=at_most X bounded (x:=b) hy
  rcases tree.dist_eq_dist_add_one_of_adj y am with h|h <;> rcases tree.dist_eq_dist_add_one_of_adj y bm with k|k
  · exact False.elim (diff (WNPlane.TreeAction.down_unique tree y m a b am bm h.symm k.symm))
  all_goals omega

include bounded nonempty in
theorem minimal_adj (tree:X.IsTree) (x y:V) (mx:∀v,radius X S x≤radius X S v)
    (my:∀v,radius X S y≤radius X S v):X.dist x y≤1:=by
  obtain ⟨p,simple,len⟩:=tree.connected.exists_path_of_dist x y
  by_contra! far
  have two:2≤p.length:=by omega
  let f (i:Nat):=radius X S (p.getVert i)
  have base:f 0≤f 1:=by simpa only [f,p.getVert_zero] using mx (p.getVert 1)
  have rise (i) (hi:i+2≤p.length) (weak:f i≤f (i+1)):f (i+1)<f (i+2):=by
    have ne:p.getVert i≠p.getVert (i+2):=by
      intro eq
      have e:=simple.getVert_injOn (by change i≤p.length;omega) (by change i+2≤p.length;omega) eq;omega
    have strict:=strict_middle X bounded nonempty tree (p.adj_getVert_succ (by omega:i<p.length)).symm
        (p.adj_getVert_succ (by omega:i+1<p.length)) ne
    change f (i+1)<max (f i) (f (i+2)) at strict;omega
  have above (i) (hi:i+2≤p.length):f 0<f (i+2) ∧ f (i+1)<f (i+2):=by
    induction i with
    | zero=>have h:=rise 0 hi base;exact ⟨base.trans_lt h,h⟩
    | succ i ih=>obtain ⟨a,b⟩:=ih (by omega);have h:=rise (i+1) hi b.le;exact ⟨a.trans h,h⟩
  have gone:f 0<f p.length:=by simpa only [Nat.sub_add_cancel two] using (above (p.length-2) (by omega)).1
  have ne:=my x;simp [f] at gone;omega

theorem bounded_fixed (tree:X.IsTree) (iso:∀g:G,∀u v:V,X.dist (g•u) (g•v)=X.dist u v)
    (typePreserving:∀g:G,∀v:V,¬X.Adj v (g•v)) (o:V) (B:Nat) (bound:∀g:G,X.dist o (g•o)≤B):
    ∃x:V,∀g:G,g•x=x:=by
  classical
  let S:Set V:=Set.range (fun g:G=>g•o)
  have nonempty:S.Nonempty:=⟨o,1,one_smul G o⟩
  have bounded (x:V):BddAbove (radii X S x):=by
    refine ⟨B+X.dist o x,?_⟩
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    have tri:=(tree.connected (g•o) o).dist_triangle_left x
    rw [X.dist_comm (u:=g•o) (v:=o)] at tri
    exact tri.trans (Nat.add_le_add_right (bound g) _)
  have stable (g:G) (x:V):radius X S (g•x)=radius X S x:=by
    apply congrArg sSup
    ext n
    constructor
    · rintro ⟨_,⟨h,rfl⟩,e⟩
      exact ⟨(g⁻¹*h)•o,⟨_,rfl⟩,by have v:=iso g ((g⁻¹*h)•o) x;rw [smul_smul,mul_inv_cancel_left] at v;exact v.symm.trans e⟩
    · rintro ⟨_,⟨h,rfl⟩,e⟩
      exact ⟨(g*h)•o,⟨_,rfl⟩,by rw [←smul_smul,iso];exact e⟩
  have exists_:∃n:Nat,∃x:V,radius X S x=n:=⟨_,o,rfl⟩
  obtain ⟨x,ex⟩:=Nat.find_spec exists_
  have minimum (y:V):radius X S x≤radius X S y:=ex ▸ Nat.find_min' exists_ ⟨y,rfl⟩
  refine ⟨x,?_⟩
  intro g
  have near:=minimal_adj X bounded nonempty tree x (g•x) minimum (fun y=>(stable g x) ▸ minimum y)
  have no:X.dist x (g•x)≠1:=fun e=>typePreserving g x (SimpleGraph.dist_eq_one_iff_adj.mp e)
  exact ((tree.connected x (g•x)).dist_eq_zero_iff.mp (by omega)).symm

#print axioms bounded_fixed
end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeCenter
