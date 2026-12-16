import WellNestedWordProblem.RelativeSurfaceMaps.SewingRank

namespace WellNestedWordProblem.SurfaceGraph.Count.Seams
variable {P V E:Type} [Group P] (s:Seams P V E)

def allErrors:(V→Lamp)→*(E→Lamp) where
  toFun a e:=FreeGroup.lift a (s.first e)*(FreeGroup.lift a (s.second e))⁻¹
  map_one':=by
    have eq:FreeGroup.lift (1:V→Lamp)=1:=FreeGroup.ext_hom _ _ (fun _=>by simp)
    funext e;simp [eq]
  map_mul' a b:=by
    have eq:FreeGroup.lift (a*b)=FreeGroup.lift a*FreeGroup.lift b:=FreeGroup.ext_hom _ _ (fun _=>by simp)
    funext e;simp [eq,mul_comm,mul_left_comm,mul_assoc]

theorem rank_lower {B:Type} [Finite V] [Finite E] [Finite B] (b:FreeGroup B≃*P) (univ:s.Realizes):Nat.card V≤Nat.card B:=by
  classical
  let K:=s.allErrors.ker
  have match_ (a:K) (e:E):FreeGroup.lift a.val (s.first e)=FreeGroup.lift a.val (s.second e):=
    mul_inv_eq_one.mp (congrFun (show s.allErrors a.val=1 from a.property) e)
  let χ (p:K×(E→Lamp)):P→*Lamp:=(univ p.1.val p.2 (match_ p.1)).choose
  have reads (p:K×(E→Lamp)): (∀i,χ p (s.vertex i)=p.1.val i) ∧ ∀e,χ p (s.seam e)=p.2 e:=(univ _ _ (match_ p.1)).choose_spec
  let encode (p:K×(E→Lamp)) (i:B):=χ p (b (FreeGroup.of i))
  have inj:Function.Injective encode:=by
    intro p q eq
    have same:(χ p).comp b.toMonoidHom=(χ q).comp b.toMonoidHom:=FreeGroup.ext_hom _ _ (congrFun eq)
    have agree (x:P):χ p x=χ q x:=by simpa using DFunLike.congr_fun same (b.symm x)
    exact Prod.ext (Subtype.ext (funext (fun v=>((reads p).1 v).symm.trans ((agree _).trans ((reads q).1 v)))))
      (funext (fun e=>((reads p).2 e).symm.trans ((agree _).trans ((reads q).2 e))))
  have upper:=Nat.card_le_card_of_injective encode inj
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,lamps] at upper
  have size:=s.allErrors.ker.card_mul_index
  rw [Subgroup.index_ker,Nat.card_fun,lamps] at size
  have small:=Nat.card_le_card_of_injective s.allErrors.range.subtype Subtype.val_injective
  rw [Nat.card_fun,lamps] at small
  apply (Nat.pow_le_pow_iff_right (by decide:1<2)).mp
  exact (size.symm.le.trans (Nat.mul_le_mul_left _ small)).trans upper

#print axioms rank_lower
end WellNestedWordProblem.SurfaceGraph.Count.Seams

namespace WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Count WellNestedWordProblem.SurfaceGraph.Spanning
variable {I E B G:Type} [Group G] {X:I→Type}
variable [Fintype I] [Fintype E] [∀i,Fintype (X i)] [Fintype B] (D:Datum X E)

/-- The Euler formula for an arbitrary finite graph of finite-rank
free groups with infinite cyclic edges and free fundamental group.
The lower bound counts characters. The upper bound uses finite wreath
products separating long powers of the edge generators. -/
theorem graph_rank (n:Represents D (inTree D.tree) G) (b:FreeGroup B≃*G)
    (live:∀e,¬IsOfFinOrder (value (n.gen.vertex (D.src e)) (D.front e))):
    Nat.card B+Nat.card I=Nat.card (Vert X)+1:=by
  classical
  let edges:=(Finset.univ:Finset E).toList
  have all (e:E):e∈edges:=Finset.mem_toList.mpr (Finset.mem_univ _)
  let m:=wordModel D (fun _=>False) edges all
  let s:=seamData m
  let k:=extend m (ignoreTree D n.gen)
  have eq:m.gen.post k=ignoreTree D n.gen:=extension ..
  have inf_ (e:E):¬IsOfFinOrder (s.rim e):=by
    intro h;apply live e
    have reads:k (s.rim e)=value (n.gen.vertex (D.src e)) (D.front e):=by
      rw [seam_rim,←val_map]
      exact congrArg (fun v:Full D _=>value (v.vertex (D.src e)) (D.front e)) eq
    rw [←reads];exact map_finite k h
  have hi:=rank_of_free s (fullBasis m n b) inf_
  have lo:=Seams.rank_lower s (fullBasis m n b) (realizing m)
  rw [Nat.card_sum] at hi lo
  have leaves:1+Nat.card (Side D)=Nat.card I:=by
    simpa only [Nat.card_sum,Nat.card_eq_fintype_card (α:={i:I // i=D.tree.tree.root}),Fintype.card_subtype_eq] using Nat.card_congr (Equiv.sumCompl (fun i:I=>i=D.tree.tree.root))
  omega

#print axioms graph_rank
end WellNestedWordProblem.SurfaceGraph.Sewing
