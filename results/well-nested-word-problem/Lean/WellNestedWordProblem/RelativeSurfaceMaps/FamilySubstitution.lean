import WellNestedWordProblem.RelativeSurfaceMaps.QuadraticFamilies
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph.Seam

variable {L I:Type} [Fintype L] {J X:L→Type} [∀l,Fintype (X l)] [∀l,Fintype (J l)]
variable (f:∀l,X l→J l) (w:∀l,X l→ℕ) (s:L→ℕ)

private theorem full_mass (sum:∀l j,total (f l) (w l) j=s l) (l:L) (j:J l):
    total (liftedPort f s) (fun x:Copies (Face:=X) s=>w x.1 x.2.2) ⟨l,j⟩=∏i,s i:=by
  classical
  rw [sum_over]
  let e:=copyFiber f s l j
  calc _=∑z:Fin (copies s l)×Ends (f l) j,w l z.2.val:=by
        apply Fintype.sum_equiv e; rintro ⟨⟨u,k,v⟩,eq⟩
        obtain rfl:u=l:=congrArg Sigma.fst eq; rfl
       _=copies s l*s l:=by
        rw [Fintype.sum_prod_type,←sum l j,sum_over]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
       _=_:=Nat.div_mul_cancel (Finset.dvd_prod_of_mem s (Finset.mem_univ l))

theorem substitution_mass (sum:∀l j,total (f l) (w l) j=s l)
    (g:((l:L)×J l)→I) (v:((l:L)×J l)→ℕ) (i:I):
    total (g∘liftedPort f s) (fun x:Copies (Face:=X) s=>v (liftedPort f s x)*w x.1 x.2.2) i=
      total g v i*(∏l,s l):=by
  classical
  rw [total_comp]
  have eq:(fun j=>v j*(total (liftedPort f s) (fun x:Copies (Face:=X) s=>w x.1 x.2.2) j))=
      (fun j=>v j*(∏l,s l)):=by funext j;rcases j with ⟨l,j⟩;rw [full_mass f w s sum l j]
  rw [eq,sum_over,sum_over,Finset.sum_mul]

variable {H:Type} [Group H] {B:L→Type} [∀l,Group (B l)] {a:I→H} {r:∀l,J l→B l}
variable (P:∀l,QuadraticFamily (r l)) (F:∀l,Hom a (r l))

abbrev Pooled:=(l:L)×Fin (copies (fun j=>(P j).sheets) l) × (P l).V
abbrev Faces (l:L):=(v:(P l).V)×(P l).J v
def arrange:((q:Pooled P)×(P q.1).J q.2.2)≃Copies (Face:=Faces P) (fun l=>(P l).sheets) where
  toFun | ⟨⟨l,k,v⟩,j⟩=>⟨l,k,⟨v,j⟩⟩
  invFun | ⟨l,k,⟨v,j⟩⟩=>⟨⟨l,k,v⟩,j⟩
  left_inv _:=rfl
  right_inv _:=rfl

noncomputable def QuadraticFamily.pool (n:ℕ) (pos:0<n)
    (degree:∀i,total (fun q:(l:L)×J l=>(F q.1).port q.2) (fun q=>(F q.1).degree q.2) i=n):QuadraticFamily a where
  V:=Pooled P
  J q:=(P q.1).J q.2.2
  piece q:=((P q.1).piece q.2.2).post (F q.1)
  sheets:=n*∏l,(P l).sheets
  positive:=Nat.mul_pos pos (Finset.prod_pos (fun l _=>(P l).positive))
  uniform i:=by
    classical
    let s (l:L):=(P l).sheets
    let f (l:L) (q:Faces P l):=((P l).piece q.1).map.port q.2
    let w (l:L) (q:Faces P l):=((P l).piece q.1).map.degree q.2
    let g (q:(l:L)×J l):=(F q.1).port q.2
    let v (q:(l:L)×J l):=(F q.1).degree q.2
    let input:=((q:Pooled P)×(P q.1).J q.2.2)
    let map_:=g∘liftedPort f s
    let wt (q:Copies (Face:=Faces P) s):=v (liftedPort f s q)*w q.1 q.2.2
    change total (map_∘arrange P) (wt∘arrange P) i=_
    rw [←degree i]
    refine Eq.trans ?_ (substitution_mass f w s (fun l=>(P l).uniform) g v i)
    let e:=restrictEquiv (arrange P) (map_∘arrange P) map_ (fun _=>rfl) i
    rw [sum_over,sum_over]; exact Fintype.sum_equiv e _ _ (fun _=>rfl)

#print axioms QuadraticFamily.pool
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
