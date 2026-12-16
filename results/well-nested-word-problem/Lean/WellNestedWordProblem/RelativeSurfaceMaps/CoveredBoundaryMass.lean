import WellNestedWordProblem.RelativeSurfaceMaps.CoveredBoundaryPieces
import WellNestedWordProblem.RelativeSurfaceMaps.FamilyFiberSums
import WellNestedWordProblem.RelativeSurfaceMaps.CoverRank
namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.Periods
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam WellNestedWordProblem.BassSerre MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {I P C H U:Type} {X Y:I→Type} [Group H] {t:Rooted U} {a:Action H U t} {A:Pieces a X Y P C}
variable [Fintype I] [Fintype P] [∀i,Fintype (Y i)] (D:Periods A)

noncomputable def scale:= (∏i,D.size i)*repeatSize A.index
theorem scale_pos:0<D.scale:=Nat.mul_pos (Finset.prod_pos (fun _ _=>Nat.card_pos)) (Finset.prod_pos (fun p _=>A.ipos p))

theorem old_mass (n:ℕ) (h:∀p,total A.port A.deg p=n) (p:P):
    total A.port A.amount p=n*A.index p:=by
  classical
  rw [←h p,sum_over,sum_over,Finset.sum_mul]
  apply Finset.sum_congr rfl
  rintro ⟨q,eq⟩ _
  change A.index (A.port q)*A.deg q=A.deg q*A.index p
  rw [eq,Nat.mul_comm]

theorem raw_mass (n:ℕ) (h:∀p,total A.port A.deg p=n) (p:Directions A.index):
    Nat.card (Ends D.dir p)*D.K (A.circle p.1)=D.scale*n:=by
  classical
  let tag':=direction D.tag A.index
  let e:=WellNestedWordProblem.RelativeSurfaceMaps.restrictEquiv D.shuffle tag' D.dir (fun _=>rfl) p
  rw [←Nat.card_congr e]
  have eq:=geometric_direction_mass A.circle A.port (Sigma.fst:APort (Y:=Y)→I) D.size A.amount
    (fun j=>Components (D.quotient j.1 (A.PieceWord j))) A.index D.K (fun j=>orderOf (D.quotient j.1 (A.PieceWord j)))
    (fun j=>from_deck _) D.clock n (old_mass n h) p.1 p.2
  change Nat.card (Ends tag' p)*D.K (A.circle p.1)=_ at eq
  rw [eq];unfold scale;ac_rfl

theorem equal_mass (n:ℕ) (h:∀p,total A.port A.deg p=n) {p q:Directions A.index} (eq:A.circle p.1=A.circle q.1):
    Nat.card (Ends D.dir p)=Nat.card (Ends D.dir q):=by
  have m:=D.raw_mass n h p
  rw [eq] at m
  exact Nat.eq_of_mul_eq_mul_right (D.positive _) (m.trans (D.raw_mass n h q).symm)

theorem euler [∀i,Fintype (X i)]:
    (∑i:D.Copies,((Nat.card (D.alphabet i):ℤ)-1))=(D.scale:ℤ)*(∑i,((Nat.card (X i):ℤ)-1)):=by
  classical
  rw [Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  have up (x:Fin (copies D.size i)×Fin (repeatSize A.index)):
      (Nat.card (D.alphabet ⟨i,x⟩):ℤ)-1=(D.size i:ℤ)*((Nat.card (X i):ℤ)-1):=by
    simpa only [size,Nat.card_eq_fintype_card] using cover_rank (D.quotient i) (D.tree i)
  simp only [up,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  have sc:copies D.size i*D.size i=∏v,D.size v:=Nat.div_mul_cancel (Finset.dvd_prod_of_mem D.size (Finset.mem_univ i))
  have cast:(copies D.size i:ℤ)*(D.size i:ℤ)=((∏v,D.size v:ℕ):ℤ):=by exact_mod_cast sc
  dsimp only [scale];push_cast at *
  linear_combination ((repeatSize A.index:ℤ)*((Nat.card (X i):ℤ)-1))*cast
#print axioms raw_mass
#print axioms euler
end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.Periods
