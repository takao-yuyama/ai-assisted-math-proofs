import WNGraphPairBoundaryCycles
namespace WellNestedWordProblem.GraphPair
variable {S I T:Type} {P:Stars S I T}

/-- Splitting a local Whitehead graph into its actual pieces may
introduce several vertices over a star and several edges over a single
middle edge. The local incidence maps remember which ones meet. -/
structure Expansion (P:Stars S I T) where
  verts : S→ℕ
  sheets : I→ℕ
  outSite : ∀s i,Fin (P.outgoing s i)→Fin (sheets i)→Fin (verts s)
  inSite : ∀s i,Fin (P.incoming s i)→Fin (sheets i)→Fin (verts s)

abbrev Expansion.V (A:Expansion P) (x:S→ℕ) := Incidences x A.verts
abbrev Expansion.E (A:Expansion P) (x:S→ℕ) := Σi,Incidences x (fun s=>P.outgoing s i)×Fin (A.sheets i)

def Expansion.initial (A:Expansion P) {x:S→ℕ} (e:A.E x) : A.V x :=
  ⟨e.2.1.1,e.2.1.2.1,A.outSite _ _ e.2.1.2.2 e.2.2⟩
def Expansion.terminal (A:Expansion P) {x:S→ℕ} (g:Gluing P x) (e:A.E x) : A.V x :=
  let u := g.matchEdge e.1 e.2.1
  ⟨u.1,u.2.1,A.inSite _ _ u.2.2 e.2.2⟩
def Expansion.forget (A:Expansion P) {x:S→ℕ} (e:A.E x) : Edges P x := ⟨e.1,e.2.1⟩

theorem Expansion.endpoints (A:Expansion P) {x:S→ℕ} (g:Gluing P x) (e:A.E x) :
    origin (A.initial e)=g.src (A.forget e) ∧ origin (A.terminal g e)=g.dst (A.forget e) := ⟨rfl,rfl⟩

variable [Fintype S] [Fintype I]

def Expansion.eulerWeight (A:Expansion P) (s:S) : ℚ :=
  (∑i,(P.outgoing s i:ℚ)*A.sheets i)-(A.verts s:ℚ)

/-- The objective on star counts is the negative Euler characteristic
of the assembled finite graph, computed with all edge sheets. -/
theorem Expansion.euler_count (A:Expansion P) (x:S→ℕ) :
    rationalTotal A.eulerWeight x=(Fintype.card (A.E x):ℚ)-(Fintype.card (A.V x):ℚ) := by
  classical
  have edges : Fintype.card (A.E x)=∑i,(total (fun s=>P.outgoing s i) x)*A.sheets i := by
    simp [Expansion.E,Fintype.card_sigma,total]
  rw [edges,incidence_count]
  simp only [rationalTotal,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Expansion.eulerWeight,
    mul_sub,Finset.sum_sub_distrib,total,Nat.cast_sum,Nat.cast_mul]
  congr 1
  simp_rw [Finset.mul_sum,Finset.sum_mul,←mul_assoc]
  exact Finset.sum_comm

/-- One actual finite expanded multigraph and boundary gluing maximizes
minus Euler characteristic divided by common boundary degree. -/
theorem maximal_graph (A:Expansion P) (base:T) (covers:∀s:S,∃t,0<P.turns s t)
    (live:∃x∈solutions (defect P base),x≠0) :
    ∃(w:S→ℕ) (_:Gluing P w) (n:ℕ),0<n ∧
      (∀t,Fintype.card (Incidences w (fun s=>P.turns s t))=n) ∧
      ∀(x:S→ℕ) (_:Gluing P x) (d:ℕ),0<d → (∀t,Fintype.card (Incidences x (fun s=>P.turns s t))=d) →
        ((Fintype.card (A.E x):ℚ)-Fintype.card (A.V x))/d≤((Fintype.card (A.E w):ℚ)-Fintype.card (A.V w))/n := by
  simpa only [A.euler_count] using maximal_gluing P base A.eulerWeight covers live

end WellNestedWordProblem.GraphPair
#print axioms WellNestedWordProblem.GraphPair.maximal_graph
