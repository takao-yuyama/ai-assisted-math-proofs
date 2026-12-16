import WNGraphPairStarGluing
namespace WellNestedWordProblem.GraphPair
variable {S I T:Type}

abbrev LocalTracks (q:S→I→ℕ) (a:I→T→ℕ) (s:S) (t:T) := Σi,Fin (q s i) × Fin (a i t)
abbrev Tracks (x:S→ℕ) (q:S→I→ℕ) (a:I→T→ℕ) (t:T) := Σi,Incidences x (fun s=>q s i) × Fin (a i t)

/-- Direction-preserving local identifications of the ends of turns
with boundary strands traversing an incident edge. Reading an edge
backwards exchanges outgoing and incoming channels. -/
structure Chart (P:Stars S I T) (next:Equiv.Perm T) where
  forward : I→T→ℕ
  backward : I→T→ℕ
  depart : ∀s t,Fin (P.turns s t) ≃ LocalTracks P.outgoing forward s t ⊕ LocalTracks P.incoming backward s t
  arrive : ∀s t,Fin (P.turns s (next t)) ≃ LocalTracks P.incoming forward s t ⊕ LocalTracks P.outgoing backward s t

def site {x:S→ℕ} {p q:S→I→ℕ} {a b:I→T→ℕ} {t:T} (v:Tracks x p a t ⊕ Tracks x q b t) : Vertices x :=
  v.elim (fun h=>origin h.2.1) (fun h=>origin h.2.1)

private def chartEquiv (x d:S→ℕ) {p q:S→I→ℕ} {a b:I→T→ℕ} {t:T}
    (h:∀s,Fin (d s) ≃ LocalTracks p a s t ⊕ LocalTracks q b s t) :
    Incidences x d ≃ Tracks x p a t ⊕ Tracks x q b t where
  toFun v := match h v.1 v.2.2 with
    | .inl ⟨i,j,k⟩ => .inl ⟨i,⟨v.1,v.2.1,j⟩,k⟩
    | .inr ⟨i,j,k⟩ => .inr ⟨i,⟨v.1,v.2.1,j⟩,k⟩
  invFun v := match v with
    | .inl ⟨i,⟨s,z,j⟩,k⟩ => ⟨s,z,(h s).symm (.inl ⟨i,j,k⟩)⟩
    | .inr ⟨i,⟨s,z,j⟩,k⟩ => ⟨s,z,(h s).symm (.inr ⟨i,j,k⟩)⟩
  left_inv := by
    rintro ⟨s,z,e⟩
    rcases eq:h s e with ⟨i,j,k⟩|⟨i,j,k⟩ <;>
      simp only [eq] <;> rw [←eq,(h s).symm_apply_apply]
  right_inv := by
    rintro (⟨i,⟨s,z,j⟩,k⟩|⟨i,⟨s,z,j⟩,k⟩) <;> simp

private theorem chart_site (x d:S→ℕ) {p q:S→I→ℕ} {a b:I→T→ℕ} {t:T}
    (h:∀s,Fin (d s) ≃ LocalTracks p a s t ⊕ LocalTracks q b s t) (v:Incidences x d) :
    site (chartEquiv x d h v)=origin v := by
  obtain ⟨s,z,e⟩ := v
  rcases eq:h s e with ⟨i,j,k⟩|⟨i,j,k⟩ <;> simp [chartEquiv,eq,site,origin]

variable {P:Stars S I T} {x:S→ℕ} {next:Equiv.Perm T}

private def cross (g:Gluing P x) (D:Chart P next) (t:T) :
    Tracks x P.outgoing D.forward t ⊕ Tracks x P.incoming D.backward t ≃
    Tracks x P.incoming D.forward t ⊕ Tracks x P.outgoing D.backward t :=
  Equiv.sumCongr (Equiv.sigmaCongrRight (fun i=>(g.matchEdge i).prodCongr (Equiv.refl _)))
    (Equiv.sigmaCongrRight (fun i=>(g.matchEdge i).symm.prodCongr (Equiv.refl _)))

def successor (g:Gluing P x) (D:Chart P next) (t:T) :
    Incidences x (fun s=>P.turns s t) ≃ Incidences x (fun s=>P.turns s (next t)) :=
  (chartEquiv x _ (fun s=>D.depart s t)).trans ((cross g D t).trans (chartEquiv x _ (fun s=>D.arrive s t)).symm)

def boundaryPermutation (g:Gluing P x) (D:Chart P next) :
    Equiv.Perm (Σt,Incidences x (fun s=>P.turns s t)) :=
  Equiv.sigmaCongr next (successor g D)

/-- The assembled permutation lifts the target multicycle, and its
transitions actually traverse edges of the assembled middle graph. -/
theorem successor_edge (g:Gluing P x) (D:Chart P next) (t:T) (v:Incidences x (fun s=>P.turns s t)) :
    ∃e:Edges P x,(g.src e=origin v ∧ g.dst e=origin (successor g D t v)) ∨
      (g.dst e=origin v ∧ g.src e=origin (successor g D t v)) := by
  let w := chartEquiv x _ (fun s=>D.depart s t) v
  have before : site w=origin v := chart_site x _ _ _
  have after : site (cross g D t w)=origin (successor g D t v) := by
    let m := chartEquiv x _ (fun s=>D.arrive s t)
    have r := chart_site x _ (fun s=>D.arrive s t) (m.symm (cross g D t w))
    change site (m (m.symm _))=origin _ at r
    rw [m.apply_symm_apply] at r; exact r
  rcases eq:w with ⟨i,h,k⟩|⟨i,h,k⟩
  · rw [eq] at before after
    exact ⟨⟨i,h⟩,Or.inl ⟨before,after⟩⟩
  · rw [eq] at before after
    refine ⟨⟨i,(g.matchEdge i).symm h⟩,Or.inr ⟨?_,after⟩⟩
    change origin (g.matchEdge i ((g.matchEdge i).symm h))=origin v
    rw [(g.matchEdge i).apply_symm_apply]; exact before

end WellNestedWordProblem.GraphPair
#print axioms WellNestedWordProblem.GraphPair.successor_edge
