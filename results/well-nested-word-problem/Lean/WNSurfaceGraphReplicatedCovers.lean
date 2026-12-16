import WNSurfaceGraphFoldedMass
import WNSurfaceGraphQuotientPackets
import WNSurfaceGraphResidueBalance
namespace WellNestedWordProblem.SurfaceGraph.Seam
open WellNestedWordProblem.SurfaceGraph.Schreier
variable {L I C:Type} [Fintype L] [Fintype I] {Port Face:L→Type} [∀l,Fintype (Port l)] [∀l,Fintype (Face l)]
variable (at_:∀l,Face l→Port l) (degree:∀l,Face l→ℕ) (sheets:L→ℕ) (d:((l:L)×Port l)→ℕ)
variable (site:((l:L)×Port l)→C)
local notation "J" => Copies (Face:=Face) sheets
variable (owner:Copies (Face:=Face) sheets→I) (Q:I→Type) [∀i,Group (Q i)] [∀i,Finite (Q i)]
variable (rim:(j:Copies (Face:=Face) sheets)→Q (owner j))
noncomputable def liftCount (i:I):ℕ:=Nat.card (Q i)
abbrev quotientLifts (j:Copies (Face:=Face) sheets):=Components (rim j)
include sheets in
/-- Replication is performed on whole pieces, so cyclic shifts never
change the number of copies of a single boundary in isolation. -/
theorem glue_decks (K:C→ℕ) (pos:∀c,0<K c)
    (synced:∀j,orderOf (rim j)*liftedDegree at_ degree sheets d j=K (site (liftedPort at_ sheets j)))
    (per:∀l p,total (at_ l) (degree l) p=2*sheets l) (dp:∀p,0<d p)
    (two:∀c,2≤depth (whereAt site d) c) :
    let tag:=portOf (liftedPort at_ sheets) owner (liftCount Q) (quotientLifts sheets owner Q rim)
    ∃r:Equiv.Perm (Lifted owner (liftCount Q) (quotientLifts sheets owner Q rim) × Fin (repeatSize d)),∀b,
      site (tag (r b).1)=site (tag b.1) ∧ direction tag d (r b)≠direction tag d b:=by
  apply residue_rotations site (liftedPort at_ sheets) owner (liftCount Q) (liftedDegree at_ degree sheets d)
    (quotientLifts sheets owner Q rim) d K pos (fun j=>orderOf (rim j)) (fun j=>from_deck (rim j)) synced _ dp two
  rintro ⟨l,p⟩ ⟨u,q⟩ same
  rw [replicated_mass at_ degree sheets d per l p,replicated_mass at_ degree sheets d per u q]
  ac_rfl
#print axioms glue_decks
end WellNestedWordProblem.SurfaceGraph.Seam
