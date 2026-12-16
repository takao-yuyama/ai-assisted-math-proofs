import WellNestedWordProblem.CubicalGeometry.WallFaceGluing

/-! A symmetry of the finite-neighborhood wall graph transports
chamber types. The transport commutes with extracting a chamber
type from a colouring and composes in the order of pullback. -/
namespace WellNestedWordProblem.CubicalGeometry.WallColoring

variable {Z : Type} (N : Z→Finset Z) (k : ℕ)

def wallTypePull {n : ℕ} (f : Z≃Z) (moves : ∀ x y,y∈N x ↔ f y∈N (f x))
    (v : Z) : WallType N k (f v) n → WallType N k v n :=
  Quotient.map (fun c=>c ∘ f) (fun c d same=>(same_natural N f moves k v c d).mpr same)

def chamberTypePull {s t : Finset Z} (f : Z≃Z)
    (moves : ∀ x y,y∈N x ↔ f y∈N (f x))
    (maps : ∀ x∈s,f x∈t) (d : ChamberType N k t) : ChamberType N k s :=
  fun v=>wallTypePull N k f moves v.val (d ⟨f v.val,maps v.val v.property⟩)

theorem chamber_type_pull_color {s t : Finset Z} (f : Z≃Z)
    (moves : ∀ x y,y∈N x ↔ f y∈N (f x))
    (maps : ∀ x∈s,f x∈t) (c : Z→Fin (k+1)) :
    chamberTypePull N k f moves maps (chamberType N k t c)=chamberType N k s (c ∘ f) := rfl

theorem chamber_type_pull_refl {s : Finset Z} (d : ChamberType N k s) :
    chamberTypePull N k (Equiv.refl Z) (fun _ _=>Iff.rfl) (fun _ h=>h) d=d := by
  funext v
  change wallTypePull N k (Equiv.refl Z) (fun _ _=>Iff.rfl) v.val (d v)=d v
  obtain ⟨c,value⟩ := Quotient.mk_surjective (d v)
  rw [←value]
  rfl

theorem chamber_type_pull_trans {s t u : Finset Z} (f h : Z≃Z)
    (fMoves : ∀ x y,y∈N x ↔ f y∈N (f x)) (hMoves : ∀ x y,y∈N x ↔ h y∈N (h x))
    (fMaps : ∀ x∈s,f x∈t) (hMaps : ∀ x∈t,h x∈u) (d : ChamberType N k u) :
    chamberTypePull N k f fMoves fMaps (chamberTypePull N k h hMoves hMaps d) =
      chamberTypePull N k (f.trans h) (fun x y=>(fMoves x y).trans (hMoves (f x) (f y)))
        (fun x hx=>hMaps (f x) (fMaps x hx)) d := by
  funext v
  let w : u := ⟨h (f v.val),hMaps _ (fMaps _ v.property)⟩
  change wallTypePull N k f fMoves v.val (wallTypePull N k h hMoves (f v.val) (d w)) =
    wallTypePull N k (f.trans h) _ v.val (d w)
  obtain ⟨c,value⟩ := Quotient.mk_surjective (d w)
  rw [←value]
  rfl

end WellNestedWordProblem.CubicalGeometry.WallColoring

#print axioms WellNestedWordProblem.CubicalGeometry.WallColoring.chamber_type_pull_trans
