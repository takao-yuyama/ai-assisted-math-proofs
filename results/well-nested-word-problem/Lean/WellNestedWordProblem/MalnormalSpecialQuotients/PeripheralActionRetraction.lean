import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralProjectionRetraction
import WellNestedWordProblem.MalnormalSpecialQuotients.RestrictedRelativeWallPaths
import WellNestedWordProblem.MalnormalSpecialQuotients.ActionCoverWallReadings

/-! The canonical retraction from any based finite action cover
kills the supported conjugate loops on another elevation whenever
the based wall projection has trivial loop groups. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open scoped Pointwise
noncomputable section

variable {L V S : Type} {E : L→L→Prop} [MulAction (Artin E) S]
variable {X : Local E V}

/-- The pullback of a peripheral local model to an action cover. -/
def actionPeripheral (P : Peripheral X) : Peripheral (actionCover X S) where
  W := P.W×S
  Y := actionCover P.Y S
  vertex u := (P.vertex u.1,u.2)
  map_edge a _ _ e := ⟨P.map_edge a e.1,e.2⟩

instance actionPeripheral_finite [Finite S] (P : Peripheral X) [Finite P.W] :
    Finite (actionPeripheral (S:=S) P).W := inferInstanceAs (Finite (P.W×S))

variable [Finite L] [Finite V] [Finite S]
variable (X) (o : V) (s : S) (P : Peripheral X)

private theorem restricted_loops_at_reached_action_vertex
    (p : P.W) (x : sites X o) (base : P.vertex p=proj X o x)
    (F : Set (Hyperplane (actionCover X S)))
    (trivial : ∀ z∈developedCarrierAt X o P p x, ∀ H : Subgroup (Artin E),
      (∀ g∈H, (∃ w∈developedCarrierAt X o P p x, w.val=z.val*g) ∧
        Path (CutLocal.cut (actionCover X S) Fᶜ) (actionPoint X o s z) g (actionPoint X o s z)) → H=⊥)
    (v : (actionPeripheral (S:=S) P).W) {g : Artin E}
    (start : Path (actionPeripheral (S:=S) P).Y (p,x.val⁻¹ • s) g v) :
    loops (LabelRestriction.sublocal (·∈F) (relativeRefined (actionPeripheral (S:=S) P)).Y) v=⊥ := by
  let Y := actionCover X S
  let B := actionPeripheral (S:=S) P
  let Z := relativeRefined B
  let R := LabelRestriction.sublocal (·∈F) Z.Y
  let H := (loops R v).map (relativeCutLabelHom Y F)
  have native := (project_path (show Path (actionCover P.Y S) (p,x.val⁻¹ • s) g v from start)).1
  have downstairs := B.map_path start
  have imageRoot : B.vertex (p,x.val⁻¹ • s)=actionPoint X o s x := Prod.ext base rfl
  rw [imageRoot] at downstairs
  obtain ⟨y,read,atY⟩ := lift_actionCover_path X o s x downstairs
  have inY : y∈developedCarrierAt X o P p x := ⟨⟨g,_,native⟩,read⟩
  have stays (h : Artin E) (loop : h∈loops P.Y v.1) :
      ∃ w∈developedCarrierAt X o P p x, w.val=y.val*h := by
    let q : sites P.Y p := ⟨g*h,v.1,native.append loop⟩
    have source := P.map_path (native.append loop)
    change Path X (P.vertex p) q.val (P.vertex v.1) at source
    rw [base] at source
    have pp : Path X o (x.val*q.val) (P.vertex v.1) := (reaches X o x).append source
    let w : sites X o := ⟨_,P.vertex v.1,pp⟩
    exact ⟨w,⟨q,rfl⟩,by change x.val*(g*h)=y.val*h; rw [read,mul_assoc]⟩
  have zero : H=⊥ := trivial y inY H (by
    intro h hh
    obtain ⟨w,loop,readW⟩ := hh
    have cut := relative_restricted_path_reads_in_cut B F loop
    change Path (CutLocal.cut Y Fᶜ) (B.vertex v) (relativeCutLabelHom Y F w) (B.vertex v) at cut
    rw [←atY] at cut
    rw [←readW]
    refine ⟨stays _ ?_,cut⟩
    have ambient := LabelRestriction.extend_path (·∈F) Z.Y loop
    have good := relative_peripheral_path_original B ambient
    exact (project_path (show Path (actionCover P.Y S) v (relativeCutLabelHom Y F w) v from good)).1)
  exact relative_restricted_loops_eq_bot_of_trivial_reading B F v zero

theorem action_peripheral_retraction_trivial_for_projected_labels [Finite P.W]
    (p : P.W) (x : sites X o) (base : P.vertex p=proj X o x)
    (F : Set (Hyperplane (actionCover X S)))
    (trivial : ∀ z∈developedCarrierAt X o P p x, ∀ H : Subgroup (Artin E),
      (∀ g∈H, (∃ w∈developedCarrierAt X o P p x, w.val=z.val*g) ∧
        Path (CutLocal.cut (actionCover X S) Fᶜ) (actionPoint X o s z) g (actionPoint X o s z)) → H=⊥)
    (g h : Artin (adj (actionCover X S)))
    (supported : h∈Artin.inducedSubgroup (adj (actionCover X S)) (·∈F))
    (closed : g*h*g⁻¹∈pulledStabilizer (relativeRefined (actionPeripheral (S:=S) P)).Y (p,x.val⁻¹ • s)) :
    retraction (relativeRefined (actionPeripheral (S:=S) P)).Y (p,x.val⁻¹ • s) ⟨g*h*g⁻¹,closed⟩=1 := by
  let B := actionPeripheral (S:=S) P
  let Z := relativeRefined B
  let root : Z.W := (p,x.val⁻¹ • s)
  let _ : Finite B.W := inferInstanceAs (Finite (P.W×S))
  apply LabelRestriction.retraction_of_conjugate_with_no_restricted_loop (·∈F) Z.Y root g h supported closed
  let dest := (travel Z.Y g (root,1)).1
  obtain ⟨v,k,path,_,returns⟩ := all_tracks Z.Y g root
  have eq : dest=v := congrArg Prod.fst (returns 1)
  have read := relative_peripheral_path_original B path
  have empty := restricted_loops_at_reached_action_vertex X o s P p x base F trivial v read
  change loops (LabelRestriction.sublocal (·∈F) Z.Y) dest=⊥
  rwa [eq]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.action_peripheral_retraction_trivial_for_projected_labels
