import WellNestedWordProblem.MalnormalSpecialQuotients.LocalCoverActions
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteWallCoarsening

/-! A finite sheet action, including a based cover that need not
be normal, gives compatible readings of developed walls in its
coarser voltage covers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section
variable {L V S Q : Type} {E : L→L→Prop} [MulAction (Artin E) S] [Group Q]
variable (X : Local E V) (o : V) (s : S)

def actionPoint (x : sites X o) : V×S := (proj X o x,x.val⁻¹ • s)

theorem lift_actionCover_path [Finite V] (x : sites X o) {y : V×S} {g : Artin E}
    (p : Path (actionCover X S) (actionPoint X o s x) g y) :
    ∃ z : sites X o, z.val=x.val*g ∧ actionPoint X o s z=y := by
  obtain ⟨native,read⟩ := project_path p
  have path := (reaches X o x).append native
  let z : sites X o := ⟨x.val*g,y.1,path⟩
  have base : proj X o z=y.1 :=
    (actionHom X z.val).injective ((path_action X (reaches X o z)).trans (path_action X path).symm)
  have sheet : z.val⁻¹ • s=y.2 := by
    change (x.val*g)⁻¹ • s=y.2
    simpa only [actionPoint,mul_inv_rev,mul_smul] using read.symm
  exact ⟨z,rfl,Prod.ext base sheet⟩

variable {X o} in
theorem DevelopedEdge.actionEdge [Finite V] {a : L} (d : DevelopedEdge X o a) :
    (actionCover X S).edge a (actionPoint X o s d.initial) (actionPoint X o s d.terminal) := by
  refine ⟨d.projects,?_⟩
  change d.terminal.val⁻¹ • s=(gen E a)⁻¹ • (d.initial.val⁻¹ • s)
  rw [d.advance,mul_inv_rev,mul_smul]

variable {X o} in
def DevelopedEdge.actionWall [Finite V] {a : L} (d : DevelopedEdge X o a) : Hyperplane (actionCover X S) :=
  wall _ a (d.actionEdge s)

theorem actionWall_of_edge_projection [Finite V] {a : L} (d : DevelopedEdge X o a)
    {u v : V×S} (e : (actionCover X S).edge a u v)
    (start : actionPoint X o s d.initial=u) (finish : actionPoint X o s d.terminal=v) :
    d.actionWall s=wall (actionCover X S) a e := by
  apply congrArg (Quot.mk (opposite (actionCover X S)))
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext start finish)

def actionToVoltage (ρ : Artin E→*Q) (read : S→Q)
    (each : ∀ g t, read (g⁻¹ • t)=read t*ρ g) : Peripheral (finiteCover X ρ) where
  W := V×S
  Y := actionCover X S
  vertex := fun t => (t.1,read t.2)
  map_edge := by
    intro a u v ed
    apply lift_edge X ρ a _ _ ed.1
    have eq : v.2=(gen E a)⁻¹ • u.2 := ed.2
    rw [eq,each]

theorem action_voltage_wall [Finite V] (ρ : Artin E→*Q) (read : S→Q)
    (each : ∀ g t, read (g⁻¹ • t)=read t*ρ g) (base : read s=1)
    {a : L} (d : DevelopedEdge X o a) :
    mapWall (actionToVoltage X ρ read each) (d.actionWall s)=d.finiteWall ρ := by
  have start : read (d.initial.val⁻¹ • s)=ρ d.initial.val := by rw [each,base,one_mul]
  have finish : read (d.terminal.val⁻¹ • s)=ρ (d.initial.val*gen E a) := by rw [each,base,one_mul,d.advance]
  apply congrArg (Quot.mk (opposite (finiteCover X ρ)))
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext (Prod.ext rfl start) (Prod.ext rfl finish))

theorem same_physical_wall_gives_same_action_wall [Finite V] [Finite S] {a : L}
    (u v : DevelopedEdge X o a)
    (equal : (QuotientGroup.mk u.initial.val : Index E a)=QuotientGroup.mk v.initial.val) :
    u.actionWall s=v.actionWall s := by
  let g := u.initial.val⁻¹*v.initial.val
  have inside : g∈linkGroup E a := QuotientGroup.eq.mp equal
  obtain ⟨h,reads⟩ := (show g∈(LabelRestriction.inclusion E (DoubleDot.link E a)).range
    from (LabelRestriction.range_eq (DoubleDot.link E a)).symm ▸ inside)
  have path : Path (actionCover X S) (actionPoint X o s u.initial) g
      (actionPoint X o s v.initial) := by
    have walk := Canonical.cover_path ((reaches X o u.initial).reverse.append (reaches X o v.initial))
      (u.initial.val⁻¹ • s)
    have phase : g⁻¹ • (u.initial.val⁻¹ • s)=v.initial.val⁻¹ • s := by
      rw [←mul_smul,show g⁻¹*u.initial.val⁻¹=v.initial.val⁻¹ by dsimp [g]; group]
    change Path (actionCover X S) (actionPoint X o s u.initial) g (proj X o v.initial,v.initial.val⁻¹ • s)
    rw [←phase]
    exact walk
  refine (same_wall (actionCover X S) a _ _).mpr ⟨h,?_⟩
  exact LabelRestriction.restrict_path (DoubleDot.link E a) (actionCover X S) (reads.symm ▸ path)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.action_voltage_wall
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.same_physical_wall_gives_same_action_wall
