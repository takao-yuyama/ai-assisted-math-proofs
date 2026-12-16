import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralFiniteCovers

/-! Relabel a peripheral immersion by the hyperplanes of its ambient
local model. Under wall injectivity this agrees with its intrinsic
wall relabelling on the labels that occur. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {L V : Type} {E : L→L→Prop} {X : Local E V}

def mapOriginal (P : Peripheral X) (p : Original P.Y) : Original X :=
  ⟨(p.val.1,P.vertex p.val.2.1,P.vertex p.val.2.2),P.map_edge _ p.property⟩

theorem opposite_map_original (P : Peripheral X) {p q : Original P.Y} (near : opposite P.Y p q) :
    opposite X (mapOriginal P p) (mapOriginal P q) := by
  obtain ⟨same,b,comm,around⟩ := near
  refine ⟨same,b,comm,?_⟩
  rcases around with ⟨h,k⟩|⟨h,k⟩
  · exact .inl ⟨P.map_edge b h,P.map_edge b k⟩
  · exact .inr ⟨P.map_edge b h,P.map_edge b k⟩

def mapWall (P : Peripheral X) : Hyperplane P.Y → Hyperplane X :=
  Quot.map (mapOriginal P) (fun _ _ rel => opposite_map_original P rel)

@[simp] theorem map_wall_of_edge (P : Peripheral X) (a : L) {x y : P.W} (ed : P.Y.edge a x y) :
    mapWall P (wall P.Y a ed)=wall X a (P.map_edge a ed) := rfl

theorem color_map_wall (P : Peripheral X) (w : Hyperplane P.Y) :
    color X (mapWall P w)=color P.Y w := by
  induction w using Quot.inductionOn with
  | _ p => rfl

theorem mapStep (P : Peripheral X) (s : Bool) (a : L) {x y : P.W} :
    step P.Y s a x y → step X s a (P.vertex x) (P.vertex y) := by
  cases s <;> exact P.map_edge a

theorem map_crossed (P : Peripheral X) (s : Bool) (a : L) {x y : P.W} (ed : step P.Y s a x y) :
    mapWall P (crossed P.Y s a x y ed)=crossed X s a (P.vertex x) (P.vertex y) (mapStep P s a ed) := by
  cases s <;> rfl

def relativeStep (P : Peripheral X) (s : Bool) (h : Hyperplane X) (x y : P.W) : Prop :=
  ∃ ed : step P.Y s (color X h) x y, mapWall P (crossed P.Y s (color X h) x y ed)=h

theorem relative_step_flip (P : Peripheral X) (h : Hyperplane X) :
    relativeStep P false h=Function.swap (relativeStep P true h) := rfl

private theorem relative_corners (P : Peripheral X) (s t : Bool) (h k : Hyperplane X) (c : adj X h k) :
    Corners (relativeStep P s h) (relativeStep P t k) := by
  rintro x y z ⟨xy,eqH⟩ ⟨xz,eqK⟩
  obtain ⟨w,yw,zw⟩ := signed_corners P.Y s t (color X h) (color X k) c xy xz
  have alignK := parallel P.Y t s (color X k) (color X h) (.inr c) xz xy zw yw
  have alignH := parallel P.Y s t (color X h) (color X k) (.inl c) xy xz yw zw
  exact ⟨w,⟨yw,(congrArg (mapWall P) alignK).symm.trans eqK⟩,
    ⟨zw,(congrArg (mapWall P) alignH).symm.trans eqH⟩⟩

/-- The peripheral local model with each edge carrying its ambient
hyperplane label. -/
def relativeRefined (P : Peripheral X) : Peripheral (refined X) where
  W := P.W
  vertex := P.vertex
  Y := {
    edge := relativeStep P true
    injective_edges h := ⟨fun e f => (P.Y.injective_edges _).next e.choose f.choose,
      fun e f => (P.Y.injective_edges _).prev e.choose f.choose⟩
    corners h k c := ⟨relative_corners P true true h k c,relative_corners P false true h k c,
      relative_corners P true false h k c,relative_corners P false false h k c⟩
  }
  map_edge := by
    intro h x y e
    exact ⟨mapStep P true (color X h) e.choose,(map_crossed P true _ e.choose).symm.trans e.choose_spec⟩

theorem intrinsic_edge_iff_relative (P : Peripheral X) (injective : Function.Injective (mapWall P))
    (h : Hyperplane P.Y) (x y : P.W) :
    (refined P.Y).edge h x y ↔ (relativeRefined P).Y.edge (mapWall P h) x y := by
  change (∃ ed : step P.Y true (color P.Y h) x y, crossed P.Y true (color P.Y h) x y ed=h) ↔
    ∃ ed : step P.Y true (color X (mapWall P h)) x y,
      mapWall P (crossed P.Y true (color X (mapWall P h)) x y ed)=mapWall P h
  rw [color_map_wall]
  exact exists_congr fun _ => injective.eq_iff.symm

end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.relativeRefined
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.intrinsic_edge_iff_relative
