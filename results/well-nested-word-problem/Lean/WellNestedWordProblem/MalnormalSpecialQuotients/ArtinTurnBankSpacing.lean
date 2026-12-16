import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinTurnChambers
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPhysicalWallSpread
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteWallCoarsening

/-! Finite Artin refinements separate both banks of distinct
elevations of a single finite hyperplane. This gives a
uniform long-turn bound for the actual turn chambers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section

variable {L V : Type} {E : L→L→Prop} {a : L} {X : Local E V} {o : V}

private theorem carry_from_terminal {x y u : V} (e : X.edge a x y)
    {g : Artin (LabelRestriction.graph E (DoubleDot.link E a))}
    (p : Path (LabelRestriction.sublocal (DoubleDot.link E a) X) y g u) :
    ∃ (v : V) (f : X.edge a v u),wall X a e=wall X a f ∧
      Path (LabelRestriction.sublocal (DoubleDot.link E a) X) x g v := by
  have independent {b : L} (comm : DoubleDot.link E a b) : Independent (X.edge a) (X.edge b) :=
    comm.elim (X.corners a b) (fun atB=>(X.corners b a atB).symm)
  induction p with
  | nil => exact ⟨x,e,rfl,.nil _⟩
  | @plus u v g b _ old ih =>
    obtain ⟨t,ut,same,read⟩ := ih
    obtain ⟨z,tz,zv⟩ := (independent b.property).np ut old
    exact ⟨z,zv,same.trans (parallel X false true a b.val b.property ut old tz zv),read.plus b tz⟩
  | @minus u v g b _ old ih =>
    obtain ⟨t,ut,same,read⟩ := ih
    obtain ⟨z,zt,zv⟩ := (independent b.property).nn ut old
    exact ⟨z,zv,same.trans (parallel X false false a b.val b.property ut old zt zv),read.minus b zt⟩

variable [Finite V]

theorem developed_edge_at_terminal_wall_bank (d : DevelopedEdge X o a) (x : sites X o)
    (inside : x∈d.turnBank false) :
    ∃ u : DevelopedEdge X o a,u.terminal=x ∧ u.physicalWall=d.physicalWall := by
  let g := d.terminal.val⁻¹*x.val
  let S := DoubleDot.link E a
  have same : (QuotientGroup.mk d.terminal.val : Index E a)=QuotientGroup.mk x.val :=
    (show (QuotientGroup.mk x.val : Index E a)=QuotientGroup.mk d.terminal.val from inside).symm
  have member : g∈Artin.inducedSubgroup E S := QuotientGroup.eq.mp same
  obtain ⟨h,read⟩ := (show g∈(LabelRestriction.inclusion E S).range from
    (LabelRestriction.range_eq S).symm ▸ member)
  have ordinary : Path X (proj X o d.terminal) (LabelRestriction.inclusion E S h) (proj X o x) := by
    rw [read]
    exact (reaches X o d.terminal).reverse.append (reaches X o x)
  have linkPath := LabelRestriction.restrict_path S X ordinary
  obtain ⟨v,e,_,along⟩ := carry_from_terminal d.projects linkPath
  have p : Path X o (d.initial.val*g) v := by
    rw [←read]
    exact (reaches X o d.initial).append (LabelRestriction.extend_path S X along)
  let y : sites X o := ⟨d.initial.val*g,v,p⟩
  have yProj : proj X o y=v := proj_of_path X y p
  have commute := central E a member
  have plus : x.val=y.val*gen E a := by
    change x.val=d.initial.val*g*gen E a
    rw [mul_assoc,←commute.eq,←mul_assoc,←d.advance,mul_inv_cancel_left]
  let u : DevelopedEdge X o a := ⟨y,x,plus,yProj.symm ▸ e⟩
  have yCoset : (QuotientGroup.mk y.val : Index E a)=QuotientGroup.mk d.initial.val :=
    QuotientGroup.mk_mul_of_mem d.initial.val member
  exact ⟨u,rfl,congrArg (Sigma.mk a) yCoset⟩

theorem developed_edge_at_turn_bank (d : DevelopedEdge X o a) (x : sites X o)
    (s : Bool) (inside : x∈d.turnBank s) :
    ∃ u : DevelopedEdge X o a,u.physicalWall=d.physicalWall ∧ (if s then u.initial else u.terminal)=x := by
  cases s
  · obtain ⟨u,end_,same⟩ := developed_edge_at_terminal_wall_bank d x inside
    exact ⟨u,same,end_⟩
  · obtain ⟨u,begin,same⟩ := developed_edge_at_positive_wall_origin X o d x inside
    exact ⟨u,same,begin⟩

private theorem base_label_of_physical_wall (d u : DevelopedEdge X o a)
    (same : u.physicalWall=d.physicalWall) : wall X a u.projects=wall X a d.projects := by
  let π : Artin E→*PUnit := 1
  have eq : (QuotientGroup.mk u.initial.val : Index E a)=QuotientGroup.mk d.initial.val :=
    eq_of_heq (Sigma.mk.inj_iff.mp same).2
  exact congrArg (forgetWall X π) (same_physical_wall_gives_same_finite_wall X π o u d eq)

theorem different_turn_banks_are_far (R : ℕ) (apart : WallOriginsSeparate X o (R+2))
    (u v : DevelopedEdge X o a) (same : wall X a u.projects=wall X a v.projects)
    (different : u.physicalWall≠v.physicalWall) {x y : sites X o} {s t : Bool}
    (atX : x∈u.turnBank s) (atY : y∈v.turnBank t) : R<(metric X o).d x y := by
  obtain ⟨f,physF,start⟩ := developed_edge_at_turn_bank u x s atX
  obtain ⟨g,physG,finish⟩ := developed_edge_at_turn_bank v y t atY
  have near (d : DevelopedEdge X o a) (b : Bool) :
      (metric X o).d d.initial (if b then d.initial else d.terminal)≤1 := by
    cases b
    · exact (step_one E ⟨(a,true),d.advance⟩).le
    · exact ((metric X o).refl _).le.trans (Nat.zero_le _)
  have h₁ : (metric X o).d f.initial x≤1 := start ▸ near f s
  have h₂ : (metric X o).d y g.initial≤1 := by
    rw [(metric X o).symm y]
    exact finish ▸ near g t
  by_contra! short
  have distance : dist E f.initial.val g.initial.val≤R+2 := by
    change (metric X o).d f.initial g.initial≤R+2
    have p := (metric X o).triangle f.initial x g.initial
    have q := (metric X o).triangle x y g.initial
    omega
  have same_ := (base_label_of_physical_wall u f physF).trans (same.trans (base_label_of_physical_wall v g physG).symm)
  have coords := apart a f.initial g.initial _ _ f.projects g.projects same_ distance
  exact different (physF.symm.trans ((congrArg (Sigma.mk a) coords).trans physG))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.different_turn_banks_are_far
