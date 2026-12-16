import SurfaceMCFGHoles

/-! Reduction of a uniform edge-isoperimetric inequality to connected sets,
and the subadditivity of edge boundary under gluing. -/
namespace WellNestedWordProblem.SurfaceMCFG.Patches.Mesh
variable (P : Mesh V E)

def Lower (u v : Int) : Prop := ∀k : List V,k.Nodup→v*(k.length:Int)≤u*((P.border k).length:Int)

def Separate (a b : List V) := ∀e,¬(P.Touch a e ∧ P.Touch b e)

theorem touch_append (a b : List V) (e : E) : P.Touch (a++b) e ↔ P.Touch a e ∨ P.Touch b e := by
  simp only [Touch,List.mem_append]; grind

theorem touch_end {k : List V} {e : E} (dir : Bool) (h : P.atEnd e dir∈k) : P.Touch k e := by
  cases dir with | true => exact Or.inl h | false => exact Or.inr h

theorem get_touch {k : List V} {e : E} (h : P.Touch k e) : ∃b : Bool,P.atEnd e b∈k :=
  h.elim (fun z => ⟨true,z⟩) (fun z => ⟨false,z⟩)

theorem border_union (a b : List V) : (P.border (a++b)).length≤(P.border a).length+(P.border b).length := by
  apply Nat.le_trans ((P.border_nodup _).length_le_of_subset (l₂ := P.border a++P.border b) ?_) (Nat.le_of_eq (List.length_append ..))
  intro e he
  obtain ⟨touch,no⟩ := (P.mem_border ..).mp he
  have sideA : ¬P.Internal a e := fun h => no ⟨List.mem_append_left _ h.1,List.mem_append_left _ h.2⟩
  have sideB : ¬P.Internal b e := fun h => no ⟨List.mem_append_right _ h.1,List.mem_append_right _ h.2⟩
  exact ((P.touch_append ..).mp touch).elim (fun ha => List.mem_append_left _ ((P.mem_border ..).mpr ⟨ha,sideA⟩))
    (fun hb => List.mem_append_right _ ((P.mem_border ..).mpr ⟨hb,sideB⟩))

theorem border_ext {k l : List V} (eq : ∀x,x∈k↔x∈l) : (P.border k).Perm (P.border l) := by
  apply (List.perm_ext_iff_of_nodup (P.border_nodup _) (P.border_nodup _)).mpr
  intro e; simp only [mem_border,Touch,Internal,eq]

theorem border_separate {a b : List V} (sep : P.Separate a b) :
    (P.border (a++b)).length=(P.border a).length+(P.border b).length := by
  apply Nat.le_antisymm (P.border_union a b)
  have dis (e) (ha : e∈P.border a) (hb : e∈P.border b) : False :=
    sep e ⟨((P.mem_border ..).mp ha).1,((P.mem_border ..).mp hb).1⟩
  have nd := List.nodup_append.mpr ⟨P.border_nodup a,P.border_nodup b,fun x hx y hy eq => dis x hx (eq ▸ hy)⟩
  rw [←List.length_append]
  apply nd.length_le_of_subset
  intro e he
  apply (P.mem_border ..).mpr
  have inc {k l : List V} (z : e∈P.border k) (no : ¬P.Touch l e) :
      P.Touch k e ∧ ¬P.Internal (k++l) e := by
    obtain ⟨t,missing⟩ := (P.mem_border ..).mp z
    refine ⟨t,fun full => missing ⟨?_,?_⟩⟩
    · exact (List.mem_append.mp full.1).resolve_right (fun h => no (Or.inl h))
    · exact (List.mem_append.mp full.2).resolve_right (fun h => no (Or.inr h))
  rcases List.mem_append.mp he with ha | hb
  · have h := inc ha (fun t => sep e ⟨((P.mem_border ..).mp ha).1,t⟩)
    exact ⟨(P.touch_append ..).mpr (Or.inl h.1),h.2⟩
  · have h := inc hb (fun t => sep e ⟨t,((P.mem_border ..).mp hb).1⟩)
    refine ⟨(P.touch_append ..).mpr (Or.inr h.1),fun z => h.2 ⟨?_,?_⟩⟩ <;>
      first | exact List.mem_append.mpr (List.mem_append.mp z.1).symm | exact List.mem_append.mpr (List.mem_append.mp z.2).symm

theorem connected_lower {u v : Int}
    (local_ : ∀k : List V,k.Nodup→P.Connected k→∀o∈k,v*(k.length:Int)≤u*((P.border k).length:Int)) :
    P.Lower u v := by
  classical
  let rec split (k : List V) (nd : k.Nodup) : v*(k.length:Int)≤u*((P.border k).length:Int) := by
    cases k with
    | nil =>
      have b : P.border []=[] := List.eq_nil_iff_forall_not_mem.mpr (fun e h => by
        have q := ((P.mem_border ..).mp h).1; exact q.elim (fun z => by cases z) (fun z => by cases z))
      rw [b]; simp
    | cons o tail =>
      let k := o::tail
      let A := P.Internal k
      let R := fun x => P.Reach A o x
      let first := k.filter (fun x => decide (R x))
      let rest := k.filter (fun x => decide (¬R x))
      have fmem (x) : x∈first ↔ x∈k ∧ R x := by simp [first]
      have rmem (x) : x∈rest ↔ x∈k ∧ ¬R x := by simp [rest]
      have fn : first.Nodup := List.Pairwise.filter _ nd
      have rn : rest.Nodup := List.Pairwise.filter _ nd
      have no : ∀x∈first,∀y∈rest,x≠y := fun x hx y hy e => ((rmem _).mp hy).2 (e ▸ ((fmem _).mp hx).2)
      have fnd := List.nodup_append.mpr ⟨fn,rn,no⟩
      have full : (first++rest).Perm k := (List.perm_ext_iff_of_nodup fnd nd).mpr (fun x => by
        rw [List.mem_append,fmem,rmem]; by_cases r : R x <;> simp [r,k])
      have start : o∈first := (fmem _).mpr ⟨List.mem_cons_self,.refl _⟩
      have join (x) (hx : x∈first) : P.Reach (P.Internal first) o x :=
        ((fmem x).mp hx).2.big_only (o := o) (fun e he path => ⟨(fmem _).mpr ⟨he.1,path⟩,
          (fmem _).mpr ⟨he.2,.trans path (.edge e he)⟩⟩) (.refl _)
      have conn : P.Connected first := fun x hx y hy => .trans (.symm (join x hx)) (join y hy)
      have separated : P.Separate first rest := by
        rintro e ⟨one,two⟩
        obtain ⟨q,hq⟩ := P.get_touch one; obtain ⟨b,hb⟩ := P.get_touch two
        obtain ⟨x,r⟩ := (fmem _).mp hq; obtain ⟨y,fail⟩ := (rmem _).mp hb
        apply fail
        cases q <;> cases b <;> first | exact r | exact .trans r (.edge e ⟨x,y⟩) | exact .trans r (.symm (.edge e ⟨y,x⟩))
      have len := full.length_eq
      rw [List.length_append] at len
      have fpos : 0<first.length := List.length_pos_of_mem start
      have short : rest.length<(o::tail).length := by change rest.length<k.length; omega
      have bound := split rest rn
      have first_bound := local_ first fn conn o start
      have edges := (P.border_ext (fun x => full.mem_iff (a := x))).length_eq
      rw [P.border_separate separated] at edges
      change v*(k.length:Int)≤u*((P.border k).length:Int)
      rw [←len,←edges,Int.natCast_add,Int.natCast_add,Int.mul_add,Int.mul_add]
      exact Int.add_le_add first_bound bound
  termination_by k.length
  decreasing_by subst_vars; simpa [rest,k,A,R] using short
  exact split

end WellNestedWordProblem.SurfaceMCFG.Patches.Mesh
