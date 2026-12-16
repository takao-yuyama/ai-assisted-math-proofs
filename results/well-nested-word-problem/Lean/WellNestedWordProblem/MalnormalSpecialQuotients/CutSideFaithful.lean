import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalPartLift

/-! Faithfulness of every overlap component in a cut gives
faithfulness of both chamber inclusions. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials
noncomputable section

variable {C : Type} [Preorder C] (o : FreeGroupoid C) (P Q : C → Prop)
variable {K : Type} [Group K]

private def pullReading {A B : Type} [Preorder A] [Preorder B] (r : Reading B K)
    (f : A → B) (mon : Monotone f) : Reading A K where
  read h := r.read (mon h)
  one x := r.one (f x)
  mul h k := r.mul (mon h) (mon k)

private theorem reading_congr {A : Type} [Preorder A] (r : Reading A K)
    {x y u v : A} (first : x = u) (last : y = v) (a : x ≤ y) (b : u ≤ v) :
    r.read a = r.read b := by
  subst u v
  rfl

private abbrev both (c : C) := P c ∧ Q c
private abbrev toLeft (u : Slice (both P Q) o) : Slice P o := ⟨u.val,u.property.1⟩

variable (inject : ∀ a : Slice (both P Q) o,
  Function.Injective ((fromPart (both P Q)).mapEnd (localBase (both P Q) o a)))

include inject in
/-- Every reading on the first side has a primitive on the
overlap, with a separate choice of constant on each component. -/
theorem overlap_has_primitive (r : Reading (Slice P o) K) :
    ∃ f : Slice (both P Q) o → K, ∀ x y (h : x ≤ y),
      r.read (x := toLeft o P Q x) (y := toLeft o P Q y) h * f x = f y := by
  let R := both P Q
  let Pick (c : Components (pull o R)) := {u : Slice R o // inPart R o u = c}
  have present (c : Components (pull o R)) : Nonempty (Pick c) := by
    induction c using Quot.ind with
    | _ u => exact ⟨⟨u,rfl⟩⟩
  let rep (c : Components (pull o R)) := (present c).some
  let cov (c : Components (pull o R)) := localCoverOrderIso R o (rep c).val (inject (rep c).val)
  let back (c : Components (pull o R)) (x : Pick c) :
      Site (localBase R o (rep c).val) :=
    (cov c).symm ⟨x.val,x.property.trans (rep c).property.symm⟩
  let value (c : Components (pull o R)) (u : Site (localBase R o (rep c).val)) : Slice P o :=
    toLeft o P Q (cov c u).val
  let lifted (c : Components (pull o R)) : Reading (Site (localBase R o (rep c).val)) K :=
    pullReading r (value c) (fun _ _ h => (cov c).monotone h)
  let f (x : Slice R o) := potential (lifted (inPart R o x)) (back (inPart R o x) ⟨x,rfl⟩)
  have primitive (c : Components (pull o R)) (x y : Pick c) (h : x ≤ y) :
      r.read (x := toLeft o P Q x.val) (y := toLeft o P Q y.val) h * f x.val = f y.val := by
    let u := back c x
    let v := back c y
    have edge : u ≤ v := (cov c).symm.monotone
      (show (⟨x.val,x.property.trans (rep c).property.symm⟩ : SameLift R o (rep c).val) ≤
        ⟨y.val,y.property.trans (rep c).property.symm⟩ from h)
    have val_x : value c u = toLeft o P Q x.val :=
      congrArg (fun z : SameLift R o (rep c).val => toLeft o P Q z.val) ((cov c).apply_symm_apply _)
    have val_y : value c v = toLeft o P Q y.val :=
      congrArg (fun z : SameLift R o (rep c).val => toLeft o P Q z.val) ((cov c).apply_symm_apply _)
    have read : (lifted c).read edge =
        r.read (x := toLeft o P Q x.val) (y := toLeft o P Q y.val) h :=
      reading_congr r val_x val_y _ h
    have fx : f x.val = potential (lifted c) u := by
      cases x with
      | mk x marked =>
        subst c
        rfl
    have fy : f y.val = potential (lifted c) v := by
      cases y with
      | mk y marked =>
        subst c
        rfl
    rw [fx,fy,←read,on_join,mul_assoc,inv_mul_cancel,mul_one]
  refine ⟨f,fun x y h => ?_⟩
  have eq : inPart R o x = inPart R o y := Quot.sound h
  exact primitive (inPart R o y) ⟨x,eq⟩ ⟨y,rfl⟩ h

variable (upP : ∀ {x y : C}, x ≤ y → P x → P y)
variable (upQ : ∀ {x y : C}, x ≤ y → Q x → Q y)
variable (cover : ∀ x, P x ∨ Q x)

include inject upP upQ cover in
/-- A based group of the first cut chamber injects into the
original face group when all common components inject. -/
theorem cut_side_faithful (x : FreeGroupoid {u // P u}) (route : o ⟶ (fromPart P).obj x) :
    Function.Injective ((fromPart P).mapEnd x) := by
  apply faithful_at P o x route
  apply simple_of_primitives
  intro K group r
  obtain ⟨f,read⟩ := overlap_has_primitive o P Q inject r
  classical
  let value (u : Slice Q o) := if p : P u.val.face then f ⟨u.val,p,u.property⟩ else 1
  let t : Reading (Slice Q o) K := {
    read := fun {x y} _ => value y * (value x)⁻¹
    one := fun u => mul_inv_cancel (value u)
    mul := by intros; simp [mul_assoc] }
  have match_ : Match (pull o P) (pull o Q) r t := by
    intro a b pa qa pb qb h
    change r.read (x := ⟨a,pa⟩) (y := ⟨b,pb⟩) h = value ⟨b,qb⟩ * (value ⟨a,qa⟩)⁻¹
    have pp : P a.face := pa
    have pq : P b.face := pb
    simp only [value,dite_eq_left pp,dite_eq_left pq]
    exact (eq_mul_inv_iff_mul_eq).mpr (read ⟨a,pa,qa⟩ ⟨b,pb,qb⟩ h)
  let upperP : ∀ {u v : Site o},u ≤ v → pull o P u → pull o P v :=
    fun {u v} h ha => upP (show u.face ≤ v.face from (show joins u v from h).choose) ha
  let upperQ : ∀ {u v : Site o},u ≤ v → pull o Q u → pull o Q v :=
    fun {u v} h ha => upQ (show u.face ≤ v.face from (show joins u v from h).choose) ha
  let covers (w : Site o) : pull o P w ∨ pull o Q w := cover w.face
  let combined := merged (pull o P) (pull o Q) upperP upperQ covers r t match_
  refine ⟨fun u => potential combined u.val,?_⟩
  intro a b h
  have relation : combined.read (x := a.val) (y := b.val) h = r.read (x := a) (y := b) h :=
    first (pull o P) (pull o Q) upperP upperQ covers r t h a.property
  rw [←relation,on_join,mul_assoc,inv_mul_cancel,mul_one]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover.cut_side_faithful
