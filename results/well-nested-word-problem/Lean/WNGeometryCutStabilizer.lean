import WNGeometryCutFrontier
import WNGeometryOrdinary

/-! The stabilizer of a cocompact cut frontier in a finitely generated
Cayley graph is finitely generated. Connectedness of the one-skeleton
frontier is derived from triangle moves rather than assumed. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking dist triangle dist_refl dist_symm dist_offset)
open MullerSchupp.Layers (Edge)
open WellNestedWordProblem.Geometry.CutFrontier (Together)
open MullerSchupp.PathGrowth (Span SubgroupPredicate FinitelyGenerated)
variable {G T : Type} [GroupLaw G] {ev : T → G}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

def Valid (ev : T→G) (c : G→Bool) (u : G×G) := Edge ev u.1 u.2 ∧ c u.1≠c u.2

def Support (ev : T→G) (c : G→Bool) (x : G) := ∃ y, Valid ev c (x,y)

private theorem transport_frontier (m : Marking ev) (c : G→Bool) {u v : G×G}
    (rel : Together (Edge ev) c u v) :
    (Valid ev c u ↔ Valid ev c v) ∧
    (Valid ev c u → WalkIn (Edge ev) (Support ev c) u.1 v.1) := by
  induction rel with
  | refl u => exact ⟨Iff.rfl,fun hu => .nil ⟨u.2,hu⟩⟩
  | sym _ ih =>
    exact ⟨ih.1.symm,fun hv => (ih.2 (ih.1.mpr hv)).reverse (fun _ _ => Edge.reverse m)⟩
  | trans _ _ ih jh =>
    exact ⟨ih.1.trans jh.1,fun hu => (ih.2 hu).trans (jh.2 (ih.1.mp hu))⟩
  | @reverse x y e ne =>
    have one : Valid ev c (x,y) := ⟨e,ne⟩
    have two : Valid ev c (y,x) := ⟨e.reverse m,Ne.symm ne⟩
    exact ⟨⟨fun _ => two,fun _ => one⟩,fun _ => .snoc (.nil ⟨y,one⟩) e ⟨x,two⟩⟩
  | @face x y z xy yz xz une vne =>
    have one : Valid ev c (x,y) := ⟨xy,une⟩
    have two : Valid ev c (y,z) := ⟨yz,vne⟩
    exact ⟨⟨fun _ => two,fun _ => one⟩,fun _ => .snoc (.nil ⟨y,one⟩) xy ⟨z,two⟩⟩

private theorem oriented {c : G→Bool} (m : Marking ev) {x y} (valid : Valid ev c (x,y)) :
    ∃ a b, Edge ev a b ∧ c a=false ∧ c b=true ∧ Together (Edge ev) c (x,y) (a,b) := by
  rcases valid with ⟨e,h⟩
  change c x ≠ c y at h
  cases hx : c x <;> cases hy : c y
  · exact False.elim (h (hx.trans hy.symm))
  · exact ⟨x,y,e,hx,hy,.refl _⟩
  · exact ⟨y,x,e.reverse m,hy,hx,.reverse e h⟩
  · exact False.elim (h (hx.trans hy.symm))

theorem support_connected (m : Marking ev) (c : G→Bool) (simple : CutFrontier.SimplyConnected (Edge ev))
    (sides : ∀ b x y, c x=b → c y=b → ∃ p : CutFrontier.Path (Edge ev) x y, p.Within c b)
    {x y} (hx : Support ev c x) (hy : Support ev c y) : WalkIn (Edge ev) (Support ev c) x y := by
  obtain ⟨x',xe⟩ := hx
  obtain ⟨y',ye⟩ := hy
  obtain ⟨a,b,ab,ca,cb,pr⟩ := oriented m xe
  obtain ⟨a',b',ab',ca',cb',qr⟩ := oriented m ye
  have mid := CutFrontier.connected_frontier (fun _ _ => Edge.reverse m) simple sides ab ab' ca cb ca' cb'
  exact (transport_frontier m c (pr.trans (mid.trans qr.sym))).2 xe

private theorem adjacent_short (m : Marking ev) {x y : G} (e : Edge ev x y) :
    dist m.norm x y≤1 := by
  obtain ⟨a,rfl⟩ := e
  rw [dist_offset]
  simpa [MullerSchupp.GrammarDifferences.read] using m.read_le [a]

private theorem bound_generates (m : Marking ev) {H : G→Prop} (sub : SubgroupPredicate H)
    (R : Nat) (connected : ∀ x, H x → WalkIn (fun a b => dist m.norm a b≤R) H 𝟙 x) :
    FinitelyGenerated H := by
  classical
  let pool := MullerSchupp.Treewidth.finiteBall m 𝟙 R
  let gens := pool.filter (fun x => decide (H x))
  refine ⟨gens,fun x => ⟨?_,?_⟩⟩
  · intro hx
    have path := connected x hx
    have carry {u v : G} (p : WalkIn (fun a b => dist m.norm a b≤R) H u v)
        (hu : Span gens u) : Span gens v := by
      induction p with
      | nil => exact hu
      | @snoc a b prior e hb ih =>
        let g := ι a ⋆ b
        have short : m.norm.len g≤R := e
        have h : H g := sub.mult (sub.inverse prior.last) hb
        have inside : g∈pool := MullerSchupp.Treewidth.contains_ball m _ _ _ (by
          change dist m.norm 𝟙 g ≤ R
          simpa [MullerSchupp.CenterGeometry.dist,show (ι𝟙:G)=𝟙 from (MullerSchupp.PathGrowth.inv_unique (GroupLaw.one_mul (𝟙:G))).symm] using short)
        have add : Span gens g := .gen (List.mem_filter.mpr ⟨inside,decide_eq_true h⟩)
        simpa [g,MullerSchupp.PathGrowth.inv_left'] using Span.mult ih add
    exact carry path .unit
  · intro h
    induction h with
    | unit => exact sub.unit
    | gen mem => exact of_decide_eq_true (List.mem_filter.mp mem).2
    | mult _ _ ih jh => exact sub.mult ih jh
    | inv _ ih => exact sub.inverse ih

private theorem along (m : Marking ev) {S H : G→Prop} {R : Nat}
    (near : ∀ x, S x → ∃ h, H h ∧ dist m.norm x h≤R)
    {x y : G} (path : WalkIn (Edge ev) S x y) {g h : G}
    (hg : H g) (hh : H h) (gx : dist m.norm x g ≤ R) (hy : dist m.norm y h ≤ R) :
    WalkIn (fun a b => dist m.norm a b≤2*R+1) H g h := by
  induction path generalizing h with
  | nil hx =>
    have d := triangle m.norm g x h
    rw [dist_symm m.norm g x] at d
    exact .snoc (.nil hg) (by omega) hh
  | @snoc a b path e hb ih =>
    obtain ⟨k,hk,nearA⟩ := near a path.last
    have tr := triangle m.norm k a b
    have tr' := triangle m.norm k b h
    have small := adjacent_short m e
    rw [dist_symm m.norm k a] at tr
    exact .snoc (ih hk nearA) (by omega) hh

private theorem member_sum {u : Nat} {s : List Nat} (h : u∈s) : u≤s.sum := by
  induction s with
  | nil => cases h
  | cons a s ih => rcases List.mem_cons.mp h with rfl | ht; simp; have h' := ih ht; simp only [List.sum_cons]; omega

/-- A subgroup preserving the two sides and acting with finitely many
orbits on their edge frontier is finitely generated. It is sufficient to
know that the support is covered by finitely many right cosets. -/
theorem frontier_stabilizer_finitely_generated (m : Marking ev) (c : G→Bool)
    (simple : CutFrontier.SimplyConnected (Edge ev))
    (sides : ∀ b x y, c x=b → c y=b → ∃ p : CutFrontier.Path (Edge ev) x y, p.Within c b)
    (H : G→Prop) (sub : SubgroupPredicate H) (preserves : ∀ h, H h → ∀ x, c (h⋆x)=c x)
    (nonempty : ∃ x, Support ev c x) (reps : List G)
    (cover : ∀ x, Support ev c x → ∃ h, H h ∧ ∃ b∈reps, x=h⋆b) :
    FinitelyGenerated H := by
  obtain ⟨a,ha⟩ := nonempty
  let R := m.norm.len a + (reps.map m.norm.len).sum
  have near (x : G) (hx : Support ev c x) : ∃ h, H h ∧ dist m.norm x h≤R := by
    obtain ⟨h,hh,b,hb,rfl⟩ := cover x hx
    have small := member_sum (List.mem_map.mpr ⟨b,hb,rfl⟩ : m.norm.len b ∈ reps.map m.norm.len)
    refine ⟨h,hh,?_⟩
    rw [dist_symm,dist_offset]; dsimp [R]; omega
  apply bound_generates m sub (2*R+1)
  intro h hh
  have moved : Support ev c (h⋆a) := by
    obtain ⟨p,ep,cut⟩ := ha
    obtain ⟨t,e⟩ := ep
    change p=a⋆ev t at e
    refine ⟨h⋆p,⟨t,by simp [e,GroupLaw.assoc]⟩,?_⟩
    change c (h⋆a)≠c (h⋆p)
    simpa [preserves h hh] using cut
  have path := support_connected m c simple sides ha moved
  apply along m near path sub.unit hh
  · have e := dist_offset m.norm 𝟙 a
    rw [GroupLaw.one_mul] at e
    rw [dist_symm,e]; dsimp [R]; omega
  · rw [dist_symm,dist_offset]; dsimp [R]; omega

#print axioms frontier_stabilizer_finitely_generated
end WellNestedWordProblem.Geometry.Walls
