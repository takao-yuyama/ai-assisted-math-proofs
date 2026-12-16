import WellNestedWordProblem.CubicalGeometry.FillingDistinctSegments
import WellNestedWordProblem.CubicalGeometry.FillingExcursions

/-! The compressed diagram has at most four geodesic sides per hole,
in addition to the exterior. Its hole segments all carry different
actual coset labels, assuming peripheral exactness at smaller hole
numbers. Their total length dominates the sum of all kernel lengths. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
variable {G I : Type} [Group G] {P : I → Subgroup G} {N : (i : I) → Subgroup (P i)}

namespace Tape
def branches : Tape P → Nat
  | .nil => 0
  | .write _ r => r.branches
  | .graft _ _ _ r => r.branches+1

def writes : Tape P → Nat
  | .nil => 0
  | .write _ r => r.writes+1
  | .graft _ _ b r => b.writes+r.writes

theorem FrameForm.count {i : I} {s : Tape P} (form : s.FrameForm i) : s.outer.length=s.branches+1 := by
  induction form with
  | last => rfl
  | next a t j b _ ih => simp [outer,branches,ih]

theorem arranged_count (s : Tape P) (h : s.arranged) : s.writes+s.branches=s.outer.length+2*s.holes := by
  induction s with
  | nil => rfl
  | write a r ih => have := ih h; simp only [writes,branches,holes,outer,List.length_cons]; omega
  | graft t i b r ib ir =>
    obtain ⟨form,hb,hr⟩ := h
    have := ib hb; have := ir hr; have := form.count
    simp only [writes,branches,outer,holes]; omega

theorem inside_tag_count [∀i,(N i).Normal] [DecidableEq (Coset P)] (s : Tape P) (x : G) (u : Coset P)
    (form : s.arranged) (good : s.Good N) (reduced : s.reduced N)
    (known : ∀q<s.holes,PeripherallyExact P N q) :
    ((s.insideSites x).filterMap siteTag).count u ≤ s.hitCount u x := by
  classical
  induction s generalizing x with
  | nil => rfl
  | write a r ih => exact ih (x*a.value) form good reduced known
  | graft t i b r ib ir =>
    obtain ⟨gb,rule,gr⟩ := good
    obtain ⟨fr,fb,ft⟩ := form
    obtain ⟨_,least,rb,rr⟩ := reduced
    have eb := ib (x*t) fb gb rb (fun q h => known q (by change q < b.holes+1+r.holes; omega))
    have er := ir (x*t*b.walk*t⁻¹) ft gr rr (fun q h => known q (by change q < b.holes+1+r.holes; omega))
    have ret := least.no_return rule gb (known b.holes (by change _ < b.holes+1+r.holes; omega))
    have dis := fr.distinct i b (x*t) ret
    let marks := (b.sites (x*t)).map (fun p => representative P i p.1)
    have count : marks.count u ≤ (if u∈(b.slots (x*t)).map (representative P i) then 1 else 0) := by
      by_cases yes : u∈(b.slots (x*t)).map (representative P i)
      · simpa [yes] using List.nodup_iff_count_le_one.mp dis u
      · have absent : u∉marks := by
          intro mem
          obtain ⟨p,hp,e⟩ := List.mem_map.mp mem
          exact yes (List.mem_map.mpr ⟨p.1,b.site_slot _ hp,e⟩)
        simp [yes,List.count_eq_zero.mpr absent]
    simp only [insideSites,List.filterMap_append,List.count_append,hitCount,fr.tags i b (x*t)]
    dsimp only [marks] at count
    omega

theorem site_values (s : Tape P) (x : G) : (s.sites x).map Prod.snd=s.outer := by
  induction s generalizing x with
  | nil => rfl
  | write a r ih => exact congrArg (a::·) (ih _)
  | graft t i b r _ ih => exact ih _

end Tape

theorem LeastDiagram.distinct_segments [∀i,(N i).Normal] [DecidableEq (Coset P)] {d : G → Nat}
    {w : List (Letter P)} {s : Tape P} (best : LeastDiagram N d w s) (form : s.arranged)
    (known : ∀q<s.holes,PeripherallyExact P N q) : ((s.insideSites 1).filterMap Tape.siteTag).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro u
  exact (s.inside_tag_count 1 u form best.typed best.reduced known).trans (best.at_most_one_hole u)

end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}
  {N : (i : I) → Subgroup (P i)}

noncomputable def weight (m : Marking ev) (a : G × Letter P) := m.norm.len a.2.value

theorem kernel_mass (m : Marking ev) (B : Nat) (deep : ∀i,∀h : N i,h≠1 → B<m.norm.len (h.val:G))
    (s : Tape P) (x : G) (legal : s.Good N) (reduced : s.reduced N) :
    s.holes*(B+1) ≤ ((s.insideSites x).map (weight m)).sum := by
  induction s generalizing x with
  | nil => simp [Tape.holes,Tape.insideSites]
  | write a r ih => exact ih (x*a.value) legal reduced
  | graft t i b r ib ir =>
    obtain ⟨gb,⟨w,eq,mem⟩,gr⟩ := legal
    obtain ⟨nz,_,rb,rr⟩ := reduced
    have eb := ib (x*t) gb rb
    have er := ir (x*t*b.walk*t⁻¹) gr rr
    let h : N i := ⟨w.prod,mem⟩
    have ne : h≠1 := by
      intro unit
      apply nz
      rw [eq,pure_read]
      exact congrArg (fun z : N i => (z.val:G)) unit
    have mass := deep i h ne
    have upper (v : List (Letter P)) : m.norm.len (read v) ≤ (v.map (fun a => m.norm.len a.value)).sum := by
      induction v with
      | nil => exact m.norm.unit.le
      | cons a v ih =>
        exact (m.norm.mult a.value (read v)).trans (Nat.add_le_add_left ih _)
    have maps : ((b.sites (x*t)).map (weight m)).sum=(b.outer.map (fun a => m.norm.len a.value)).sum := by
      rw [←b.site_values (x*t),List.map_map]; rfl
    have top := upper b.outer
    rw [eq,pure_read] at top
    change B<m.norm.len (w.prod:G) at mass
    rw [eq] at maps
    simp only [Tape.holes,Nat.add_mul,Tape.insideSites,List.map_append,List.sum_append]
    omega

#print axioms kernel_mass
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
