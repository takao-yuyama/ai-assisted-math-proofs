import WellNestedWordProblem.CubicalGeometry.FillingBoundaryArcs
import WellNestedWordProblem.CubicalGeometry.FillingMatchedCuts

/-! In a normalized least diagram any two written segments of the
same peripheral boundary are separated by a child cut. Exactness for
smaller hole numbers precludes a return to the same developed coset. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
variable {G I : Type} [Group G] {P : I → Subgroup G} {N : (i : I) → Subgroup (P i)}

namespace Tape
def sites (x : G) : Tape P → List (G × Letter P)
  | .nil => []
  | .write a r => (x,a)::r.sites (x*a.value)
  | .graft t _ b r => r.sites (x*t*b.walk*t⁻¹)

def insideSites (x : G) : Tape P → List (G × Letter P)
  | .nil => []
  | .write a r => r.insideSites (x*a.value)
  | .graft t _ b r => b.sites (x*t) ++ b.insideSites (x*t) ++ r.insideSites (x*t*b.walk*t⁻¹)

def siteTag : G × Letter P → Option (Coset P)
  | (_, .ordinary _) => none
  | (x, .peripheral i _) => some (representative P i x)

@[simp] theorem join_nil (s : Tape P) : s.join .nil=s := by
  induction s with
  | nil => rfl
  | write a s ih => exact congrArg (write a) ih
  | graft t i b s _ ih => exact congrArg (graft t i b) ih

theorem join_assoc (l b r : Tape P) : (l.join b).join r=l.join (b.join r) := by
  induction l with
  | nil => rfl
  | write a l ih => exact congrArg (write a) ih
  | graft t i p l _ ih => exact congrArg (graft t i p) ih

theorem site_slot (s : Tape P) (x : G) {z : G × Letter P} (mem : z∈s.sites x) : z.1∈s.slots x := by
  induction s generalizing x with
  | nil => contradiction
  | write a r ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih _ h)
  | graft t i b r _ ih => exact List.mem_cons_of_mem _ (ih _ mem)

theorem FrameForm.tags (i : I) (s : Tape P) (h : FrameForm i s) (x : G) :
    (s.sites x).filterMap siteTag=(s.sites x).map (fun p => representative P i p.1) := by
  induction h generalizing x with
  | last a => rfl
  | next a t j b h ih => simp [sites,siteTag,ih]

def NoReturn (i : I) (s : Tape P) := ∀l b r : Tape P, s=l.join (b.join r) → b.walk∈P i → b.holes=0

theorem NoReturn.suffix {i : I} {l r : Tape P} (h : NoReturn i (l.join r)) : NoReturn i r := by
  rintro a b c eq val
  exact h (l.join a) b c (by rw [join_assoc,←eq]) val

theorem FrameForm.distinct (i : I) (s : Tape P) (form : FrameForm i s) (x : G) (no : NoReturn i s) :
    ((s.sites x).map (fun p => representative P i p.1)).Nodup := by
  induction form generalizing x with
  | last a => simp [sites]
  | @next a t j b r form ih =>
    let first : Tape P := .write (.peripheral i a) (.graft t j b .nil)
    let y := x*(((a:G)*t)*b.walk*t⁻¹)
    have glue : (first.join r)=.write (.peripheral i a) (.graft t j b r) := rfl
    have tail := ih y ((glue ▸ no : NoReturn i (first.join r)).suffix)
    have start : x*first.walk=y := by simp [first,y,walk,Letter.value,mul_assoc]
    change (representative P i x :: (r.sites (x*(a:G)*t*b.walk*t⁻¹)).map _).Nodup
    rw [show x*(a:G)*t*b.walk*t⁻¹=y by dsimp [y]; group]
    apply List.nodup_cons.mpr
    refine ⟨?_,tail⟩
    intro dup
    obtain ⟨p,hit,same⟩ := List.mem_map.mp dup
    obtain ⟨l,q,eq,port⟩ := r.slots_split y p.1 (r.site_slot y hit)
    have loc : x*(first.join l).walk=p.1 := by rw [walk_join,←mul_assoc,start,port]
    change representative P i p.1=representative P i x at same
    have coset := QuotientGroup.eq.mp (coset_mk_inj P i same.symm)
    have mem : (first.join l).walk∈P i := by simpa [←loc,mul_assoc] using coset
    have small := no .nil (first.join l) q (by rw [←glue]; change first.join r=(first.join l).join q; rw [join_assoc,←eq]) mem
    simp [first,holes] at small

end Tape

theorem TightFrame.no_return [∀i,(N i).Normal] {i : I} {s : Tape P} (min_ : TightFrame N i s)
    (frame : Boundary N i s.outer) (good : s.Good N) (known : PeripherallyExact P N s.holes) :
    s.NoReturn i := by
  rintro l b r rfl mem
  apply min_.no_child_return l b r frame good mem
  intro j h f size val
  exact known j h f (size.trans (by simp; omega)) val

#print axioms Tape.FrameForm.distinct
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
