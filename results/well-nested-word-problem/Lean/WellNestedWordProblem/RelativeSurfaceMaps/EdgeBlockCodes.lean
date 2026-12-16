import WellNestedWordProblem.RelativeSurfaceMaps.VertexBlockCatalog
import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiBlockPorts

/-! Finite edge-block types and the exact criterion for matching ports. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead

/-- The incidences and the three partitions at one labelled port. -/
@[ext] structure EdgeBlockCode {I E : Type} (w : Multiword I E) where
  direction : Direction E
  active : WellNestedWordProblem.GraphPair.Flag (Tag w) → Prop
  sameDart : WellNestedWordProblem.GraphPair.Flag (Tag w) → WellNestedWordProblem.GraphPair.Flag (Tag w) → Prop
  sameOpen : WellNestedWordProblem.GraphPair.Flag (Tag w) → WellNestedWordProblem.GraphPair.Flag (Tag w) → Prop
  sameClosed : WellNestedWordProblem.GraphPair.Flag (Tag w) → WellNestedWordProblem.GraphPair.Flag (Tag w) → Prop

namespace EdgeBlockCode

variable {I E : Type} {w : Multiword I E}

instance instFiniteOfFintype [Fintype I] [Finite E] : Finite (EdgeBlockCode w) := by
  classical
  let _ := Fintype.ofFinite E
  apply Finite.of_injective (fun e : EdgeBlockCode w =>
    (e.direction,e.active,e.sameDart,e.sameOpen,e.sameClosed))
  rintro ⟨d,a,p,o,c⟩ ⟨d',a',p',o',c'⟩ eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq
  rfl

/-- Reversal crosses the marked flags and exchanges the open and closed partitions. -/
def reverse (e : EdgeBlockCode w) : EdgeBlockCode w where
  direction := opposite e.direction
  active f := e.active (cross (cyclicNext w) f)
  sameDart f h := e.sameDart (cross (cyclicNext w) f) (cross (cyclicNext w) h)
  sameOpen f h := e.sameClosed (cross (cyclicNext w) f) (cross (cyclicNext w) h)
  sameClosed f h := e.sameOpen (cross (cyclicNext w) f) (cross (cyclicNext w) h)

@[simp] theorem reverse_reverse (e : EdgeBlockCode w) : e.reverse.reverse = e := by
  apply EdgeBlockCode.ext
  · exact opposite_twice e.direction
  all_goals simp [reverse]

private def atPort (s : VertexBlock.Signature (Tag w)) (g : Direction E)
    (f : WellNestedWordProblem.GraphPair.Flag (Tag w)) : Prop :=
  f.1 ∈ s.phases ∧ turnGerm (cyclicNext w) (cyclicDir w) f = g

/-- Restriction is defined on a signature, so it is invariant under marked
block isomorphism. -/
def ofSignature (s : VertexBlock.Signature (Tag w)) (g : Direction E) : EdgeBlockCode w where
  direction := g
  active := atPort s g
  sameDart f h := atPort s g f ∧ atPort s g h ∧ s.sameDart f h
  sameOpen f h := atPort s g f ∧ atPort s g h ∧ s.sameOpen f h
  sameClosed f h := atPort s g f ∧ atPort s g h ∧ s.sameClosed f h

end EdgeBlockCode

namespace VertexBlock

variable {I E : Type} {w : Multiword I E}
variable (B : VertexBlock w) (g : Direction E)

def portCode : EdgeBlockCode w := EdgeBlockCode.ofSignature B.signature g

def portFlag (f : WellNestedWordProblem.GraphPair.Flag (Tag w)) (h : (B.portCode g).active f) : B.PortFlags g :=
  ⟨⟨f,h.1⟩,h.2⟩

theorem portFlag_active (f : B.PortFlags g) : (B.portCode g).active f.val.val :=
  ⟨f.val.property,f.property⟩

theorem port_sameDart (f h : B.PortFlags g) :
    (B.portCode g).sameDart f.val.val h.val.val ↔ B.owner f.val = B.owner h.val := by
  constructor
  · rintro ⟨_,_,_,_,eq⟩
    exact eq
  · intro eq
    exact ⟨B.portFlag_active g f,B.portFlag_active g h,f.val.property,h.val.property,eq⟩

theorem port_sameOpen (f h : B.PortFlags g) :
    (B.portCode g).sameOpen f.val.val h.val.val ↔ B.openClass (B.owner f.val) = B.openClass (B.owner h.val) := by
  constructor
  · rintro ⟨_,_,_,_,eq⟩
    exact eq
  · intro eq
    exact ⟨B.portFlag_active g f,B.portFlag_active g h,f.val.property,h.val.property,eq⟩

theorem port_sameClosed (f h : B.PortFlags g) :
    (B.portCode g).sameClosed f.val.val h.val.val ↔
      B.closedClass (B.owner f.val) = B.closedClass (B.owner h.val) := by
  constructor
  · rintro ⟨_,_,_,_,eq⟩
    exact eq
  · intro eq
    exact ⟨B.portFlag_active g f,B.portFlag_active g h,f.val.property,h.val.property,eq⟩

namespace PortMatch

variable {B g} {C : VertexBlock w} (m : B.PortMatch C g)

include m in
private theorem active_iff (f : WellNestedWordProblem.GraphPair.Flag (Tag w)) :
    (B.portCode g).active (cross (cyclicNext w) f) ↔ (C.portCode (opposite g)).active f := by
  constructor
  · intro active
    let p := B.portFlag g (cross (cyclicNext w) f) active
    have atF : (m.flags p).val.val = f :=
      (m.crosses p).trans (cross_cross (cyclicNext w) f)
    rw [← atF]
    exact C.portFlag_active (opposite g) (m.flags p)
  · intro active
    let p := C.portFlag (opposite g) f active
    obtain ⟨q,hit⟩ := m.flags.surjective p
    have atF : cross (cyclicNext w) q.val.val = f :=
      (m.crosses q).symm.trans (congrArg (fun q : C.PortFlags (opposite g) => q.val.val) hit)
    have back : q.val.val = cross (cyclicNext w) f :=
      (cross_cross (cyclicNext w) q.val.val).symm.trans (congrArg (cross (cyclicNext w)) atF)
    rw [← back]
    exact B.portFlag_active g q

private theorem relation_iff
    {r s : WellNestedWordProblem.GraphPair.Flag (Tag w) → WellNestedWordProblem.GraphPair.Flag (Tag w) → Prop}
    (domR : ∀ {f h}, r f h → (B.portCode g).active f ∧ (B.portCode g).active h)
    (domS : ∀ {f h}, s f h → (C.portCode (opposite g)).active f ∧ (C.portCode (opposite g)).active h)
    (agree : ∀ f h : B.PortFlags g, r f.val.val h.val.val ↔ s (m.flags f).val.val (m.flags h).val.val)
    (f h : WellNestedWordProblem.GraphPair.Flag (Tag w)) :
    r (cross (cyclicNext w) f) (cross (cyclicNext w) h) ↔ s f h := by
  have crosses (f : WellNestedWordProblem.GraphPair.Flag (Tag w)) (used : (B.portCode g).active (cross (cyclicNext w) f)) :
      (m.flags (B.portFlag g _ used)).val.val = f :=
    (m.crosses _).trans (cross_cross (cyclicNext w) f)
  constructor
  · intro rel
    obtain ⟨a,b⟩ := domR rel
    have image := (agree (B.portFlag g _ a) (B.portFlag g _ b)).mp rel
    change s (m.flags (B.portFlag g _ a)).val.val (m.flags (B.portFlag g _ b)).val.val at image
    rw [crosses f a,crosses h b] at image
    exact image
  · intro rel
    obtain ⟨a,b⟩ := domS rel
    have one := (m.active_iff f).mpr a
    have two := (m.active_iff h).mpr b
    apply (agree (B.portFlag g _ one) (B.portFlag g _ two)).mpr
    rw [crosses f one,crosses h two]
    exact rel

include m in
theorem code_eq : (B.portCode g).reverse = C.portCode (opposite g) := by
  apply EdgeBlockCode.ext
  · rfl
  · exact funext fun f => propext (m.active_iff f)
  · funext f h
    apply propext
    exact m.relation_iff (r := (B.portCode g).sameDart) (s := (C.portCode (opposite g)).sameDart)
      (fun rel => ⟨rel.1,rel.2.1⟩) (fun rel => ⟨rel.1,rel.2.1⟩)
      (fun f h => (B.port_sameDart g f h).trans ((m.dart_eq f h).trans
        (C.port_sameDart (opposite g) (m.flags f) (m.flags h)).symm)) f h
  · funext f h
    apply propext
    exact m.relation_iff (r := (B.portCode g).sameClosed) (s := (C.portCode (opposite g)).sameOpen)
      (fun rel => ⟨rel.1,rel.2.1⟩) (fun rel => ⟨rel.1,rel.2.1⟩)
      (fun f h => (B.port_sameClosed g f h).trans ((m.closed_open f h).trans
        (C.port_sameOpen (opposite g) (m.flags f) (m.flags h)).symm)) f h
  · funext f h
    apply propext
    exact m.relation_iff (r := (B.portCode g).sameOpen) (s := (C.portCode (opposite g)).sameClosed)
      (fun rel => ⟨rel.1,rel.2.1⟩) (fun rel => ⟨rel.1,rel.2.1⟩)
      (fun f h => (B.port_sameOpen g f h).trans ((m.open_closed f h).trans
        (C.port_sameClosed (opposite g) (m.flags f) (m.flags h)).symm)) f h

end PortMatch

variable {B g} {C : VertexBlock w}

def portMatchOfCodeEq (same : (B.portCode g).reverse = C.portCode (opposite g)) :
    B.PortMatch C g := by
  let before := B.portCode g
  let after := C.portCode (opposite g)
  let step := cross (cyclicNext w)
  have active (f : WellNestedWordProblem.GraphPair.Flag (Tag w)) : before.active (step f) = after.active f :=
    congrFun (congrArg EdgeBlockCode.active same) f
  let forward (f : B.PortFlags g) : C.PortFlags (opposite g) :=
    let within : before.active (step (step f.val.val)) := by
      simpa only [step, WellNestedWordProblem.GraphPair.cross_cross] using B.portFlag_active g f
    C.portFlag (opposite g) _ (Eq.mp (active (step f.val.val)) within)
  let backward (f : C.PortFlags (opposite g)) : B.PortFlags g :=
    B.portFlag g _ (Eq.mpr (active f.val.val) (C.portFlag_active (opposite g) f))
  let flags : B.PortFlags g ≃ C.PortFlags (opposite g) :=
    ⟨forward,backward,fun f => Subtype.ext (Subtype.ext (cross_cross (cyclicNext w) f.val.val)),
      fun f => Subtype.ext (Subtype.ext (cross_cross (cyclicNext w) f.val.val))⟩
  have relation (pick : EdgeBlockCode w → WellNestedWordProblem.GraphPair.Flag (Tag w) → WellNestedWordProblem.GraphPair.Flag (Tag w) → Prop)
      (r : WellNestedWordProblem.GraphPair.Flag (Tag w) → WellNestedWordProblem.GraphPair.Flag (Tag w) → Prop)
      (agree : ∀ f h, pick before.reverse f h = r (step f) (step h))
      (f h : B.PortFlags g) :
      r f.val.val h.val.val ↔ pick after (flags f).val.val (flags h).val.val := by
    have eq := congrFun (congrFun (congrArg pick same) (step f.val.val)) (step h.val.val)
    have computed := agree (step f.val.val) (step h.val.val)
    rw [computed] at eq
    have onFlag (j : B.PortFlags g) : (flags j).val.val = step j.val.val := rfl
    rw [onFlag f,onFlag h]
    exact Iff.of_eq (by simpa only [step, WellNestedWordProblem.GraphPair.cross_cross] using eq)
  refine ⟨flags,fun _ => rfl,?_,?_,?_⟩
  · intro f h
    exact (B.port_sameDart g f h).symm.trans
      ((relation EdgeBlockCode.sameDart before.sameDart (fun _ _ => rfl) f h).trans
        (C.port_sameDart (opposite g) (flags f) (flags h)))
  · intro f h
    exact (B.port_sameOpen g f h).symm.trans
      ((relation EdgeBlockCode.sameClosed before.sameOpen (fun _ _ => rfl) f h).trans
        (C.port_sameClosed (opposite g) (flags f) (flags h)))
  · intro f h
    exact (B.port_sameClosed g f h).symm.trans
      ((relation EdgeBlockCode.sameOpen before.sameClosed (fun _ _ => rfl) f h).trans
        (C.port_sameOpen (opposite g) (flags f) (flags h)))

theorem port_match_iff (B C : VertexBlock w) (g : Direction E) :
    Nonempty (B.PortMatch C g) ↔ (B.portCode g).reverse = C.portCode (opposite g) :=
  ⟨fun ⟨m⟩ => m.code_eq,fun eq => ⟨portMatchOfCodeEq eq⟩⟩

end VertexBlock
end WellNestedWordProblem.RelativeSurfaceMaps

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock.port_match_iff
