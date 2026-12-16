import WellNestedWordProblem.FiniteCyclicHierarchy.ConePieces
import WellNestedWordProblem.FiniteCyclicHierarchy.ConeCycles

/-! A cone component retains the simple cones that generate its relation. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Complex

open SimpleGraph
variable {V : Type} (X : Complex V)

private theorem cone_dart_of_cycle {x u : V} {p : (X.link x).Walk u u}
    (cycle : p.IsCycle) {a b : V} (f : X.face x a b)
    (mem : (⟨(a, b), f⟩ : (X.link x).Dart) ∈ p.darts) :
    X.cone (X.ordered f) = X.cone (X.coneAt p ⟨0, Walk.not_nil_iff_lt_length.mp cycle.not_nil⟩) := by
  obtain ⟨i, bound, hit⟩ := List.mem_iff_getElem.mp mem
  have il : i < p.length := by simpa only [Walk.length_darts] using bound
  have hit' := (Walk.darts_getElem_eq_getVert i bound).symm.trans hit
  have aEq : p.getVert i = a := congrArg (fun d : (X.link x).Dart => d.fst) hit'
  have bEq : p.getVert (i + 1) = b := congrArg (fun d : (X.link x).Dart => d.snd) hit'
  have fEq : X.ordered f = X.coneAt p ⟨i, il⟩ :=
    Subtype.ext (Prod.ext rfl (Prod.ext aEq.symm bEq.symm))
  exact (congrArg X.cone fEq).trans (X.coneAt_class cycle ⟨i, il⟩)

private theorem away_avoids {x b y z : V} (p : (X.linkAway x b).Walk y z) (away : y ≠ b) :
    b ∉ p.support := by
  induction p with
  | nil => simpa [eq_comm] using away
  | cons h p ih => simp only [Walk.support_cons, List.mem_cons, not_or]; exact ⟨away.symm, ih h.2.1⟩

theorem fan_cycle {x b y z : V} (f : X.face x b y) (g : X.face x b z)
    (reach : (X.linkAway x b).Reachable y z) (different : y ≠ z) :
    ∃ (p : (X.linkAway x b).Walk y z) (q : (X.link x).Walk z z), q.IsCycle ∧
      (⟨(b, y), f⟩ : (X.link x).Dart) ∈ q.darts ∧
      (⟨(z, b), X.rotate (X.swap g)⟩ : (X.link x).Dart) ∈ q.darts ∧
      ∀ d ∈ p.darts, X.cone (X.ordered d.adj.2.2) = X.cone (X.ordered f) := by
  obtain ⟨p, simple⟩ := reach.exists_isPath
  let forget : X.linkAway x b →g X.link x :=
    { toFun := id, map_rel' := fun h => h.2.2 }
  let inner : (X.link x).Walk y z := p.map forget
  have avoids : b ∉ inner.support := by
    have avoids' := X.away_avoids p (X.side (X.rotate f)).ne.symm
    change b ∉ (p.map forget).support
    rw [Walk.support_map]
    intro hit
    obtain ⟨v, hv, eq⟩ := List.mem_map.mp hit
    exact avoids' ((show v = b from eq) ▸ hv)
  have fromB : (X.link x).Adj b y := f
  let t : (X.link x).Walk b z := inner.cons fromB
  have tPath : t.IsPath := (simple.map (fun _ _ h => h)).cons avoids
  have back : (X.link x).Adj z b := (show (X.link x).Adj b z from g).symm
  have noBack : s(z, b) ∉ t.edges := by
    intro hit
    change s(z, b) ∈ (inner.cons fromB).edges at hit
    rw [Walk.edges_cons, List.mem_cons] at hit
    rcases hit with ends | inInner
    · rcases Sym2.eq_iff.mp ends with ⟨zb, _⟩ | ⟨zy, _⟩
      · exact (X.side (X.rotate g)).ne zb.symm
      · exact different zy.symm
    · exact avoids (inner.snd_mem_support_of_mem_edges inInner)
  let q := t.cons back
  have qCycle : q.IsCycle := (Walk.cons_isCycle_iff t back).mpr ⟨tPath, noBack⟩
  have fMem : (⟨(b, y), f⟩ : (X.link x).Dart) ∈ q.darts := by
    change (⟨(b, y), f⟩ : (X.link x).Dart) ∈ (t.cons back).darts
    rw [Walk.darts_cons]
    apply List.mem_cons_of_mem
    change (⟨(b, y), f⟩ : (X.link x).Dart) ∈ (inner.cons fromB).darts
    rw [Walk.darts_cons]
    exact List.mem_cons_self
  have gMem : (⟨(z, b), X.rotate (X.swap g)⟩ : (X.link x).Dart) ∈ q.darts := by
    change (⟨(z, b), back⟩ : (X.link x).Dart) ∈ (t.cons back).darts
    rw [Walk.darts_cons]
    exact List.mem_cons_self
  refine ⟨p, q, qCycle, fMem, gMem, fun d hd => ?_⟩
  have dMem : forget.mapDart d ∈ q.darts := by
    change forget.mapDart d ∈ (t.cons back).darts
    rw [Walk.darts_cons]
    apply List.mem_cons_of_mem
    change forget.mapDart d ∈ (inner.cons fromB).darts
    rw [Walk.darts_cons]
    apply List.mem_cons_of_mem
    exact (Walk.darts_map (p := p) (f := forget)).symm ▸ List.mem_map.mpr ⟨d, hd, rfl⟩
  exact (X.cone_dart_of_cycle qCycle d.adj.2.2 dMem).trans (X.cone_dart_of_cycle qCycle f fMem).symm

variable (C : X.ConeBlock)

private def forgetFace (f : (X.conePiece C).OrderedFace) : X.OrderedFace :=
  X.ordered f.property.choose

private def liftFace (f : X.OrderedFace) (inside : X.cone f = C) : (X.conePiece C).OrderedFace :=
  ⟨(⟨_, _, X.side f.property, f, inside, Or.inl rfl⟩,
    ⟨_, _, X.side (X.rotate f.property), f, inside, Or.inr (Or.inl rfl)⟩,
    ⟨_, _, X.side (X.rotate (X.rotate f.property)), f, inside, Or.inr (Or.inr rfl)⟩),
    f.property, inside⟩

private theorem liftFace_of_forget (f : (X.conePiece C).OrderedFace) :
    X.liftFace C (X.forgetFace C f) f.property.choose_spec = f :=
  Subtype.ext (Prod.ext (Subtype.ext rfl) (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)))

private theorem liftAwayWalk {x b : X.ConeVertex C} {y z : V}
    (p : (X.linkAway x.val b.val).Walk y z)
    (inside : ∀ d ∈ p.darts, X.cone (X.ordered d.adj.2.2) = C) :
    ∀ (y' z' : X.ConeVertex C), y'.val = y → z'.val = z →
      ((X.conePiece C).linkAway x b).Reachable y' z' := by
  induction p with
  | nil =>
    intro y' z' atY atZ
    have eq : y' = z' := Subtype.ext (atY.trans atZ.symm)
    exact eq ▸ Reachable.rfl
  | @cons u v w h p ih =>
    rintro ⟨u, uy⟩ ⟨w, uz⟩ rfl rfl
    let f := X.ordered h.2.2
    have same : X.cone f = C := inside ⟨(u, v), h⟩ (by simp [Walk.darts_cons])
    have vv : ∃ s, X.InCone C v s :=
      ⟨x.val, X.side (X.rotate (X.rotate h.2.2)), f, same, Or.inr (Or.inr rfl)⟩
    let v' : X.ConeVertex C := ⟨v, vv⟩
    have adj : ((X.conePiece C).linkAway x b).Adj ⟨u, uy⟩ v' :=
      ⟨fun eq => h.1 (congrArg Subtype.val eq), fun eq => h.2.1 (congrArg Subtype.val eq),
        h.2.2, same⟩
    exact adj.reachable.trans (ih (fun d hd => inside d (List.mem_cons_of_mem _ hd)) v' ⟨w, uz⟩ rfl rfl)

private theorem liftConeStep {a b : X.OrderedFace} (step : X.ConeStep a b)
    (first : X.cone a = C) (second : X.cone b = C) :
    (X.conePiece C).cone (X.liftFace C a first) = (X.conePiece C).cone (X.liftFace C b second) := by
  cases step with
  | rotate =>
    refine ((X.conePiece C).cone_rotate _).symm.trans (congrArg (X.conePiece C).cone ?_)
    exact Subtype.ext (Prod.ext (Subtype.ext rfl) (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)))
  | swap =>
    refine ((X.conePiece C).cone_swap _).symm.trans (congrArg (X.conePiece C).cone ?_)
    exact Subtype.ext (Prod.ext (Subtype.ext rfl) (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)))
  | @fan x b y z f g reaches =>
    by_cases different : y = z
    · subst z
      rfl
    · obtain ⟨p, _, _, _, _, hp⟩ := X.fan_cycle f g reaches different
      let a' := X.liftFace C (X.ordered f) first
      let b' := X.liftFace C (X.ordered g) second
      have atZ : (X.conePiece C).face a'.val.1 a'.val.2.1 b'.val.2.2 := ⟨g, second⟩
      have lifted := X.liftAwayWalk C (x := a'.val.1) (b := a'.val.2.1)
        p (fun d hd => (hp d hd).trans first) a'.val.2.2 b'.val.2.2 rfl rfl
      exact (X.conePiece C).cone_of_linkAway a'.property atZ lifted

theorem conePiece_single_cone (a b : (X.conePiece C).OrderedFace) :
    (X.conePiece C).cone a = (X.conePiece C).cone b := by
  have lift {d e : X.OrderedFace} (moves : Relation.EqvGen X.ConeStep d e) :
      ∀ (inside : X.cone d = C) (next : X.cone e = C),
      (X.conePiece C).cone (X.liftFace C d inside) =
        (X.conePiece C).cone (X.liftFace C e next) := by
    induction moves with
    | rel _ _ step => exact X.liftConeStep C step
    | refl => intro _ _; rfl
    | symm _ _ _ ih => intro inside next; exact (ih next inside).symm
    | trans d e _ first _ ihFirst ihSecond =>
      intro inside next
      have middle : X.cone e = C :=
        (Quotient.sound (s := X.coneSetoid) first).symm.trans inside
      exact (ihFirst inside middle).trans (ihSecond middle next)
  rw [← X.liftFace_of_forget C a, ← X.liftFace_of_forget C b]
  exact lift (Quotient.exact (s := X.coneSetoid)
    (a.property.choose_spec.trans b.property.choose_spec.symm)) _ _

end WellNestedWordProblem.FiniteCyclicHierarchy.Complex

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Complex.conePiece_single_cone
