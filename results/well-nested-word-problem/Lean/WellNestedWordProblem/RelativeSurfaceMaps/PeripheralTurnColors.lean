import WellNestedWordProblem.RelativeSurfaceMaps.FinitePrefixColors
import WellNestedWordProblem.RelativeSurfaceMaps.ForwardWhiteheadLinks
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralTurnPaths
import WellNestedWordProblem.RelativeSurfaceMaps.PhysicalPathColors
import Mathlib.Data.List.Induction

/-! A peripheral turn has arbitrarily long forward continuations of
the same colour if the peripheral is carried by a free factor. -/

namespace WellNestedWordProblem.GraphPair.Whitehead

variable {F : Type} [DecidableEq F]

/-- Being conjugate into a factor gives equality of the first-factor
colours far out in both directions, after any fixed prefix. -/
theorem firstSide_carried_ends (side : F → Bool) {z : FreeGroup F} (live : z ≠ 1)
    (carried : ∃ k : FreeGroup F, ∃ v : Bool, k⁻¹*z*k ∈ sideSubgroup side v)
    (p : FreeGroup F) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      firstSide side (p*z^n) = firstSide side (p*z⁻¹^n) := by
  obtain ⟨k,v,inFactor⟩ := carried
  let y := k⁻¹*z*k
  have zy : z = k*y*k⁻¹ := by dsimp [y]; group
  have inv : z⁻¹ = k*y⁻¹*k⁻¹ := by rw [zy]; group
  have yn : y ≠ 1 := by intro dead; exact live (by simp [zy,dead])
  obtain ⟨N,ends⟩ := peripheral_ends side v yn inFactor (p*k) k⁻¹ k⁻¹
  refine ⟨N,fun n large => ?_⟩
  have plus : p*z^n = (p*k)*y^n*k⁻¹ := by rw [zy,conj_pow,mul_assoc p k]; group
  have minus : p*z⁻¹^n = (p*k)*y⁻¹^n*k⁻¹ := by rw [inv,conj_pow,mul_assoc p k]; group
  rw [plus,minus]
  exact ends n large

end WellNestedWordProblem.GraphPair.Whitehead

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open Function WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.RelativeSurfaceMaps.FinitePrefix (FarExtension)

variable {I E F J : Type} [DecidableEq F] {w : Multiword I E}
variable {G : PeripheralGraph w} [DecidableEq G.E']
variable (t : Choice G.src G.dst)
variable (basis : FreeGroup (NonTree t) ≃* FreeGroup F) (side : F → Bool)

omit [DecidableEq G.E'] in
theorem pathColor_on_extension {N : ℕ}
    (stable : ∀ {v : G.V} {p : Word G.E'}, Trace G.src G.dst t.tree.root p v →
      FreeGroup.IsReduced p → N ≤ p.length → ∀ d,
      G.pathColor t basis side (p ++ [d]) = G.pathColor t basis side p)
    {p q : Word G.E'} (h : FarExtension (G.basedWord t.tree.root) N p q)
    (deep : N ≤ p.length) :
    G.pathColor t basis side p = G.pathColor t basis side q := by
  obtain ⟨suffix,rfl⟩ := h.2.2
  have good := h.1
  clear h
  induction suffix using List.reverseRecOn with
  | nil => simp
  | append_singleton tail d ih =>
    rw [← List.append_assoc] at good ⊢
    have initial : p ++ tail <+: (p ++ tail) ++ [d] := ⟨[d],rfl⟩
    have short := G.basedWord_prefix t.tree.root good initial
    obtain ⟨v,walk⟩ := short.2
    have long : N ≤ (p ++ tail).length := by simp only [List.length_append]; omega
    exact (ih short).trans (stable walk short.1 long d).symm

omit [DecidableEq G.E'] in
private theorem append_extension {p q : Word G.E'} {s : G.Visit} {a : Lit G.E'}
    (walk : Trace G.src G.dst t.tree.root p (G.vertex s))
    (path : Trace G.src G.dst (G.vertex s) q (G.vertex s)) (reduced : FreeGroup.IsReduced q)
    (forward : G.basedWord t.tree.root (p ++ [a])) (head : q.head? = some a)
    (N : ℕ) (enough : N ≤ q.length) :
    FarExtension (G.basedWord t.tree.root) N (p ++ [a]) (p ++ q) := by
  have pref : p <+: p ++ [a] := ⟨[a],rfl⟩
  have redP := (G.basedWord_prefix t.tree.root forward pref).1
  have last := ((G.basedWord_snoc_iff t.tree.root walk redP a).mp forward).2
  have allRed : FreeGroup.IsReduced (p ++ q) := by
    refine (reduced_append_iff _ _).mpr ⟨redP,reduced,fun d hd e he => ?_⟩
    have exactHead : a = e := by simpa only [head,Option.mem_some] using he
    exact exactHead ▸ last d hd
  have pref : p ++ [a] <+: p ++ q := by
    cases q with
    | nil => simp at head
    | cons e es =>
      have pick := Option.some.inj head
      exact ⟨es,by simp [List.append_assoc, pick]⟩
  exact ⟨⟨allRed,_,append_trace G.src G.dst walk path⟩,
    enough.trans (by simp),pref⟩

namespace CircuitMarking

variable (mark : CircuitMarking G J)

theorem turnAt_same_color (noBack : G.NoBacktracking)
    (carried : ∀ j, ∃ k : FreeGroup F, ∃ v : Bool,
      k⁻¹*basis (contractHom t (FreeGroup.mk (mark.word j)))*k ∈ sideSubgroup side v)
    (N : ℕ) (p : Word G.E') (a b : Lit G.E')
    (ha : G.basedWord t.tree.root (p ++ [a])) (hb : G.basedWord t.tree.root (p ++ [b]))
    (turn : G.turnAt t.tree.root p a b) :
    ∃ u v, FarExtension (G.basedWord t.tree.root) N (p ++ [a]) u ∧
      FarExtension (G.basedWord t.tree.root) N (p ++ [b]) v ∧
      G.pathColor t basis side u = G.pathColor t basis side v := by
  obtain ⟨s,walk,rfl,rfl⟩ := turn
  obtain ⟨j,q,pos,closed,cycle⟩ := mark.visit_period_conjugate s
  let f := basis.toMonoidHom.comp (contractHom t)
  let z := f (FreeGroup.mk (G.visitWord s (mark.length j)))
  let preceding := f (FreeGroup.mk p)
  obtain ⟨k,v,member⟩ := carried j
  let key := (f (FreeGroup.mk q))⁻¹ * k
  have now : key⁻¹*z*key ∈ sideSubgroup side v := by
    have eq : key⁻¹*z*key = k⁻¹*f (FreeGroup.mk (mark.word j))*k := by
      dsimp only [key,z]
      rw [cycle,map_mul,map_mul,map_inv]
      group
    exact eq.symm ▸ member
  have cycleTrace : Trace G.src G.dst (G.vertex s) (G.visitWord s (mark.length j)) (G.vertex s) := by
    simpa only [closed] using G.visit_path s (mark.length j)
  have live : z ≠ 1 := by
    intro dead
    have short := norm_of_reduced (G.visitWord_reduced noBack s (mark.length j))
    have eq : contractHom t (FreeGroup.mk (G.visitWord s (mark.length j))) = 1 :=
      basis.injective (dead.trans basis.map_one.symm)
    by_cases nil : FreeGroup.mk (G.visitWord s (mark.length j)) = 1
    · rw [nil,FreeGroup.norm_one,G.visitWord_length] at short
      omega
    · exact G.contract_loop_ne_one t cycleTrace nil eq
  obtain ⟨height,both⟩ := firstSide_carried_ends side live ⟨key,v,now⟩ preceding
  let n := N+height+1
  let m := n * mark.length j
  have mulLong : n ≤ m := by
    dsimp only [m]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (show 1 ≤ mark.length j from pos)
  have mPos : 0 < m := by dsimp [n] at mulLong; omega
  have close : G.next^[m] s = s :=
    (show IsPeriodicPt G.next (mark.length j) s from closed).const_mul n
  let w := G.visitWord s m
  have red := G.visitWord_reduced noBack s m
  have loop : Trace G.src G.dst (G.vertex s) w (G.vertex s) := by
    simpa only [w,close] using G.visit_path s m
  have length : N ≤ w.length := by rw [show w.length = m from G.visitWord_length s m]; dsimp [n] at mulLong; omega
  have backLength : N ≤ (inverted w).length := by simpa only [inverted,List.length_map,List.length_reverse] using length
  have wPow : f (FreeGroup.mk w) = z^n := by
    change f (FreeGroup.mk (G.visitWord s (n*mark.length j))) = _
    rw [G.visitWord_period_power s closed, map_pow]
  have backPow : f (FreeGroup.mk (inverted w)) = z⁻¹^n := by
    rw [inverted_eq_invRev,← FreeGroup.inv_mk,map_inv,wPow,inv_pow]
  refine ⟨p ++ inverted w,p ++ w,
    append_extension t walk (reverse_trace G.src G.dst loop) (reduced_inverted red) ha
      (G.visitWord_reverse_head s mPos close) N backLength,
    append_extension t walk loop red hb (G.visitWord_forward_head s mPos) N length,?_⟩
  change firstSide side (f (FreeGroup.mk (p ++ inverted w))) =
    firstSide side (f (FreeGroup.mk (p ++ w)))
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul,backPow,wPow]
  exact (both n (by dsimp [n]; omega)).symm

end CircuitMarking
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.turnAt_same_color
