import WNSurfaceGraphSeamBalance
import WNSurfaceGraphSynchronizedCovers
namespace WellNestedWordProblem.SurfaceGraph.Seam
open WellNestedWordProblem.SurfaceGraph.Schreier
variable {H J:Type} [Group H] (rim:J→H) (period:J→ℕ)

/-- Quotient data retain the maps determining all actual boundary
elevations and their deck cosets. -/
structure Packet where
  Q:Type
  [group:Group Q]
  [finite:Finite Q]
  quotient:H→*Q
  onto:Function.Surjective quotient
  clock:∀j,orderOf (quotient (rim j))=period j
attribute [instance] Packet.group Packet.finite
variable {rim period}
abbrev Packet.Lifts (P:Packet rim period) (j:J):=Components (P.quotient (rim j))
noncomputable def Packet.size (P:Packet rim period):ℕ:=Nat.card P.Q
theorem Packet.count (P:Packet rim period) (j:J):Nat.card (P.Lifts j)*period j=P.size:=by
  rw [←P.clock j]; exact from_deck _
theorem Packet.positive (P:Packet rim period):0<P.size:=Nat.card_pos

theorem quotient_packet (N:Subgroup H) [N.Normal] [N.FiniteIndex]
    (test:∀j k,(rim j)^k∈N ↔ period j∣k):Nonempty (Packet rim period):=by
  let q:=QuotientGroup.mk' N
  refine ⟨{Q:=H ⧸ N,group:=inferInstance,finite:=inferInstance,quotient:=q,onto:=QuotientGroup.mk'_surjective N,clock:=fun j=>?_}⟩
  have iff (k:ℕ):orderOf (q (rim j))∣k ↔ period j∣k:=by
    rw [orderOf_dvd_iff_pow_eq_one,←map_pow]
    exact (QuotientGroup.eq_one_iff _).trans (test _ _)
  exact Nat.dvd_antisymm ((iff _).mpr dvd_rfl) ((iff _).mp dvd_rfl)
#print axioms quotient_packet
end WellNestedWordProblem.SurfaceGraph.Seam
