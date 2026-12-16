import WellNestedWordProblem.MalnormalSpecialQuotients.ShortestTurnItinerary
import WellNestedWordProblem.MalnormalSpecialQuotients.WholeCollarRouteLength
import WellNestedWordProblem.MalnormalSpecialQuotients.AlternatingCollarTracking

/-! The connected bank and turn pieces of a wall have short
routes in the ambient metric. The same estimates prevent a
wall from revisiting a collar in different turn chambers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open Relation
noncomputable section

variable {V W T I : Type} {D : Distance V}

structure BankTurnGeometry (D : Distance V) (W T I : Type) (δ M : ℕ) where
  bank : W→Set V
  turn : T→Set V
  collar : T→I
  baseCollar : I→Set V
  attach : W→T→Prop
  bankConvex : ∀ w,Convex D (bank w)
  turnConvex : ∀ t,Convex D (turn t)
  bankGated : ∀ w,Gated D (bank w)
  turnGated : ∀ t,Gated D (turn t)
  interface : ∀ {w t},attach w t → (bank w∩turn t).Nonempty
  unique : ∀ {w t s},attach w t → attach w s → collar t=collar s → t=s
  inside : ∀ t,turn t⊆baseCollar (collar t)
  overlap : ∀ {i j},i≠j → OverlapBound D (baseCollar i) (baseCollar j) (4*δ) M
  separation : ∀ {w w' t},w≠w' → attach w t → attach w' t →
    ∀ x∈bank w∩turn t,∀ y∈turn t∩bank w',collarTurnThreshold δ (2*δ+1) M≤D.d x y

variable {δ M : ℕ} (S : BankTurnGeometry D W T I δ M)

def BankTurnGeometry.SameWall (first last : W) : Prop :=
  ReflTransGen (fun w w' : W=>∃ t,S.attach w t ∧ S.attach w' t) first last

theorem BankTurnGeometry.route
    (hyp : Rips.FourPoint D δ) (geo : Geodesic D)
    {first last : W} (connected : S.SameWall first last)
    {x y : V} (atX : x∈S.bank first) (atY : y∈S.bank last) :
    ∃ n,∃ p : TurnItinerary S.attach first last n,
      ∃ R : AlternatingCollarRoute D δ (2*δ+1) M n,
        R.v 0=x ∧ R.v (R.point (2*n+1))=y ∧
        (∀ i (hi : i<n),R.region i=S.turn (p.turn i hi)) ∧
        (∀ i (hi : i+1<n), S.collar (p.turn i (by omega))≠S.collar (p.turn (i+1) hi)) ∧
        (∀ i<n,p.bank i≠p.bank (i+1)) ∧
        ∀ i (hi : i<n),
          R.v (R.point (2*i+1))∈S.bank (p.bank i)∩S.turn (p.turn i hi) ∧
          R.v (R.point (2*i+2))∈S.turn (p.turn i hi)∩S.bank (p.bank (i+1)) := by
  obtain ⟨n,p,noRepeat,different⟩ := shortest_turn_itinerary S.attach S.collar
    (fun _ _ _ h h' eq=>S.unique h h' eq) (turn_itinerary_of_incidence_chain S.attach connected)
  let turn (i : ℕ) := if h : i<n then S.turn (p.turn i h) else S.bank first
  let U (i : ℕ) := if i%2=0 then S.bank (p.bank (i/2)) else turn (i/2)
  have atBank (i : ℕ) : U (2*i)=S.bank (p.bank i) := by
    simp [U,Nat.mul_comm 2 i]
  have atTurn (i : ℕ) (hi : i<n) : U (2*i+1)=S.turn (p.turn i hi) := by
    have half : (2*i+1)/2=i := by omega
    simp [U,turn,half,hi]
  have firstAt : x∈U 0 := by
    change x∈U (2*0)
    rwa [atBank,p.start]
  have lastAt : y∈U (2*n) := by
    rwa [atBank,p.finish]
  have access {i : ℕ} (hi : i≤2*n) :
      (∃ k,U i=S.bank (p.bank k)) ∨ ∃ (k : ℕ) (h : k<n),U i=S.turn (p.turn k h) := by
    by_cases even : i%2=0
    · exact Or.inl ⟨i/2,ite_eq_left even⟩
    · have odd : 2*(i/2)+1=i := by omega
      have h : i/2<n := by omega
      exact Or.inr ⟨i/2,h,(congrArg U odd).symm.trans (atTurn _ h)⟩
  have convex (i : ℕ) (hi : i≤2*n) : Convex D (U i) := by
    rcases access hi with ⟨k,eq⟩|⟨k,h,eq⟩
    · rw [eq]; exact S.bankConvex _
    · rw [eq]; exact S.turnConvex _
  have gated (i : ℕ) (hi : i≤2*n) : Gated D (U i) := by
    rcases access hi with ⟨k,eq⟩|⟨k,h,eq⟩
    · rw [eq]; exact S.bankGated _
    · rw [eq]; exact S.turnGated _
  have crossing (i : ℕ) (hi : i<2*n) : (U i∩U (i+1)).Nonempty := by
    let k := i/2
    have hk : k<n := by dsimp [k]; omega
    by_cases even : i%2=0
    · have eq : i=2*k := by dsimp [k]; omega
      rw [eq,atBank,atTurn _ hk]
      exact S.interface (p.attaches k hk).1
    · have eq : i=2*k+1 := by dsimp [k]; omega
      rw [eq,atTurn _ hk,show 2*k+1+1=2*(k+1) by omega,atBank,Set.inter_comm]
      exact S.interface (p.attaches k hk).2
  have narrow (i : ℕ) (hi : i+1<n) :
      OverlapBound D (U (2*i+1)) (U (2*(i+1)+1)) (4*δ) M := by
    rw [atTurn i (by omega : i<n),atTurn (i+1) hi]
    have lift (t : T) {x : V} (close : x∈Superconvex.neighborhood D (S.turn t) (4*δ)) :
        x∈Superconvex.neighborhood D (S.baseCollar (S.collar t)) (4*δ) := by
      obtain ⟨y,hy,r⟩ := close
      exact ⟨y,S.inside t hy,r⟩
    intro x hx y hy
    exact S.overlap (different i hi) x ⟨lift _ hx.1,lift _ hx.2⟩ y ⟨lift _ hy.1,lift _ hy.2⟩
  have wide (i : ℕ) (hi : i<n) : ∀ x∈U (2*i)∩U (2*i+1),∀ y∈U (2*i+1)∩U (2*i+2),
      collarTurnThreshold δ (2*δ+1) M≤D.d x y := by
    rw [atBank,atTurn _ hi,show 2*i+2=2*(i+1) by omega,atBank]
    exact S.separation (noRepeat i hi) (p.attaches i hi).1 (p.attaches i hi).2
  obtain ⟨R,firstEq,lastEq,region,joints⟩ := minimized_route_through_collars δ M n hyp geo U firstAt lastAt
    convex gated crossing narrow wide
  refine ⟨n,p,R,firstEq,lastEq,fun i hi=>(region i).trans (atTurn i hi),different,noRepeat,?_⟩
  intro i hi
  have left := (joints (2*i) (by omega)).2
  have turn_ := joints (2*i+1) (by omega)
  have right := (joints (2*i+2) (by omega)).1
  rw [atBank] at left
  rw [atTurn _ hi,show 2*i+1+1=2*i+2 by omega] at turn_
  rw [show 2*i+2=2*(i+1) by omega,atBank] at right
  have next : R.v (R.point (2*i+2))∈S.bank (p.bank (i+1)) := by
    simpa only [show 2*(i+1)=2*i+2 by omega] using right
  exact ⟨⟨left,turn_.1⟩,⟨turn_.2,next⟩⟩

theorem BankTurnGeometry.banks_disjoint_within_wall (hyp : Rips.FourPoint D δ) (geo : Geodesic D)
    {first last : W} (connected : S.SameWall first last) (distinct : first≠last) :
    Disjoint (S.bank first) (S.bank last) := by
  rw [Set.disjoint_left]
  intro x left right
  obtain ⟨n,p,R,firstEq,lastEq,_,_⟩ := S.route hyp geo connected left right
  have steps : 0<n := by
    by_contra! zero
    obtain rfl : n=0 := by omega
    exact distinct (p.start.symm.trans p.finish)
  exact R.endpoints_differ_of_turn hyp geo steps (firstEq.trans lastEq.symm)

theorem BankTurnGeometry.no_backtracking_of_tracked_routes {κ : ℕ}
    (hyp : Rips.FourPoint D δ) (geo : Geodesic D) (track : CollarRouteTracking D δ M κ) :
    ∀ i,∀ L : ℕ,
      (∀ j,j≠i → OverlapBound D (S.baseCollar j) (S.baseCollar i) κ L) → Convex D (S.baseCollar i) →
      (∀ t w w',w≠w' → S.attach w t → S.attach w' t →
        ∀ a∈S.bank w∩S.turn t,∀ b∈S.turn t∩S.bank w',L<D.d a b) →
      ∀ {u v},S.SameWall u v → u≠v → ∀ x∈S.bank u∩S.baseCollar i,∀ y∈S.bank v∩S.baseCollar i,
        ∃ t,S.attach u t ∧ S.attach v t ∧ S.collar t=i := by
  have noBack := no_backtracking_of_tracked_collar_routes (I:=I) geo track
  intro i L overlap convex long u v same neq x atX y atY
  obtain ⟨n,p,R,eqX,eqY,regions,separate,noRepeat,joints⟩ := S.route hyp geo same atX.1 atY.1
  let label (j : ℕ) := if h : j<n then S.collar (p.turn j h) else i
  have labelAt (j : ℕ) (hj : j<n) : label j=S.collar (p.turn j hj) := dite_eq_left hj
  have containment (j : ℕ) (hj : j<n) : R.region j⊆S.baseCollar (label j) := by
    rw [labelAt j hj,regions j hj]
    exact S.inside _
  have reduced (j : ℕ) (hj : j+1<n) : label j≠label (j+1) := by
    rw [labelAt j (by omega),labelAt (j+1) hj]
    exact separate j hj
  have size (j : ℕ) (hj : j<n) : L<R.point (2*j+2)-R.point (2*j+1) := by
    have steps : 2*j+1+1=2*j+2 := by omega
    have len : D.d (R.v (R.point (2*j+1))) (R.v (R.point (2*j+2)))=
        R.point (2*j+2)-R.point (2*j+1) := by
      simpa only [steps] using R.leg (2*j+1) (by omega) (R.point (2*j+1)) (R.point (2*j+1+1))
        le_rfl (R.ordered (by omega)) le_rfl
    rw [←len]
    exact long _ _ _ (noRepeat j hj) (p.attaches j hj).1 (p.attaches j hj).2
      _ (joints j hj).1 _ (joints j hj).2
  obtain ⟨one,atEach⟩ := noBack n R S.baseCollar label i L containment reduced size overlap convex
    (eqX.symm ▸ atX.2) (eqY.symm ▸ atY.2)
  have pos : 0<n := by
    by_contra! zero
    obtain rfl : n=0 := by omega
    exact neq (p.start.symm.trans p.finish)
  obtain rfl : n=1 := by omega
  have atBanks := p.attaches 0 Nat.zero_lt_one
  rw [p.start,Nat.zero_add,p.finish] at atBanks
  exact ⟨p.turn 0 Nat.zero_lt_one,atBanks.1,atBanks.2,
    (labelAt 0 Nat.zero_lt_one).symm.trans (atEach 0 Nat.zero_lt_one)⟩

theorem BankTurnGeometry.no_backtracking
    (hyp : Rips.FourPoint D δ) (geo : Geodesic D) :
    ∃ κ : ℕ,∀ i,∀ L : ℕ,
      (∀ j,j≠i → OverlapBound D (S.baseCollar j) (S.baseCollar i) κ L) → Convex D (S.baseCollar i) →
      (∀ t w w',w≠w' → S.attach w t → S.attach w' t →
        ∀ a∈S.bank w∩S.turn t,∀ b∈S.turn t∩S.bank w',L<D.d a b) →
      ∀ {u v},S.SameWall u v → u≠v → ∀ x∈S.bank u∩S.baseCollar i,∀ y∈S.bank v∩S.baseCollar i,
        ∃ t,S.attach u t ∧ S.attach v t ∧ S.collar t=i := by
  obtain ⟨κ,track⟩ := alternating_collar_routes_track (K:=2*δ+1) (M:=M) hyp geo
  exact ⟨κ,S.no_backtracking_of_tracked_routes hyp geo track⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.BankTurnGeometry.banks_disjoint_within_wall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.BankTurnGeometry.no_backtracking
