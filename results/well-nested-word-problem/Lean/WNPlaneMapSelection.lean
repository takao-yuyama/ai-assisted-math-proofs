import WNPlaneMapComparison
import WNPlaneMovingDirections
import WNPlaneMixedOrders

/-! Choose one element simultaneously separating finitely many pairs
of homomorphisms and avoiding finitely many fixed cyclic directions.
Any prescribed conjugation-invariant property of the starting element
survives all the adjustments. -/
namespace WNPlane.MapDirections
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.ParentCosets (Related InfiniteOrder conj)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {F G T I : Type} [Group F] [Group G] [Group.FG F]

inductive Target (I G : Type)
  | map (j : I)
  | fixed (z : G)

structure Demand (I G : Type) where
  first : I
  second : Target I G

def Target.atPoint (f : I→F→*G) (x : F) : Target I G→G
  | .map j => f j x
  | .fixed z => z

def Target.mover (f : I→F→*G) (x : F) : Target I G→G
  | .map j => f j x
  | .fixed _ => 1

def Demand.allowed (f : I→F→*G) (c : Demand I G) :=
  match c.second with
  | .map j => ¬((f c.first).eqLocus (f j)).FiniteIndex
  | .fixed z => InfiniteOrder z

def Demand.satisfied (f : I→F→*G) (x : F) (c : Demand I G) := ¬Related (f c.first x) (c.second.atPoint f x)
def Demand.test (f : I→F→*G) (x u : F) (c : Demand I G) : Test G :=
  ⟨f c.first x,c.second.atPoint f x,f c.first u,c.second.mover f u⟩

omit [Group.FG F] in
private theorem transport {f : I→F→*G} (x u : F) (n : ℕ) (c : Demand I G) :
    c.satisfied f (u^n*x*(u^n)⁻¹) ↔ (c.test f x u).good n := by
  obtain ⟨i,t⟩ := c
  cases t with
  | map j => simp [Demand.satisfied,Demand.test,Test.good,Target.atPoint,Target.mover,map_conj]
  | fixed z => simp [Demand.satisfied,Demand.test,Test.good,Target.atPoint,Target.mover,map_conj,raw_conj]

private theorem escape_fixed (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (f : F→*G) (large : ¬Group.IsVirtuallyCyclic f.range)
    (z : G) (inf : InfiniteOrder z) : ∃v,InfiniteOrder (f v) ∧ ¬Related z (f v) := by
  obtain ⟨v,hv⟩ := infinite_value tf m wp f large
  have live := (infinite_iff _).mpr hv
  by_cases eq : Related z (f v)
  · obtain ⟨u,move⟩ := moves_direction tf m wp f large z inf
    refine ⟨u*v*u⁻¹,?_,?_⟩
    · rw [map_conj]; exact MullerSchupp.ParentCosets.infinite_conj _ live
    · rw [map_conj]
      exact fun h => move (MullerSchupp.ParentCosets.related_trans h (MullerSchupp.ParentCosets.related_conj _ (MullerSchupp.ParentCosets.related_symm eq)))
  · exact ⟨v,live,eq⟩

private theorem separate_target (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (f : I→F→*G) (large : ∀i,¬Group.IsVirtuallyCyclic (f i).range)
    (x : F) (live : ∀i,InfiniteOrder (f i x)) (c : Demand I G) (yes : c.allowed f) :
    ∃u:F,∃K:ℕ,∀n>K,(c.test f x u).good n := by
  obtain ⟨i,t⟩ := c
  cases t with
  | map j =>
    obtain ⟨u,iu,ju,apart⟩ := detect tf m wp (f i) (f j) (large _) (large _) yes
    exact ⟨u,eventually_separate tf m wp (f i x) (f j x) (f i u) (f j u) (live i) (live j) iu ju apart⟩
  | fixed z =>
    obtain ⟨u,iu,apart⟩ := escape_fixed tf m wp (f i) (large i) z yes
    obtain ⟨K,h⟩ := eventually_avoid tf m wp (f i x) z (f i u) yes iu apart
    exact ⟨u,K,fun n hn => by simpa [Demand.test,Target.mover,Target.atPoint,Test.good,raw_conj] using h n hn⟩

theorem adjust (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (f : I→F→*G) (large : ∀i,¬Group.IsVirtuallyCyclic (f i).range)
    (P : F→Prop) (closed : ∀u x,P x→P (u*x*u⁻¹)) (start : ∃x,P x ∧ ∀i,InfiniteOrder (f i x))
    (cs : List (Demand I G)) (allowed : ∀c∈cs,c.allowed f) :
    ∃x,P x ∧ (∀i,InfiniteOrder (f i x)) ∧ ∀c∈cs,c.satisfied f x := by
  classical
  induction cs with
  | nil => obtain ⟨x,p,h⟩ := start; exact ⟨x,p,h,by simp⟩
  | cons c cs ih =>
    obtain ⟨x,ok,live,done_⟩ := ih (fun b hb => allowed b (by simp [hb]))
    obtain ⟨u,K,new_⟩ := separate_target tf m wp f large x live c (allowed c (by simp))
    let ts := cs.map (Demand.test f x u)
    obtain ⟨d,pos,M,old⟩ := preserve tf m wp ts
      (by intro t ht; obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht; exact live _)
      (by intro t ht; obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
          apply (transport x u 0 b).mp
          simpa only [pow_zero,one_mul,inv_one,mul_one] using done_ b hb)
    let N := M+K+1
    have enough : K<d*N := lt_of_lt_of_le (by dsimp [N]; omega) (Nat.le_mul_of_pos_left N pos)
    let v := u^(d*N)
    refine ⟨v*x*v⁻¹,closed v x ok,fun i => ?_,?_⟩
    · rw [map_conj]; exact MullerSchupp.ParentCosets.infinite_conj _ (live i)
    · intro b hb
      apply (transport x u (d*N) b).mpr
      rcases List.mem_cons.mp hb with rfl|hb
      · exact new_ _ enough
      · exact old N (by dsimp [N]; omega) _ (List.mem_map.mpr ⟨b,hb,rfl⟩)

theorem select [Finite I] (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (f : I→F→*G) (large : ∀i,¬Group.IsVirtuallyCyclic (f i).range)
    (cs : List (Demand I G)) (allowed : ∀c∈cs,c.allowed f) :
    ∃x,(∀i,InfiniteOrder (f i x)) ∧ ∀c∈cs,c.satisfied f x := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨v,live⟩ := ShortCoset.simultaneous_infinite tf m wp f Finset.univ (fun i _ => infinite_value tf m wp _ (large i))
  obtain ⟨x,_,all,ok⟩ := adjust tf m wp f large (fun _ => True) (by simp) ⟨v,trivial,fun i => (infinite_iff _).mpr (live i (by simp))⟩ cs allowed
  exact ⟨x,all,ok⟩

theorem select_characters [Finite I] (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (f : I→F→*G) (large : ∀i,¬Group.IsVirtuallyCyclic (f i).range)
    (cs : List (Demand I G)) (allowed : ∀c∈cs,c.allowed f) {J : Type}
    (q : J→F→*Multiplicative ℚ) (T₀ : Finset J) (nonzero : ∀j∈T₀,∃x,(q j x).toAdd≠0) :
    ∃x,(∀i,InfiniteOrder (f i x)) ∧ (∀c∈cs,c.satisfied f x) ∧ ∀j∈T₀,(q j x).toAdd≠0 := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨v,live,qv⟩ := rational_start (ShortCoset.different_powers tf m wp) f q Finset.univ T₀
    (fun i _ => infinite_value tf m wp _ (large i)) nonzero
  let P (x:F) := ∀j∈T₀,(q j x).toAdd≠0
  have invariant (u x:F) (hx : P x) : P (u*x*u⁻¹) := by
    intro j hj
    simpa [map_mul,map_inv,mul_comm,mul_left_comm,mul_assoc] using hx j hj
  obtain ⟨x,qx,inf,sat⟩ := adjust tf m wp f large P invariant
    ⟨v,qv,fun i => (infinite_iff _).mpr (live i (by simp))⟩ cs allowed
  exact ⟨x,inf,sat,qx⟩

theorem all_directions [Finite I] (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (f : I→F→*G) (large : ∀i,¬Group.IsVirtuallyCyclic (f i).range)
    (zs : List G) (directions : ∀z∈zs,InfiniteOrder z) {J : Type}
    (q : J→F→*Multiplicative ℚ) (T₀ : Finset J) (nonzero : ∀j∈T₀,∃x,(q j x).toAdd≠0) :
    ∃x,(∀i,InfiniteOrder (f i x)) ∧
      (∀i j,¬((f i).eqLocus (f j)).FiniteIndex→¬Related (f i x) (f j x)) ∧
      (∀i,∀z∈zs,¬Related (f i x) z) ∧ ∀j∈T₀,(q j x).toAdd≠0 := by
  classical
  let _ := Fintype.ofFinite I
  let is_ := (Finset.univ : Finset I).toList
  let ts : List (Target I G) := is_.map Target.map++zs.map Target.fixed
  let ds := is_.flatMap (fun i => ts.map (Demand.mk i))
  let cs := ds.filter (fun c => c.allowed f)
  have yes (c:Demand I G) (h:c∈cs) : c.allowed f := of_decide_eq_true (List.mem_filter.mp h).2
  obtain ⟨x,live,all,qs⟩ := select_characters tf m wp f large cs yes q T₀ nonzero
  have covered (i:I) (t:Target I G) (ht:t∈ts) (ok : (Demand.mk i t).allowed f) : (Demand.mk i t).satisfied f x := by
    apply all
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨i,by simp [is_],List.mem_map.mpr ⟨t,ht,rfl⟩⟩,decide_eq_true ok⟩
  refine ⟨x,live,fun i j h => covered i (.map j) (by simp [ts,is_]) h,?_,qs⟩
  exact fun i z hz => covered i (.fixed z) (by simp [ts,hz]) (directions z hz)

#print axioms all_directions
#print axioms select_characters
#print axioms adjust
#print axioms select
end WNPlane.MapDirections
