import WNExchangeOrderedTree
import WNExchangeRootRendering
import WNExchangeCornerNode

/-! Heavy interchange on the actual auxiliary frames of an ordered
expansion tree, with the final unexpanded exterior in the last packet. -/
namespace WellNestedWordProblem.Exchange.RenderedFamily
open WellNestedWordProblem.Exchange.Minority WellNestedWordProblem.Exchange.TreeWord WellNestedWordProblem.Exchange.Expand WellNestedWordProblem.Exchange.RowOrder WellNestedWordProblem.Exchange.RootRendering WellNestedWordProblem.Exchange.SpelledExpansion
open WellNestedWordProblem.Exchange.Word (value)
open WellNestedWordProblem.Exchange.Cells
variable {T G : Type} [Group G] {d : Nat} {sg : Fin d→Bool}

structure Grid (d : Nat) (sg : Fin d→Bool) where
  s : Nat
  m : Nat
  tree : Tree d (Fin (s+1))
  render : Rendering s m d tree sg
  prior : List (Fin (s+1)×Fin m)
  last : Fin (s+1)×Fin m
  visited : ∀ r,Within (.leaf r) tree
  aligned : route (List.finRange (s+1)) (fun r => order (render.orientation r) (List.finRange m))=prior++[last]
  fresh : last∉prior

abbrev Row (g : Grid d sg) := Fin (g.s+1)
abbrev Col (g : Grid d sg) := Fin g.m
abbrev Key (g : Grid d sg) := Row g×Col g
abbrev Aux (g : Grid d sg) := Slot d (Row g)×Bool

def keys (g : Grid d sg) := g.prior++[g.last]

def left (g : Grid d sg) (sp : Aux g→List T) (k : Key g) := (g.render.before k).flatMap (constants sp [])
def right (g : Grid d sg) (sp : Aux g→List T) (k : Key g) := (g.render.after_ k).flatMap (constants sp [])
def rowCells (g : Grid d sg) (cs : Row g→Bool→Col g→List T) (k : Key g) := cs k.1 (g.render.orientation k.1) k.2

def payload (g : Grid d sg) (sp : Aux g→List T) (cs : Row g→Bool→Col g→List T) (ex : List T) :=
  WellNestedWordProblem.Exchange.FrameRecord.payload g.last (left g sp) (rowCells g cs) (right g sp) ex

structure Record {I : Type} [Fintype I] (g : Grid d sg) (e : T→G) (mark : T) (sp : I→Aux g→List T)
    (cs : I→Row g→Bool→Col g→List T) (ex : I→List T) (weight : I→ℝ) (bound : Nat) where
  event : Finset I
  flags : Key g→List Bool
  column : Col g
  kids : Fin d→Tree d (Row g)
  minor : Finset (Fin d)
  side : Bool
  nonempty : event.Nonempty
  mass : (∑ x,weight x) ≤ (bound:ℝ)*(∑x∈event,weight x)
  widths : ∀ x j,j∈keys g → (flags j).length=(markCell mark (payload g (sp x) (cs x) (ex x) j)).length
  purity : ∀r,∃b,∀v∈flags (r,column), v=b
  path : Within (.node kids) g.tree
  positive : 0<minor.card
  drop : 2*minor.card<d+1
  on : ∀j∈minor,∀r,Within (.leaf r) (kids j) → ∀v∈flags (r,column), v=side
  off : ∀j∉minor,∀r,Within (.leaf r) (kids j) → ∀v∈flags (r,column), v=(!side)
  swap : ∀ x∈event,∀y∈event,WellNestedWordProblem.Exchange.Word.value e ((WellNestedWordProblem.Exchange.Positions.overlay ((keys g).flatMap flags)
    ((keys g).flatMap (fun k => markCell mark (payload g (sp x) (cs x) (ex x) k)))
    ((keys g).flatMap (fun k => markCell mark (payload g (sp y) (cs y) (ex y) k)))).map Prod.fst)=1

theorem build_of_grid [Finite T] [Nonempty T] (e : T→G) (gridLaw : WellNestedWordProblem.Exchange.Cells.GridLaw {w | WellNestedWordProblem.Exchange.Word.value e w=1})
    (d : Nat) (hd : 2≤d) (sg : Fin d→Bool) :
    ∃ (g : Grid d sg) (k D : Nat),∀ {n : Nat} (I : Type) [Fintype I] (mark : T) (sp : I→Aux g→List T)
    (cs : I→Row g→Bool→Col g→List T) (ex : I→List T) (weight : I→ℝ), (∀x,0≤weight x) → 0<∑ x,weight x →
    (∀x y j,(payload g (sp x) (cs x) (ex x) j).length=(payload g (sp y) (cs y) (ex y) j).length) →
    let words := fun x => (keys g).flatMap (fun k => markCell mark (payload g (sp x) (cs x) (ex x) k))
    (∀x,(words x).length=n) → (∀x,WellNestedWordProblem.Exchange.Word.value e ((words x).map Prod.fst)=1) →
    Nonempty (Record g e mark sp cs ex weight (D*((n+1)*((k+1)*(((k+1)*((n+1)*(n+1))+1)^k))))) := by
  obtain ⟨k,B,hk,hB,choose⟩ := gridLaw
  obtain ⟨s,t,hr,vis,uniq⟩ := WellNestedWordProblem.Exchange.FullTree.full_grid d (2*k) hd
  obtain ⟨t,vis,ordered⟩ := WellNestedWordProblem.Exchange.OrderedTree.ordered s d (fun _ => sg) t vis uniq
  let m := 4*B*k+4*k+2
  obtain ⟨k₁,D,exchange⟩ := choose s m
  have hm : 2≤m := by dsimp [m]; omega
  obtain ⟨r⟩ := exists_rendering t sg m (by omega) ordered
  let ord (i : Fin (s+1)) := order (r.orientation i) (List.finRange m)
  have perms (i) : (ord i).Perm (List.finRange m) := by cases h : r.orientation i <;> simp [ord,order,h]
  let ks := route (List.finRange (s+1)) ord
  have nd : ks.Nodup := route_nodup _ _ (List.nodup_finRange _) (fun i _ => (perms i).nodup_iff.mpr (List.nodup_finRange _))
  have size : ks.length=(s+1)*m := by simpa [ks] using route_length (List.finRange (s+1)) ord m (fun i => (perms i).length_eq.trans List.length_finRange)
  have many : 2≤(s+1)*m := hm.trans (Nat.le_mul_of_pos_left _ (by omega))
  have ne : ks≠[] := by
    intro ek
    have zero : ks.length=0 := by simp [ek]
    omega
  let tail := ks.getLast ne
  have eq : ks=ks.dropLast++[tail] := (List.dropLast_append_getLast ne).symm
  have fr : tail∉ks.dropLast := by
    have separate := (List.nodup_append.mp (eq ▸ nd)).2.2
    exact fun h => separate tail h tail (by simp) rfl
  let grid : Grid d sg := ⟨s,m,t,r,ks.dropLast,tail,vis,eq,fr⟩
  have lo : 2*B*(2*k*(s+1))<(s+1)*m := by
    rw [show 2*B*(2*k*(s+1))=(4*B*k)*(s+1) by ring,Nat.mul_comm (s+1) m]
    exact Nat.mul_lt_mul_of_pos_right (by dsimp [m]; omega) (by omega)
  have hi : 2*(2*k*(s+1))<(s+1)*m := by
    rw [show 2*(2*k*(s+1))=(4*k)*(s+1) by ring,Nat.mul_comm (s+1) m]
    exact Nat.mul_lt_mul_of_pos_right (by dsimp [m]; omega) (by omega)
  refine ⟨grid,k₁,D,?_⟩
  intro n I _ mark sp cs ex weight pos prob fixed word width unit
  have order_eq : route (List.finRange (s+1)) ord=keys grid := eq
  obtain ⟨E,flags,c,f,J,b,hn,mass,fl,pure,path,pres,drop,on,off,exc⟩ := WellNestedWordProblem.Exchange.Focused.focused_at exchange (n:=n) t vis ord perms hr lo hi many I mark
    (fun x => payload grid (sp x) (cs x) (ex x)) weight pos prob fixed (fun x => by rw [order_eq]; exact width x)
    (fun x => by rw [order_eq]; exact unit x)
  refine ⟨⟨E,flags,c,f,J,b,hn,mass,?_,pure,path,pres,drop,on,off,?_⟩⟩
  · intro x j hj; exact fl x j (by rw [order_eq]; exact hj)
  · intro x hx y hy; have he := exc x hx y hy; rw [order_eq] at he; exact he

theorem build [Finite T] [Nonempty T] (e : T→G) (wn : WellNestedMCFG.IsWellNestedMCFL {w | WellNestedWordProblem.Exchange.Word.value e w=1})
    (d : Nat) (hd : 2≤d) (sg : Fin d→Bool) :
    ∃ (g : Grid d sg) (k D : Nat),∀ {n : Nat} (I : Type) [Fintype I] (mark : T) (sp : I→Aux g→List T)
    (cs : I→Row g→Bool→Col g→List T) (ex : I→List T) (weight : I→ℝ), (∀x,0≤weight x) → 0<∑ x,weight x →
    (∀x y j,(payload g (sp x) (cs x) (ex x) j).length=(payload g (sp y) (cs y) (ex y) j).length) →
    let words := fun x => (keys g).flatMap (fun k => markCell mark (payload g (sp x) (cs x) (ex x) k))
    (∀x,(words x).length=n) → (∀x,WellNestedWordProblem.Exchange.Word.value e ((words x).map Prod.fst)=1) →
    Nonempty (Record g e mark sp cs ex weight (D*((n+1)*((k+1)*(((k+1)*((n+1)*(n+1))+1)^k))))) :=
  build_of_grid e (WellNestedWordProblem.Exchange.Cells.grid_law wn) d hd sg

#print axioms build
end WellNestedWordProblem.Exchange.RenderedFamily
