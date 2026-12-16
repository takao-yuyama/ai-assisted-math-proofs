import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierIncidenceForest

/-! The alternating carriers of a simple path in the intersection
graph, with the colour of every intermediate vertex specified by
its parity. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open SimpleGraph
variable {A B:Type} {f:A→B→Prop} {a:A} {v:A⊕B}

theorem even_left (p:(intersectionGraph f).Walk (.inl a) v) (i:Nat) (valid:2*i≤p.length):
    ∃x:A,p.getVert (2*i)=.inl x:=by
  induction i with
  | zero=>exact ⟨a,by simp⟩
  | succ i ih=>
    obtain ⟨b,eb⟩:=ih (by omega)
    obtain ⟨r,er⟩:=other_right b (eb ▸ p.adj_getVert_succ (i:=2*i) (by omega))
    obtain ⟨z,ez⟩:=other_left r (er ▸ p.adj_getVert_succ (i:=2*i+1) (by omega))
    exact ⟨z,(show 2*i+1+1=2*(i+1) by omega) ▸ ez⟩

theorem odd_right (p:(intersectionGraph f).Walk (.inl a) v) (i:Nat) (valid:2*i+1≤p.length):
    ∃z:B,p.getVert (2*i+1)=.inr z:=by
  obtain ⟨x,e⟩:=even_left p i (by omega)
  exact other_right x (e ▸ p.adj_getVert_succ (i:=2*i) (by omega))

theorem entire_even {b:A} (p:(intersectionGraph f).Walk (.inl a) (.inl b)):2*(p.length/2)=p.length:=by
  let i:=p.length/2
  by_contra ne
  have eq:2*i+1=p.length:=by dsimp [i];omega
  obtain ⟨r,e⟩:=odd_right p i eq.le
  rw [eq,p.getVert_length] at e
  cases e

def getBlack (fallback:A):A⊕B→A | .inl x=>x | .inr _=>fallback
def getRed (fallback:B):A⊕B→B | .inl _=>fallback | .inr y=>y

structure FamilyRoute (f:A→B→Prop) (a b:A) (n:Nat) where
  black:Nat→A
  red:Nat→B
  start:black 0=a
  finish:black n=b
  one:∀i,i<n→f (black i) (red i)
  two:∀i,i<n→f (black (i+1)) (red i)
  distinct_black:∀i,i<n→black i≠black (i+1)
  distinct_red:∀i,i+1<n → red i≠red (i+1)
  reachable_black:∀i,i≤n→(intersectionGraph f).Reachable (.inl a) (.inl (black i))
  reachable_red:∀i,i<n→(intersectionGraph f).Reachable (.inl a) (.inr (red i))

theorem path_route {b:A} (p:(intersectionGraph f).Walk (.inl a) (.inl b)) (simple:p.IsPath) (fallback:B):
    Nonempty (FamilyRoute f a b (p.length/2)):=by
  let n:=p.length/2
  have len:2*n=p.length:=entire_even p
  let bl (i:Nat):=getBlack a (p.getVert (2*i))
  let red (i:Nat):=getRed fallback (p.getVert (2*i+1))
  have even (i) (hi:i≤n):p.getVert (2*i)=.inl (bl i):=by
    obtain ⟨x,e⟩:=even_left p i (by omega)
    simp only [bl,e,getBlack]
  have odd (i) (hi:i<n):p.getVert (2*i+1)=.inr (red i):=by
    obtain ⟨y,e⟩:=odd_right p i (by omega)
    simp only [red,e,getRed]
  refine ⟨⟨bl,red,by simp [bl,getBlack],by change getBlack a (p.getVert (2*n))=b;rw [len,p.getVert_length];rfl,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    have h:=p.adj_getVert_succ (i:=2*i) (by omega)
    rw [even i hi.le,odd i hi] at h;exact h
  · intro i hi
    have h:=p.adj_getVert_succ (i:=2*i+1) (by omega)
    rw [odd i hi,show 2*i+1+1=2*(i+1) by omega,even (i+1) (by omega)] at h;exact h
  · intro i hi eq
    have e: p.getVert (2*i)=p.getVert (2*(i+1)):=(even i hi.le).trans ((congrArg Sum.inl eq).trans (even (i+1) (by omega)).symm)
    have :=simple.getVert_injOn (by change 2*i≤p.length;omega) (by change 2*(i+1)≤p.length;omega) e
    omega
  · intro i hi eq
    have e:p.getVert (2*i+1)=p.getVert (2*(i+1)+1):=(odd i (by omega)).trans ((congrArg Sum.inr eq).trans (odd (i+1) hi).symm)
    have :=simple.getVert_injOn (by change 2*i+1≤p.length;omega) (by change 2*(i+1)+1≤p.length;omega) e
    omega
  · intro i hi
    exact (even i hi) ▸ (show (intersectionGraph f).Reachable (.inl a) (p.getVert (2*i)) from ⟨p.take _⟩)
  · intro i hi
    exact (odd i hi) ▸ (show (intersectionGraph f).Reachable (.inl a) (p.getVert (2*i+1)) from ⟨p.take _⟩)

#print axioms path_route
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

