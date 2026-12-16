import WNGraphPairSpliceConnectivity
namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E:Type}

/-- A based ray in the Cayley tree of the marked free group. -/
structure TreeRay (E:Type) where
  letterAt : ℕ→Direction E
  reduced : ∀n,letterAt (n+1)≠opposite (letterAt n)

namespace TreeRay
def agree (n:ℕ) (r s:TreeRay E):Prop:=∀k,k<n → r.letterAt k=s.letterAt k
def forward (r:TreeRay E) (n:ℕ) (d:Direction E):Prop:=
  ∀k,n=k+1 → d≠opposite (r.letterAt k)

theorem own (r:TreeRay E) (n:ℕ):forward r n (r.letterAt n) := by
  rintro k rfl; exact r.reduced k

theorem coherent (r s:TreeRay E) (n:ℕ) (h:agree n r s) : forward r n (s.letterAt n) := by
  rintro k rfl; rw [h k (by omega)]; exact s.reduced k

/-- If the two ends of every peripheral line have the same colour,
no nonconstant finite-prefix colouring survives. At each vertex the
link of outgoing directions must stay connected after omitting the
edge back towards the root. The actual turn relations may vary
from vertex to vertex, as in a finite cover with one elevation removed. -/
theorem constant_of_turns (color:TreeRay E→Bool)
    (L:TreeRay E→ℕ→Direction E→Direction E→Prop)
    (window:∃N,∀r s,agree N r s → color r=color s)
    (localConnected:∀r n (c:Direction E→Bool),
      (∀d e,forward r n d → forward r n e → L r n d e → c d=c e) →
      ∀d e,forward r n d → forward r n e → c d=c e)
    (lines:∀r n d e,forward r n d → forward r n e → L r n d e →
      ∃u v,agree n r u ∧ agree n r v ∧ u.letterAt n=d ∧ v.letterAt n=e ∧ color u=color v) :
    ∀r s,color r=color s := by
  classical
  let Uniform (k:ℕ):Prop:=∀r s,agree k r s → color r=color s
  have shorter (n:ℕ) (hn:Uniform (n+1)): Uniform n := by
    intro r s rs
    let Child (d:Direction E) (t:TreeRay E):Prop:=agree n r t ∧ t.letterAt n=d
    let c (d:Direction E):=if h:∃t,Child d t then color h.choose else false
    have hit (t:TreeRay E) (h:agree n r t):c (t.letterAt n)=color t := by
      have ex:∃z,Child (t.letterAt n) z:=⟨t,h,rfl⟩
      rw [show c (t.letterAt n)=color ex.choose by simp [c,ex]]
      apply hn
      intro k hk
      by_cases eq:k=n
      · subst k; exact ex.choose_spec.2
      · exact (ex.choose_spec.1 k (by omega)).symm.trans (h k (by omega))
    have edge (d e:Direction E) (hd:forward r n d) (he:forward r n e) (turn:L r n d e):c d=c e := by
      obtain ⟨u,v,hu,hv,rfl,rfl,eq⟩:=lines r n d e hd he turn
      exact (hit u hu).trans (eq.trans (hit v hv).symm)
    exact (hit r (fun _ _=>rfl)).symm.trans ((localConnected r n c edge _ _ (own r n) (coherent r s n rs)).trans (hit s rs))
  obtain ⟨N,hn⟩:=window
  have descend (k:ℕ):Uniform k → Uniform 0 := by
    induction k with
    | zero => exact id
    | succ n ih => exact fun h=>ih (shorter n h)
  exact fun r s=>descend N hn r s (fun k hk=>by omega)

/-- Full connectivity at the root and one-vertex-deletion connectivity
at all other vertices give the exact local assumption of the pruning
argument. -/
theorem connected_forward (L:TreeRay E→ℕ→Direction E→Direction E→Prop)
    (root:∀r (c:Direction E→Bool),(∀d e,L r 0 d e → c d=c e) → ∀d e,c d=c e)
    (uncut:∀r n,Splice.Uncut (L r (n+1))) (r:TreeRay E) (n:ℕ) (c:Direction E→Bool)
    (h:∀d e,forward r n d → forward r n e → L r n d e → c d=c e) :
    ∀d e,forward r n d → forward r n e → c d=c e := by
  cases n with
  | zero => exact fun d e _ _=>root r c (fun x y=>h x y (by simp [forward]) (by simp [forward])) d e
  | succ k =>
    have f (d:Direction E):forward r (k+1) d ↔ d≠opposite (r.letterAt k) := by simp [forward]
    exact fun d e hd he=>uncut r k _ c (fun x y hx hy=>h x y ((f x).mpr hx) ((f y).mpr hy))
      d e ((f d).mp hd) ((f e).mp he)

end TreeRay
end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.TreeRay.constant_of_turns
