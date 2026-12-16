import WNGeometryPolygonTracking

/-! The quasiconvex orbit of a peripheral subgroup has a
fixed neighbourhood containing every bi-infinite geodesic which
lies in any bounded neighbourhood of the orbit. This removes
the individual line's distance bound from the cubical hull
used in the superconvex construction. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
variable {V:Type} {D:Distance V}

def neighborhood (D:Distance V) (S:Set V) (r:Nat):Set V:={x|∃y∈S,D.d x y≤r}

/-- The middle of a long geodesic with endpoints close to S is
uniformly close to S, independently of the endpoint bound. -/
theorem middle (geo:Geodesic D) (C Q:Nat) (hyp:Rips.FourPoint D C) (S:Set V) (qc:SetConvex D S Q)
    (a:Arc D) (R i:Nat) (start:a.first∈neighborhood D S R) (finish:a.last∈neighborhood D S R)
    (left:R+4*C < i) (right:i+R+4*C < a.n):a.v i∈neighborhood D S (Q+4*C):=by
  obtain ⟨p,hp,dp⟩:=start
  obtain ⟨q,hq,dq⟩:=finish
  obtain ⟨b,b0,b1,bn⟩:=geo a.first p
  obtain ⟨d,d0,d1,_⟩:=geo a.last p
  obtain ⟨e,e0,e1,en⟩:=geo a.last q
  obtain ⟨f,f0,f1,_⟩:=geo p q
  have hi:i≤a.n:=by omega
  rcases triangle_near C hyp a b d b0.symm d0.symm (b1.trans d1.symm) i hi with ⟨j,hj,dj⟩|⟨j,hj,dj⟩
  · have tri:=D.triangle a.first (b.v j) (a.v i)
    rw [a.from_first _ hi,←b0,b.from_first _ hj,D.symm (b.v j) (a.v i)] at tri
    omega
  · rcases triangle_near C hyp d e f (d0.trans e0.symm) (d1.trans f0.symm) (e1.trans f1.symm) j hj with ⟨k,hk,dk⟩|⟨k,hk,dk⟩
    · have tri:=D.triangle (a.v i) (d.v j) (e.v k)
      have tri':=D.triangle (a.v i) (e.v k) a.last
      rw [a.to_last _ hi,←e0,D.symm (e.v k) e.first,e.from_first _ hk] at tri'
      omega
    · obtain ⟨y,hy,dist⟩:=qc f (f0 ▸ hp) (f1 ▸ hq) k hk
      refine ⟨y,hy,?_⟩
      have :=D.triangle (a.v i) (d.v j) (f.v k)
      have :=D.triangle (a.v i) (f.v k) y
      omega

structure Line (D:Distance V) where
  atIndex:ℤ→V
  isometric:∀m n:ℤ,m≤n→D.d (atIndex m) (atIndex n)=(n-m).toNat

def Line.window (line:Line D) (i:ℤ) (radius:Nat):Arc D where
  n:=2*radius
  v k:=line.atIndex (i-radius+k)
  iso j k h _:=by rw [line.isometric _ _ (by omega)]; omega

def ContainsLines (D:Distance V) (Y:Set V):Prop:=∀l:Line D,(∃R,∀i,l.atIndex i∈neighborhood D Y R)→∀i,l.atIndex i∈Y

theorem uniform_lines (geo:Geodesic D) (C Q:Nat) (hyp:Rips.FourPoint D C) (S:Set V) (qc:SetConvex D S Q)
    (line:Line D) (R:Nat) (near:∀i,line.atIndex i∈neighborhood D S R):
    ∀i,line.atIndex i∈neighborhood D S (Q+4*C):=by
  intro i
  let width:=R+4*C+1
  let a:=line.window i width
  have h:=middle geo C Q hyp S qc a R width (near _) (near _) (by dsimp [width]; omega)
    (by change width+R+4*C<2*width; dsimp [width]; omega)
  have e:a.v width=line.atIndex i:=congrArg line.atIndex (show i-width+(width:ℤ)=i by omega)
  exact e ▸ h

theorem bounded_hull_contains_lines (geo:Geodesic D) (C Q:Nat) (hyp:Rips.FourPoint D C)
    (S Y:Set V) (qc:SetConvex D S Q) (contains:neighborhood D S (Q+4*C) ⊆ Y)
    (bound:∃b,Y ⊆ neighborhood D S b):ContainsLines D Y:=by
  obtain ⟨b,small⟩:=bound
  rintro line ⟨R,near⟩ i
  apply contains
  apply uniform_lines geo C Q hyp S qc line (R+b) _ i
  intro n
  obtain ⟨y,hy,dist⟩:=near n
  obtain ⟨z,hz,close⟩:=small hy
  exact ⟨z,hz,by have :=D.triangle (line.atIndex n) y z; omega⟩

#print axioms bounded_hull_contains_lines
end WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex

