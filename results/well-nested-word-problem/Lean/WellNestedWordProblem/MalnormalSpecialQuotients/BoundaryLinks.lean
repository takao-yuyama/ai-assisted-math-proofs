import WellNestedWordProblem.MalnormalSpecialQuotients.DeepCorridor

/-! Adding a prescribed endpoint from the first or last black
carrier gives the same corner budget as an interior turn. A
singleton on the red side has coarse overlap at most twice the
chosen radius. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.BrokenGeodesic WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
variable {V:Type} {D:Distance V}
theorem singleton_near (x:V) (Q:Nat):SetConvex D {x} Q:=by
  intro a start finish i hi
  change a.first=x at start;change a.last=x at finish
  have e:=a.endpoints
  rw [start,finish,D.refl] at e
  have eq:i=0:=by omega
  subst i
  exact ⟨x,rfl,by change D.d a.first x≤Q;rw [start,D.refl];omega⟩

theorem singleton_overlap (x:V) (S:Set V) (R M:Nat) (bound:2*R≤M):OverlapBound D {x} S R M:=by
  rintro u ⟨⟨a,ha,du⟩,_⟩ v ⟨⟨b,hb,dv⟩,_⟩
  change a=x at ha;change b=x at hb;subst a;subst b
  have tri:=D.triangle u x v
  rw [D.symm x v] at tri;omega

theorem boundary_corner (geo:Geodesic D) (C Q M:Nat) (hyp:Rips.FourPoint D C) (A R:Set V)
    (black:SetConvex D A Q) (red:SetConvex D R Q) (big:2*(Q+4*C)≤M)
    (x y p q:V) (hx:x∈A) (hy:y∈A) (ry:y∈R) (rp:p∈R)
    (far:∀z∈A,allowance C Q M≤D.d p z) (line:D.d y p+D.d p q=D.d y q):
    3*C<D.d x p ∧ D.d x p+D.d p q≤D.d x q+C:=by
  have h:=shortcut_corner geo C Q (3*C) M hyp A {x} R black (singleton_near x Q) red
    (singleton_overlap x R _ M big) hx (Set.mem_singleton x) hy ry rp (Set.mem_singleton x)
    (fun z hz=>by have cap:=far z hz;unfold allowance at cap;omega) (by omega) line
  exact ⟨(D.symm p x) ▸ h.1,h.2⟩

def ends (v:Nat→V) (k:Nat) (x y:V):Nat→V
  | 0=>x
  | j+1=>if j≤k then v j else y

theorem inner (v:Nat→V) (k:Nat) (x y:V) (j:Nat) (h:j≤k):ends v k x y (j+1)=v j:=if_pos h
theorem last (v:Nat→V) (k:Nat) (x y:V):ends v k x y (k+2)=y:=if_neg (by omega)
theorem first (v:Nat→V) (k:Nat) (x y:V):ends v k x y 0=x:=rfl

theorem extend (v:Nat→V) (k C:Nat) (pos:0<k) (x y:V)
    (turns:Corners D v (fun _=>C) k) (long:∀i,i<k→3*C<D.d (v i) (v (i+1)))
    (l:3*C<D.d x (v 0)) (r:3*C<D.d (v k) y)
    (tl:D.d x (v 0)+D.d (v 0) (v 1)≤D.d x (v 1)+C)
    (tr:D.d (v (k-1)) (v k)+D.d (v k) y≤D.d (v (k-1)) y+C):
    let p:=ends v k x y
    Corners D p (fun _=>C) (k+2) ∧ ∀i,i<k+2→3*C<D.d (p i) (p (i+1)):=by
  constructor
  · intro i hi
    cases i with
    | zero=>simpa only [first,inner v k x y 0 (Nat.zero_le _),inner v k x y 1 pos] using tl
    | succ j=>
      by_cases eq:j+1=k
      · have e:j=k-1:=by omega
        have k2:j+1+2=k+2:=by omega
        rw [inner v k x y j (by omega),inner v k x y (j+1) (by omega),k2,last,eq,e] 
        exact tr
      · rw [inner v k x y j (by omega),inner v k x y (j+1) (by omega),inner v k x y (j+2) (by omega)]
        exact turns j (by omega)
  · intro i hi
    cases i with
    | zero=>simpa only [first,inner v k x y 0 (Nat.zero_le _)] using l
    | succ j=>
      by_cases eq:j=k
      · subst j;rw [inner v k x y k le_rfl,last];exact r
      · rw [inner v k x y j (by omega),inner v k x y (j+1) (by omega)]
        exact long j (by omega)

#print axioms extend
#print axioms boundary_corner
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
