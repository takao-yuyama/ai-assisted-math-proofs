import WellNestedWordProblem.MalnormalSpecialQuotients.OrbitIntersection

/-! A convex black piece stabilized cocompactly by H intersects
a superconvex peripheral carrier stabilized cocompactly by P
whenever their common stabilizer is infinite. This deals with
elliptic paths of length zero in the attachment forest. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
noncomputable section
variable {G V:Type} [Group G] [MulAction G V] {D:Distance V}
variable (o:V) (iso:∀g:G,∀x y:V,D.d (g•x) (g•y)=D.d x y)
variable (properOrbit:∀R:Nat,{g:G|D.d o (g•o)≤R}.Finite)

include iso properOrbit in
theorem long_orbits (L:Subgroup G) [Infinite L] (x:V) (n:Nat):∃g:L,n≤D.d x (g.val•x):=by
  classical
  by_contra! bounded
  have maps:Set.MapsTo (Subtype.val:L→G) Set.univ {g:G|D.d o (g•o)≤2*D.d o x+n}:=by
    intro g _
    have a:=D.triangle o x (g.val•x)
    have b:=D.triangle o (g.val•x) (g.val•o)
    rw [iso,D.symm x o] at b
    have c:=bounded g
    change D.d o (g.val•o)≤_;omega
  exact (Set.infinite_of_injOn_mapsTo Subtype.val_injective.injOn maps Set.infinite_univ) (properOrbit _)

theorem segment_near (geo:Geodesic D) (C Q:Nat) (hyp:Rips.FourPoint D C) (Y:Set V) (qc:SetConvex D Y Q)
    (p:Arc D) (r:Nat) (left:p.first∈neighborhood D Y r) (right:p.last∈neighborhood D Y r):
    ∀i≤p.n,p.v i∈neighborhood D Y (2*r+Q+4*C):=by
  intro i hi
  by_cases a : (r + 4*C < i)
  · by_cases b : (i+r+4*C < p.n)
    · obtain ⟨v,hv,dist⟩:=middle geo C Q hyp Y qc p r i left right a b
      exact ⟨v,hv,by omega⟩
    · obtain ⟨v,hv,dist⟩:=right
      have e:=D.triangle (p.v i) p.last v
      rw [p.to_last _ hi] at e
      exact ⟨v,hv,by omega⟩
  · obtain ⟨v,hv,dist⟩:=left
    have e:=D.triangle (p.v i) p.first v
    rw [D.symm (p.v i) p.first,p.from_first _ hi] at e
    exact ⟨v,hv,by omega⟩

include iso properOrbit in
/-- An infinite common stabilizer supplies a full line in the intersection,
under cocompactness and superconvexity of the two invariant sets. -/
theorem convex_intersection_contains_line (proper:∀r,{v:V|D.d o v≤r}.Finite) (geo:Geodesic D) (C Q:Nat) (hyp:Rips.FourPoint D C)
    (H P:Subgroup G) (big:Infinite (H⊓P:Subgroup G)) (A Y:Set V) (ha:A.Nonempty) (hy:Y.Nonempty)
    (black:∀h∈H,∀x∈A,h•x∈A) (red:∀h∈P,∀x∈Y,h•x∈Y)
    (cv:∀p:Arc D,p.first∈A→p.last∈A→∀i≤p.n,p.v i∈A) (qc:SetConvex D Y Q) (super_:ContainsLines D Y)
    (r s:Nat) (nearA:A⊆orbitNear (D:=D) o H r) (nearY:Y⊆orbitNear (D:=D) o P s) :
    ∃ p : Line D, ∀ i, p.atIndex i ∈ A ∩ Y := by
  classical
  obtain ⟨x,hx⟩:=ha
  obtain ⟨y,hy⟩:=hy
  let width:=D.d x y
  let R:=2*width+Q+4*C
  obtain ⟨B,centre⟩:=intersection_cocompact (D:=D) o iso properOrbit H P r (R+s)
  apply line_in_intersection_of_windows o A Y B R proper super_
  intro n
  obtain ⟨g,long⟩:=long_orbits (D:=D) o iso properOrbit (H⊓P) x (2*n)
  obtain ⟨p,a,b,len⟩:=geo x (g.val•x)
  have inA:=cv p (a.symm ▸ hx) (b.symm ▸ black g.val g.property.1 x hx)
  have left:p.first∈neighborhood D Y width:=⟨y,hy,a ▸ le_rfl⟩
  have right:p.last∈neighborhood D Y width:=⟨g.val•y,red _ g.property.2 y hy,by rw [b,iso]⟩
  have near:=segment_near geo C Q hyp Y qc p width left right
  have cap:2*n≤p.n:=by omega
  have hn:n≤p.n:=by omega
  obtain ⟨u,hu,du⟩:=near n hn
  obtain ⟨e,de⟩:=nearY hu
  have on:(p.v n)∈orbitNear (D:=D) o P (R+s):=⟨e,(D.triangle _ u _).trans (Nat.add_le_add du de)⟩
  obtain ⟨k,kH,kP,dk⟩:=centre (p.v n) ⟨nearA (inA n hn),on⟩
  let j (i:ℤ):Nat:=(n+i).toNat
  let f (i:ℤ):=k•p.v (j i)
  have base:j 0=n:=by dsimp [j];omega
  refine ⟨f,by simpa only [f,base] using dk,?_,?_⟩
  · intro i hi
    have good:j i≤p.n:=by dsimp [j];omega
    obtain ⟨z,hz,dist⟩:=near (j i) good
    exact ⟨black k kH _ (inA _ good),k•z,red k kP z hz,(iso k _ _).le.trans dist⟩
  · intro i l hi hl ord
    have ij:j i≤j l:=by dsimp [j];omega
    have jl:j l≤p.n:=by dsimp [j];omega
    change D.d (k•p.v (j i)) (k•p.v (j l))=_
    rw [iso,p.iso _ _ ij jl]
    dsimp [j];omega

include iso properOrbit in
theorem convex_meets_peripheral (proper:∀r,{v:V|D.d o v≤r}.Finite) (geo:Geodesic D) (C Q:Nat) (hyp:Rips.FourPoint D C)
    (H P:Subgroup G) (big:Infinite (H⊓P:Subgroup G)) (A Y:Set V) (ha:A.Nonempty) (hy:Y.Nonempty)
    (black:∀h∈H,∀x∈A,h•x∈A) (red:∀h∈P,∀x∈Y,h•x∈Y)
    (cv:∀p:Arc D,p.first∈A→p.last∈A→∀i≤p.n,p.v i∈A) (qc:SetConvex D Y Q) (super_:ContainsLines D Y)
    (r s:Nat) (nearA:A⊆orbitNear (D:=D) o H r) (nearY:Y⊆orbitNear (D:=D) o P s):(A∩Y).Nonempty:=by
  obtain ⟨p, inside⟩ := convex_intersection_contains_line o iso properOrbit proper geo C Q hyp
    H P big A Y ha hy black red cv qc super_ r s nearA nearY
  exact ⟨p.atIndex 0, inside 0⟩

#print axioms convex_intersection_contains_line
#print axioms convex_meets_peripheral
end
end WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
