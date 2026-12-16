import WNGeometryRayVisuality

/-! Left multiplication acts on the actual based-ray boundary. A radial
limit rebases the translated ray; synchronous tracks give a quantitative
continuity bound and the group action laws. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.Product Set
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

private theorem group_ray (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (g:G) (r:Ray (wordDistance m) 1) : ∃u:Ray (wordDistance m) 1,∀i,
      (wordDistance m).d (u.pt i) (g*r.pt i)≤3*(wordDistance m).d 1 g+C := by
  let O := wordDistance m
  let L := O.d 1 g
  let v (i:Nat) := g*r.pt i
  have rad (i:Nat) : O.d g (v i)=i := by
    simpa [v] using (translated m g 1 (r.pt i)).trans (r.rad i)
  have parts (i j:Nat) (ij:i≤j) : O.d (v i) (v j)=j-i := (translated m g _ _).trans (r.iso i j ij)
  have lower (i:Nat) : i≤L+O.d 1 (v i) := by
    have h:=O.triangle g 1 (v i); rw [rad,O.symm g 1] at h; exact h
  have upper (i:Nat) : O.d 1 (v i)≤L+i := by have h:=O.triangle 1 g (v i); rw [rad] at h; exact h
  choose a starts ends ls using (fun n:Nat=>OrdinaryHyperbolicity.geodesic m (1:G) (v (n+L)))
  have long (n:Nat) : n≤(a n).n := by rw [ls]; have h:=lower (n+L); change n≤O.d 1 (v (n+L)); omega
  obtain ⟨f,f0,iso,toward⟩ := radial_limit m a starts long
  let u : Ray O (1:G) := ⟨f,f0,iso⟩
  refine ⟨u,?_⟩
  intro i
  obtain ⟨n,nlarge,room,meet⟩ := toward i i
  let j := n+L
  have ij : i≤j := le_trans nlarge (Nat.le_add_right ..)
  have back := (a n).to_last i room
  rw [ends n,ls n,meet] at back
  change O.d (f i) (v j)=O.d 1 (v j)-i at back
  have here : O.d 1 (f i)=i := u.rad i
  have forward := four m C hyp (f i) (v j) (v i)
  change min ((O.d 1 (f i):Int)+O.d 1 (v j)-O.d (f i) (v j)) ((O.d 1 (v j):Int)+O.d 1 (v i)-O.d (v j) (v i))≤
    (O.d 1 (f i):Int)+O.d 1 (v i)-O.d (f i) (v i)+C at forward
  rw [O.symm (v j) (v i),parts i j ij,here,back] at forward
  have a₁ := lower j; have a₂ := lower i; have a₃ := upper i
  have deep : i≤O.d 1 (v j) := ls n ▸ room
  change O.d (f i) (v i)≤3*L+C
  omega

noncomputable def move (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (g:G) (p:Boundary (wordDistance m) (1:G)) := point (group_ray m C hyp g (repr p)).choose

theorem moved_track (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (g:G) (p:Boundary (wordDistance m) (1:G)) (i:Nat) :
    (wordDistance m).d ((repr (move m C hyp g p)).pt i) (g*(repr p).pt i)≤3*(wordDistance m).d 1 g+3*C := by
  let O := wordDistance m
  let r := (group_ray m C hyp g (repr p)).choose
  let q := move m C hyp g p
  have same : Same (repr q) r := Quotient.exact (s:=equivalence O 1) (point_repr q)
  have h:=uniform_same C hyp _ _ same i
  have t:O.d (r.pt i) (g*(repr p).pt i)≤3*O.d 1 g+C := (group_ray m C hyp g (repr p)).choose_spec i
  change O.d ((repr q).pt i) (g*(repr p).pt i)≤3*O.d 1 g+3*C
  exact (O.triangle ..).trans ((Nat.add_le_add h t).trans (by omega))

private theorem point_eq {X:Type} {D:Distance X} {o:X} {p q:Boundary D o} (h:Same (repr p) (repr q)) : p=q :=
  (point_repr p).symm.trans ((Quotient.sound (s:=equivalence D o) h).trans (point_repr q))

theorem move_one (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (p:Boundary (wordDistance m) (1:G)) : move m C hyp 1 p=p := by
  apply point_eq; refine ⟨3*C,fun i=>?_⟩
  simpa [(wordDistance m).refl] using moved_track m C hyp 1 p i

theorem move_mul (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (g h:G) (p:Boundary (wordDistance m) (1:G)) :
    move m C hyp (g*h) p=move m C hyp g (move m C hyp h p) := by
  let O := wordDistance m
  let f := move m C hyp
  let K (a:G) := 3*O.d 1 a+3*C
  apply point_eq; refine ⟨K (g*h)+K h+K g,fun i=>?_⟩
  let l := (repr (f (g*h) p)).pt i; let v := (repr p).pt i
  let w := (repr (f h p)).pt i; let r := (repr (f g (f h p))).pt i
  have ldist : O.d l (g*(h*v))≤K (g*h) := by rw [←mul_assoc]; exact moved_track m C hyp (g*h) p i
  have mdist : O.d (g*(h*v)) (g*w)≤K h := by rw [translated m,O.symm]; exact moved_track m C hyp h p i
  have rdist : O.d (g*w) r≤K g := by rw [O.symm]; exact moved_track m C hyp g _ i
  exact (O.triangle l (g*w) r).trans (Nat.add_le_add ((O.triangle ..).trans (Nat.add_le_add ldist mdist)) rdist)

theorem continuous_move (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (g:G) :
    Continuous (move m C hyp g) := by
  let O := wordDistance m
  let f := move m C hyp g
  let B := 3*O.d 1 g+3*C
  apply continuous_def.mpr
  intro U openness p pin
  obtain ⟨k,inside⟩ := openness (f p) pin
  let t := k+(B+2*C+B)
  refine ⟨t,?_⟩; intro q close
  let l := (repr p).pt t; let r := (repr q).pt t
  let x := (repr (f p)).pt t; let y := (repr (f q)).pt t
  have near : O.d (g*l) (g*r)≤2*C := (translated m g l r) ▸ synchronized C hyp _ _ t close
  have lp : O.d x (g*l)≤B := moved_track m C hyp g p t
  have rq : O.d (g*r) y≤B := by rw [O.symm]; exact moved_track m C hyp g q t
  apply inside (f q); apply checkpoint (repr (f p)) (repr (f q)) t (B+2*C+B) k _ le_rfl
  exact (O.triangle x (g*r) y).trans (Nat.add_le_add ((O.triangle ..).trans (Nat.add_le_add lp near)) rq)

noncomputable def boundaryAction (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) :
    G →* Homeomorph (Boundary (wordDistance m) (1:G)) (Boundary (wordDistance m) (1:G)) where
  toFun g := {
    toFun := move m C hyp g
    invFun := move m C hyp g⁻¹
    left_inv p := by rw [←move_mul,inv_mul_cancel,move_one]
    right_inv p := by rw [←move_mul,mul_inv_cancel,move_one]
    continuous_toFun := continuous_move m C hyp g
    continuous_invFun := continuous_move m C hyp g⁻¹ }
  map_one' := by ext p; exact move_one m C hyp p
  map_mul' g h := by ext p; exact move_mul m C hyp g h p

#print axioms boundaryAction
end WellNestedWordProblem.Geometry.RayBoundary
