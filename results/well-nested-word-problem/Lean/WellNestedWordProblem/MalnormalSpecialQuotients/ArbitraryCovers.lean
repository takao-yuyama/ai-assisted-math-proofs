import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalCover

/-! A labelled cover of a finite local Salvetti map admits the
canonical completed permutations even if the cover is infinite.
Only the vertices downstairs are used to close an open chain. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
open Function Relation
variable {U V L:Type} {R:U→U→Prop} {S:V→V→Prop}

structure Over (R:U→U→Prop) (S:V→V→Prop) (p:U→V) : Prop where
  projects:∀{u v},R u v→S (p u) (p v)
  outward:∀{u b},S (p u) b→∃v,p v=b ∧ R u v
  inward:∀{u a},S a (p u)→∃v,p v=a ∧ R v u

theorem Over.reverse {p} (over:Over R S p) : Over (swap R) (swap S) p :=
  ⟨fun h=>over.projects h,fun h=>over.inward h,fun h=>over.outward h⟩

theorem Over.backward {p} (over:Over R S p) {a b} (path:ReflTransGen S a b) :
    ∀u,p u=b → ∃v,p v=a ∧ ReflTransGen R v u := by
  induction path with
  | refl => exact fun u h=>⟨u,h,.refl⟩
  | tail _ last ih =>
    intro u eq
    obtain ⟨w,hw,wu⟩:=over.inward (eq.symm ▸ last)
    obtain ⟨v,hv,vw⟩:=ih w hw
    exact ⟨v,hv,vw.tail wu⟩

def Total (R:U→U→Prop):=∀u,∃v,Completed R u v

theorem Over.total {p} (over:Over R S p) (down:Total S) : Total R := by
  intro x
  obtain ⟨b,old|⟨stop,start,back⟩⟩:=down (p x)
  · obtain ⟨y,_,e⟩:=over.outward old
    exact ⟨y,Or.inl e⟩
  · obtain ⟨y,hy,path⟩:=over.backward back x rfl
    refine ⟨y,Or.inr ⟨fun z h=>stop _ (over.projects h),fun z h=>start (p z) ?_,path⟩⟩
    simpa [←hy] using over.projects h

noncomputable def infiniteRotation (h:PartialBijection R) (up:Total R) (down:Total (swap R)) : Equiv.Perm U :=
  let f (x:U):=(up x).choose
  let edge (x:U):Completed R x (f x):=(up x).choose_spec
  Equiv.ofBijective f ⟨fun x y eq=>completed_unique h.reverse (completed_reverse (edge x)) (eq ▸ completed_reverse (edge y)),
    fun y=>by
      obtain ⟨x,e⟩:=down y
      have old:Completed R x y:=completed_reverse e
      exact ⟨x,completed_unique h (edge x) old⟩⟩

theorem infinite_rotated (h:PartialBijection R) (up:Total R) (down:Total (swap R)) (v:U) :
    Completed R v (infiniteRotation h up down v) := (up v).choose_spec

theorem full_commute {S:U→U→Prop} (hr:PartialBijection R) (hs:PartialBijection S) (ind:Independent R S)
    (f g:Equiv.Perm U) (ff:∀u,Completed R u (f u)) (gg:∀u,Completed S u (g u)) : Commute f g := by
  have forward {x y:U} (e:S x y) : S (f x) (f y):=by
    obtain ⟨t,h,k⟩:=completed_corner ind (ff x) e
    exact (completed_unique hr k (ff y)) ▸ h
  have rev:Independent (swap R) S:=⟨ind.np,ind.pp,ind.nn,ind.pn⟩
  have backedge (x:U) : Completed (swap R) x (f.symm x):=by simpa using completed_reverse (ff (f.symm x))
  have backward {x y:U} (e:S x y):S (f.symm x) (f.symm y):=by
    obtain ⟨t,h,k⟩:=completed_corner rev (backedge x) e
    exact (completed_unique hr.reverse k (backedge y)) ▸ h
  exact Equiv.ext (fun x=>completed_unique hs (completed_map f (fun e=>forward e) (fun e=>backward e) (gg x)) (gg (f x)))

variable {E:L→L→Prop} (X:Local E V) (Y:Local E U) (p:U→V)
    (over:∀a,Over (Y.edge a) (X.edge a) p) [Finite V]

noncomputable def upstairs (a:L) : Equiv.Perm U:=infiniteRotation (Y.injective_edges a)
  ((over a).total (completed_exists (X.injective_edges a)))
  ((over a).reverse.total (completed_exists (X.injective_edges a).reverse))

theorem upstairs_edge (a:L) (u:U) : Completed (Y.edge a) u (upstairs X Y p over a u):=infinite_rotated ..

noncomputable def upstairsAction : Artin E→*Equiv.Perm U:=artinLift (fun a=>(upstairs X Y p over a)⁻¹)
  (fun a b e=>(full_commute (Y.injective_edges a) (Y.injective_edges b) (Y.corners a b e) _ _
    (upstairs_edge X Y p over a) (upstairs_edge X Y p over b)).inv_inv)

theorem upstairs_path_action {u v:U} {g:Artin E} (path:Path Y u g v) : upstairsAction X Y p over g v=u := by
  have gen_eq (a:L) : upstairsAction X Y p over (gen E a)=(upstairs X Y p over a)⁻¹ := artinLift_gen ..
  induction path with
  | nil=>simp
  | plus a _ e ih=>
    have step:=completed_unique (Y.injective_edges a) (upstairs_edge X Y p over a _) (.inl e)
    rw [map_mul,Equiv.Perm.mul_apply,gen_eq,←step]
    simpa using ih
  | minus a _ e ih=>
    have step:=completed_unique (Y.injective_edges a) (upstairs_edge X Y p over a _) (.inl e)
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,gen_eq,inv_inv,step,ih]

#print axioms upstairs_path_action
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

