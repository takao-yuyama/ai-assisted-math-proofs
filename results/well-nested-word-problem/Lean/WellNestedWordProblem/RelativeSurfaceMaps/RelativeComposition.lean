import WellNestedWordProblem.RelativeSurfaceMaps.SurfaceMaps
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon
variable {A B C I J L:Type} [Group A] [Group B] [Group C]
variable {a:I→A} {b:J→B} {c:L→C}

private theorem nest (s r:Bool) (t u:A) (d m:ℕ):
    (signed s (t*(signed r u)^d*t⁻¹))^m=t*(signed (s==r) u)^(d*m)*t⁻¹:=by
  change (signed s ((MulAut.conj t).toMonoidHom ((signed r u)^d)))^m=_
  rw [signed_map (MulAut.conj t).toMonoidHom,←map_pow]
  cases s <;> cases r <;> simp [signed,pow_mul,inv_pow,MulEquiv.coe_toMonoidHom,MulAut.conj_apply]

/-- Composition with its full action on peripheral cosets, signed
degrees and basepoint paths. -/
def Hom.comp (F:Hom a b) (f:Hom b c):Hom a c where
  hom:=F.hom.comp f.hom
  faithful:=F.faithful.comp f.faithful
  port j:=F.port (f.port j)
  degree j:=F.degree (f.port j)*f.degree j
  positive j:=Nat.mul_pos (F.positive _) (f.positive _)
  sign j:=f.sign j==F.sign (f.port j)
  turn j:=F.hom (f.turn j)*F.turn (f.port j)
  reads j:=by
    change F.hom (f.hom (c j))=_
    rw [f.reads,map_mul,map_mul,map_inv,map_pow,←signed_map,F.reads,nest]
    group
  essential i j x same hit:=by
    let y:=(f.turn j)⁻¹*f.hom x*f.turn i
    have h:(F.turn (f.port j))⁻¹*F.hom y*F.turn (f.port i)∈Subgroup.zpowers (a (F.port (f.port j))):=by
      simpa [y,mul_assoc] using hit
    obtain ⟨match_,inside⟩:=F.essential (f.port i) (f.port j) y same h
    exact f.essential i j x match_ inside

def Surface.push (S:Surface b) (F:Hom a b):Surface a:=by
  cases S with
  | orient g k K m f=>exact .orient g k K m (F.comp f)
  | cross r k f=>exact .cross r k (F.comp f)

def Surface.identify (S:Surface b) (F:Hom a b):S.J≃(S.push F).J:=by cases S <;> exact Equiv.refl _

theorem Surface.pushed_port (S:Surface b) (F:Hom a b) (j:S.J):
    (S.push F).port (S.identify F j)=F.port (S.port j):=by cases S <;> rfl

theorem Surface.pushed_degree (S:Surface b) (F:Hom a b) (j:S.J):
    (S.push F).degree (S.identify F j)=F.degree (S.port j)*S.degree j:=by cases S <;> rfl

#print axioms Hom.comp
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
