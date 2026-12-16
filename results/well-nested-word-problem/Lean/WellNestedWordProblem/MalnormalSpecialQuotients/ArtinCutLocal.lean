import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSuperconvexHull
import WellNestedWordProblem.MalnormalSpecialQuotients.RefinedEquivalence

/-! Removing every edge in any selected collection of finite
hyperplanes leaves a labelled local Salvetti map. Each lift of
a remaining component is convex for the original Artin metric. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.CutLocal
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull
noncomputable section
variable {L V:Type} {E:L→L→Prop} (X:Local E V) (C:Set (Hyperplane X))
def allowed (s:Bool) (a:L) (x y:V):Prop:=∃e:step X s a x y,crossed X s a x y e∉C
theorem negative (a:L):allowed X C false a=Function.swap (allowed X C true a):=rfl

theorem squares (s t:Bool) (a b:L) (adj:E a b):Corners (allowed X C s a) (allowed X C t b):=by
  rintro x y z ⟨xy,hy⟩ ⟨xz,hz⟩
  obtain ⟨w,yw,zw⟩:=signed_corners X s t a b adj xy xz
  exact ⟨w,⟨yw,(parallel X t s b a (.inr adj) xz xy zw yw) ▸ hz⟩,
    ⟨zw,(parallel X s t a b (.inl adj) xy xz yw zw) ▸ hy⟩⟩

def cut:Local E V where
  edge:=allowed X C true
  injective_edges a:=⟨fun ⟨e,_⟩ ⟨f,_⟩=>(X.injective_edges a).next e f,
    fun ⟨e,_⟩ ⟨f,_⟩=>(X.injective_edges a).prev e f⟩
  corners a b adj:=⟨squares X C true true a b adj,squares X C false true a b adj,
    squares X C true false a b adj,squares X C false false a b adj⟩

theorem forget {x y:V} {g:Artin E} (h:Path (cut X C) x g y):Path X x g y:=by
  induction h with
  | nil=>exact .nil _
  | plus a _ e ih=>exact ih.plus a e.choose
  | minus a _ e ih=>exact ih.minus a e.choose

variable [Finite V] (o:V)
def same (x y:sites X o):Prop:=Path (cut X C) (proj X o x) (x.val⁻¹*y.val) (proj X o y)

theorem same_refl (x:sites X o):same X C o x x:=by
  unfold same;rw [inv_mul_cancel];exact .nil _
theorem same_symm {x y:sites X o} (h:same X C o x y):same X C o y x:=by
  simpa only [same,mul_inv_rev,inv_inv] using h.reverse
theorem same_trans {x y z:sites X o} (h:same X C o x y) (k:same X C o y z):same X C o x z:=by
  simpa only [same,mul_assoc,mul_inv_cancel_left] using h.append k

def component (x:sites X o):Set (Artin E):={g|∃v:sites X o,v.val=g ∧ same X C o x v}

theorem conv_component {x:sites X o} {z w:Artin E} (hz:z∈component X C o x) (hw:w∈component X C o x)
    (v:Artin E) (bt:interval E z v w):v∈component X C o x:=by
  obtain ⟨z,rfl,z0⟩:=hz;obtain ⟨w,rfl,w0⟩:=hw
  let m:sites X o:=⟨v,metric_convex X o z.property w.property bt⟩
  let G:=cut X C
  let p:=proj X o x
  have inZ:x.val⁻¹*z.val∈sites G p:=⟨_,z0⟩
  have inW:x.val⁻¹*w.val∈sites G p:=⟨_,w0⟩
  have translated (j k:Artin E):dist E (x.val⁻¹*j) (x.val⁻¹*k)=dist E j k:=by
    change size E _=size E _;simp [mul_assoc]
  have inside:x.val⁻¹*v∈sites G p:=metric_convex G p inZ inW (by change dist E (x.val⁻¹*z.val) (x.val⁻¹*v)+dist E (x.val⁻¹*v) (x.val⁻¹*w.val)=dist E (x.val⁻¹*z.val) (x.val⁻¹*w.val);simpa only [translated,interval] using bt)
  obtain ⟨u,path⟩:=inside
  have q:= (reaches X o x).append (forget X C path)
  rw [mul_inv_cancel_left] at q
  have eq:proj X o m=u:=(actionHom X m.val).injective ((path_action X (reaches X o m)).trans (path_action X q).symm)
  refine ⟨m,rfl,?_⟩
  change Path G p (x.val⁻¹*v) (proj X o m);rw [eq];exact path

#print axioms conv_component
end
end WellNestedWordProblem.MalnormalSpecialQuotients.CutLocal
