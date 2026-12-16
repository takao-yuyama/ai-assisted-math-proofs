import WNSurfaceGraphQuadraticCuts
import WNSurfaceGraphPolygonSurgery
namespace WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.SurfaceOrientation
variable {I G H:Type} [Group G] [Group H]

def signed (b:Bool) (x:G) := if b then x else x⁻¹
theorem signed_twice (b:Bool) (x:G) : signed b (signed b x)=x := by cases b <;> simp [signed]
theorem signed_flip (b:Bool) (x:G) : signed (!b) x=(signed b x)⁻¹ := by cases b <;> simp [signed]
theorem signed_map (k:G→*H) (b:Bool) (x:G) : signed b (k x)=k (signed b x) := by cases b <;> simp [signed]
def lit (f:I→G) (x:Lit I) := signed x.2 (f x.1)
def value (f:I→G) (w:Word I) := (w.map (lit f)).prod
@[simp] theorem lit_flip (f:I→G) (x:Lit I) : lit f (flip x)=(lit f x)⁻¹ := signed_flip ..
@[simp] theorem val_nil (f:I→G) : value f []=1 := rfl
@[simp] theorem val_cons (f:I→G) (a:Lit I) (w:Word I) : value f (a::w)=lit f a*value f w := rfl
@[simp] theorem val_append (f:I→G) (u v:Word I) : value f (u++v)=value f u*value f v := by simp [value]
theorem val_map (k:G→*H) (f:I→G) (w:Word I) : value (k∘f) w=k (value f w) := by
  induction w with | nil => simp | cons a w ih => simp [lit,ih,signed_map]
theorem val_eq {f j:I→G} (w:Word I) (e:∀i,uses w i→f i=j i) : value f w=value j w := by
  unfold value; congr 1
  apply List.map_congr_left; intro x hx
  exact congrArg (signed x.2) (e _ (uses_mem hx))

structure Nielsen (I:Type) where
  sub : ∀{G:Type} [Group G],(I→G) ≃ (I→G)
  natural : ∀{G H:Type} [Group G] [Group H] (k:G→*H) (f:I→G),sub (k∘f)=k∘sub f

def Nielsen.refl (I:Type) : Nielsen I := ⟨Equiv.refl _,fun _ _=>rfl⟩
def Nielsen.thenDo (x y:Nielsen I) : Nielsen I :=
  ⟨x.sub.trans y.sub,fun k f=>by change y.sub (x.sub (k∘f))=k∘y.sub (x.sub f); rw [x.natural,y.natural]⟩

def Fixed (t:Nielsen I) (w:Word I) := ∀{G:Type} [Group G] (f:I→G) i,¬uses w i→t.sub f i=f i

abbrev Pairs (I:Type) := List (I×I)
def keys (p:Pairs I) := p.flatMap (fun q=>[q.1,q.2])
def handles (p:Pairs I) (f:I→G) := clashes (p.map (fun s=>(f s.1,f s.2)))
@[simp] theorem hnil (f:I→G) : handles [] f=1 := rfl
@[simp] theorem hcons (a:I×I) (p:Pairs I) (f:I→G) : handles (a::p) f=cross (f a.1) (f a.2)*handles p f := rfl
@[simp] theorem happ (p q:Pairs I) (f:I→G) : handles (p++q) f=handles p f*handles q f := by simp [handles,clashes]
theorem handles_eq (p:Pairs I) {f j:I→G} (e:∀i∈keys p,f i=j i) : handles p f=handles p j := by
  unfold handles; congr 1; apply List.map_congr_left; intro s hs
  exact Prod.ext (e _ (List.mem_flatMap.mpr ⟨s,hs,by simp⟩)) (e _ (List.mem_flatMap.mpr ⟨s,hs,by simp⟩))

theorem handles_conj (p:Pairs I) (f:I→G) (z:G) : handles p (fun i=>conj z (f i))=conj z (handles p f) := by
  induction p with
  | nil => simp [conj]
  | cons s w ih => rw [hcons,hcons,ih]; unfold conj cross; group

structure Normal (w:Word I) where
  pairs : Pairs I
  simple : (keys pairs).Nodup
  occurs : ∀i∈keys pairs,uses w i
  change : Nielsen I
  outside : Fixed change w
  correct : ∀{G:Type} [Group G] (f:I→G),value f w=handles pairs (change.sub f)
end WellNestedWordProblem.SurfaceGraph.Polygon
