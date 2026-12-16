import WNSurfaceGraphNielsen
namespace WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.SurfaceOrientation
variable {I G H:Type} [Group G] [Group H] [DecidableEq I]
def put (a b:I) (f:I→G) (p:G×G) (i:I) := if i=a then p.1 else if i=b then p.2 else f i
@[simp] theorem put_a (a b:I) (f:I→G) (p:G×G) : put a b f p a=p.1 := by simp [put]
@[simp] theorem put_b (a b:I) (h:a≠b) (f:I→G) (p:G×G) : put a b f p b=p.2 := by simp [put,h.symm]
theorem put_other {a b i:I} (ha:i≠a) (hb:i≠b) (f:I→G) (p:G×G) : put a b f p i=f i := by simp [put,ha,hb]
theorem put_put (a b:I) (f:I→G) (p q:G×G) : put a b (put a b f p) q=put a b f q := by
  funext i; by_cases h:i=a <;> by_cases k:i=b <;> simp_all [put]
theorem put_self (a b:I) (f:I→G) : put a b f (f a,f b)=f := by
  funext i; by_cases h:i=a <;> by_cases k:i=b <;> simp_all [put]
theorem map_put (a b:I) (k:G→*H) (f:I→G) (p:G×G) :
    put a b (k∘f) (pairMap k p)=k∘put a b f p := by
  funext i; by_cases h:i=a <;> by_cases t:i=b <;> simp_all [put,pairMap]

def liftTwo (a b:I) (h:a≠b) (e:(I→G)→(G×G)≃(G×G)) (untouched:∀f p,e (put a b f p)=e f) : (I→G)≃(I→G) where
  toFun f := put a b f (e f (f a,f b))
  invFun f := put a b f ((e f).symm (f a,f b))
  left_inv f := by dsimp only; rw [untouched,put_a,put_b a b h,Prod.mk.eta,Equiv.symm_apply_apply,put_put,put_self]
  right_inv f := by dsimp only; rw [untouched,put_a,put_b a b h,Prod.mk.eta,Equiv.apply_symm_apply,put_put,put_self]

def signedEquiv (b:Bool) : G≃G := ⟨signed b,signed b,signed_twice b,signed_twice b⟩
def pairOperation (a b:Lit I) (L M N:Word I) (f:I→G) :=
  ((signedEquiv a.2).prodCongr (signedEquiv b.2)).trans (handleChange (value f L) (value f M) (value f N))

theorem put_word (a b:I) (w:Word I) (ha:¬uses w a) (hb:¬uses w b) (f:I→G) (p:G×G) :
    value (put a b f p) w=value f w :=
  val_eq w (fun i use=>put_other (a:=a) (b:=b) (i:=i) (fun e=>ha (e ▸ use)) (fun e=>hb (e ▸ use)) _ _)

noncomputable def crossingChange (a b:Lit I) (L M N P:Word I) (ne:a.1≠b.1)
    (ha:¬uses (N++M++L++P) a.1) (hb:¬uses (N++M++L++P) b.1) : Nielsen I where
  sub := liftTwo a.1 b.1 ne (pairOperation a b L M N) (by
    intro f p
    simp only [uses_append,not_or] at ha hb
    unfold pairOperation
    rw [put_word _ _ L ha.1.2 hb.1.2,put_word _ _ M ha.1.1.2 hb.1.1.2,put_word _ _ N ha.1.1.1 hb.1.1.1])
  natural k f := by
    change put a.1 b.1 (k∘f) (handleChange _ _ _ (signed a.2 _,signed b.2 _))=_
    rw [val_map,val_map,val_map]
    change put a.1 b.1 (k∘f) (handleChange _ _ _ (signed a.2 (k (f a.1)),signed b.2 (k (f b.1))))=_
    rw [signed_map,signed_map]
    let r := (lit f a,lit f b)
    change put a.1 b.1 _ (handleChange _ _ _ (pairMap k r))=k∘put a.1 b.1 f (handleChange (value f L) (value f M) (value f N) r)
    rw [←natural,map_put]

theorem crossing_correct (a b:Lit I) (L M N P:Word I) (ne:a.1≠b.1)
    (ha:¬uses (N++M++L++P) a.1) (hb:¬uses (N++M++L++P) b.1) (f:I→G) :
    let C:=crossingChange a b L M N P ne ha hb
    value f (a::(L++b::(M++flip a::(N++flip b::P))))=
      cross (C.sub f a.1) (C.sub f b.1)*value f (N++M++L++P) := by
  dsimp only
  change _=cross (put a.1 b.1 f _ a.1) (put a.1 b.1 f _ b.1)*_
  rw [put_a,put_b _ _ ne]
  simp only [val_cons,val_append,lit_flip]
  have id := crossing (value f L) (value f M) (value f N) (value f P) (lit f a) (lit f b)
  simp only [between,mul_assoc] at id ⊢
  exact id

end WellNestedWordProblem.SurfaceGraph.Polygon
