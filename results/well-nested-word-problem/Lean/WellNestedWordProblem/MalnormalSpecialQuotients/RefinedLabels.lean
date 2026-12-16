import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCarriers
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSubgraphs

/-! Refine the Salvetti labels to the actual hyperplanes of the
local graph. Opposite edges retain their new label in every
commuting square, so this is again a cubical local isometry. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Artin Function
variable {L V:Type} {E:L→L→Prop} (X:Local E V)

def color : Hyperplane X→L:=Quot.lift (fun p:Original X=>p.val.1) (fun _ _ h=>h.1)

def adj (h k:Hyperplane X):=E (color X h) (color X k)

def refineStep (s:Bool) (h:Hyperplane X) (x y:V) := ∃e:step X s (color X h) x y,crossed X s (color X h) x y e=h

theorem refines (a:L) {x y:V} (e:X.edge a x y) : refineStep X true (wall X a e) x y:=⟨e,rfl⟩

theorem flip_step (h:Hyperplane X):refineStep X false h=swap (refineStep X true h):=rfl

theorem refine_corners (s t:Bool) (h k:Hyperplane X) (comm:adj X h k) :
    Corners (refineStep X s h) (refineStep X t k):=by
  rintro x y z ⟨xy,e⟩ ⟨xz,f⟩
  obtain ⟨w,yw,zw⟩:=signed_corners X s t _ _ comm xy xz
  exact ⟨w,⟨yw,(parallel X t s _ _ (.inr comm) xz xy zw yw).symm.trans f⟩,
    ⟨zw,(parallel X s t _ _ (.inl comm) xy xz yw zw).symm.trans e⟩⟩

def refined : Local (adj X) V where
  edge := refineStep X true
  injective_edges h:=⟨fun e f=>(X.injective_edges _).next e.choose f.choose,
    fun e f=>(X.injective_edges _).prev e.choose f.choose⟩
  corners h k c:=⟨refine_corners X true true h k c,refine_corners X false true h k c,
    refine_corners X true false h k c,refine_corners X false false h k c⟩

def labelHom : Artin (adj X)→*Artin E:=reindex (color X) (fun _ _ h=>h)

@[simp] theorem labelHom_gen (h:Hyperplane X) : labelHom X (gen _ h)=gen E (color X h):=reindex_gen ..

theorem original_path {x y:V} {g:Artin (adj X)} (p:Path (refined X) x g y) : Path X x (labelHom X g) y:=by
  induction p with
  | nil => simpa using Path.nil _
  | plus a _ e ih=>simpa using ih.plus (color X a) e.choose
  | minus a _ e ih=>simpa using ih.minus (color X a) e.choose

theorem refined_path {x y:V} {g:Artin E} (p:Path X x g y) :
    ∃k:Artin (adj X),Path (refined X) x k y ∧ labelHom X k=g:=by
  induction p with
  | nil => exact ⟨1,.nil _,map_one _⟩
  | plus a _ e ih=>
    obtain ⟨k,q,h⟩:=ih
    exact ⟨_,q.plus _ (refines X a e),by rw [map_mul,h,labelHom_gen]; rfl⟩
  | minus a _ e ih=>
    obtain ⟨k,q,h⟩:=ih
    exact ⟨_,q.minus _ (refines X a e),by rw [map_mul,h,map_inv,labelHom_gen]; rfl⟩

#print axioms refined_path
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

