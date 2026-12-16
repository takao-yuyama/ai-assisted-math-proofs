import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotChambers
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotParity

/-! The actual peripheral elevations in the double-dot cover are
fiber products. Their based groups are the intersections with the
ambient parity kernel, with no choice of a new generating alphabet. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Peripheral
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical Function
variable {L V:Type} {E:L→L→Prop} {X:Local E V} (Z:Peripheral X)

def image (u:Z.W×Mask X) : Sheets X:=(Z.vertex u.1,u.2)

def side (s:Bool) (a:L) (u v:Z.W×Mask X) : Prop :=
  step Z.Y s a u.1 v.1 ∧ marked X s a (image Z u) (image Z v)

theorem side_inverse (a:L) : side Z false a=swap (side Z true a) := by
  funext p q
  apply propext
  change (Z.Y.edge a q.1 p.1 ∧ marked X false a _ _) ↔ _
  rw [reverse_eq]
  rfl

theorem project_step (s:Bool) (a:L) {x y:Z.W} (e:step Z.Y s a x y) : step X s a (Z.vertex x) (Z.vertex y) := by
  cases s <;> exact Z.map_edge a e

theorem side_corners (s t:Bool) (a b:L) (comm:E a b) : Corners (side Z s a) (side Z t b) := by
  rintro x y z ⟨e,⟨xy,hy⟩⟩ ⟨f,⟨xz,hz⟩⟩
  obtain ⟨w,yw,zw⟩:=signed_corners Z.Y s t a b comm e f
  let yb:=project_step Z t b yw
  let za:=project_step Z s a zw
  let finish:=y.2+unit X (crossed X t b _ _ yb)
  refine ⟨(w,finish),⟨yw,yb,rfl⟩,⟨zw,za,?_⟩⟩
  change y.2+unit X (crossed X t b _ _ yb)=z.2+unit X (crossed X s a _ _ za)
  change y.2=x.2+unit X (crossed X s a (Z.vertex x.1) (Z.vertex y.1) xy) at hy
  change z.2=x.2+unit X (crossed X t b (Z.vertex x.1) (Z.vertex z.1) xz) at hz
  have left:crossed X s a (Z.vertex x.1) (Z.vertex y.1) xy=crossed X s a (Z.vertex z.1) (Z.vertex w) za:=
    parallel X s t a b (.inl comm) xy xz yb za
  have right:crossed X t b (Z.vertex x.1) (Z.vertex z.1) xz=crossed X t b (Z.vertex y.1) (Z.vertex w) yb:=
    parallel X t s b a (.inr comm) xz xy za yb
  rw [hy,hz,←left,←right,add_right_comm]

def elevation : Local E (Z.W×Mask X) where
  edge:=side Z true
  injective_edges a:=by
    constructor
    · intro x y z e f
      refine Prod.ext ((Z.Y.injective_edges a).next e.1 f.1) (congrArg (fun p:Sheets X=>p.2) (((cover X).injective_edges a).next e.2 f.2))
    · intro x y z e f
      refine Prod.ext ((Z.Y.injective_edges a).prev e.1 f.1) (congrArg (fun p:Sheets X=>p.2) (((cover X).injective_edges a).prev e.2 f.2))
  corners a b e:=by
    refine ⟨side_corners Z true true a b e,?_,?_,?_⟩
    · rw [←side_inverse]; exact side_corners Z false true a b e
    · rw [←side_inverse]; exact side_corners Z true false a b e
    · rw [←side_inverse,←side_inverse]; exact side_corners Z false false a b e

theorem ambient {x y:Z.W×Mask X} {g:Artin E} (p:Path (elevation Z) x g y) :
    Path (cover X) (image Z x) g (image Z y) := by
  induction p with
  | nil=>exact .nil _
  | plus a _ e ih=>exact ih.plus a e.2
  | minus a _ e ih=>exact ih.minus a e.2

theorem downstairs {x y:Z.W×Mask X} {g:Artin E} (p:Path (elevation Z) x g y) :
    Path Z.Y x.1 g y.1 := by
  induction p with
  | nil=>exact .nil _
  | plus a _ e ih=>exact ih.plus a e.1
  | minus a _ e ih=>exact ih.minus a e.1

theorem lift_path {x y:Z.W} {g:Artin E} (p:Path Z.Y x g y) (u:Mask X) :
    ∃v,Path (elevation Z) (x,u) g (y,v) := by
  induction p with
  | nil => exact ⟨u,.nil _⟩
  | plus a _ e ih =>
    obtain ⟨t,h⟩:=ih
    exact ⟨t+unit X (wall X a (Z.map_edge a e)),h.plus a ⟨e,Z.map_edge a e,rfl⟩⟩
  | minus a _ e ih =>
    obtain ⟨t,h⟩:=ih
    exact ⟨t+unit X (wall X a (Z.map_edge a e)),h.minus a ⟨e,Z.map_edge a e,(toggle_inverse X).mp rfl⟩⟩

theorem loops_eq [Finite L] [Finite V] (x:Z.W) (s:Mask X) :
    loops (elevation Z) (x,s)=loops Z.Y x⊓loops (cover X) (Z.vertex x,s) := by
  ext g
  constructor
  · intro h
    exact ⟨downstairs Z h,ambient Z h⟩
  · rintro ⟨red,black⟩
    obtain ⟨t,path⟩:=lift_path Z red s
    have same: image Z (x,t)=(Z.vertex x,s):=(actionHom (cover X) g).injective
      ((path_action (cover X) (ambient Z path)).trans (path_action (cover X) black).symm)
    have ts:t=s:=congrArg Prod.snd same
    subst t
    exact path

#print axioms loops_eq
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Peripheral

