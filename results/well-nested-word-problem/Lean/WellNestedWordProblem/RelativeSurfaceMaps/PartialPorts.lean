import WNSurfaceGraphBoundarySystem
import WellNestedWordProblem.RelativeSurfaceMaps.OpenDevelopment
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Partial
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.BassSerre MullerSchupp.GroupTree
variable {I E K:Type} {X J:I→Type} (p:(E×Bool)⊕K≃(i:I)×J i)
def used (i:I):Type:={j:J i // ∃s:E×Bool,p (.inl s)=⟨i,j⟩}
def include_ (q:(i:I)×used p i):(i:I)×J i:=⟨q.1,q.2.val⟩
def feed (s:E×Bool):(i:I)×used p i:=⟨(p (.inl s)).1,(p (.inl s)).2,s,rfl⟩
theorem feed_all:Function.Bijective (feed p):=by
  constructor
  · intro a b eq
    exact Sum.inl.inj (p.injective (congrArg (include_ p) eq))
  · rintro ⟨i,j,s,hs⟩
    have faithful:Function.Injective (include_ p):=by
      rintro ⟨i,x⟩ ⟨k,y⟩ eq
      obtain rfl:i=k:=congrArg Sigma.fst eq
      exact congrArg (Sigma.mk i) (Subtype.ext (eq_of_heq (Sigma.mk.inj eq).2))
    exact ⟨s,faithful hs⟩
noncomputable def wired:E×Bool≃(i:I)×used p i:=Equiv.ofBijective (feed p) (feed_all p)
theorem wire_name (s:E×Bool):include_ p (wired p s)=p (.inl s):=rfl

theorem unused_ (k:K): ¬∃s:E×Bool,p (.inl s)=p (.inr k):=by rintro ⟨s,eq⟩;cases p.injective eq
def activeWords (W:∀i,J i→Word (X i)) (i:I) (j:used p i):Word (X i):=W i j.val

variable (W:∀i,J i→Word (X i)) (T:Choice (source (wired p)) (target (wired p)))
noncomputable abbrev shape:=glued (activeWords p W) (wired p) T
abbrev RimAt (k:K):= (p (.inr k)).1

theorem spells (s:E×Bool):sides (shape p W T) s=bundled W (p (.inl s)):=by
  obtain ⟨e,b⟩:=s;cases b <;> rfl

noncomputable def name (i:I) (q:Midpoints.Socket (shape p W T) (.inl i)):J i:=
  (Midpoints.boundary (activeWords p W) (wired p) T q.2).val

theorem used_name (i:I) (q:Midpoints.Socket (shape p W T) (.inl i)):
    ∃s:E×Bool,p (.inl s)=⟨i,name p W T i q⟩:=
  (Midpoints.boundary (activeWords p W) (wired p) T q.2).property

theorem unique_name (i:I) (q s:Midpoints.Socket (shape p W T) (.inl i))
    (same:name p W T i q=name p W T i s):q=s:=
  Midpoints.boundary_unique (activeWords p W) (wired p) T i q s (Subtype.ext same)

theorem name_rim (i:I) (q:Midpoints.Socket (shape p W T) (.inl i)):
    Midpoints.localRim (shape p W T) q.snd=value FreeGroup.of (W i (name p W T i q)):=
  Midpoints.glued_rim (activeWords p W) (wired p) T i q

#print axioms unique_name
end WellNestedWordProblem.SurfaceGraph.Sewing.Partial
