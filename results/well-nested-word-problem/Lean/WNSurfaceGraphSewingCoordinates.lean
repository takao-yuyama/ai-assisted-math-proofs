import WNSurfaceGraphGaugeCoordinates
import WNSurfaceGraphNielsen
namespace WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceOrientation
variable {I E:Type} {X:I→Type} {L H:Type} [Group L] [Group H]

structure Datum (X:I→Type) (E:Type) where
  src : E→I
  dst : E→I
  front : ∀e,Word (X (src e))
  back : ∀e,Word (X (dst e))
  tree : Choice src dst

variable (D:Datum X E)
structure Values (vanish:E→Prop) (L:Type) [Group L] where
  vertex : (v:I)→X v→L
  seam : E→L
  gluing : ∀e,value (vertex (D.src e)) (D.front e)=seam e*(value (vertex (D.dst e)) (D.back e))⁻¹*(seam e)⁻¹
  trivial : ∀e,vanish e→seam e=1

variable {D} {vand:E→Prop}
@[ext] theorem Values.ext {a b:Values D vand L} (x:∀i j,a.vertex i j=b.vertex i j) (y:∀e,a.seam e=b.seam e) : a=b := by
  cases a; cases b; congr <;> funext i <;> first | exact y i | exact funext (x i)

def Values.post (d:Values D vand L) (f:L→*H) : Values D vand H where
  vertex i := f∘d.vertex i
  seam := f∘d.seam
  gluing e := by rw [val_map,val_map]; simpa using congrArg f (d.gluing e)
  trivial e h := by simp [d.trivial e h]

theorem conj_value (a:L) (f:Y→L) (w:Word Y) : value (fun i=>a*f i*a⁻¹) w=a*value f w*a⁻¹ :=
  val_map (MulAut.conj a).toMonoidHom f w

abbrev Full (D:Datum X E) (L:Type) [Group L] := Values D (fun _=>False) L
abbrev Based (D:Datum X E) (L:Type) [Group L] := Values D (inTree D.tree) L
abbrev Side (D:Datum X E) := {i:I // i≠D.tree.tree.root}

noncomputable def sectionAt (D:Datum X E) (p:Side D→L) (v:I) : L := by
  classical
  exact if h:v=D.tree.tree.root then 1 else p ⟨v,h⟩
theorem section_root (D:Datum X E) (p:Side D→L) : sectionAt D p D.tree.tree.root=1 := by simp [sectionAt]

noncomputable def norm (d:Full D L) : Based D L where
  vertex i j := gauge D.tree d.seam i*d.vertex i j*(gauge D.tree d.seam i)⁻¹
  seam e := reduced D.tree d.seam e
  gluing e := by rw [conj_value,conj_value,d.gluing]; unfold reduced; group
  trivial e h := spanning_one D.tree d.seam e h

noncomputable def full (b:Based D L) (p:Side D→L) : Full D L where
  vertex i j := (sectionAt D p i)⁻¹*b.vertex i j*sectionAt D p i
  seam e := (sectionAt D p (D.src e))⁻¹*b.seam e*sectionAt D p (D.dst e)
  gluing e := by
    have alt (v:I) := conj_value (sectionAt D p v)⁻¹ (b.vertex v)
    simp only [inv_inv] at alt
    rw [alt,alt,b.gluing]; group
  trivial _ h := h.elim

theorem full_gauge (b:Based D L) (p:Side D→L) (v:I) : gauge D.tree (full b p).seam v=sectionAt D p v := by
  apply uniquely _ _ _ (section_root _ _)
  intro e he
  change _*((sectionAt D p (D.src e))⁻¹*b.seam e*sectionAt D p (D.dst e))=_
  rw [b.trivial e he]; group

theorem norm_full (b:Based D L) (p:Side D→L) : norm (full b p)=b := by
  apply Values.ext
  · intro i j; change gauge _ _ i*(_*b.vertex i j*_)*(gauge _ _ i)⁻¹=_
    rw [full_gauge]; group
  · intro e; change gauge _ _ _*(_*b.seam e*_)*(gauge _ _ _)⁻¹=_
    rw [full_gauge,full_gauge]; group

theorem section_gauge (d:Full D L) (v:I) : sectionAt D (fun s:Side D=>gauge D.tree d.seam s.val) v=gauge D.tree d.seam v := by
  classical
  by_cases h:v=D.tree.tree.root
  · subst v; rw [section_root,gauge_root]
  · simp [sectionAt,h]

theorem full_norm (d:Full D L) : full (norm d) (fun s:Side D=>gauge D.tree d.seam s.val)=d := by
  apply Values.ext
  · intro i j; change (sectionAt _ _ _)⁻¹*(gauge _ _ i*_*(gauge _ _ i)⁻¹)*sectionAt _ _ _=_
    rw [section_gauge]; group
  · intro e; change (sectionAt _ _ _)⁻¹*(gauge _ _ _*_*(gauge _ _ _)⁻¹)*sectionAt _ _ _=_
    rw [section_gauge,section_gauge]; group

theorem norm_post (d:Full D L) (f:L→*H) : norm (d.post f)=(norm d).post f := by
  apply Values.ext
  · intro i j; change gauge _ (f∘d.seam) _*f _*(gauge _ (f∘d.seam) _)⁻¹=f (_*_*_)
    rw [gauge_map]; simp
  · intro e; change gauge _ (f∘d.seam) _*f _*(gauge _ (f∘d.seam) _)⁻¹=f (_*_*_)
    rw [gauge_map,gauge_map]; simp

#print axioms full_norm
end WellNestedWordProblem.SurfaceGraph.Sewing
