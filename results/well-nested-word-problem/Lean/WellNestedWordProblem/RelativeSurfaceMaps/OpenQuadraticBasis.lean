import WellNestedWordProblem.RelativeSurfaceMaps.QuadraticPivot
import WNSurfaceGraphMultiIsolated

namespace WellNestedWordProblem.SurfaceGraph.Polygon.Open
open WellNestedWordProblem.SurfaceOrientation WellNestedWordProblem.SurfaceMCFG Cayley
variable {X Y J:Type}
structure Basis (F:Rows X) (R:J→Word X) (labels:List J) where
  Y:Type
  [finite:Fintype Y]
  chart:MultiGroup F≃*FreeGroup Y
  rim:J→Word Y
  quadratic:Quadratic (labels.map rim).flatten
  correct:∀j,chart (value (gen F) (R j))=value FreeGroup.of (rim j)
  bound:Nat.card X≤Nat.card Y+F.length
attribute [instance] Basis.finite

def Excludes (G:Type) [Group G]:Prop:=∀g,0<g→∀f:SurfaceMCFG.Cayley.Vertex g→*G,¬Function.Injective f

theorem excludes_equiv {G H:Type} [Group G] [Group H] (e:G≃*H) (h:Excludes G):Excludes H:=
  fun g pos f inj=>h g pos (e.symm.toMonoidHom.comp f) (e.symm.injective.comp inj)

theorem same_gen (F N:Rows X) (h:∀{L:Type} [Group L] (a:X→L),Fits F a↔Fits N a):
    (samePresentation F N h)∘gen F=gen N:=multi_gen F (gen N) ((h _).mpr (gen_fits N))

theorem same_values (F N:Rows X) (h:∀{L:Type} [Group L] (a:X→L),Fits F a↔Fits N a) (w:Word X):
    samePresentation F N h (value (gen F) w)=value (gen N) w:=by
  change (samePresentation F N h).toMonoidHom (value _ _) = _
  rw [←val_map (samePresentation F N h).toMonoidHom]
  exact congrArg (fun f:X→MultiGroup N=>value f w) (same_gen F N h)

theorem other_card [Fintype X] (a:X):Nat.card X=Nat.card (Other a)+1:=by
  classical
  have eq:=Nat.card_congr (Equiv.sumCompl (fun x:X=>x=a))
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α:={x:X // x=a}),Fintype.card_subtype_eq] at eq
  change 1+Nat.card (Other a)=Nat.card X at eq
  omega

private theorem basis_aux (n:ℕ):∀{X:Type} [Fintype X] (F:Rows X) (R:J→Word X) (labels:List J),
    F.length≤n→Quadratic (F.flatten++(labels.map R).flatten)→Excludes (MultiGroup F)→Nonempty (Basis F R labels):=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    intro X inst F R labels size quad no
    cases F with
    | nil=>
      refine ⟨⟨X,(emptyFree X).symm,R,by simpa using quad,?_,by simp⟩⟩
      intro j
      change (emptyFree X).symm.toMonoidHom (value _ _) = _
      rw [←val_map (emptyFree X).symm.toMonoidHom]
      have e:(emptyFree X).symm∘gen ([]:Rows X)=FreeGroup.of:=multi_gen [] FreeGroup.of (fun _ h=>by simp at h)
      exact congrArg (fun f:X→FreeGroup X=>value f (R j)) e
    | cons w F=>
      let tail:=F.flatten++(labels.map R).flatten
      have q:Quadratic (w++tail):=by simpa [tail,List.append_assoc] using quad
      have smaller:F.length<n:=by simpa only [List.length_cons] using Nat.lt_of_lt_of_le (Nat.lt_succ_self _) size
      by_cases touch:∃s∈w,flip s∈tail
      · obtain ⟨a,used,dual⟩:=touch
        obtain ⟨l,r,rfl⟩:=List.append_of_mem used
        let u:=r++l
        have perm:((l++a::r)++tail).Perm ((a::u)++tail):=
          (List.perm_append_comm (l₁:=l) (l₂:=a::r)).append (List.Perm.refl _)
        obtain ⟨fresh,reduced⟩:=crossing a u tail (q.perm perm) dual
        let pr:=((l++a::r)::F)
        let nr:=newRows a u F
        let next:=substWord a u∘R
        have rotate:∀{L:Type} [Group L] (f:X→L),Fits pr f↔Fits ((a::u)::F) f:=by
          intro L _ f; simp only [pr,fits_cons,rotation,u]
        let e:MultiGroup pr≃*MultiGroup nr:=(samePresentation pr _ rotate).trans (eliminate a u fresh F)
        have nextQuad:Quadratic (nr.flatten++(labels.map next).flatten):=by
          have compose:labels.map next=(labels.map R).map (substWord a u):=List.map_map.symm
          rw [compose]
          change Quadratic ((newRows a u F).flatten++((labels.map R).map (substWord a u)).flatten)
          rw [subst_rows,show ((labels.map R).map (substWord a u)).flatten=substWord a u (labels.map R).flatten from subst_rows ..,←subst_append]
          exact reduced
        have len:nr.length=F.length:=List.length_map _
        classical
        obtain ⟨v⟩:=ih F.length smaller nr next labels (le_of_eq len) nextQuad (excludes_equiv e no)
        refine ⟨⟨v.Y,e.trans v.chart,v.rim,v.quadratic,?_,?_⟩⟩
        · intro j
          change v.chart (eliminate a u fresh F (samePresentation pr _ rotate (value (gen pr) (R j))))=_
          rw [same_values,reads_eliminate];exact v.correct j
        · have b:=v.bound;rw [len] at b
          have c:=other_card a.1
          simp only [List.length_cons];omega
      · obtain ⟨qw,qt,apart⟩:=isolated q touch
        have rest:∀r∈F,∀a∈r,¬uses w a.1:=by
          intro r hr a ha used
          exact apart _ used (uses_mem (s:=a) (List.mem_append_left _ (List.mem_flatten.mpr ⟨r,hr,ha⟩)))
        by_cases trivial:value FreeGroup.of w=1
        · have same:∀{L:Type} [Group L] (f:X→L),Fits (w::F) f↔Fits F f:=by
            intro L _ f;rw [fits_cons];simp [erased w trivial f]
          let e:=samePresentation (w::F) F same
          obtain ⟨v⟩:=ih F.length smaller F R labels le_rfl qt (excludes_equiv e no)
          refine ⟨⟨v.Y,e.trans v.chart,v.rim,v.quadratic,?_,?_⟩⟩
          · intro j
            change v.chart (samePresentation _ _ same (value _ _))=_
            rw [same_values];exact v.correct j
          · have h:=v.bound;simp only [List.length_cons];omega
        · obtain ⟨g,positive,f,inj⟩:=isolated_subgroup w F qw trivial rest
          exact (no g positive f inj).elim

/-- For a quadratic system of filled polygons and marked boundary words,
exclude closed surface subgroups in the actual presentation. Every
marked value then has a simultaneous quadratic spelling in a free basis.
Its rank is at least the number of generators minus the number of
filled polygons. -/
theorem open_basis [Fintype X] (F:Rows X) (R:J→Word X) (labels:List J)
    (quad:Quadratic (F.flatten++(labels.map R).flatten)) (no:Excludes (MultiGroup F)):
    Nonempty (Basis F R labels):=basis_aux F.length F R labels le_rfl quad no

#print axioms open_basis
end WellNestedWordProblem.SurfaceGraph.Polygon.Open
