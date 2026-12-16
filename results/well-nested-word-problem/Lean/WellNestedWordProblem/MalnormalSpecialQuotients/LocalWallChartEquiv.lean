import WellNestedWordProblem.MalnormalSpecialQuotients.RefinedLabels

/-! Reindexing local colour and vertex sets transports the actual
hyperplanes and their refined edge relations. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section

variable {L M U V : Type} {E : L→L→Prop} {F : M→M→Prop}
variable (X : Local E U) (Y : Local F V)

def originalEdgeMap (a : L→M) (f : U→V)
    (edges : ∀ l u v, X.edge l u v → Y.edge (a l) (f u) (f v)) (p : Original X) :
    Original Y := ⟨(a p.val.1,f p.val.2.1,f p.val.2.2),edges _ _ _ p.property⟩

theorem opposite_original_edge_map (a : L→M) (f : U→V)
    (comm : ∀ k l, E k l → F (a k) (a l))
    (edges : ∀ l u v, X.edge l u v → Y.edge (a l) (f u) (f v)) (p q : Original X)
    (side : opposite X p q) :
    opposite Y (originalEdgeMap X Y a f edges p) (originalEdgeMap X Y a f edges q) := by
  obtain ⟨eq,l,meet,h⟩ := side
  refine ⟨congrArg a eq,a l,meet.imp (comm _ _) (comm _ _),?_⟩
  rcases h with ⟨left,right⟩ | ⟨left,right⟩
  · exact .inl ⟨edges _ _ _ left,edges _ _ _ right⟩
  · exact .inr ⟨edges _ _ _ left,edges _ _ _ right⟩

variable (a : L≃M) (f : U≃V) (comm : ∀ k l, E k l ↔ F (a k) (a l))
variable (edges : ∀ l u v, X.edge l u v ↔ Y.edge (a l) (f u) (f v))

include edges in
private theorem edge_map_reverse (l : M) (u v : V) (p : Y.edge l u v) : X.edge (a.symm l) (f.symm u) (f.symm v) :=
  (edges _ _ _).mpr (by simpa only [a.apply_symm_apply,f.apply_symm_apply] using p)

include comm in
private theorem comm_reverse (k l : M) (h : F k l) : E (a.symm k) (a.symm l) :=
  (comm _ _).mpr (by simpa only [a.apply_symm_apply] using h)

include comm edges in
def hyperplaneChartEquiv : Hyperplane X≃Hyperplane Y where
  toFun := Quot.map (originalEdgeMap X Y a f (fun l u v => (edges l u v).mp))
    (opposite_original_edge_map X Y a f (fun k l => (comm k l).mp) _)
  invFun := Quot.map (originalEdgeMap Y X a.symm f.symm (edge_map_reverse X Y a f edges))
    (opposite_original_edge_map Y X a.symm f.symm (comm_reverse a comm) _)
  left_inv h := by
    induction h using Quot.inductionOn with
    | _ p =>
      apply congrArg (Quot.mk (opposite X))
      apply Subtype.ext
      simp only [originalEdgeMap,a.symm_apply_apply,f.symm_apply_apply]
  right_inv h := by
    induction h using Quot.inductionOn with
    | _ p =>
      apply congrArg (Quot.mk (opposite Y))
      apply Subtype.ext
      simp only [originalEdgeMap,a.apply_symm_apply,f.apply_symm_apply]

@[simp] theorem hyperplane_chart_color (h : Hyperplane X) :
    color Y (hyperplaneChartEquiv X Y a f comm edges h)=a (color X h) := by
  induction h using Quot.inductionOn
  rfl

@[simp] theorem hyperplane_chart_of_edge (l : L) {u v : U} (e : X.edge l u v) :
    hyperplaneChartEquiv X Y a f comm edges (wall X l e)=wall Y (a l) ((edges l u v).mp e) := rfl

theorem hyperplane_chart_adjacency (h k : Hyperplane X) :
    adj X h k↔adj Y (hyperplaneChartEquiv X Y a f comm edges h) (hyperplaneChartEquiv X Y a f comm edges k) := by
  simpa only [adj,hyperplane_chart_color] using comm (color X h) (color X k)

theorem hyperplane_chart_refined_edges (h : Hyperplane X) (u v : U) :
    (refined X).edge h u v ↔ (refined Y).edge (hyperplaneChartEquiv X Y a f comm edges h) (f u) (f v) := by
  let m := hyperplaneChartEquiv X Y a f comm edges
  change (∃ e : X.edge (color X h) u v, wall X (color X h) e=h) ↔
    (∃ e : Y.edge (color Y (m h)) (f u) (f v), wall Y (color Y (m h)) e=m h)
  rw [show color Y (m h)=a (color X h) from hyperplane_chart_color X Y a f comm edges h]
  constructor
  · rintro ⟨e,read⟩
    exact ⟨(edges _ _ _).mp e,(hyperplane_chart_of_edge X Y a f comm edges _ e).symm.trans (congrArg m read)⟩
  · rintro ⟨e,read⟩
    let e' := (edges _ _ _).mpr e
    refine ⟨e',m.injective ?_⟩
    exact (hyperplane_chart_of_edge X Y a f comm edges _ e').trans read

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.hyperplane_chart_refined_edges
