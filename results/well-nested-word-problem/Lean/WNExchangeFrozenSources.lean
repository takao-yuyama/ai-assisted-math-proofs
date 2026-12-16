import WNExchangeFourSwitches
import WNExchangeSourceMap
import WNExchangeSignedStep

/-! Freeze all column and node data outside the chosen node, along with the
base copy of the chosen column. On that fiber, the original coefficient law
and the four independent auxiliary coordinates keep exactly their laws. -/
namespace WellNestedWordProblem.Exchange.FrozenSources
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.SliceProbability WellNestedWordProblem.Exchange.FourSwitches WellNestedWordProblem.Exchange.RunData
open WellNestedWordProblem.Exchange.ChainRadius WellNestedWordProblem.Exchange.Radius WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Runs WellNestedWordProblem.Exchange.RunsMap
open WellNestedWordProblem.Exchange.RenderedFamily WellNestedWordProblem.Exchange.FieldModel WellNestedWordProblem.Exchange.RoleLaw WellNestedWordProblem.Exchange.DonorModel WellNestedWordProblem.Exchange.GrammarStep
open WellNestedWordProblem.Exchange.ColumnProduct WellNestedWordProblem.Exchange.PaddedModel WellNestedWordProblem.Exchange.MiddleCoefficients WellNestedWordProblem.Exchange.NormalizedReduction
variable {H K B X Y G T : Type} [Group G] [Fintype H] [Fintype K] [Fintype B] [Fintype X] [Fintype Y]

def embed (k : K) (b : B) (t : Four H X Y) : WellNestedWordProblem.Exchange.StageReduction.Outside (H×K) B (X×Y) :=
  ((t.1,k),b,t.2)

def hom (k : K) (b : B) : (WellNestedWordProblem.Exchange.StageReduction.Outside (H×K) B (X×Y)→G) →* (Four H X Y→G) where
  toFun f := f ∘ embed k b
  map_one' := rfl
  map_mul' _ _ := rfl

omit [Group G] in
theorem from_fibers (h : Law H) (k : Law K) (b : Law B) (p : Law X) (q : Law Y) (η : ℝ)
    (f : WellNestedWordProblem.Exchange.StageReduction.Outside (H×K) B (X×Y)→G)
    (bound : ∀a z,Atom (WellNestedWordProblem.Exchange.FourSwitches.law h p q) η (f ∘ embed a z)) :
    Atom (WellNestedWordProblem.Exchange.StageReduction.law (h.prod k) b (p.prod q)) η f := by
  classical
  intro y
  let F (i : H) (j : K) (z : B) := chance ((p.prod q).prod (p.prod q)) (fun uv => f ((i,j),z,uv)=y)
  change chance ((h.prod k).prod (b.prod ((p.prod q).prod (p.prod q)))) _≤η
  rw [WellNestedWordProblem.Exchange.StageBase.prod_chance,avg_prod]
  change h.avg (fun i => k.avg (fun j => chance (b.prod ((p.prod q).prod (p.prod q))) (fun a => f ((i,j),a)=y)))≤η
  have outer (i : H) (j : K) : chance (b.prod ((p.prod q).prod (p.prod q))) (fun a => f ((i,j),a)=y)=b.avg (F i j) :=
    WellNestedWordProblem.Exchange.StageBase.prod_chance .. 
  simp only [outer]
  change h.avg (fun i => k.avg (fun j => b.avg (F i j)))≤η
  rw [WellNestedWordProblem.Exchange.PairLaw.avg_swap h k]
  apply chance_bound; intro j
  rw [WellNestedWordProblem.Exchange.PairLaw.avg_swap h b]
  apply chance_bound; intro z
  have t := bound j z y
  change chance (h.prod ((p.prod q).prod (p.prod q))) _≤η at t
  rw [WellNestedWordProblem.Exchange.StageBase.prod_chance] at t
  exact t

variable {d : Nat} {sg : Fin d→Bool} {g : Grid d sg}
abbrev K₀ (g : Grid d sg) (X : Type) (c : Col g) (j : Node g) :=
  ({k : Col g // k≠c}→X)×({k : Node g // k≠j}→X×X)

theorem bound {e : T→G} (mark : T) (d2 : 2≤d) (n r : Nat) (f Z : R g→X→G) (bs : R g→X)
    (cf₀ : H→G) (cf : H→Fin d→G) (h : Law H) (p : R g→Law X)
    (c : Col g) (j : Node g) (s : Slice c) (J : Finset (Fin d)) :
    let V₀ := values f Z bs cf₀ cf
    let M := model V₀ e mark r
    let O := W g H X (X×X) c j
    let law₀ := WellNestedWordProblem.Exchange.StageReduction.law (frozenLaw h (columns p) (WellNestedWordProblem.Exchange.RoleLaw.nodes p) c j) (columns p c) (WellNestedWordProblem.Exchange.RoleLaw.nodes p j)
    ∀ (pre : List (Letter (O→G))) (a : Pick (O→G)) (ps : List (Pick (O→G))),
    flatten ⟨pre,a::ps⟩=WellNestedWordProblem.Exchange.GrammarStep.jobs M c j J →
    ∀ δ η : ℝ,δ≤η →
    (∀z∈WellNestedWordProblem.Exchange.OriginalSwitches.original (WellNestedWordProblem.Exchange.AtNormalForm.originalSlots cf₀ cf sg),Atom h δ z.2) →
    Bounded V₀ e r → (g.m+1)*r≤n →
    Oracle e h (p (.inl j)) (Z (.inl j)) d ((5*d+4)*(n+n)) δ η →
    Oracle e h (p (.inr (.inr j))) (Z (.inr (.inr j))) d ((5*d+4)*(n+n)) δ η →
    ∀w∈sources (base M c) (u M j) (v M j) (u' M j) (v' M j) pre a ps,
      Atom law₀ η (conjugate (rmul M s) w) ∧ Atom law₀ η (conjugate (lmul M s)⁻¹ w) := by
  classical
  intro V₀ M O law₀ pre a ps shape δ η order old bd rn ou ov
  let src := WellNestedWordProblem.Exchange.CornerNode.jobs (fun i z => V₀.coeff z i) sg J
  let lift := pull (G:=G) (fun t : O => t.1.1 : O→H)
  have form : flatten ⟨pre,a::ps⟩=src.map (job lift) := shape.trans (by
    dsimp only [src,WellNestedWordProblem.Exchange.GrammarStep.jobs]
    rw [←jobs_map]
    congr 1)
  obtain ⟨P,A,As,sh,rfl,rfl,rfl⟩ := descends lift src pre a ps form
  let full := WellNestedWordProblem.Exchange.AtNormalForm.remaining (x₀ f bs) cf₀ cf sg
  have full_eq : WellNestedWordProblem.Exchange.OriginalSwitches.letters (flatten ⟨P,A::As⟩)=full := by
    rw [sh]; exact WellNestedWordProblem.Exchange.AtNormalForm.field_letters f Z bs cf₀ cf J
  have rg : r≤n := by rw [Nat.add_mul] at rn; omega
  have sizes (z : Letter (H→G)) (hz : z∈full) : Uniform e n z.1 := by
    dsimp only [full] at hz
    rw [←WellNestedWordProblem.Exchange.AtNormalForm.literal] at hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact fun t => (bd.coeff t i).mono rg
  obtain ⟨ini,gaps⟩ := cut (d:=d) P A As full full_eq (by simp [full,WellNestedWordProblem.Exchange.AtNormalForm.remaining,WellNestedWordProblem.Exchange.IndexedCoefficients.size])
    sizes (WellNestedWordProblem.Exchange.AtNormalForm.switch_atoms h δ _ _ _ old)
  intro w hw
  have each (k : K₀ g X c j) (b : X) :
      let F := hom (G:=G) (H:=H) (X:=X) (Y:=X) k b
      Atom (WellNestedWordProblem.Exchange.FourSwitches.law h (p (.inl j)) (p (.inr (.inr j)))) η (F w) := by
    intro F
    let row := WellNestedWordProblem.Exchange.GrammarCorners.product (WellNestedWordProblem.Exchange.FieldModel.row M (WellNestedWordProblem.Exchange.FieldRectangle.put c k.1 b))
    have R : Radius e n row := by
      have z := WellNestedWordProblem.Exchange.Radius.product (List.finRange g.m) (WellNestedWordProblem.Exchange.FieldModel.row M (WellNestedWordProblem.Exchange.FieldRectangle.put c k.1 b))
        (fun _ => r) (fun i _ => bd.change i _)
      simp only [List.map_const',List.sum_replicate_nat,List.length_finRange] at z
      exact z.mono ((Nat.mul_le_mul_right r (Nat.le_succ _)).trans rn)
    have U (x) : Radius e n (Z (.inl j) x) := ((bd.aux j (x,x)).1).mono rg
    have V (x) : Radius e n (Z (.inr (.inr j)) x) := ((bd.aux j (x,x)).2).mono rg
    have mem := List.mem_map_of_mem (f:=⇑F) hw
    rw [WellNestedWordProblem.Exchange.SourceMap.sources_map] at mem
    have shapes (qs : List (Letter (H→G))) : (qs.map (letter lift)).map (letter F)=qs.map (letter (pull Prod.fst)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro z _
      exact Prod.ext (funext (fun _ => rfl)) rfl
    have pa (z : Pick (H→G)) : pick F (pick lift z)=pick (pull Prod.fst) z := by
      exact Prod.ext rfl (shapes z.2)
    simp only [shapes,pa,List.map_map,Function.comp_def] at mem
    exact all_sources e h (p (.inl j)) (p (.inr (.inr j))) (Z (.inl j)) (Z (.inr (.inr j))) row d n d2 δ η order
      P A As ini gaps R U V ou ov (F w) mem
  constructor <;> apply from_fibers <;> intro k b
  · exact fixed_conjugate _ η ((s.after_.map (frozen c M.change k.1)).prod) (each k b)
  · exact fixed_conjugate _ η ((s.before.map (frozen c M.change k.1)).prod)⁻¹ (each k b)

#print axioms bound
end WellNestedWordProblem.Exchange.FrozenSources
