import WNQuotientCensusLaw
import WNQuotientHybridSound
import WNQuotientHeavyRecord
import WNQuotientPolynomialFactor

/-! The independent successful-row experiment yields the fixed-grid
exchange inequality for the almost-action quotient. The same record
controls every pair of samples in the heavy projected event. -/
namespace WellNestedWordProblem.Quotient.FixedGrid
open WellNestedMCFG WellNestedWordProblem.Quotient.TaggedGrammar WellNestedWordProblem.Quotient.RepeatedRows WellNestedWordProblem.Quotient.ChartCount
  WellNestedWordProblem.Quotient.GridScale WellNestedWordProblem.Quotient.RowCensus WellNestedWordProblem.Quotient.RowOverlay WellNestedWordProblem.Quotient.PhysicalOverlay
  WellNestedWordProblem.Quotient.GoodAddresses WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionPartition
  WellNestedWordProblem.Quotient.HeavyRecord WellNestedWordProblem.NormalizerReduction WellNestedWordProblem.FixedAction
open WellNestedWordProblem.Exchange.Cells (GridLaw FixedGrid route markCell)
attribute [local instance] WNPlane.projectInstance
variable {U S N H : Type} [Group H] {Γ:Grammar (Tag U S) N} {F K:Subgroup H} {e:S→H}

theorem grid [Fintype U] [Fintype N] (census:CensusLaw Γ) (wn:Γ.WellNested)
    (norm:F≤Subgroup.normalizer (K:Set H)) (apart:Disjoint F K)
    (a:U→F) (lang:Γ.language=language F a e)
    (spell:∀t:K,∃w:List S,WellNestedWordProblem.Exchange.Word.value e w=(t:H)) :
    GridLaw {w | WellNestedWordProblem.Exchange.Word.value (fun u=>QuotientGroup.mk' (almost (action F K norm)) (a u)) w=1} := by
  classical
  let q := QuotientGroup.mk' (almost (action F K norm))
  have mapval (w:List U) : q (WellNestedWordProblem.Exchange.Word.value a w)=WellNestedWordProblem.Exchange.Word.value (fun u=>q (a u)) w := by
    simp [WellNestedWordProblem.Exchange.Word.value,map_list_prod,List.map_map,Function.comp_def]
  let k := Finset.univ.sup Γ.arity+1
  have rank (A:N) : Γ.arity A≤k := (Finset.le_sup (f:=Γ.arity) (Finset.mem_univ A)).trans (Nat.le_succ _)
  let rs := Γ.rules_finite.toFinset.toList
  let B := (rs.map (fun r=>r.body.length)).sum+1
  let a₀ := (rs.map (fun r=>MCFG.value marked (terminals r.terms))).sum
  have bounds (r) (hr:r∈Γ.rules) : r.body.length≤B ∧ MCFG.value marked (terminals r.terms)≤a₀ := by
    have mem:r∈rs := by simpa [rs] using hr
    have branch : r.body.length≤(rs.map (fun v=>v.body.length)).sum := List.single_le_sum (fun n _=>Nat.zero_le n) _ (List.mem_map_of_mem mem)
    exact ⟨branch.trans (Nat.le_succ _),
      List.single_le_sum (fun n _=>Nat.zero_le n) _ (List.mem_map_of_mem mem)⟩
  let b := 3*k
  have bk : 0<b := Nat.mul_pos (by decide) (Nat.zero_lt_succ _)
  let B' := scale B a₀*b
  have bb : 0<B' := Nat.mul_pos (by unfold scale; positivity) bk
  refine ⟨b,B',bk,bb,?_⟩
  intro s m
  let p := (s+1)*m
  let M := threshold p B a₀
  let D := upper p B a₀
  let c := exponent b D p
  let C := (Fintype.card N+2)^(3*(p+1))*((WellNestedWordProblem.Quotient.SketchCode.alphabet k B).length+3)^((B+5)*(p+1))
  obtain ⟨k₁,D₁,price⟩ := polynomial_factor C (2*k*(p+1)+1) c
  refine ⟨k₁,D₁,?_⟩
  intro l order perms wide inside outside many I inst mark payload w nonneg positive uniform keys cell word len accepts
  obtain ⟨mpos,fits,_,half,light⟩ := WellNestedWordProblem.Quotient.GridScale.bounds p B a₀ b s bk inside
  have keycount : keys.length=p := by
    simpa [keys,p] using WellNestedWordProblem.Exchange.Cells.route_length (List.finRange (s+1)) order m
      (fun i=>(perms i).length_eq.trans List.length_finRange)
  have marks (x:I) : MCFG.value flag (word x)=p := (WellNestedWordProblem.Exchange.Cells.grid_mass keys mark (payload x)).trans keycount
  have hits (x:I) : q (WellNestedWordProblem.Exchange.Word.value a ((word x).map Prod.fst))=1 := (mapval _).trans (accepts x)
  obtain ⟨t,gate,n,npos,gatecost,spelled,detect,charts⟩ :=
    family wn norm apart a lang spell mpos (Nat.zero_lt_succ _) rank bounds word len marks hits
  choose snap cap full using charts
  let w₀ := 2*l+1
  let code (z:Fin n→I) := encode (snap z).cut n p w₀ k B (Nat.zero_lt_succ _)
  let A := base (N:=N) p w₀ k B
  have one : 0<A := by dsimp [A,base]; positivity
  obtain ⟨z₀,heavy⟩ := heavy_record w nonneg positive n A code (cardinal n p w₀ k B).le one
  have same {x y:Fin n→I} (eq:code x=code y) : WellNestedWordProblem.Quotient.ChartPositions.Same (enclose (snap x).cut) (enclose (snap y).cut) :=
    recover _ (cap x) (cap y) (fun r hr=>⟨(snap x).valid.portLinearity r hr,(snap x).plans r hr⟩)
      (fun r hr=>⟨(snap y).valid.portLinearity r hr,(snap y).plans r hr⟩) eq
  let receiver := (snap z₀).cut
  obtain ⟨stat⟩ := census npos len marks rank light (snap z₀)
  have supply := plenty (snap z₀).valid (full z₀) npos mpos fits
  obtain ⟨S₀,owner,has,num,apartRows⟩ := owners stat npos mpos supply
  obtain ⟨out,j,E,nonempty,mass,fields⟩ := heavy S₀ c has num
  let addr := (owner j).val
  let bits := mask (enclose receiver) addr
  let localMask := slice bits j.val l
  obtain ⟨a₁,a₂⟩ := balanced p B a₀ b s (stat.marks (owner j) j) bk inside (apartRows j).1 (stat.upper _ _)
  have sel : stat.marks (owner j) j=selected localMask (word (z₀ j)) := stat.count _ _
  rw [sel] at a₁ a₂
  have sz (x:Fin n→I) (eq:code x=code z₀) : bits.length=(WellNestedWordProblem.Quotient.Tester.packed (rows word (List.ofFn x)) gate).length := by
    have h := WellNestedWordProblem.Quotient.PhysicalOverlay.accepted (same eq) (sealed _) (sealed _) (snap x).root (snap x).written (snap z₀).written addr
    rw [WellNestedWordProblem.Quotient.PhysicalOverlay.shared (same eq) (sealed _) (sealed _) addr] at h
    exact h.1
  have room : n*l≤bits.length := by
    rw [sz z₀ rfl]
    have len' := row_length len (List.ofFn z₀)
    simp only [List.length_ofFn] at len'
    simp [WellNestedWordProblem.Quotient.Tester.packed,len',Nat.mul_comm]
  obtain ⟨pre,spans,sw,sh⟩ := stat.shape (owner j) j
  obtain ⟨flags,col,i,bit,flatten,cf,pure,left,right⟩ :=
    WellNestedWordProblem.Exchange.Cells.expose order perms mark (payload (z₀ j)) localMask pre spans sw sh wide inside outside
      ((size room j).trans (len _).symm) a₁ a₂
  have mul : (A:ℝ)^c≤(WellNestedWordProblem.Exchange.Commuting.factor k₁ D₁ l:ℝ) := by exact_mod_cast price l
  refine ⟨E,flags,col,i,bit,nonempty,mass.trans (mul_le_mul_of_nonneg_right mul (Finset.sum_nonneg fun x _=>nonneg x)),
    fun x t ht=>(cf t ht).trans (by simp [cell,markCell,uniform (z₀ j) x t]),pure,left,right,?_⟩
  intro x hx y hy
  obtain ⟨z,hz,atX,ox⟩ := fields x hx
  obtain ⟨v,hv,atY,oy⟩ := fields y hy
  have sxy := same (hz.trans hv.symm)
  have actual := (WellNestedWordProblem.Quotient.PhysicalOverlay.accepted sxy (sealed _) (sealed _) (snap z).root (snap z).written (snap v).written addr).2
  rw [lang,WellNestedWordProblem.Quotient.PhysicalOverlay.shared (same hz) (sealed _) (sealed _) addr] at actual
  have other (i:Fin n) (ne:i≠j.val) : z i=v i ∨ ∀t∈slice bits i l,t=false := by
    by_cases si:i∈S₀
    · exact Or.inr (stat.silent _ _ ((apartRows j).2 i si ne))
    · exact Or.inl ((ox ⟨i,si⟩).trans (oy ⟨i,si⟩).symm)
  have mixed := WellNestedWordProblem.Quotient.HybridSound.sound spelled npos word len hits detect z v bits j other (sz z hz) actual
  change WellNestedWordProblem.Exchange.Word.value (fun u=>q (a u)) _=1
  rw [←mapval]
  change keys.flatMap flags=localMask at flatten
  simpa only [flatten,←atX,←atY] using mixed

#print axioms grid
end WellNestedWordProblem.Quotient.FixedGrid
