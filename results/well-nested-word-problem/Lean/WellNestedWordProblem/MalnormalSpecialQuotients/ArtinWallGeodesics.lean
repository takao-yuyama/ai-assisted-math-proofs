import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinMetricMedians

/-! No shortest Artin word crosses one physical hyperplane
twice. For equal directions this would give a shortest word in
the link containing the transverse generator. For opposite
directions the two letters cancel through the link. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
variable {L:Type} (E:L→L→Prop) (a:L)
def origin (x:Artin E) (s:Bool):Artin E:=if s then x else x*(gen E a)⁻¹

theorem central {g:Artin E} (h:g∈linkGroup E a):Commute (gen E a) g:=by
  obtain ⟨w,rfl,m⟩:=has_shortest E g
  exact commute_word E a true w (supported E _ _ m h)

theorem no_repeat (ir:¬E a a) (x:Artin E) (s t:Bool) (q:Word L)
    (m:Minimal E ((a,s)::(q++[(a,t)]))):
    (QuotientGroup.mk (origin E a x s):Index E a)≠QuotientGroup.mk (origin E a (x*letter E (a,s)*eval E q) t):=by
  intro eq
  have in_:=QuotientGroup.eq.mp eq
  have ex (w:Word L) (min_:Minimal E w) (val:eval E w∈linkGroup E a) (d:Bool) (occur:(a,d)∈w):False:=
    (supported E _ w min_ val (a,d) occur).elim ir ir
  cases s <;>cases t
  · have e:(origin E a x false)⁻¹*origin E a (x*letter E (a,false)*eval E q) false=eval E (q++[(a,false)]):=by
      simp [origin,letter,SquarePaths.signed];group
    have mem:eval E (q++[(a,false)])∈linkGroup E a:=e ▸ in_
    exact ex _ (tail_minimal E m) mem false (by simp)
  · have e:(origin E a x false)⁻¹*origin E a (x*letter E (a,false)*eval E q) true=eval E q:=by
      simp [origin,letter,SquarePaths.signed];group
    exact no_backtrack E a false [] q [] m (e ▸ in_)
  · have e:(origin E a x true)⁻¹*origin E a (x*letter E (a,true)*eval E q) false=gen E a*eval E q*(gen E a)⁻¹:=by
      simp [origin,letter,SquarePaths.signed];group
    have mem:gen E a*eval E q*(gen E a)⁻¹∈linkGroup E a:=e ▸ in_
    have comm:=(central E a mem).eq
    have same:gen E a*eval E q*(gen E a)⁻¹=eval E q:=by
      have k:=congrArg (fun z=>(gen E a)⁻¹*z) comm
      simpa [mul_assoc] using k
    exact no_backtrack E a true [] q [] m (same ▸ mem)
  · have e:(origin E a x true)⁻¹*origin E a (x*letter E (a,true)*eval E q) true=eval E ((a,true)::q):=by
      simp [origin,letter,SquarePaths.signed];group
    have sub:Minimal E ((a,true)::q):=minimal_subword E [] ((a,true)::q) [(a,true)] m
    exact ex _ sub (e ▸ in_) true List.mem_cons_self

theorem origins_distance (x:Artin E) (s t:Bool) (q:Word L):dist E (origin E a x s) (origin E a (x*letter E (a,s)*eval E q) t)≤q.length+2:=by
  let A:=gen E a
  have unit:size E A≤1:=by simpa [A,letter,SquarePaths.signed] using size_le E [(a,true)]
  let g:=eval E q
  have len:size E g≤q.length:=size_le E q
  have d (v:Artin E) (one:(origin E a x s)⁻¹*origin E a (x*letter E (a,s)*g) t=v) (sz:size E v≤q.length+2):
      dist E (origin E a x s) (origin E a (x*letter E (a,s)*eval E q) t)≤q.length+2:=by change size E _≤_;rwa [one]
  have norm:size E A⁻¹≤1:=(size_inv E A).le.trans unit
  cases s <;>cases t
  · apply d (g*A⁻¹) (by simp [origin,letter,SquarePaths.signed,A];group)
    exact (size_mul E ..).trans (by omega)
  · apply d g (by simp [origin,letter,SquarePaths.signed,A];group)
    omega
  · apply d (A*g*A⁻¹) (by simp [origin,letter,SquarePaths.signed,A];group)
    have h:=size_mul E A g
    exact (size_mul E ..).trans (by omega)
  · apply d (A*g) (by simp [origin,letter,SquarePaths.signed,A];group)
    exact (size_mul E ..).trans (by omega)

#print axioms no_repeat
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall
