import WNGeometryAlternatingWords
import Mathlib.GroupTheory.PushoutI

/-! Cyclically reduced alternating normal forms imply the amalgam
universal property. A shortest contradictory word in pairs (J,H) can
be shortened whenever either letter belongs to the common subgroup. -/
namespace WellNestedWordProblem.Geometry.Amalgam
variable {G F : Type} [Group G] [Group F]

def written (J H : Type*) {K : Type*} [Group K] (j:J→K) (h:H→K) (w : List (J×H)) :=
  (w.map (fun p => j p.1*h p.2)).prod

@[simp] theorem written_nil (j:J→F) (h:H→F) : written J H j h []=1 := rfl
@[simp] theorem written_cons (j:J→F) (h:H→F) (p:J×H) (w:List (J×H)) :
    written J H j h (p::w)=(j p.1*h p.2)*written J H j h w := rfl
@[simp] theorem written_append (j:J→F) (h:H→F) (v w : List (J×H)) :
    written J H j h (v++w)=written J H j h v*written J H j h w := by simp [written]

private theorem at_occurrence {α : Type*} (w : List α) (p : α) (hp : p∈w) :
    ∃u v,w=u++p::v := by
  induction w with
  | nil => simp at hp
  | cons a w ih =>
    rcases List.mem_cons.mp hp with rfl|hw
    · exact ⟨[],w,rfl⟩
    · obtain ⟨u,v,e⟩ := ih hw
      exact ⟨a::u,v,by simp [e]⟩

private theorem at_last {α : Type*} (w:List α) (h:w≠[]) : ∃u a,w=u++[a] := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases e : w=[]
    · exact ⟨[],a,by simp [e]⟩
    · obtain ⟨u,b,t⟩ := ih e
      exact ⟨a::u,b,by simp [t]⟩

/-- Genuine cyclic normal form criterion, entirely inside the ambient group. -/
def CyclicallyReducedInjects (H J : Subgroup G) :=
  ∀ w : List (J×H),w≠[] → (∀p∈w,p.1.val∉H ∧ p.2.val∉J) →
    written J H Subtype.val Subtype.val w≠1

/-- Every compatible pair of factor homomorphisms respects all relations
in arbitrary mixed words if reduced cyclic words survive in G. -/
theorem transfer (H J : Subgroup G) (injects : CyclicallyReducedInjects H J)
    (fh : H→*F) (fj : J→*F)
    (same : ∀g (hh:g∈H) (hj:g∈J),fh ⟨g,hh⟩=fj ⟨g,hj⟩)
    (w : List (J×H)) (null : written J H Subtype.val Subtype.val w=1) :
    written J H fj fh w=1 := by
  classical
  by_contra nontrivial
  let bad (u : List (J×H)) := written J H Subtype.val Subtype.val u=1 ∧ written J H fj fh u≠1
  have ex : ∃n,∃u,bad u ∧ u.length=n := ⟨w.length,w,⟨null,nontrivial⟩,rfl⟩
  obtain ⟨u,bu,nu⟩ := Nat.find_spec ex
  have least (v) (hv:bad v) : u.length≤v.length := by rw [nu]; exact Nat.find_min' ex ⟨v,hv,rfl⟩
  have turn (a b : List (J×H)) (h:bad (a++b)) : bad (b++a) := by
    change _=1 ∧ _≠1 at h ⊢
    simp only [written_append] at h ⊢
    exact ⟨mul_eq_one_comm.mp h.1,fun e => h.2 (mul_eq_one_comm.mp e)⟩
  have wide : 2≤u.length := by
    by_contra! tiny
    cases u with
    | nil => exact bu.2 rfl
    | cons p us =>
      have nil : us=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at tiny; omega)
      subst us
      have id : p.1.val=p.2.val⁻¹ := by
        exact eq_inv_of_mul_eq_one_left (by simpa using bu.1)
      let y : H := ⟨p.1.val,id ▸ H.inv_mem p.2.property⟩
      have e := same p.1.val y.property p.1.property
      have inverse : y=p.2⁻¹ := Subtype.ext id
      change fh y=fj p.1 at e
      have z := bu.2
      exact z (by simp [←e,inverse])
  have minimal (v : List (J×H)) (bound:v.length<u.length) (h:bad v) : False :=
    Nat.not_lt_of_ge (least v h) bound
  have reduced (p:J×H) (hp:p∈u) : p.1.val∉H ∧ p.2.val∉J := by
    obtain ⟨s,t,eq⟩ := at_occurrence u p hp
    let tail := t++s
    have headBad : bad (p::tail) := by simpa [tail,List.append_assoc] using turn s (p::t) (eq ▸ bu)
    have tailLen : (p::tail).length=u.length := by simp [eq,tail]; omega
    have ne : tail≠[] := by intro h; simp [h] at tailLen; omega
    constructor
    · intro belongs
      let hp' : H := ⟨p.1.val,belongs⟩
      have matchJ := same p.1.val belongs p.1.property
      change fh hp'=fj p.1 at matchJ
      obtain ⟨rest,q,form⟩ := at_last tail ne
      have endBad := turn [p] tail headBad
      have rt : bad (rest++[q,p]) := by simpa [form,List.append_assoc] using endBad
      let pair : J×H := (q.1,q.2*hp'*p.2)
      have keepG : written J H Subtype.val Subtype.val (rest++[pair])=written J H Subtype.val Subtype.val (rest++[q,p]) := by
        simp [pair,hp',mul_assoc]
      have keepF : written J H fj fh (rest++[pair])=written J H fj fh (rest++[q,p]) := by
        simp [pair,map_mul,matchJ,mul_assoc]
      apply minimal (rest++[pair]) (by simp [form] at tailLen; simp; omega)
      exact ⟨keepG.trans rt.1,fun e => rt.2 (keepF.symm.trans e)⟩
    · intro belongs
      let jp : J := ⟨p.2.val,belongs⟩
      have matchH := same p.2.val p.2.property belongs
      change fh p.2=fj jp at matchH
      obtain ⟨q,rest,form⟩ := List.exists_cons_of_ne_nil ne
      have rt : bad (p::q::rest) := form ▸ headBad
      let pair : J×H := (p.1*jp*q.1,q.2)
      have keepG : written J H Subtype.val Subtype.val (pair::rest)=written J H Subtype.val Subtype.val (p::q::rest) := by
        simp [pair,jp,mul_assoc]
      have keepF : written J H fj fh (pair::rest)=written J H fj fh (p::q::rest) := by
        simp [pair,map_mul,matchH,mul_assoc]
      apply minimal (pair::rest) (by simp [form] at tailLen; simp; omega)
      exact ⟨keepG.trans rt.1,fun e => rt.2 (keepF.symm.trans e)⟩
  exact injects u (by intro z; simp [z] at wide) reduced bu.1

#print axioms transfer
end WellNestedWordProblem.Geometry.Amalgam
