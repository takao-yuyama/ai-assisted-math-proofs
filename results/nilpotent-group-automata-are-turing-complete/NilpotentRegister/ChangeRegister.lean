import NilpotentRegister.Main
import Mathlib.Algebra.Group.Submonoid.Membership

/-! Changing the register group by an embedding or a quotient map. -/

namespace NilpotentRegister

open Program Relation
open BlindSimulation (Action RightMul)

namespace BlindGroupAutomaton

variable {A G H : Type} [Group G] [Group H]

/-- Apply a group homomorphism to all transition weights. -/
def mapWeights (m : BlindGroupAutomaton A G) (f : G →* H) : BlindGroupAutomaton A H :=
  { m with label := fun e => ((m.label e).1, f (m.label e).2) }

@[simp] theorem accepts_mapWeights (m : BlindGroupAutomaton A G) (f : G →* H)
    (hf : Function.Injective f) : (m.mapWeights f).accepts = m.accepts := by
  ext w
  simp only [mem_accepts_iff]
  apply exists_congr
  intro l
  change List m.Edge at l
  have hp : (m.mapWeights f).registerProduct l = f (m.registerProduct l) := by
    change (l.map fun e => f (m.label e).2).prod = f (l.map fun e => (m.label e).2).prod
    rw [map_list_prod, List.map_map]
    rfl
  rw [hp, ← map_one f, hf.eq_iff]
  rfl

/-- Lift the register weights across a surjection and erase the remaining kernel
element in a new final state. -/
theorem exists_accepts_eq_of_surjective (f : G →* H) (hf : Function.Surjective f)
    (hk : f.ker.FG) (m : BlindGroupAutomaton A H) :
    ∃ n : BlindGroupAutomaton A G, n.accepts = m.accepts := by
  classical
  obtain ⟨s, hs, hsf⟩ := (Subgroup.fg_iff f.ker).mp hk
  let _ : Fintype m.State := m.finiteState
  let _ : Fintype m.Edge := m.finiteEdge
  let _ : Fintype s := hsf.fintype
  let lift := Function.surjInv hf
  have hlift (h : H) : f (lift h) = h := Function.rightInverse_surjInv hf h
  let n : BlindGroupAutomaton A G :=
    { State := Option m.State
      Edge := m.Edge ⊕ ({q : m.State // m.final q = true} ⊕ (s × Bool))
      finiteState := inferInstance
      finiteEdge := inferInstance
      start := some m.start
      final := Option.isNone
      source := fun
        | .inl e => some (m.source e)
        | .inr (.inl q) => some q.val
        | .inr (.inr _) => none
      target := fun
        | .inl e => some (m.target e)
        | .inr _ => none
      label := fun
        | .inl e => ((m.label e).1, lift (m.label e).2)
        | .inr (.inl _) => (none, 1)
        | .inr (.inr (k, b)) => (none, bif b then k.val else k.val⁻¹) }
  refine ⟨n, ?_⟩
  ext w
  change n.Runs Action (w, 1) ([], 1) ↔ m.Runs Action (w, 1) ([], 1)
  have hsker : s ⊆ f.ker := hs ▸ Subgroup.subset_closure
  constructor
  · rintro ⟨q, hq, hr⟩
    have hq' : q = none := by
      cases q with
      | none => rfl
      | some q => simp [n] at hq
    subst q
    let Reaches (q : m.State) (v : List A) (g : G) :=
      ReflTransGen (m.Step Action) (m.start, (w, 1)) (q, (v, f g))
    let Invariant (p : n.State × (List A × G)) :=
      match p.1 with
      | some q => Reaches q p.2.1 p.2.2
      | none => ∃ q, m.final q = true ∧ Reaches q p.2.1 p.2.2
    have hstart : Invariant (n.start, (w, 1)) := by
      simpa [Invariant, Reaches, n] using
        (ReflTransGen.refl (r := m.Step Action) (a := (m.start, (w, 1))))
    have hstep (p q : n.State × (List A × G)) (hp : Invariant p)
        (h : n.Step Action p q) : Invariant q := by
      rcases p with ⟨p, v, x⟩
      rcases q with ⟨q, u, y⟩
      obtain ⟨e, heP, heQ, hact⟩ := h
      rcases e with e | (e | ⟨k, b⟩)
      · change some (m.source e) = p at heP
        change some (m.target e) = q at heQ
        subst p q
        change Reaches _ _ _ at hp ⊢
        obtain ⟨hv, hy⟩ := hact
        exact hp.tail ⟨e, rfl, rfl, hv, by
          change f y = f x * (m.label e).2
          rw [show y = x * lift (m.label e).2 from hy, map_mul, hlift]⟩
      · change some e.val = p at heP
        change none = q at heQ
        subst p q
        have hv : u = v := hact.1
        have hy : y = x := by simpa [RightMul] using hact.2
        subst u y
        exact ⟨e.val, e.property, hp⟩
      · change none = p at heP
        change none = q at heQ
        subst p q
        have hv : u = v := hact.1
        subst u
        have h1 : f k.val = 1 := hsker k.property
        have hmul : y = x * (bif b then k.val else k.val⁻¹) := hact.2
        have hy : f y = f x := by
          rw [hmul, map_mul]
          cases b <;> simp [h1]
        simpa [Invariant, Reaches, hy] using hp
    have hInv (z : n.State × (List A × G))
        (hz : ReflTransGen (n.Step Action) (n.start, (w, 1)) z) : Invariant z := by
      induction hz with
      | refl => exact hstart
      | tail _ h ih => exact hstep _ _ ih h
    simpa [Invariant, Reaches, FiniteControl.Runs] using hInv _ hr
  · rintro ⟨q, hq, hr⟩
    have hliftRun (a : m.State × (List A × H))
        (ha : ReflTransGen (m.Step Action) (m.start, (w, 1)) a) :
        ∃ x, f x = a.2.2 ∧
          ReflTransGen (n.Step Action) (n.start, (w, 1)) (some a.1, (a.2.1, x)) := by
      induction ha with
      | refl => exact ⟨1, map_one _, .refl⟩
      | @tail p t _ hpt ih =>
        obtain ⟨x, hx, hr⟩ := ih
        obtain ⟨e, heP, heQ, hv, hmul⟩ := hpt
        let y := x * lift (m.label e).2
        refine ⟨y, ?_, hr.tail ⟨Sum.inl e, congrArg some heP, congrArg some heQ, hv, rfl⟩⟩
        change t.2.2 = p.2.2 * (m.label e).2 at hmul
        rw [hmul, ← hx, ← hlift (m.label e).2, show y = _ from rfl, map_mul]
    obtain ⟨x, hx, hpath⟩ := hliftRun _ hr
    have henter : n.Step Action (some q, ([], x)) (none, ([], x)) :=
      ⟨Sum.inr (Sum.inl ⟨q, hq⟩), rfl, rfl, rfl, by simp [RightMul]⟩
    have hclean (k : G) (hk : k ∈ f.ker) (y : G) :
        ReflTransGen (n.Step Action) (none, ([], y)) (none, ([], y * k)) := by
      rw [← hs, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at hk
      induction hk using Submonoid.closure_induction_left generalizing y with
      | one => simpa using (ReflTransGen.refl (r := n.Step Action) (a := (none, ([], y))))
      | mul_left a ha b hb ih =>
        obtain ⟨e, e_eq⟩ : ∃ e : s × Bool, (bif e.2 then e.1.val else e.1.val⁻¹) = a := by
          rcases ha with ha | ha
          · exact ⟨(⟨a, ha⟩, true), rfl⟩
          · exact ⟨(⟨a⁻¹, ha⟩, false), inv_inv a⟩
        have he : n.Step Action (none, ([], y)) (none, ([], y * a)) :=
          ⟨Sum.inr (Sum.inr e), rfl, rfl, rfl, by
            change y * a = y * (bif e.2 then e.1.val else e.1.val⁻¹)
            rw [e_eq]⟩
        simpa only [mul_assoc] using (ih (y * a)).head he
    refine ⟨none, rfl, (hpath.tail henter).trans ?_⟩
    simpa only [mul_inv_cancel] using hclean x⁻¹ (f.ker.inv_mem (show x ∈ f.ker from hx)) x

end BlindGroupAutomaton

open BlindSimulation in
/-- A relabeled path can be lifted from any specified preimage of its starting register. -/
theorem eval_map_weights {A G H : Type} [Group G] [Group H] (f : G →* H)
    (p : Code (Option A × G)) :
    Simulates (fun s : List A × G => (s.1, f s.2)) (Eval Action p)
      (Eval Action (p.map fun (a, g) => (a, f g))) := by
  intro s t
  rw [eval_map]
  have hid : subst RegularExpression.char p = p := by
    induction p <;> simp_all [subst]
  have h (l : Option A × G) : Simulates (fun s : List A × G => (s.1, f s.2))
      (Action l) (Eval (fun l : Option A × G => Action (l.1, f l.2)) (.char l)) := by
    rcases l with ⟨a, g⟩
    rintro ⟨w, x⟩ ⟨v, y⟩
    constructor
    · rintro ⟨hw, hy⟩
      exact ⟨(v, x * g), ⟨hw, rfl⟩, Prod.ext rfl (by simpa [map_mul] using hy.symm)⟩
    · rintro ⟨⟨u, z⟩, ⟨hw, hz⟩, he⟩
      obtain rfl : u = v := congrArg Prod.fst he
      obtain rfl : z = x * g := hz
      exact ⟨hw, by simpa [RightMul] using (congrArg Prod.snd he).symm⟩
  simpa only [hid] using eval_subst h p s t

end NilpotentRegister
