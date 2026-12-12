import CesaroCFL.Blocks
import CesaroCFL.Grammar

/-! A finite grammar for the red block contents that can be skipped. -/

namespace CesaroCFL

open scoped Computability

def aRun (n : ℕ) : List Bool := List.replicate n false

def run (n : ℕ) : List Bool := aRun n ++ [true]

def runWord (ns : List ℕ) (k : ℕ) : List Bool := ns.flatMap run ++ aRun k

@[simp] lemma aRun_zero : aRun 0 = [] := rfl

@[simp] lemma aRun_add (n m : ℕ) : aRun (n+m) = aRun n ++ aRun m := by
  exact List.replicate_add n m false

@[simp] lemma runWord_nil (k : ℕ) : runWord [] k = aRun k := rfl

@[simp] lemma runWord_cons (n : ℕ) (ns : List ℕ) (k : ℕ) :
    runWord (n :: ns) k = run n ++ runWord ns k := by
  simp [runWord, List.append_assoc]

@[simp] lemma runWord_append (ns ms : List ℕ) (k : ℕ) :
    runWord (ns ++ ms) k = ns.flatMap run ++ runWord ms k := by
  simp [runWord, List.append_assoc]

private def runs : List Bool → List ℕ × ℕ
  | [] => ([], 0)
  | true :: w => (0 :: (runs w).1, (runs w).2)
  | false :: w =>
    match runs w with
    | ([], k) => ([], k+1)
    | (n::ns, k) => ((n+1) :: ns, k)

lemma runWord_runs (w : List Bool) : runWord (runs w).1 (runs w).2 = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | true => simpa [runs, run, aRun] using congrArg (List.cons true) ih
    | false =>
      cases h : runs w with
      | mk ns k =>
        cases ns <;>
          simpa [runs, h, run, aRun, List.replicate_succ] using congrArg (List.cons false) ih

lemma runs_runWord (ns : List ℕ) (k : ℕ) : runs (runWord ns k) = (ns, k) := by
  induction ns with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [runWord_nil] at ih ⊢
      have he : aRun (k+1) = false :: aRun k := List.replicate_succ
      rw [he, runs, ih]
  | cons n ns ih =>
    rw [runWord_cons]
    induction n with
    | zero => simp [runs, run, ih]
    | succ n hn =>
      have he : run (n+1) = false :: run n := by
        simp only [run, aRun, List.replicate_succ, List.cons_append]
      rw [he, List.cons_append, runs, hn]

lemma runWord_inj {ns ms : List ℕ} {n m : ℕ} (h : runWord ns n = runWord ms m) :
    ns = ms ∧ n = m := by
  simpa only [runs_runWord, Prod.mk.injEq] using congrArg runs h

def doubling (s : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => s :: doubling (2*s) n

lemma doubling_snoc (s n : ℕ) :
    doubling s (n+1) = doubling s n ++ [s * 2^n] := by
  induction n generalizing s with
  | zero => simp [doubling]
  | succ n ih =>
    change s :: doubling (2*s) (n+1) = (s :: doubling (2*s) n) ++ [s * 2^(n+1)]
    rw [ih (2*s), List.cons_append, List.cons.injEq]
    refine ⟨rfl, ?_⟩
    congr 2
    ring

lemma demandWord_eq_runWord (j : ℕ) : demandWord j = runWord (doubling 1 (j+1)) 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [demandWord, ih, doubling_snoc 1 (j+1), runWord_append]
    simp [runWord, run, aRun]

lemma doubling_adjacent {s n u v : ℕ} {p q : List ℕ}
    (he : doubling s n = p ++ u :: v :: q) : v = 2*u := by
  induction n generalizing s p with
  | zero => simp [doubling] at he
  | succ n ih =>
    cases p with
    | nil =>
      cases n with
      | zero => simp [doubling] at he
      | succ n => simp [doubling] at he; omega
    | cons a p =>
      exact ih (List.cons.inj he).2

lemma doubling_or_mismatch (s : ℕ) (ns : List ℕ) :
    s :: ns = doubling s (ns.length+1) ∨
      ∃ p u v q, s :: ns = p ++ u :: v :: q ∧ v ≠ 2*u := by
  induction ns generalizing s with
  | nil => exact Or.inl rfl
  | cons u ns ih =>
    by_cases hu : u = 2*s
    · rcases ih u with h | ⟨p, a, b, q, h, hne⟩
      · left
        change s :: u :: ns = s :: doubling (2*s) (ns.length+1)
        rw [← hu, h]
      · exact Or.inr ⟨s::p, a, b, q, congrArg (List.cons s) h, hne⟩
    · exact Or.inr ⟨[], s, u, ns, rfl, hu⟩

private def equalRuns : Language Bool :=
  {w | ∃ n, w = run n ++ aRun (2*n)}

private lemma isContextFree_equalRuns : equalRuns.IsContextFree := by
  let G : ContextFreeGrammar Bool :=
    ⟨Unit, (), {⟨(), [t true]⟩, ⟨(), [t false, nt (), t false, t false]⟩}⟩
  let S : Unit → Language Bool := fun _ => equalRuns
  have extend (n : ℕ) :
      run (n+1) ++ aRun (2*(n+1)) = false :: ((run n ++ aRun (2*n)) ++ [false, false]) := by
    rw [show 2*(n+1) = 2*n+2 by omega, aRun_add]
    simp [run, aRun, List.replicate_succ, List.append_assoc]
  refine ⟨G, Language.ext fun w => ⟨?_, ?_⟩⟩
  · intro hw
    apply from_le G S ?_ () hw
    intro r hr
    have h : r = ⟨(), [t true]⟩ ∨ r = ⟨(), [t false, nt (), t false, t false]⟩ := by
      simpa [G] using hr
    rcases h with rfl | rfl
    · intro w hw
      rw [yields_t, yields_nil, mul_one] at hw
      exact ⟨0, hw⟩
    · simp only [yields_t, yields_nt, yields_nil, mul_one]
      rintro w ⟨_, rfl, _, ⟨v, ⟨n, rfl⟩, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩, rfl⟩
      exact ⟨n+1, (extend n).symm⟩
  · rintro ⟨n, rfl⟩
    change run n ++ aRun (2*n) ∈ generatedFrom G ()
    induction n with
    | zero =>
      apply step_of_mem G (r := [t true]) (by simp [G])
      simp only [yields_t, yields_nil, mul_one]
      rfl
    | succ n ih =>
      rw [extend]
      apply step_of_mem G (r := [t false, nt (), t false, t false]) (by simp [G])
      simp only [yields_t, yields_nt, yields_nil, mul_one]
      exact ⟨[false], rfl, _, ⟨_, ih, [false,false], ⟨[false], rfl, [false], rfl, rfl⟩, rfl⟩, rfl⟩

private def atomA : Language Bool := {[false]}
private def atomC : Language Bool := {[true]}
def redContent : Language Bool := ⊤

private lemma atomA_star_mem {w : List Bool} : w ∈ atomA∗ ↔ ∃ n, w = aRun n := by
  constructor
  · rintro ⟨l, rfl, hl⟩
    induction l with
    | nil => exact ⟨0, rfl⟩
    | cons v l ih =>
      have hv : v = [false] := hl v (by simp)
      obtain ⟨n, hn⟩ := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
      exact ⟨n+1, by simp [hv, hn, aRun, List.replicate_succ]⟩
  · rintro ⟨n, rfl⟩
    refine ⟨List.replicate n [false], ?_, ?_⟩
    · induction n <;> simp_all [aRun, List.replicate_succ]
    · intro v hv
      exact (List.eq_of_mem_replicate hv)

lemma isContextFree_redContent : redContent.IsContextFree := by
  classical
  let X : Language Bool := (↑({[false],[true]} : Finset (List Bool)) : Set (List Bool))
  have h := (isContextFree_coe_finset ({[false],[true]} : Finset (List Bool))).kstar
  suffices X∗ = redContent by simpa [← this, X] using h
  apply top_unique
  intro w _
  refine ⟨w.map (fun a => [a]), ?_, ?_⟩
  · induction w with
    | nil => rfl
    | cons a w ih => simpa using congrArg (List.cons a) (ih trivial)
  rintro _ hu
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
  change [a] ∈ ({[false], [true]} : Finset (List Bool))
  cases a <;> simp

private def posRuns : Language Bool := atomA * atomA∗
private def maybeA : Language Bool := 1 + atomA
private def mismatch : Language Bool :=
  equalRuns * posRuns + posRuns * equalRuns * maybeA
private def runPrefix : Language Bool := (atomA∗ * atomC)∗

private lemma posRuns_mem {w : List Bool} : w ∈ posRuns ↔ ∃ n > 0, w = aRun n := by
  change w ∈ atomA * atomA∗ ↔ _
  constructor
  · rintro ⟨_, rfl, v, hv, rfl⟩
    obtain ⟨n, rfl⟩ := atomA_star_mem.mp hv
    exact ⟨n+1, by omega, by simp [aRun, List.replicate_succ]⟩
  · rintro ⟨n, hn, rfl⟩
    cases n with
    | zero => omega
    | succ n => exact ⟨[false], rfl, aRun n, atomA_star_mem.mpr ⟨n,rfl⟩, rfl⟩

private lemma maybeA_mem {w : List Bool} : w ∈ maybeA ↔ ∃ n ≤ 1, w = aRun n := by
  change w = [] ∨ w = [false] ↔ _
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    interval_cases n <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma mismatch_mem {w : List Bool} : w ∈ mismatch ↔
    ∃ u v, v ≠ 2*u ∧ w = run u ++ aRun v := by
  change w ∈ equalRuns * posRuns ∨ w ∈ posRuns * equalRuns * maybeA ↔ _
  simp only [Language.mem_mul, posRuns_mem, maybeA_mem]
  constructor
  · rintro (⟨_, ⟨u, rfl⟩, _, ⟨d, hd, rfl⟩, rfl⟩ |
      ⟨_, ⟨_, ⟨d, hd, rfl⟩, _, ⟨u, rfl⟩, rfl⟩, _, ⟨e, he, rfl⟩, rfl⟩)
    · exact ⟨u, 2*u+d, by omega, by simp [List.append_assoc]⟩
    · exact ⟨d+u, 2*u+e, by omega, by simp [run, List.append_assoc]⟩
  · rintro ⟨u, v, hne, rfl⟩
    rcases lt_or_gt_of_ne hne with hl | hg
    · right
      let a := v / 2
      let d := u - a
      let e := v % 2
      have hd : 0 < d := by dsimp [d,a]; omega
      have he : e ≤ 1 := by dsimp [e]; omega
      have hu : d + a = u := by dsimp [a,d]; omega
      have hv : 2*a + e = v := by dsimp [a,e]; omega
      refine ⟨aRun d ++ (run a ++ aRun (2*a)),
        ⟨aRun d, ⟨d, hd, rfl⟩, _, ⟨a,rfl⟩, rfl⟩, _, ⟨e,he,rfl⟩, ?_⟩
      rw [← hu, ← hv]
      simp [run, List.append_assoc]
    · left
      refine ⟨run u ++ aRun (2*u), ⟨u, rfl⟩, _, ⟨v-2*u, by omega, rfl⟩, ?_⟩
      conv_rhs => rw [show v = 2*u+(v-2*u) by omega]
      simp [List.append_assoc]

private lemma runPrefix_mem {w : List Bool} :
    w ∈ runPrefix ↔ ∃ ns : List ℕ, w = ns.flatMap run := by
  have hb {v : List Bool} : v ∈ atomA∗ * atomC ↔ ∃ n, v = run n := by
    simp only [Language.mem_mul, atomA_star_mem]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, _, rfl, rfl⟩; exact ⟨n,rfl⟩
    · rintro ⟨n, rfl⟩; exact ⟨_, ⟨n,rfl⟩, [true], rfl, rfl⟩
  constructor
  · rintro ⟨l, rfl, hl⟩
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons v l ih =>
      obtain ⟨n, rfl⟩ := hb.mp (hl v (by simp))
      obtain ⟨ns, hns⟩ := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
      exact ⟨n::ns, by simp [hns]⟩
  · rintro ⟨ns, rfl⟩
    refine ⟨ns.map run, ?_, ?_⟩
    · induction ns <;> simp_all
    intro v hv
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hv
    exact hb.mpr ⟨n,rfl⟩

def nonDemandContent : Language Bool := {w | ¬IsDemandWord w}

private def badExpr : Language Bool :=
  1 + atomC * redContent + {[false,false]} * redContent + redContent * atomA +
    runPrefix * mismatch * atomC * redContent

private lemma demandWord_head (j : ℕ) :
    ∃ v, demandWord j = false :: true :: v := by
  cases j with
  | zero => exact ⟨[],rfl⟩
  | succ j =>
    induction j with
    | zero => exact ⟨_,rfl⟩
    | succ j ih =>
      obtain ⟨v, hv⟩ := ih
      rw [demandWord, hv]
      exact ⟨_,rfl⟩

private lemma demandWord_last (j : ℕ) : ∃ v, demandWord j = v ++ [true] := by
  cases j with
  | zero => exact ⟨[false],rfl⟩
  | succ j => exact ⟨demandWord j ++ List.replicate (2^(j+1)) false, by simp [demandWord, List.append_assoc]⟩

private lemma badExpr_eq : badExpr = nonDemandContent := by
  apply Language.ext
  intro w
  change w ∈ badExpr ↔ ¬IsDemandWord w
  constructor
  · intro hw
    rintro ⟨j, rfl⟩
    obtain ⟨v, hv⟩ := demandWord_head j
    obtain ⟨z, hz⟩ := demandWord_last j
    simp only [badExpr, Language.mem_add, Language.mem_one, Language.mem_mul,
      runPrefix_mem, mismatch_mem] at hw
    rcases hw with (((h | ⟨_, rfl, u, _, hu⟩) | ⟨_, rfl, u, _, hu⟩) |
      ⟨u, _, _, rfl, hu⟩) | ⟨_, ⟨_, ⟨_, ⟨ps, rfl⟩,
        _, ⟨a,b,hab,rfl⟩, rfl⟩, _, rfl, rfl⟩, u, _, hu⟩
    · rw [hv] at h; cases h
    · rw [hv] at hu; cases hu
    · rw [hv] at hu; cases hu
    · rw [hz] at hu
      have he := congrArg List.reverse hu
      simp at he
    · obtain ⟨qs, k, rfl⟩ : ∃ qs k, u = runWord qs k :=
        ⟨_, _, (runWord_runs u).symm⟩
      have he : runWord (ps ++ a :: b :: qs) k = demandWord j := by
        simpa [run, List.append_assoc] using hu
      rw [demandWord_eq_runWord] at he
      exact hab (doubling_adjacent (runWord_inj he).1.symm)
  · intro hw
    obtain ⟨ns,k,rfl⟩ : ∃ ns k, w = runWord ns k := ⟨_,_,(runWord_runs w).symm⟩
    simp only [badExpr, Language.mem_add, Language.mem_one, Language.mem_mul,
      runPrefix_mem, mismatch_mem]
    cases k with
    | succ k =>
      left; right
      exact ⟨runWord ns k, trivial, [false], rfl, by
        rw [runWord, runWord, aRun_add k 1, List.append_assoc]; rfl⟩
    | zero =>
      cases ns with
      | nil => exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
      | cons a ns =>
        by_cases ha : a = 1
        · subst a
          rcases doubling_or_mismatch 1 ns with he | ⟨ps, u, v, qs, he, hne⟩
          · exact (hw ⟨ns.length, by rw [he, demandWord_eq_runWord]⟩).elim
          · right
            refine ⟨_, ⟨_, ⟨_, ⟨ps,rfl⟩, _, ⟨u,v,hne,rfl⟩, rfl⟩, [true], rfl, rfl⟩,
              runWord qs 0, trivial, ?_⟩
            rw [he]
            simp [run, List.append_assoc]
        · cases a with
          | zero =>
            exact Or.inl (Or.inl (Or.inl (Or.inr ⟨[true],rfl,_,trivial,rfl⟩)))
          | succ a =>
            cases a with
            | zero => exact (ha rfl).elim
            | succ a =>
              exact Or.inl (Or.inl (Or.inr ⟨[false,false],rfl,_,trivial,rfl⟩))

theorem isContextFree_nonDemandContent : nonDemandContent.IsContextFree := by
  rw [← badExpr_eq]
  have ca := isContextFree_singleton [false]
  have cc := isContextFree_singleton [true]
  have ce := isContextFree_singleton ([] : List Bool)
  have hp := ca.mul ca.kstar
  have hm := (isContextFree_equalRuns.mul hp).add
    ((hp.mul isContextFree_equalRuns).mul (ce.add ca))
  exact (((ce.add (cc.mul isContextFree_redContent)).add
    ((isContextFree_singleton [false,false]).mul isContextFree_redContent)).add
    (isContextFree_redContent.mul ca)).add
    (((ca.kstar.mul cc).kstar.mul hm).mul cc |>.mul isContextFree_redContent)

end CesaroCFL
