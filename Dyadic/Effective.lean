import Dyadic.Basic

/-!
# Effective tests for the dyadic construction

We diagonalize against the program computing the *integer part* of a scaled
prefix sum.  This avoids an interpreter with real-valued inputs or outputs.
The predicate 'Paid' is semidecidable: all its tests are finite conjunctions
of semidecidable conditions.
-/

namespace Dyadic

open Nat.Partrec (Code)
open Denumerable (ofNat)
open Encodable (encode)

/-- The universal partial function, indexed by natural numbers. -/
def program (e a : ℕ) : Part ℕ := Code.eval (ofNat Code e) a

/-- Diagonal halting for this same numbering of the programs. -/
def Halt (j : ℕ) : Prop := (program j j).Dom

theorem halt_re : REPred Halt :=
  (Code.eval_part.comp (Computable.ofNat Code) Computable.id).dom_re

/-- A putative decider yields a program halting exactly on negative answers. -/
theorem halt_not_computable : ¬ ComputablePred Halt := by
  intro h
  obtain ⟨f, hf, hf'⟩ := ComputablePred.computable_iff.mp h
  have hp : Partrec (fun j => cond (f j) Part.none (Part.some (0 : ℕ))) :=
    Partrec.cond hf Partrec.none (Partrec.const' (Part.some 0))
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hp)
  have bad : Halt (encode c) ↔ f (encode c) = true := by rw [hf']
  unfold Halt program at bad
  rw [Denumerable.ofNat_encode, hc] at bad
  cases hh : f (encode c) <;> simp [hh] at bad

/-- The program belonging to this column hits a nonzero grid point
with the prescribed residue. -/
def Seen (j r : ℕ) : Prop :=
  ∃ n v : ℕ, v ∈ program (col j) (Nat.pair (K j) n) ∧
    2 ≤ v ∧ v % (4 * L j) = 2 * r

/-- An initial segment of payments in the present block, after all
preceding blocks in the same column have been completed. -/
def Paid (j r : ℕ) : Prop :=
  r < L j ∧
    (∀ i < j.unpair.2, ∀ s < L (Nat.pair (col j) i), Seen (Nat.pair (col j) i) s) ∧
    ∀ s ≤ r, Seen j s

/-! ## Closure lemmas for computability and semidecidability -/

section Computations

variable {α β : Type} [Primcodable α] [Primcodable β]

private theorem cSum {b : α → ℕ} {g : α → ℕ → ℕ}
    (hb : Computable b) (hg : Computable₂ g) :
    Computable (fun a => ∑ i ∈ Finset.range (b a), g a i) := by
  have step : Computable₂ (fun a : α => fun q : ℕ × ℕ => q.2 + g a q.1) :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine (Computable.nat_rec hb (Computable.const 0) step).of_eq ?_
  intro a
  generalize b a = n
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, ih]

private theorem cpLe {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred (fun a => f a ≤ g a) :=
  ⟨inferInstance, (show Primrec₂ (fun x y : ℕ => decide (x ≤ y)) from
    Primrec.nat_le).to_comp.comp hf hg⟩

private theorem cpEq [DecidableEq β] {f g : α → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred (fun a => f a = g a) :=
  ⟨inferInstance, (show Primrec₂ (fun x y : β => decide (x = y)) from
    Primrec.eq).to_comp.comp hf hg⟩

private theorem cpAnd {p q : α → Prop} (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun a => p a ∧ q a) := by
  obtain ⟨ip, hp⟩ := hp
  obtain ⟨iq, hq⟩ := hq
  exact ⟨inferInstance, (Primrec.and.to_comp.comp hp hq).of_eq fun a => by simp⟩

private theorem reEx {p : α × ℕ → Prop} (hp : ComputablePred p) :
    REPred (fun a => ∃ n, p (a, n)) := by
  obtain ⟨ip, hp⟩ := hp
  refine (Partrec.rfind hp.to₂.partrec₂).dom_re.of_eq ?_
  intro a
  simp [Nat.rfind_dom, Part.mem_some_iff]

private theorem reComp {p : β → Prop} {f : α → β} (hp : REPred p) (hf : Computable f) :
    REPred (fun a => p (f a)) := by
  unfold REPred at *
  exact hp.comp hf

private def test (p : Prop) : Part Unit := Part.assert p (fun _ => Part.some ())

private theorem test_dom (p : Prop) : (test p).Dom ↔ p := by
  simp [test, Part.assert]

private theorem reAnd {p q : α → Prop} (hp : REPred p) (hq : REPred q) :
    REPred (fun a => p a ∧ q a) := by
  have h₁ : Partrec (fun a => test (p a)) := hp
  have h₂ : Partrec (fun a => test (q a)) := hq
  have h : Partrec (fun a => (test (p a)).bind fun _ => test (q a)) :=
    h₁.bind (h₂.comp Computable.fst).to₂
  exact h.dom_re.of_eq (fun a => by simp [Part.bind_dom, test_dom])

/-- Sequentially run finitely many semidecisions.  The resulting computation
terminates exactly when all of them succeed. -/
private theorem reAll {p : α × ℕ → Prop} {b : α → ℕ}
    (hb : Computable b) (hp : REPred p) :
    REPred (fun a => ∀ i < b a, p (a, i)) := by
  let step : α → ℕ × Unit → Part Unit := fun a z => test (p (a, z.1))
  have hs : Partrec₂ step := by
    have h : Partrec (fun z => test (p z)) := hp
    exact (h.comp (Computable.fst.pair (Computable.fst.comp Computable.snd))).to₂
  let run (a : α) (n : ℕ) : Part Unit :=
    Nat.rec (motive := fun _ => Part Unit) (Part.some ())
      (fun i prev => prev.bind fun u => step a (i, u)) n
  have hr : Partrec (fun a => run a (b a)) :=
    Partrec.nat_rec hb (Computable.const ()).partrec hs
  refine hr.dom_re.of_eq ?_
  intro a
  change (run a (b a)).Dom ↔ ∀ i < b a, p (a, i)
  generalize b a = n
  induction n with
  | zero => simp [run]
  | succ n ih =>
    change ((run a n).bind fun u => step a (n, u)).Dom ↔ _
    rw [Part.bind_dom]
    simp only [step, test_dom, exists_prop, ih]
    constructor
    · rintro ⟨left, last⟩ i hi
      by_cases h : i = n
      · exact h.symm ▸ last
      · exact left i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

end Computations

/-! ## Witnessing 'Seen' and 'Paid'

The time bound, the prefix length and the output of a run are packed
in a single natural number.  Only finite computations are inspected. -/

private def witnessed (z : (ℕ × ℕ) × ℕ) : Prop :=
  let j := z.1.1
  let r := z.1.2
  let t := z.2.unpair.1
  let n := z.2.unpair.2.unpair.1
  let v := z.2.unpair.2.unpair.2
  Code.evaln t (ofNat Code (col j)) (Nat.pair (K j) n) = some v ∧
    2 ≤ v ∧ v % (4 * L j) = 2 * r

private theorem witnessed_comp : ComputablePred witnessed := by
  have j : Computable (fun z : (ℕ × ℕ) × ℕ => z.1.1) :=
    Computable.fst.comp Computable.fst
  have r : Computable (fun z : (ℕ × ℕ) × ℕ => z.1.2) :=
    Computable.snd.comp Computable.fst
  have w : Computable (fun z : (ℕ × ℕ) × ℕ => z.2.unpair) :=
    Computable.unpair.comp Computable.snd
  have t := Computable.fst.comp w
  have rest := Computable.unpair.comp (Computable.snd.comp w)
  have n := Computable.fst.comp rest
  have v := Computable.snd.comp rest
  have he := (Computable.ofNat Code).comp (computable_col.comp j)
  have ha := Primrec₂.natPair.to_comp.comp (computable_K.comp j) n
  have hv := Code.evaln_prim.to_comp.comp ((t.pair he).pair ha)
  exact cpAnd (cpEq hv (Computable.option_some.comp v))
    (cpAnd (cpLe (Computable.const 2) v)
      (cpEq (Primrec.nat_mod.to_comp.comp v
        (Primrec.nat_mul.to_comp.comp (Computable.const 4) (computable_L.comp j)))
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) r)))

theorem seen_re : REPred (fun p : ℕ × ℕ => Seen p.1 p.2) := by
  refine (reEx witnessed_comp).of_eq ?_
  rintro ⟨j,r⟩
  constructor
  · rintro ⟨w,hv,hle,hmod⟩
    exact ⟨w.unpair.2.unpair.1, w.unpair.2.unpair.2, Code.evaln_sound hv, hle, hmod⟩
  · rintro ⟨n,v,hv,hle,hmod⟩
    obtain ⟨t,ht⟩ := Code.evaln_complete.mp hv
    refine ⟨Nat.pair t (Nat.pair n v), ?_⟩
    simpa [witnessed] using (show Code.evaln t (ofNat Code (col j)) (Nat.pair (K j) n)
      = some v ∧ 2 ≤ v ∧ v % (4 * L j) = 2 * r from ⟨ht, hle, hmod⟩)

theorem paid_re : REPred (fun p : ℕ × ℕ => Paid p.1 p.2) := by
  have prev : Computable (fun z : (ℕ × ℕ) × ℕ => Nat.pair (col z.1.1) z.2) :=
    Primrec₂.natPair.to_comp.comp
      (computable_col.comp (Computable.fst.comp Computable.fst)) Computable.snd
  have allPrev := reAll (computable_L.comp prev)
    (reComp seen_re ((prev.comp Computable.fst).pair Computable.snd))
  have hp := reAll (Computable.snd.comp (Computable.unpair.comp
    (show Computable (fun z : ℕ × ℕ => z.1) from Computable.fst))) allPrev
  have last : REPred (fun z : ℕ × ℕ => ∀ i < z.2 + 1, Seen z.1 i) :=
    reAll (Computable.succ.comp Computable.snd)
      (reComp seen_re ((Computable.fst.comp Computable.fst).pair Computable.snd))
  have small : REPred (fun z : ℕ × ℕ => z.2 + 1 ≤ L z.1) :=
    (cpLe (Computable.succ.comp Computable.snd) (computable_L.comp Computable.fst)).to_re
  refine (reAnd small (reAnd hp last)).of_eq ?_
  intro z
  simp [Paid, Nat.succ_le_iff, Nat.lt_succ_iff]

/-! ## Integer arithmetic for an arbitrary computable prefix

Use the sum of the finitely many exponents as a common exponent.  This
rough bound is enough and is computable by natural number recursion. -/

private def commonExp (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, f i

private def numerator (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, 2 ^ (commonExp f n - f i)

private def grid (f : ℕ → ℕ) (k n : ℕ) : ℕ :=
  (2 ^ (k + 1) * numerator f n) / 2 ^ commonExp f n

private theorem computable_grid {f : ℕ → ℕ} (hf : Computable f) :
    Computable₂ (grid f) := by
  have he : Computable (commonExp f) :=
    cSum Computable.id (hf.comp Computable.snd).to₂
  have hn : Computable (numerator f) :=
    cSum Computable.id (computable_pow.comp (Computable.const 2)
      (Primrec.nat_sub.to_comp.comp (he.comp Computable.fst) (hf.comp Computable.snd))).to₂
  exact (Primrec.nat_div.to_comp.comp
    (Primrec.nat_mul.to_comp.comp
      (computable_pow.comp (Computable.const 2) (Computable.succ.comp Computable.fst))
      (hn.comp Computable.snd))
    (computable_pow.comp (Computable.const 2) (he.comp Computable.snd))).to₂

private theorem numerator_eq (f : ℕ → ℕ) (n : ℕ) :
    (numerator f n : ℝ) = ((2 ^ commonExp f n : ℕ) : ℝ) * pref f n := by
  unfold numerator pref
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hle : f i ≤ commonExp f n :=
    Finset.single_le_sum (f := f) (fun j _ => Nat.zero_le _) hi
  have hp : (2 : ℝ) ^ commonExp f n =
      (2 : ℝ) ^ (commonExp f n - f i) * (2 : ℝ) ^ f i := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  simp only [Nat.cast_pow, Nat.cast_ofNat, coin, inv_pow]
  rw [hp]
  field_simp

private theorem grid_bounds (f : ℕ → ℕ) (k n : ℕ) :
    (grid f k n : ℝ) * coin (k+1) ≤ pref f n ∧
    pref f n < ((grid f k n : ℝ) + 1) * coin (k+1) := by
  let D : ℕ := 2 ^ commonExp f n
  let M : ℕ := 2 ^ (k+1) * numerator f n
  have hd : 0 < D := by unfold D; positivity
  have lower : grid f k n * D ≤ M := Nat.div_mul_le_self M D
  have upper : M < (grid f k n + 1) * D := by
    rw [Nat.succ_mul]
    exact Nat.lt_div_mul_add hd
  have he : 0 < (D : ℝ) * (2 : ℝ) ^ (k + 1) := by positivity
  have hc : coin (k+1) * ((D : ℝ) * (2 : ℝ) ^ (k + 1)) = (D : ℝ) := by
    rw [mul_left_comm]
    simp [coin, inv_pow]
  have hm : pref f n * ((D : ℝ) * (2 : ℝ) ^ (k + 1)) = (M : ℝ) := by
    unfold M D
    rw [Nat.cast_mul, numerator_eq, Nat.cast_pow (2 : ℕ) (k + 1), Nat.cast_ofNat]
    ring
  constructor
  · rw [← mul_le_mul_iff_of_pos_right he, mul_assoc, hc, hm]
    exact_mod_cast lower
  · rw [← mul_lt_mul_iff_of_pos_right he, mul_assoc, hc, hm]
    exact_mod_cast upper

private theorem grid_eq_iff (f : ℕ → ℕ) (k n v : ℕ) :
    v = grid f k n ↔
    (v : ℝ) * coin (k+1) ≤ pref f n ∧
    pref f n < ((v : ℝ) + 1) * coin (k+1) := by
  have unique (i j : ℕ) (hi : (i : ℝ) * coin (k+1) ≤ pref f n)
      (hj : pref f n < ((j : ℝ) + 1) * coin (k+1)) : i ≤ j := by
    by_contra! h
    have hz : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hz (coin_pos _).le).trans hi)) hj
  have hg := grid_bounds f k n
  constructor
  · rintro rfl
    exact hg
  · exact fun hv => Nat.le_antisymm (unique _ _ hv.1 hg.2) (unique _ _ hg.1 hv.2)

/-- Any computable name supplies a column.  On that column the abstract
semidecision is precisely occurrence in an interval of the real grid. -/
theorem index_exists {f : ℕ → ℕ} (hf : Computable f) :
    ∃ e : ℕ, ∀ j, col j = e → ∀ r, (Seen j r ↔
      ∃ n v : ℕ, 2 ≤ v ∧ v % (4 * L j) = 2*r ∧
        (v : ℝ) * coin (K j+1) ≤ pref f n ∧
        pref f n < ((v : ℝ) + 1) * coin (K j+1)) := by
  let g (p : ℕ) := grid f p.unpair.1 p.unpair.2
  have hg : Computable g := (computable_grid hf).comp
    (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair)
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hg.partrec)
  refine ⟨encode c, ?_⟩
  intro j hj r
  have heval (n v : ℕ) :
      v ∈ program (col j) (Nat.pair (K j) n) ↔ v = grid f (K j) n := by
    unfold program
    rw [hj, Denumerable.ofNat_encode, hc]
    change v ∈ Part.some (g (Nat.pair (K j) n)) ↔ _
    simp [g]
  unfold Seen
  constructor
  · rintro ⟨n,v,hv,hmin,heq⟩
    exact ⟨n,v,hmin,heq,(grid_eq_iff _ _ _ _).mp ((heval _ _).mp hv)⟩
  · rintro ⟨n,v,hmin,heq,hlo,hhi⟩
    exact ⟨n,v,(heval _ _).mpr ((grid_eq_iff _ _ _ _).mpr ⟨hlo,hhi⟩),hmin,heq⟩

end Dyadic
