import Dyadic.Diagonal
import Dyadic.Upper
import Dyadic.Rate

/-! # A reordered computable real without a rate-minimizing name -/
noncomputable section
namespace Dyadic
open Filter Topology

theorem in_unit : 0 < realX ∧ realX < 1 :=
  ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (value_sum amount_le bit_le).2.1,
    (value_sum amount_le bit_le).2.2⟩

/-- The positive gap depends on an index of the computable grid of f. -/
theorem strict_gap {f : ℕ → ℕ} (hf : Name realX f) : 1 < rate f := by
  obtain ⟨e, he⟩ := diagonal hf
  exact lt_of_lt_of_le (Real.one_lt_rpow (by norm_num) (by positivity))
    (rate_lower hf.2 in_unit.2 e he)

/-- The quantifiers are nonuniform in d. -/
theorem approximate (d : ℕ) (hd : 0 < d) :
    ∃ f, Name realX f ∧ ∀ᶠ k in atTop, mult f k ≤ 2^(k/d) := by
  obtain ⟨f,hc,hs,hb⟩ := upper_names (x := realX) amount_le bit_le amount_re bit_re
    exceptions (value_sum amount_le bit_le).1 d hd
  exact ⟨f,⟨hc,hs⟩,hb⟩

theorem reordered_realX : Reordered realX := by
  obtain ⟨f,hf,hb⟩ := approximate 2 (by decide)
  obtain ⟨C,hC⟩ := geometric_tail hb
  exact ⟨f,hf,fun n => 2*n+C,
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      Computable.id) (Computable.const C),hC⟩

theorem infimum : sInf (rates realX) = 1 := by
  obtain ⟨f,hf,_⟩ := approximate 1 (by decide)
  have hne : (rates realX).Nonempty := ⟨rate f, f, hf, rfl⟩
  have hlo : (1:ℝ) ∈ lowerBounds (rates realX) := by
    rintro _ ⟨g,hg,rfl⟩
    exact (strict_gap hg).le
  apply le_antisymm _ (le_csInf hne hlo)
  have ht : Tendsto (fun d : ℕ => (2:ℝ)^((d:ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x := (2:ℝ))).rpow tendsto_inverse_atTop_nhds_zero_nat
        (Or.inl (by norm_num))
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  obtain ⟨g,hg,hb⟩ := approximate d hd
  exact (csInf_le (show BddBelow (rates realX) from ⟨1,hlo⟩)
    (show rate g ∈ rates realX from ⟨g,hg,rfl⟩)).trans (rate_upper hd hb)

theorem reserved_digit (j : ℕ) : digit realX (K j + 3) = 1 ↔ Halt j := by
  change digit (value amount bit) (K j + 3) = 1 ↔ _
  rw [(window amount_le bit_le j).2]
  unfold bit
  split <;> simp_all

/-- Main theorem. Both x and the computable positions h are existential
witnesses. All names in the universal quantifier are total and computable. -/
theorem main :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ Reordered x ∧ sInf (rates x) = 1 ∧
      (∀ f, Name x f → 1 < rate f) ∧
      ∃ h : ℕ → ℕ, Computable h ∧ StrictMono h ∧ ∀ j, (digit x (h j) = 1 ↔ Halt j) := by
  refine ⟨realX,in_unit.1,in_unit.2,reordered_realX,infimum,
    fun _ hf => strict_gap hf,fun j => K j + 3,?_,?_,reserved_digit⟩
  · exact Primrec.nat_add.to_comp.comp computable_K (Computable.const 3)
  · intro i j hij
    exact Nat.add_lt_add_right (K_strict hij) 3

end Dyadic

#print axioms Dyadic.main

end
