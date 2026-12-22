import Mathlib.Computability.Halting
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
/-! # Computable dyadic names and their blocks -/
namespace Dyadic
open Filter
noncomputable section

def coin (k : ℕ) : ℝ := (2:ℝ)⁻¹ ^ k
def pref (f : ℕ → ℕ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, coin (f i)
def mult (f : ℕ → ℕ) (k : ℕ) : ℕ := Nat.card {i | f i = k}
def rate (f : ℕ → ℕ) : ℝ :=
  limsup (fun k : ℕ => (mult f k : ℝ) ^ ((k : ℝ)⁻¹)) atTop

def Name (x : ℝ) (f : ℕ → ℕ) : Prop := Computable f ∧ HasSum (fun i => coin (f i)) x
def rates (x : ℝ) : Set ℝ := {r | ∃ f, Name x f ∧ rate f = r}
def Reordered (x : ℝ) : Prop :=
  ∃ f, Name x f ∧ ∃ m : ℕ → ℕ, Computable m ∧ ∀ n t : ℕ,
    (∑ k ∈ Finset.Ico (m n) t, (mult f k : ℝ) * coin k) ≤ coin n

def col (j : ℕ) := j.unpair.1
def K (j : ℕ) : ℕ := 2 ^ (j+7)
def A (j : ℕ) : ℕ := K j / (col j + 4)
def L (j : ℕ) : ℕ := 2 ^ A j
def term (a b : ℕ → ℕ) (j : ℕ) : ℝ :=
  (a j:ℝ)*coin (K j) + coin (K j+2) + (b j:ℝ)*coin (K j+3)

theorem coin_pos (k : ℕ) : 0 < coin k := by unfold coin; positivity
theorem coin_add (k d : ℕ) : coin (k+d) = coin k * coin d := pow_add _ _ _
theorem coin_succ (k : ℕ) : coin (k+1) = coin k / 2 := by
  rw [coin_add]; simp [coin, div_eq_mul_inv]
theorem coin_anti : Antitone coin := by
  intro i j h
  unfold coin
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem K_succ (j : ℕ) : K (j+1) = 2 * K j := by
  unfold K
  rw [show j+1+7 = j+7+1 by omega, pow_succ, mul_comm]
theorem K_ge (j : ℕ) : 128 ≤ K j := by
  change 2^7 ≤ 2^(j+7)
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left 7 j)
theorem K_strict : StrictMono K := strictMono_nat_of_lt_succ fun j => by
  rw [K_succ]; have := K_ge j; omega
theorem A_le (j : ℕ) : 4 * A j ≤ K j :=
  (Nat.mul_le_mul_right (A j) (Nat.le_add_left 4 (col j))).trans (Nat.mul_div_le _ _)

theorem computable_col : Computable col := Computable.fst.comp Computable.unpair
theorem computable_pow : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp
theorem computable_K : Computable K :=
  computable_pow.comp (Computable.const 2)
    (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 7))
theorem computable_A : Computable A :=
  Primrec.nat_div.to_comp.comp computable_K
    (Primrec.nat_add.to_comp.comp computable_col (Computable.const 4))
theorem computable_L : Computable L :=
  computable_pow.comp (Computable.const 2) computable_A

end
end Dyadic
