import Dyadic.Basic

/-! # Separation of blocks
The digit at K j + 2 is always one. This places the limit strictly inside
a mesh interval of width 2^(-K j - 1). The digit at K j + 3 carries b j.
-/
noncomputable section
namespace Dyadic
open Finset

def value (a b : ℕ → ℕ) : ℝ := 1/2 + ∑' j, term a b j
def digit (x : ℝ) (k : ℕ) : ℕ := ⌊x / coin k⌋₊ % 2

theorem coin_scale {i m : ℕ} (h : i ≤ m) :
    coin i = ((2 ^ (m-i) : ℕ) : ℝ) * coin m := by
  conv_rhs => arg 2; rw [← Nat.sub_add_cancel h, coin_add]
  push_cast
  unfold coin
  rw [← mul_assoc, ← mul_pow]
  norm_num

variable {a b : ℕ → ℕ}

theorem term_nn (a b : ℕ → ℕ) (j : ℕ) : 0 ≤ term a b j := by
  unfold term coin
  positivity

theorem term_cap (ha : ∀ j, a j ≤ L j) (hb : ∀ j, b j ≤ 1) (j : ℕ) :
    term a b j ≤ 2 * coin (K j - A j) := by
  have h := A_le j
  have eq : coin (K j - A j) = (L j : ℝ) * coin (K j) := by
    rw [coin_scale (Nat.sub_le (K j) (A j)), show K j - (K j - A j) = A j by omega]
    rfl
  have h₁ : (a j : ℝ) * coin (K j) ≤ coin (K j - A j) := by
    rw [eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha j) (coin_pos _).le
  have h₂ : (b j : ℝ) * coin (K j+3) ≤ coin (K j+2) :=
    calc
      _ ≤ 1 * coin (K j+3) := mul_le_mul_of_nonneg_right
         (by exact_mod_cast hb j) (coin_pos _).le
      _ ≤ _ := by rw [one_mul]; exact coin_anti (by omega)
  have h₃ : 2 * coin (K j+2) ≤ coin (K j - A j) := by
    rw [show K j+2 = K j+1+1 by omega, coin_succ (K j+1)]
    linarith only [coin_anti (show K j - A j ≤ K j + 1 by omega)]
  unfold term
  linarith only [h₁,h₂,h₃]

private theorem growth (j i : ℕ) : K j + 2*i ≤ K (i+j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show i+1+j = i+j+1 by omega, K_succ]
    have := K_ge (i+j)
    omega

private theorem tail_bound (ha : ∀ j, a j ≤ L j) (hb : ∀ j, b j ≤ 1)
    (j c : ℕ) (hc : 4*c ≤ 3 * K j) :
    Summable (fun i => term a b (i+j)) ∧
    (∑' i, term a b (i+j)) ≤ 4 * coin c := by
  have hs : HasSum coin 2 := by
    exact (show HasSum (fun i : ℕ => ((2:ℝ)⁻¹)^i) 2 from by
      convert hasSum_geometric_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num) using 1
      norm_num)
  have ht := hs.mul_left (2 * coin c)
  have hle (i : ℕ) : term a b (i+j) ≤ 2 * coin c * coin i := by
    rw [mul_assoc, ← coin_add]
    apply (term_cap ha hb _).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply coin_anti
    have := A_le (i+j)
    have := growth j i
    omega
  have h := ht.summable.of_nonneg_of_le (fun i => term_nn a b (i+j)) hle
  exact ⟨h, (h.tsum_le_tsum hle ht.summable).trans (by rw [ht.tsum_eq]; linarith)⟩

theorem value_sum (ha : ∀ j, a j ≤ L j) (hb : ∀ j, b j ≤ 1) :
    HasSum (term a b) (value a b - 1/2) ∧ 1/2 ≤ value a b ∧ value a b < 1 := by
  obtain ⟨hs, ht⟩ := tail_bound ha hb 0 5 (by have := K_ge 0; omega)
  simp only [Nat.add_zero] at hs ht
  unfold value
  refine ⟨by simpa using hs.hasSum, le_add_of_nonneg_right (tsum_nonneg (term_nn a b)), ?_⟩
  norm_num [coin] at ht
  linarith

private theorem tail_small (ha : ∀ j, a j ≤ L j) (hb : ∀ j, b j ≤ 1) (j : ℕ) :
    (∑' i, term a b (i+(j+1))) < coin (K j + 3) := by
  have ht := (tail_bound ha hb (j+1) (K j+6) (by rw [K_succ]; have := K_ge j; omega)).2
  apply lt_of_le_of_lt ht
  rw [coin_add, coin_add]
  norm_num [show coin 6 = 1/64 by norm_num [coin], show coin 3 = 1/8 by norm_num [coin]]
  linarith [coin_pos (K j)]

private theorem whole_prefix (a b : ℕ → ℕ) (j : ℕ) :
    ∃ n : ℕ, 1/2 + ∑ i ∈ range j, term a b i =
      (n : ℝ) * coin (K j - A j - 1) := by
  let m := K j - A j - 1
  have h₀ : 1 ≤ m := by unfold m; have := K_ge j; have := A_le j; omega
  have h (i : ℕ) (hi : i ∈ range j) : ∃ n : ℕ, term a b i = (n:ℝ) * coin m := by
    have hk := K_strict.monotone (show i+1 ≤ j from mem_range.mp hi)
    rw [K_succ] at hk
    have h' : K i+3 ≤ m := by unfold m; have := K_ge i; have := A_le j; omega
    refine ⟨a i * 2^(m-K i) + 2^(m-(K i+2)) + b i * 2^(m-(K i+3)), ?_⟩
    unfold term
    rw [coin_scale (show K i ≤ m by omega), coin_scale (show K i+2 ≤ m by omega),
        coin_scale h']
    push_cast
    ring
  choose! f hf using h
  refine ⟨2^(m-1) + ∑ i ∈ range j, f i, ?_⟩
  have half : (1:ℝ)/2 = ((2^(m-1):ℕ):ℝ) * coin m := by
    rw [← coin_scale h₀]; norm_num [coin]
  rw [half, sum_congr rfl hf, ← sum_mul, ← add_mul, Nat.cast_add, Nat.cast_sum]

/-- The two projections of a block. The first is an open cell, which
makes the same grid value observable on converging finite prefixes. -/
theorem window (ha : ∀ j, a j ≤ L j) (hb : ∀ j, b j ≤ 1) (j : ℕ) :
    (∃ v : ℕ, 2 ≤ v ∧ v % (4 * L j) = 2 * a j ∧
      (v:ℝ)*coin (K j+1) < value a b ∧
      value a b < ((v:ℝ)+1)*coin (K j+1)) ∧
    digit (value a b) (K j+3) = b j := by
  obtain ⟨n, hn⟩ := whole_prefix a b j
  let v := n * (4 * L j) + 2 * a j
  let c := coin (K j+3)
  let t := ∑' i, term a b (i+(j+1))
  have hp : 0 < c := coin_pos _
  have ht : 0 ≤ t := tsum_nonneg fun i => term_nn a b _
  have hlt : t < c := tail_small ha hb j
  have hc : coin (K j+1) = 4*c := by
    unfold c
    rw [show K j+3 = K j+1+1+1 by omega, coin_succ (K j+1+1), coin_succ (K j+1)]
    ring
  have hpref : 1/2 + ∑ i ∈ range j, term a b i =
      ((n*(4*L j):ℕ):ℝ) * coin (K j+1) := by
    have hk := A_le j
    rw [hn, coin_scale (show K j - A j - 1 ≤ K j+1 by omega),
        show K j + 1 - (K j - A j - 1) = A j+2 by have := K_ge j; omega]
    unfold L
    push_cast
    rw [pow_add]
    ring
  have hx : value a b = ((v:ℝ)*4+2+(b j:ℝ))*c + t := by
    have h := (value_sum ha hb).1.summable.sum_add_tsum_nat_add (j+1)
    rw [sum_range_succ] at h
    change 1/2 + ∑' i, term a b i = _
    rw [← h, ← add_assoc, ← add_assoc, hpref]
    change _ + term a b j + t = _
    have h2 : coin (K j+2) = 2*c := by
      rw [show K j+2 = K j+1+1 by omega, coin_succ (K j+1), hc]; ring
    have h1 : coin (K j) = 8*c := by rw [coin_succ] at hc; linarith
    unfold term
    rw [h1, h2, hc]
    change _ + (_ + _ + _ * c) + t = _
    unfold v
    push_cast
    ring
  have hb' : (b j:ℝ) * c ≤ c := by
    simpa using mul_le_mul_of_nonneg_right (show (b j : ℝ) ≤ 1 by exact_mod_cast hb j) hp.le
  have hb0 : 0 ≤ (b j:ℝ) * c := by positivity
  have up : value a b < ((v:ℝ)+1)*coin (K j+1) := by
    rw [hc]; linarith only [hx, hlt, hb']
  constructor
  · refine ⟨v, ?_, ?_, ?_, up⟩
    · by_contra! hv
      have hv' : (v:ℝ) ≤ 1 := by exact_mod_cast (show v ≤ 1 by omega)
      have h₁ := coin_anti (show 3 ≤ K j + 1 by have := K_ge j; omega)
      norm_num [show coin 3 = 1/8 by norm_num [coin]] at h₁
      linarith only [(value_sum ha hb).2.1, up, h₁, mul_le_mul_of_nonneg_right hv' (coin_pos (K j+1)).le]
    · have h := ha j
      have : 0 < L j := by unfold L; positivity
      unfold v
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · rw [hc]; linarith only [hx, hp, ht, hb0]
  · have heq : ⌊value a b / c⌋₊ = v * 4 + 2 + b j := by
      apply (Nat.floor_eq_iff (div_nonneg (by linarith [(value_sum ha hb).2.1]) hp.le)).mpr
      push_cast
      rw [le_div_iff₀ hp, div_lt_iff₀ hp]
      constructor <;> linarith only [hx, ht, hlt]
    change ⌊value a b / c⌋₊ % 2 = b j
    rw [heq]; have := hb j; omega

end Dyadic

end
