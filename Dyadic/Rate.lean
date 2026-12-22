import Dyadic.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.SetTheory.Cardinal.Finite

/-! Bounds on the limsup of the roots of the multiplicities.

Rather than splitting the series into large and small entries, we compare the
same finite segments at two bases. A bound on the multiplicities gives a
uniform geometric bound for all weighted prefixes at the larger base. -/

open Filter
open scoped BigOperators

namespace Dyadic
noncomputable section
namespace RateProof

def roots (u : ℕ → ℕ) (l : ℕ) : ℝ := (u l : ℝ) ^ ((l:ℝ)⁻¹)
def growth (u : ℕ → ℕ) : ℝ := limsup (roots u) atTop
def rootTwo (d : ℕ) : ℝ := (2 : ℝ) ^ ((d:ℝ)⁻¹)

/-- The natural-power inverse law is the only use of real exponents. -/
lemma roots_pow (u : ℕ → ℕ) {d : ℕ} (hd : 0 < d) :
    (roots u d) ^ d = (u d : ℝ) :=
  Real.rpow_inv_natCast_pow (by positivity) hd.ne'

lemma rootTwo_pow {d : ℕ} (hd : 0 < d) :
    (rootTwo d) ^ d = (2 : ℝ) :=
  Real.rpow_inv_natCast_pow (by norm_num) hd.ne'

lemma one_lt_rootTwo {d : ℕ} (hd : 0 < d) : 1 < rootTwo d :=
  Real.one_lt_rpow (by norm_num) (by positivity)

lemma rootTwo_le_two {d : ℕ} (hd : 0 < d) : rootTwo d ≤ 2 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  exact Real.rpow_le_self_of_one_le (by norm_num) (inv_le_one_of_one_le₀ hd')

lemma roots_le {u : ℕ → ℕ} {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b)
    (h : (u d : ℝ) ≤ b^d) : roots u d ≤ b := by
  by_contra! hgt
  have h1 := pow_lt_pow_left₀ hgt hb hd.ne'
  rw [roots_pow u hd] at h1
  exact (not_lt_of_ge h) h1

lemma eventual_pow_from_small_growth {u : ℕ → ℕ} {b : ℝ}
    (hu : ∀ n, (u n : ℝ) ≤ 2^n) (h : growth u < b) :
    ∀ᶠ n in atTop, (u n : ℝ) ≤ b^n := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (roots u) := by
    refine isBoundedUnder_of_eventually_le (a := 2) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact roots_le hn (by norm_num) (hu n)
  have hlt : ∀ᶠ n in atTop, roots u n < b :=
    eventually_lt_of_limsup_lt h hbdd
  filter_upwards [hlt, eventually_gt_atTop (0:ℕ)] with n hn hn0
  have hroot : 0 ≤ roots u n := by unfold roots; positivity
  have hz := pow_le_pow_left₀ hroot hn.le n
  rw [roots_pow _ hn0] at hz
  exact hz

lemma bound_from_small_growth {u : ℕ → ℕ} {b : ℝ}
    (hu : ∀ n, (u n : ℝ) ≤ 2^n) (hb : 1 < b) (h : growth u < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, (u n : ℝ) ≤ C * b^n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventual_pow_from_small_growth hu h)
  refine ⟨2^N, by positivity, fun n => ?_⟩
  have ht : (1:ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
  by_cases hn : N ≤ n
  · have h0 : 0 ≤ b := by linarith
    exact (hN n hn).trans (le_mul_of_one_le_left (by positivity) ht)
  · exact (hu n).trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show n ≤ N by omega)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb.le)))


private lemma finite_fiber {f : ℕ → ℕ} {x : ℝ}
    (hs : HasSum (fun i => coin (f i)) x) (k : ℕ) :
    {i | f i = k}.Finite := by
  have hh : Summable (fun _ : {i | f i = k} => coin k) := by
    apply (hs.summable.subtype {i | f i = k}).congr
    intro i
    exact congrArg coin i.property
  exact Set.finite_coe_iff.mp (Finite.of_summable_const
    (show 0 < coin k by unfold coin; positivity) hh)

private lemma mult_eq {f : ℕ → ℕ} {k : ℕ} (hf : {i | f i = k}.Finite) :
    mult f k = hf.toFinset.card :=
  Nat.card_eq_card_finite_toFinset hf

lemma mult_bound {f : ℕ → ℕ} {x : ℝ} (hs : HasSum (fun i => coin (f i)) x)
    (hx : x < 1) (k : ℕ) : (mult f k : ℝ) ≤ 2^k := by
  have hf := finite_fiber hs k
  have hh : (mult f k : ℝ) * coin k ≤ x := by
    calc
      _ = ∑ _ ∈ hf.toFinset, coin k := by
        rw [Finset.sum_const, nsmul_eq_mul, mult_eq hf]
      _ = ∑ i ∈ hf.toFinset, coin (f i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        have he : f i = k := hf.mem_toFinset.mp hi
        rw [he]
      _ ≤ x := sum_le_hasSum _ (fun i _ => by unfold coin; positivity) hs
  unfold coin at hh
  have hh' := hh.trans hx.le
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity),one_mul] at hh'
  exact hh'


def count (f : ℕ → ℕ) (n l : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => f i = l).card

lemma count_le_mult {f : ℕ → ℕ} {x : ℝ} (hs : HasSum (fun i => coin (f i)) x)
    (n k : ℕ) : count f n k ≤ mult f k := by
  have hf := finite_fiber hs k
  rw [mult_eq hf]
  apply Finset.card_le_card
  intro i hi
  exact hf.mem_toFinset.mpr (Finset.mem_filter.mp hi).2

def weighted (f : ℕ → ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (a⁻¹)^f i

lemma weighted_nonneg (f : ℕ → ℕ) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 ≤ weighted f a n := by
  unfold weighted
  exact Finset.sum_nonneg (fun _ _ => by positivity)

lemma weighted_expansion (f : ℕ → ℕ) (a : ℝ) (n : ℕ) :
    weighted f a n =
    ∑ l ∈ Finset.range ((Finset.range n).sup f + 1), (count f n l:ℝ) * (a⁻¹)^l := by
  let m := (Finset.range n).sup f + 1
  calc
    _ = ∑ i ∈ Finset.range n, ∑ l ∈ Finset.range m,
          if f i = l then (a⁻¹)^l else 0 := by
      unfold weighted
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hm : f i ∈ Finset.range m := by
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f:=f) hi))
      simp [hm]
    _ = ∑ l ∈ Finset.range m, ∑ i ∈ Finset.range n,
          if f i = l then (a⁻¹)^l else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl

lemma geometric_eq (q : ℝ) (n : ℕ) :
    (∑ l ∈ Finset.range n, q ^ l) * (1 - q) + q^n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linarith

/-- A growth envelope bounds all weighted prefixes by a single geometric series. -/
lemma weighted_bound {f : ℕ → ℕ} {a b C : ℝ}
    (hb : 1 < b) (hab : b < a) (hC : 0 < C)
    (h : ∀ n l, (count f n l : ℝ) ≤ C * b^l) (n : ℕ) :
    weighted f a n ≤ C / (1 - b * a⁻¹) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hratio : b * a⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ ha0, one_mul]
    exact hab
  let m := (Finset.range n).sup f + 1
  rw [weighted_expansion]
  calc
    _ ≤ ∑ l ∈ Finset.range m, C * (b*a⁻¹)^l := by
      refine Finset.sum_le_sum ?_
      intro l _
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h n l) (by positivity)
    _ = C * ∑ l ∈ Finset.range m, (b*a⁻¹)^l := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      rw [le_div_iff₀ (by linarith : 0 < 1 - b * a⁻¹), mul_assoc]
      exact mul_le_of_le_one_right hC.le (by
        have hs := geometric_eq (b*a⁻¹) m
        linarith [show 0 ≤ (b*a⁻¹)^m by positivity])

lemma weighted_diff (f : ℕ → ℕ) (a : ℝ) {m n : ℕ} (h : m ≤ n) :
    weighted f a n = (∑ i ∈ Finset.range n \ Finset.range m, (a⁻¹)^f i) + weighted f a m := by
  exact (Finset.sum_sdiff (Finset.range_mono h)).symm

lemma compare_segment {f : ℕ → ℕ} {I : Finset ℕ} {a : ℝ} {k : ℕ}
    (ha : 1 ≤ a) (ha2 : a ≤ 2)
    (h : (2:ℝ)⁻¹ ^ k ≤ ∑ i ∈ I, (2:ℝ)⁻¹ ^ f i) :
    1 ≤ a^k * ∑ i ∈ I, a⁻¹ ^ f i := by
  have ha0 : 0 < a := by linarith
  rw [Finset.mul_sum]
  by_cases hsmall : ∃ i ∈ I, f i ≤ k
  · obtain ⟨i,hi,hik⟩ := hsmall
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => a^k * a⁻¹ ^ f j)
      (fun _ _ => by positivity) hi)
    change 1 ≤ a^k * a⁻¹ ^ f i
    rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_right₀ ha hik
  · have h2 : 1 ≤ ∑ i ∈ I, (2:ℝ)^k * (2:ℝ)⁻¹ ^ f i := by
      rw [← Finset.mul_sum]
      have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^k by positivity)
      rw [inv_pow, mul_inv_cancel₀ (by positivity)] at hh
      exact hh
    refine le_trans h2 (Finset.sum_le_sum ?_)
    intro i hi
    have hf : k ≤ f i := le_of_not_gt (fun h' => hsmall ⟨i,hi,h'.le⟩)
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hf
    have hcancel (x : ℝ) (hx : 0 < x) :
        x^k * (x⁻¹)^(k+l) = (x⁻¹)^l := by
      rw [pow_add, ← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
    rw [hl, hcancel 2 (by norm_num), hcancel a ha0]
    have hanti : (2:ℝ)⁻¹ ≤ a⁻¹ := by
      rw [← one_div, ← one_div, div_le_div_iff₀ (by norm_num : (0:ℝ)<2) ha0]
      simpa using ha2
    exact pow_le_pow_left₀ (by norm_num) hanti l

lemma compare_step {f : ℕ → ℕ} {m n k : ℕ} {a : ℝ}
    (ha : 1 ≤ a) (ha2 : a ≤ 2) (hmn : m ≤ n)
    (h : weighted f 2 m + (2:ℝ)⁻¹ ^ k ≤ weighted f 2 n) :
    a^k * weighted f a m + 1 ≤ a^k * weighted f a n := by
  rw [weighted_diff f 2 hmn] at h
  have h' : (2:ℝ)⁻¹^k ≤ ∑ i ∈ Finset.range n \ Finset.range m, (2:ℝ)⁻¹ ^ f i := by linarith
  have h'' := compare_segment ha ha2 h'
  rw [weighted_diff f a hmn, mul_add]
  linarith

lemma compare_chain {f t : ℕ → ℕ} {L k : ℕ} {a : ℝ}
    (ha : 1 ≤ a) (ha2 : a ≤ 2) (ht : ∀ i < L, t i ≤ t (i+1) ∧
      weighted f 2 (t i) + (2:ℝ)⁻¹ ^ k ≤ weighted f 2 (t (i+1))) :
    (L:ℝ) ≤ a^k * weighted f a (t L) := by
  suffices hh : ∀ m ≤ L, (m:ℝ) ≤ a^k * weighted f a (t m) from hh L le_rfl
  intro m hm
  induction m with
  | zero =>
    simp only [Nat.cast_zero]
    have ha0 : 0 < a := by linarith
    exact mul_nonneg (by positivity) (weighted_nonneg _ ha0 _)
  | succ n ih =>
    obtain ⟨h1,h2⟩ := ht n hm
    have hst := compare_step ha ha2 h1 h2
    have hn := ih (Nat.le_of_succ_le hm)
    rw [Nat.cast_succ]
    linarith

/-- Eventually the completed block length beats any fixed multiple of a smaller exponential. -/
lemma final_width {d : ℕ} (hd : 0 < d) {a B : ℝ}
    (ha : 1 < a) (hSmall : a < rootTwo d) (hB : 0 < B) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → a^(k+1) * B < (2:ℝ)^(k/d) := by
  have ha0 : 0 < a := by linarith
  have hpow := pow_lt_pow_left₀ hSmall ha0.le hd.ne'
  rw [rootTwo_pow hd] at hpow
  have hq : 1 < (2:ℝ)/a^d := (one_lt_div (by positivity)).mpr hpow
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt (a^d * B) hq
  refine ⟨M*d, ?_⟩
  intro k hk
  have hlo : M ≤ k / d := (Nat.le_div_iff_mul_le hd).mpr hk
  have hup : k+1 ≤ d * (k/d) + d := by
    have h1 := Nat.mod_add_div k d
    have h2 := Nat.mod_lt k hd
    omega
  have hlim := hM.trans_le (pow_le_pow_right₀ hq.le hlo)
  rw [div_pow, lt_div_iff₀ (by positivity)] at hlim
  calc
    _ ≤ a^(d*(k/d)+d) * B :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha.le hup) hB.le
    _ = a^d * B * (a^d)^(k/d) := by rw [pow_add, pow_mul]; ring
    _ < _ := hlim

private def pot (k : ℕ) : ℝ :=
  2 * (coin (k/2) + coin ((k+1)/2))

private lemma pot_step (k : ℕ) : pot k - pot (k+1) = coin (k/2) := by
  unfold pot
  rw [show (k+1+1)/2 = k/2 + 1 by omega]
  unfold coin
  rw [pow_succ]
  ring

private lemma half_bound {f : ℕ → ℕ} {k : ℕ} (h : mult f k ≤ 2^(k/2)) :
    (mult f k : ℝ) * coin k ≤ coin (k/2) := by
  have hcast : (mult f k : ℝ) ≤ (2:ℝ)^(k/2) := by exact_mod_cast h
  calc
    _ ≤ (2:ℝ)^(k/2) * coin (k/2+k/2) :=
      mul_le_mul hcast (coin_anti (by omega)) (by unfold coin; positivity) (by positivity)
    _ = _ := by
      unfold coin
      rw [pow_add, ← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]

lemma finite_tail {f : ℕ → ℕ} {N : ℕ}
    (h : ∀ k ≥ N, mult f k ≤ 2^(k/2)) (n m : ℕ) :
    (∑ k ∈ Finset.Ico (2*n+(N+4)) m, (mult f k:ℝ) * coin k) ≤ coin n := by
  let A := 2*n+(N+4)
  have hpot : pot A ≤ coin n := by
    calc
      pot A ≤ 2 * (coin (n+2) + coin (n+2)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add (coin_anti (by unfold A; omega)) (coin_anti (by unfold A; omega))
      _ = coin n := by unfold coin; rw [pow_add]; ring
  change (∑ k ∈ Finset.Ico A m, (mult f k:ℝ) * coin k) ≤ coin n
  have htel : ∀ j ≥ A,
      (∑ k ∈ Finset.Ico A j, (mult f k:ℝ) * coin k) + pot j ≤ pot A := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [Finset.sum_Ico_succ_top hj]
      have hjN : N ≤ j := by unfold A at hj; omega
      have hs := half_bound (h j hjN)
      linarith [pot_step j]
  by_cases hm : A ≤ m
  · have hp : 0 ≤ pot m := by unfold pot coin; positivity
    linarith [htel m hm]
  · rw [Finset.Ico_eq_empty_of_le (by omega : m ≤ A),Finset.sum_empty]
    unfold coin
    positivity
end RateProof

open RateProof

/-- Completing arbitrarily large blocks rules out every smaller exponential rate. -/
theorem rate_lower {f : ℕ → ℕ} {x : ℝ}
    (hs : HasSum (fun i => coin (f i)) x) (hx : x < 1) (e : ℕ)
    (hgap : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∃ t : ℕ → ℕ,
      ∀ i < 2^(k/(e+4)), t i ≤ t (i+1) ∧
        pref f (t i) + coin (k+1) ≤ pref f (t (i+1))) :
    (2:ℝ)^(((e:ℝ)+4)⁻¹) ≤ rate f := by
  have hd : 0 < e + 4 := by omega
  have heq : (2:ℝ)^(((e:ℝ)+4)⁻¹) = rootTwo (e+4) := by
    unfold rootTwo
    simp
  rw [heq]
  change rootTwo (e+4) ≤ growth (mult f)
  by_contra! hr
  have hroot := one_lt_rootTwo hd
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hr hroot)
  obtain ⟨a,ha,ha'⟩ := exists_between hb'
  have hb0 : 1 < b := (le_max_right _ _).trans_lt hb
  have ha1 := hb0.trans ha
  have ha0 : 0 < a := by linarith
  have ha2 := ha'.le.trans (rootTwo_le_two hd)
  obtain ⟨C,hC,hbound⟩ :=
    bound_from_small_growth (mult_bound hs hx) hb0 ((le_max_left _ _).trans_lt hb)
  have hcount (n l : ℕ) : (count f n l : ℝ) ≤ C * b^l :=
    (Nat.cast_le.mpr (count_le_mult hs n l)).trans (hbound l)
  have hr' : b * a⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ ha0, one_mul]
    exact ha
  have hB : 0 < C / (1 - b * a⁻¹) := div_pos hC (sub_pos.mpr hr')
  obtain ⟨N,hN⟩ := final_width hd ha1 ha' hB
  obtain ⟨k,hk,t,ht⟩ := hgap N
  have hmany := compare_chain (f:=f) (t:=t) (k:=k+1) (L:=2^(k/(e+4))) ha1.le ha2 ht
  have hlarge := hmany.trans (mul_le_mul_of_nonneg_left
    (weighted_bound hb0 ha hC hcount _) (by positivity))
  push_cast at hlarge
  exact (not_lt_of_ge hlarge) (hN k hk)

/-- An eventual pointwise bound on the multiplicities gives the corresponding limsup bound. -/
theorem rate_upper {f : ℕ → ℕ} {d : ℕ} (hd : 0 < d)
    (h : ∀ᶠ k in Filter.atTop, mult f k ≤ 2^(k/d)) :
    rate f ≤ (2:ℝ)^((d:ℝ)⁻¹) := by
  change growth (mult f) ≤ rootTwo d
  refine limsup_le_of_le (u := roots (mult f)) ?_ ?_
  · exact isCoboundedUnder_le_of_le atTop
      (show ∀ i, (0:ℝ) ≤ roots (mult f) i from fun i => by unfold roots; positivity)
  · filter_upwards [h, eventually_gt_atTop (0:ℕ)] with k hk hk0
    have ht := one_lt_rootTwo hd
    apply roots_le hk0 (show 0 ≤ rootTwo d by linarith)
    have hcast : (mult f k : ℝ) ≤ (2:ℝ)^(k/d) := by exact_mod_cast hk
    refine hcast.trans ?_
    rw [← rootTwo_pow hd, ← pow_mul]
    exact pow_le_pow_right₀ ht.le (Nat.mul_div_le k d)

/-- A concrete tail modulus for the grouped series. -/
theorem geometric_tail {f : ℕ → ℕ}
    (h : ∀ᶠ k in Filter.atTop, mult f k ≤ 2^(k/2)) :
    ∃ C : ℕ, ∀ n m : ℕ,
      (∑ k ∈ Finset.Ico (2*n+C) m, (mult f k:ℝ)*coin k) ≤ coin n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  exact ⟨N+4, finite_tail hN⟩

end
end Dyadic
