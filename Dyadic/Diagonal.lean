import Dyadic.Effective
import Dyadic.Digits

/-! # Diagonalization by finite observations of grid cells -/
noncomputable section
namespace Dyadic
open Filter Finset

private theorem unpaid (j : ℕ) : ∃ r, ¬ Paid j r := ⟨L j, fun h => lt_irrefl _ h.1⟩

/-- The first missing certificate. No computation of this minimum is required. -/
def amount (j : ℕ) : ℕ := by classical exact Nat.find (unpaid j)

theorem amount_le (j : ℕ) : amount j ≤ L j := by
  classical
  exact Nat.find_min' (unpaid j) (fun h => lt_irrefl _ h.1)

theorem cutoff (j : ℕ) : ¬ Paid j (amount j) := by
  classical
  exact Nat.find_spec (unpaid j)

theorem paid_iff (j r : ℕ) : Paid j r ↔ r < amount j := by
  classical
  constructor
  · intro h
    by_contra! hn
    exact cutoff j ⟨hn.trans_lt h.1, h.2.1, fun s hs => h.2.2 s (hs.trans hn)⟩
  · intro h
    exact not_not.mp (Nat.find_min (unpaid j) h)

theorem amount_re : REPred (fun p : ℕ × ℕ => p.2 < amount p.1) :=
  paid_re.of_eq fun p => paid_iff p.1 p.2

def bit (j : ℕ) : ℕ := by classical exact if Halt j then 1 else 0
theorem bit_le (j : ℕ) : bit j ≤ 1 := by unfold bit; split <;> decide
theorem bit_re : REPred (fun j => 0 < bit j) := by
  apply halt_re.of_eq
  intro j
  unfold bit; split <;> simp_all

def realX : ℝ := value amount bit

private def Prior (j : ℕ) : Prop :=
  ∀ i < j.unpair.2, ∀ s < L (Nat.pair (col j) i), Seen (Nat.pair (col j) i) s

private theorem earlier_full {j m : ℕ} (hc : col j = col m)
    (ho : j.unpair.2 < m.unpair.2) (hp : 0 < amount m) : L j ≤ amount j := by
  have prior : Prior m := ((paid_iff m 0).mpr hp).2.1
  have hj : ∀ s < L j, Seen j s := by
    have he : Nat.pair (col m) j.unpair.2 = j := by rw [← hc]; exact Nat.pair_unpair j
    simpa only [he] using prior _ ho
  by_contra! h
  apply cutoff j
  refine ⟨h, ?_, fun s hs => hj _ (hs.trans_lt h)⟩
  intro i hi
  rw [hc]
  exact prior i (hi.trans ho)

/-- Even when a program is partial, each of the first E columns has
at most one nonempty incomplete block. -/
theorem exceptions (E : ℕ) :
    Set.Finite {j | col j < E ∧ 0 < amount j ∧ amount j < L j} := by
  let S := {j | col j < E ∧ 0 < amount j ∧ amount j < L j}
  let g : S → Fin E := fun j => ⟨col j.val, j.property.1⟩
  have hinj : Function.Injective g := by
    intro j m he
    have hc : col j.val = col m.val := congrArg Fin.val he
    rcases lt_trichotomy j.val.unpair.2 m.val.unpair.2 with h | h | h
    · exact False.elim (not_le.mpr j.property.2.2 (earlier_full hc h m.property.2.1))
    · apply Subtype.ext
      have hu : j.val.unpair = m.val.unpair := Prod.ext hc h
      exact (Nat.pair_unpair j.val).symm.trans (by rw [hu, Nat.pair_unpair])
    · exact False.elim (not_le.mpr m.property.2.2 (earlier_full hc.symm h j.property.2.1))
  exact Finite.of_injective g hinj

private theorem pref_mono (f : ℕ → ℕ) : Monotone (pref f) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold pref; rw [sum_range_succ]; exact le_add_of_nonneg_right (coin_pos _).le

/-- A hit is expressed using a *finite* prefix. -/
def Hit (f : ℕ → ℕ) (j r : ℕ) : Prop :=
  ∃ n v : ℕ, 2 ≤ v ∧ v % (4 * L j) = 2*r ∧
    (v : ℝ)*coin (K j+1) ≤ pref f n ∧ pref f n < ((v : ℝ)+1)*coin (K j+1)

private theorem last_hit {f : ℕ → ℕ} (hf : Name realX f) (j : ℕ) : Hit f j (amount j) := by
  obtain ⟨v,hv,hr,hl,hu⟩ := (window amount_le bit_le j).1
  have hs : Tendsto (pref f) atTop (nhds realX) := hf.2.tendsto_sum_nat
  obtain ⟨n,hn⟩ := (hs.eventually (lt_mem_nhds (show (v:ℝ)*coin (K j+1) < realX from hl))).exists
  exact ⟨n,v,hv,hr,le_of_lt hn, lt_of_le_of_lt
    (sum_le_hasSum (range n) (fun i _ => (coin_pos _).le) hf.2) hu⟩

/-- For a real name, a first missing hit would itself be witnessed by
convergence inside the open cell. Induct only on the column position. -/
private theorem all_hits {f : ℕ → ℕ} (hf : Name realX f) (e : ℕ)
    (he : ∀ j, col j = e → ∀ r, Seen j r ↔ Hit f j r) (i : ℕ) :
    ∀ r < L (Nat.pair e i), Seen (Nat.pair e i) r := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let j := Nat.pair e i
    have hc : col j = e := by simp [j, col]
    have prior : Prior j := by
      unfold Prior
      rw [hc, show j.unpair.2 = i by simp [j]]
      exact ih
    have full : L j ≤ amount j := by
      by_contra! h
      apply cutoff j
      refine ⟨h,prior,?_⟩
      intro s hs
      rcases hs.eq_or_lt with rfl | hs
      · exact (he j hc _).mpr (last_hit hf j)
      · exact ((paid_iff j s).mpr hs).2.2 s le_rfl
    intro r hr
    exact ((paid_iff j r).mpr (hr.trans_le full)).2.2 r le_rfl

private theorem blocks_to_segments {f : ℕ → ℕ} {j : ℕ}
    (h : ∀ r < L j, Hit f j r) :
    ∃ t : ℕ → ℕ, ∀ i < L j, t i ≤ t (i+1) ∧
        pref f (t i) + coin (K j+1) ≤ pref f (t (i+1)) := by
  let c := coin (K j+1)
  have hp : 0 < c := coin_pos _
  have hw (r : Fin (L j)) : ∃ n v : ℕ, 2 ≤ v ∧ v % (4 * L j) = 2*r.val ∧
      (v:ℝ)*c ≤ pref f n ∧ pref f n < ((v:ℝ)+1)*c := h r r.isLt
  choose n v hv hr hl hu using hw
  have vle (r s : Fin (L j)) (H : n r ≤ n s) : v r ≤ v s := by
    have hh := (hl r).trans_lt (((pref_mono f) H).trans_lt (hu s))
    have hlt : (v r:ℝ) < (v s:ℝ)+1 := lt_of_mul_lt_mul_right hh hp.le
    exact Nat.le_of_lt_succ (by exact_mod_cast hlt)
  have hn : Function.Injective n := by
    intro r s he
    have he' := le_antisymm (vle r s he.le) (vle s r he.ge)
    have h1 := hr r
    rw [he',hr] at h1
    exact Fin.ext (by omega)
  have even (r : Fin (L j)) : v r % 2 = 0 := by
    have he := Nat.mod_add_div (v r) (4 * L j)
    rw [hr r, mul_assoc] at he
    omega
  have sep (r s : Fin (L j)) (H : n r < n s) : pref f (n r) + c ≤ pref f (n s) := by
    have hvne : v r ≠ v s := by
      intro he
      have h1 := hr r
      rw [he,hr] at h1
      exact H.ne (congrArg n (Fin.ext (by omega) : r = s))
    have hgap : (v r:ℝ)+2 ≤ (v s:ℝ) := by
      have := vle r s H.le
      have := even r
      have := even s
      exact_mod_cast (show v r + 2 ≤ v s by omega)
    linarith only [mul_le_mul_of_nonneg_right hgap hp.le, hu r, hl s]
  let B := univ.image n
  have card : B.card = L j := by simp [B,card_image_of_injective _ hn]
  let u := B.orderEmbOfFin card
  have hu' (i : Fin (L j)) : ∃ r, n r = u i := by
    obtain ⟨r,_,hr'⟩ := mem_image.mp (B.orderEmbOfFin_mem card i)
    exact ⟨r,hr'⟩
  let t : ℕ → ℕ := fun m => if h : 0 < m ∧ m ≤ L j then u ⟨m-1, by omega⟩ else 0
  have step (m : ℕ) (hm : m < L j) : t (m+1) = u ⟨m,hm⟩ := by
    simp [t,show m+1 ≤ L j from hm]
  refine ⟨t, ?_⟩
  intro i hi
  rw [step i hi]
  cases i with
  | zero =>
    obtain ⟨r,hr'⟩ := hu' ⟨0,hi⟩
    rw [show t 0 = 0 by simp [t], ← hr']
    refine ⟨Nat.zero_le _, ?_⟩
    have hmin : (1:ℝ) ≤ v r := by exact_mod_cast (show 1 ≤ v r from le_trans (by decide) (hv r))
    have heq : pref f 0 = 0 := by simp [pref]
    rw [heq,zero_add]
    exact le_trans (by simpa using mul_le_mul_of_nonneg_right hmin hp.le) (hl r)
  | succ i =>
    have hi' : i < L j := by omega
    rw [step i hi']
    have ho : u ⟨i,hi'⟩ < u ⟨i+1,hi⟩ := u.strictMono (by exact Nat.lt_succ_self i)
    refine ⟨ho.le,?_⟩
    obtain ⟨r,hr'⟩ := hu' ⟨i,hi'⟩
    obtain ⟨s,hs'⟩ := hu' ⟨i+1,hi⟩
    rw [← hr',← hs'] at ho ⊢
    exact sep r s ho

theorem diagonal {f : ℕ → ℕ} (hf : Name realX f) :
    ∃ e : ℕ, ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∃ t : ℕ → ℕ, ∀ i < 2^(k/(e+4)),
      t i ≤ t (i+1) ∧ pref f (t i) + coin (k+1) ≤ pref f (t (i+1)) := by
  obtain ⟨e,he⟩ := index_exists hf.1
  refine ⟨e, fun N => ?_⟩
  let j := Nat.pair e N
  have hc : col j = e := by simp [j,col]
  have h : ∀ r < L j, Hit f j r :=
    fun r hr => (he j hc r).mp (all_hits hf e he N r hr)
  refine ⟨K j,(Nat.right_le_pair e N).trans (K_strict.id_le j),?_⟩
  rw [← show L j = 2^(K j/(e+4)) by unfold L A; rw [hc]]
  exact blocks_to_segments h

end Dyadic

end
