import Dyadic.Basic
import Mathlib.Computability.Halting
import Mathlib.Logic.Equiv.Nat
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
A name using only a bounded part of the construction's final information.
The background mass 1/2 is split into one reserve coin for each possible
certificate.  Its two output slots work whether that certificate succeeds
or fails, so the enumerating function is total without a search for the
next successful certificate.
-/

namespace Dyadic
namespace Upper

open Filter
open Nat.Partrec.Code
open Encodable

/-- A computable pulse occurs exactly once when the corresponding c.e.
    test succeeds and never otherwise. -/
structure Pulse {α : Type} [Primcodable α] (P : α → Prop) where
  fire : α → ℕ → Bool
  comp : Computable₂ fire
  occurs : ∀ a, (∃ s, fire a s = true) ↔ P a
  unique : ∀ a s t, fire a s = true → fire a t = true → s = t

private theorem pulse_exists {α : Type} [Primcodable α] {P : α → Prop}
    (hp : REPred P) : Nonempty (Pulse P) := by
  classical
  unfold REPred Partrec at hp
  obtain ⟨c, hc⟩ := exists_code.mp hp
  let seen : α → ℕ → Bool := fun a s => (evaln s c (encode a)).isSome
  have comput : Computable₂ seen := by
    apply Computable₂.mk
    exact Primrec.option_isSome.to_comp.comp
      (evaln_prim.to_comp.comp
        ((Computable.snd.pair (Computable.const c)).pair
          (Computable.encode.comp Computable.fst)))
  have hmono (a : α) {s t : ℕ} (hst : s ≤ t)
      (hs : seen a s = true) : seen a t = true := by
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hs
    exact Option.isSome_iff_exists.mpr ⟨v,evaln_mono hst hv⟩
  have hseen (a : α) : (∃ s, seen a s = true) ↔ P a := by
    have hdom : (eval c (encode a)).Dom ↔ P a := by
      rw [hc]
      simp [encodek, Part.dom_iff_mem]
      exact fun _ => ⟨encode (), (), rfl⟩
    rw [← hdom, Part.dom_iff_mem]
    constructor
    · rintro ⟨s,hs⟩
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨x,evaln_sound hx⟩
    · rintro ⟨x,hx⟩
      obtain ⟨s,hs⟩ := evaln_complete.mp hx
      exact ⟨s, Option.isSome_iff_exists.mpr ⟨x,hs⟩⟩
  let pulseAt : α → ℕ → Bool := fun a s => seen a (s+1) && !(seen a s)
  have hfirst (a : α) (s : ℕ) :
      pulseAt a s = true ↔ seen a (s+1) = true ∧ seen a s = false := by
    simp [pulseAt]
  refine ⟨⟨pulseAt,?_,?_,?_⟩⟩
  · apply Computable₂.mk
    exact Primrec.and.to_comp.comp
      (comput.comp Computable.fst (Computable.succ.comp Computable.snd))
      (Primrec.not.to_comp.comp (comput.comp Computable.fst Computable.snd))
  · intro a
    rw [← hseen]
    constructor
    · rintro ⟨s,hs⟩
      exact ⟨s+1, ((hfirst a s).mp hs).1⟩
    · intro hex
      have h := Nat.find_spec hex
      cases hkey : Nat.find hex with
      | zero =>
        rw [hkey] at h
        simp [seen,evaln] at h
      | succ n =>
        rw [hkey] at h
        refine ⟨n,(hfirst a n).mpr ⟨h,?_⟩⟩
        exact Bool.eq_false_iff.mpr (Nat.find_min hex (show n < Nat.find hex by omega))
  · intro a s t hs ht
    obtain ⟨h₁,h₂⟩ := (hfirst a s).mp hs
    obtain ⟨h₃,h₄⟩ := (hfirst a t).mp ht
    rcases lt_trichotomy s t with h|h|h
    · have hh := hmono a (show s+1 ≤ t by omega) h₁
      simp [h₄] at hh
    · exact h
    · have hh := hmono a (show t+1 ≤ s by omega) h₃
      simp [h₂] at hh

private theorem cIf {α β : Type} [Primcodable α] [Primcodable β]
    {p : α → Bool} {f g : α → β} (hp : Computable p) (hf : Computable f)
    (hg : Computable g) :
    Computable fun a => if p a then f a else g a :=
  (hp.cond hf hg).of_eq fun a => by cases p a <;> rfl

private theorem cEq {α β : Type} [Primcodable α] [Primcodable β]
    {p : α → ℕ} (n : ℕ) {f g : α → β} (hp : Computable p) (hf : Computable f)
    (hg : Computable g) :
    Computable fun a => if p a = n then f a else g a := by
  have heq : Computable₂ (fun i j : ℕ => decide (i = j)) :=
    Primrec₂.to_comp Primrec.eq
  exact (cIf (heq.comp hp (Computable.const n)) hf hg).of_eq fun a => by simp

private theorem computable_finite {S : Set ℕ} (hs : S.Finite) :
    ∃ g : ℕ → Bool, Computable g ∧ ∀ j, g j = true ↔ j ∈ S := by
  classical
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => false, Computable.const false, by simp⟩
  | @insert i S _ _ ih =>
    obtain ⟨g,hg,hmem⟩ := ih
    refine ⟨fun j => if j = i then true else g j,
      cEq i Computable.id (Computable.const true) hg, ?_⟩
    intro j
    by_cases hj : j = i <;> simp [hj,hmem]

/-- Nonnegative repeated sums, with the inner sums supplied explicitly. -/
private theorem sum_rows {α β : Type} {f : α → β → ℝ} {g : α → ℝ} {x : ℝ}
    (hn : ∀ i j, 0 ≤ f i j) (hr : ∀ i, HasSum (f i) (g i))
    (hs : HasSum g x) : HasSum (fun p : α × β => f p.1 p.2) x := by
  have h₁ : ∀ i, Summable (f i) := fun i => (hr i).summable
  have h₂ : (fun i => ∑' j, f i j) = g := funext fun i => (hr i).tsum_eq
  have h : Summable (fun p : α × β => f p.1 p.2) :=
    (summable_prod_of_nonneg (f := fun p : α × β => f p.1 p.2)
      (fun p => hn p.1 p.2)).mpr
      ⟨h₁, h₂.symm ▸ hs.summable⟩
  apply h.hasSum_iff.mpr
  rw [h.tsum_prod' h₁, h₂, hs.tsum_eq]

private theorem sum_pairs {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {x : ℝ}
    (hn : ∀ i j, 0 ≤ f i j) (hr : ∀ i, HasSum (f i) (g i))
    (hs : HasSum g x) :
    HasSum (fun n : ℕ => f n.unpair.1 n.unpair.2) x :=
  (Equiv.hasSum_iff (f := fun p : ℕ × ℕ => f p.1 p.2) (a := x)
    Nat.pairEquiv.symm).mpr (sum_rows hn hr hs)

open scoped Classical in
private theorem sum_fire {p : ℕ → Bool} {z : ℝ}
    (hu : ∀ s t, p s = true → p t = true → s = t)
    (a : ℝ) (hy : z = if ∃ s, p s = true then a else 0) :
    HasSum (fun s => if p s then a else 0) z := by
  classical
  rw [hy]
  by_cases h : ∃ s, p s = true
  · rw [if_pos h]
    obtain ⟨s,hs⟩ := h
    apply (hasSum_ite_eq s a).congr_fun
    intro t
    by_cases ht : p t = true
    · simp [ht,hu t s ht hs,hs]
    · have hts : t ≠ s := by rintro rfl; exact ht hs
      simp [ht,hts]
  · rw [if_neg h]
    apply (hasSum_zero (β := ℕ) (α := ℝ)).congr_fun
    intro t
    simp [show ¬ p t = true from fun hp => h ⟨t,hp⟩]

private theorem nn_coin (k : ℕ) : 0 ≤ coin k := by
  unfold coin
  positivity

/-- The two positions assigned to a failed ticket split its reserve
    coin into two halves. For a valid ticket one of the positions
    returns the entire reserve coin and the other carries its value. -/
def emit (go : ℕ → Bool) (slot : ℕ → ℕ) (n : ℕ) : ℕ :=
  if go n.div2 then (if n.bodd then slot n.div2 else n.div2 + 2)
  else n.div2 + 3

private theorem computable_emit {go : ℕ → Bool} {slot : ℕ → ℕ}
    (hu : Computable go) (hc : Computable slot) : Computable (emit go slot) := by
  exact cIf (hu.comp Computable.nat_div2)
    (cIf Computable.nat_bodd (hc.comp Computable.nat_div2)
      (Primrec.nat_add.to_comp.comp Computable.nat_div2 (Computable.const 2)))
    (Primrec.nat_add.to_comp.comp Computable.nat_div2 (Computable.const 3))

private theorem sum_emit {go : ℕ → Bool} {slot : ℕ → ℕ} {x : ℝ}
    (hs : HasSum (fun n => if go n then coin (slot n) else 0) (x - 1/2)) :
    HasSum (fun n => coin (emit go slot n)) x := by
  have hreserve : HasSum (fun n => coin (n+2)) (1/2) := by
    have hgeom := hasSum_geometric_of_lt_one
      (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
    convert hgeom.mul_right ((2:ℝ)⁻¹ ^ 2) using 1
    · funext n; simp [coin, pow_add]
    · norm_num
  have h := hreserve.add hs
  rw [show (1:ℝ)/2 + (x - 1/2) = x by ring] at h
  let e : ℕ × Bool ≃ ℕ :=
    (Equiv.prodComm ℕ Bool).trans Equiv.boolProdNatEquivNat
  apply e.hasSum_iff.mp
  apply sum_rows (f := fun n b => coin (emit go slot (Nat.bit b n)))
      (fun _ _ => nn_coin _) _ h
  intro n
  convert hasSum_fintype (fun b => coin (emit go slot (Nat.bit b n))) using 1
  rw [Fintype.sum_bool]
  cases hg : go n <;> simp [emit,hg,coin,pow_add,Nat.bodd_bit,Nat.div2_bit] <;> ring

/-- For blocks kept in unary, one ticket is issued for each payment.
    For the other blocks, the first payment witnesses final saturation. -/
def den (raw : ℕ → Bool) (j : ℕ) : ℕ :=
  if raw j then K j else K j - A j

def width (a : ℕ → ℕ) (raw : ℕ → Bool) (j : ℕ) : ℕ :=
  if raw j then a j else min 1 (a j)

private theorem compressed_eq {a : ℕ → ℕ} {raw : ℕ → Bool}
    (ha : ∀ j, a j ≤ L j)
    (hex : ∀ j, 0 < a j → a j < L j → raw j = true) (j : ℕ) :
    (width a raw j : ℝ) * coin (den raw j) = (a j : ℝ) * coin (K j) := by
  cases h : raw j with
  | true => simp [width,den,h]
  | false =>
    by_cases hz : a j = 0
    · simp [width,den,h,hz]
    have heq : a j = L j := by
      have := ha j
      by_contra hne
      have ht := hex j (by omega) (by omega)
      simp [h] at ht
    have hm : min 1 (a j) = 1 := by omega
    simp only [width, den, h, Bool.false_eq_true, ↓reduceIte, hm, Nat.cast_one, one_mul]
    rw [heq]
    have hak : A j ≤ K j := by have := A_le j; omega
    have hc : coin (K j) = coin (A j) * coin (K j - A j) := by
      simp only [coin, ← pow_add, Nat.add_sub_of_le hak]
    rw [hc, ← mul_assoc]
    simp [L,coin]

variable {a b : ℕ → ℕ}
abbrev AP (a : ℕ → ℕ) := Pulse (fun p : ℕ × ℕ => p.2 < a p.1)
abbrev BP (b : ℕ → ℕ) := Pulse (fun j => 0 < b j)

/-- Tickets 0 and 1 are reserved, the tickets starting at 2 count payments. -/
def check (raw : ℕ → Bool) (u : AP a) (v : BP b) (j r s : ℕ) : Bool :=
  if r = 0 then s == 0 else
  if r = 1 then v.fire j s else
  (raw j || r == 2) && u.fire (j,r-2) s

def place (raw : ℕ → Bool) (j r : ℕ) : ℕ :=
  if r = 0 then K j + 2 else
  if r = 1 then K j + 3 else den raw j

def go (raw : ℕ → Bool) (u : AP a) (v : BP b) (n : ℕ) : Bool :=
  check raw u v n.unpair.1 n.unpair.2.unpair.1 n.unpair.2.unpair.2

def slot (raw : ℕ → Bool) (n : ℕ) : ℕ :=
  place raw n.unpair.1 n.unpair.2.unpair.1

private theorem computable_go {raw : ℕ → Bool} (u : AP a) (v : BP b)
    (h : Computable raw) : Computable (go raw u v) := by
  have hj : Computable (fun n : ℕ => n.unpair.1) := Computable.fst.comp Computable.unpair
  have ht : Computable (fun n : ℕ => n.unpair.2.unpair) :=
    Computable.unpair.comp (Computable.snd.comp Computable.unpair)
  have hr := Computable.fst.comp ht
  have hs := Computable.snd.comp ht
  have hv := v.comp.comp hj hs
  have hu := u.comp.comp (hj.pair (Primrec.nat_sub.to_comp.comp hr (Computable.const 2))) hs
  exact cEq 0 hr (Primrec.beq.to_comp.comp hs (Computable.const 0))
    (cEq 1 hr hv (Primrec.and.to_comp.comp
      (Primrec.or.to_comp.comp (h.comp hj) (Primrec.beq.to_comp.comp hr (Computable.const 2))) hu))

private theorem computable_slot {raw : ℕ → Bool} (h : Computable raw) :
    Computable (slot raw) := by
  have hj : Computable (fun n : ℕ => n.unpair.1) := Computable.fst.comp Computable.unpair
  have hr : Computable (fun n : ℕ => n.unpair.2.unpair.1) :=
    hj.comp (Computable.snd.comp Computable.unpair)
  have hk := computable_K.comp hj
  exact cEq 0 hr (Primrec.nat_add.to_comp.comp hk (Computable.const 2))
    (cEq 1 hr (Primrec.nat_add.to_comp.comp hk (Computable.const 3))
      (cIf (h.comp hj) hk (Primrec.nat_sub.to_comp.comp hk (computable_A.comp hj))))

private theorem check_unique (raw : ℕ → Bool) (u : AP a) (v : BP b)
    (j r s t : ℕ) (hs : check raw u v j r s = true)
    (ht : check raw u v j r t = true) : s = t := by
  by_cases h₀ : r = 0
  · simp [check,h₀] at hs ht; omega
  by_cases h₁ : r = 1
  · simp [check,h₀,h₁] at hs ht
    exact v.unique j s t hs ht
  simp only [check, h₀,h₁,↓reduceIte,Bool.and_eq_true] at hs ht
  exact u.unique (j,r-2) s t hs.2 ht.2

private theorem check_occurs (raw : ℕ → Bool) (u : AP a) (v : BP b)
    (j i : ℕ) :
    (∃ s, check raw u v j (i+2) s = true) ↔ i < width a raw j := by
  simp only [check, Nat.add_sub_cancel, Nat.succ_ne_zero, Nat.succ.injEq, ↓reduceIte,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, exists_and_left, u.occurs]
  cases h : raw j <;> simp [width,h]

noncomputable def value (raw : ℕ → Bool) (a b : ℕ → ℕ) (j r : ℕ) : ℝ :=
  if r = 0 then coin (K j+2) else
  if r = 1 then (b j : ℝ) * coin (K j+3) else
  if r-2 < width a raw j then coin (den raw j) else 0

noncomputable def price (raw : ℕ → Bool) (u : AP a) (v : BP b)
    (j r s : ℕ) : ℝ :=
  if check raw u v j r s then coin (place raw j r) else 0

private theorem sum_ticket (raw : ℕ → Bool) (u : AP a) (v : BP b)
    (hb : ∀ j, b j ≤ 1) (j r : ℕ) :
    HasSum (price raw u v j r) (value raw a b j r) := by
  classical
  apply sum_fire (check_unique raw u v j r) (coin (place raw j r))
  rcases r with _|(_|i)
  · simp [check,place,value]
  · have : b j = 0 ∨ b j = 1 := by have := hb j; omega
    rw [show (∃ s, check raw u v j 1 s = true) ↔ 0 < b j by
      simpa [check] using v.occurs j]
    rcases this with h|h <;> simp [value,place,h]
  · simp [check_occurs,place,value]

private theorem sum_level {raw : ℕ → Bool} (ha : ∀ j, a j ≤ L j)
    (hex : ∀ j, 0 < a j → a j < L j → raw j = true) (j : ℕ) :
    HasSum (value raw a b j) (term a b j) := by
  apply (hasSum_nat_add_iff' 2).mp
  have h0 : HasSum (fun i : ℕ => if i < width a raw j then coin (den raw j) else 0)
      ((width a raw j : ℝ) * coin (den raw j)) := by
    have hh := hasSum_sum_of_ne_finset_zero
      (s := Finset.range (width a raw j))
      (f := fun i => if i < width a raw j then coin (den raw j) else 0)
      (fun i hi => if_neg (by simpa using hi))
    simpa [Finset.sum_congr rfl (show ∀ i ∈ Finset.range (width a raw j),
       (if i < width a raw j then coin (den raw j) else 0) = coin (den raw j)
       from fun _ hi => if_pos (Finset.mem_range.mp hi))] using hh
  rw [compressed_eq ha hex j] at h0
  have he : term a b j - ∑ i ∈ Finset.range 2, value raw a b j i =
      (a j : ℝ) * coin (K j) := by
    simp [Finset.sum_range_succ, term, value]
  rw [he]
  exact h0.congr_fun (fun i => by simp [value])

private theorem sum_total {x : ℝ} {raw : ℕ → Bool} (ha : ∀ j, a j ≤ L j)
    (hb : ∀ j, b j ≤ 1) (hex : ∀ j, 0 < a j → a j < L j → raw j = true)
    (u : AP a) (v : BP b) (hx : HasSum (term a b) (x - 1/2)) :
    HasSum (fun n => coin (emit (go raw u v) (slot raw) n)) x := by
  apply sum_emit
  have hn (j r s : ℕ) : 0 ≤ price raw u v j r s := by
    unfold price; split; exact nn_coin _; exact le_rfl
  have hr (j : ℕ) : HasSum (fun m : ℕ => price raw u v j m.unpair.1 m.unpair.2)
      (term a b j) :=
    sum_pairs (hn j) (sum_ticket raw u v hb j) (sum_level ha hex j)
  exact sum_pairs (f := fun j m => price raw u v j m.unpair.1 m.unpair.2)
    (fun j _ => hn j _ _) hr hx

private theorem place_bounds (raw : ℕ → Bool) (j r : ℕ) :
    K j - A j ≤ place raw j r ∧ place raw j r ≤ K j + 3 := by
  unfold place den
  split_ifs <;> omega

private theorem place_lt (raw : ℕ → Bool) {i j : ℕ} (r s : ℕ) (h : i < j) :
    place raw i r < place raw j s := by
  have hk := K_strict.monotone (show i+1 ≤ j from h)
  rw [K_succ] at hk
  have := K_ge i
  have hA := A_le j
  have h1 := (place_bounds raw i r).2
  have h2 := (place_bounds raw j s).1
  omega

/-- A block and a ticket determine the unique successful stage. The
    numerical exponent alone determines the block, by separation. -/
private theorem go_inj (raw : ℕ → Bool) (u : AP a) (v : BP b) (n m : ℕ)
    (hn : go raw u v n = true) (hm : go raw u v m = true)
    (hk : slot raw n = slot raw m)
    (ht : n.unpair.2.unpair.1 = m.unpair.2.unpair.1) : n = m := by
  unfold slot at hk
  have hrow : n.unpair.1 = m.unpair.1 := by
    rcases lt_trichotomy n.unpair.1 m.unpair.1 with h|h|h
    · exact False.elim ((place_lt raw _ _ h).ne hk)
    · exact h
    · exact False.elim ((place_lt raw _ _ h).ne hk.symm)
  unfold go at hn hm
  rw [hrow,ht] at hn
  have hs := check_unique raw u v _ _ _ _ hn hm
  have htail : n.unpair.2 = m.unpair.2 := by
    apply Nat.pairEquiv.symm.injective
    exact Prod.ext ht hs
  apply Nat.pairEquiv.symm.injective
  exact Prod.ext hrow htail

/-- Indices 0,1,2 distinguish the three possible reserve coins of a
    given exponent.  The remaining labels encode the ticket number. -/
def serial (active : ℕ → Bool) (i : ℕ) : ℕ :=
  if active i.div2 then
    (if i.bodd then i.div2.unpair.2.unpair.1 + 3 else 0)
  else (if i.bodd then 1 else 2)

private theorem emit_inj (raw : ℕ → Bool) (u : AP a) (v : BP b) (i t : ℕ)
    (hk : emit (go raw u v) (slot raw) i = emit (go raw u v) (slot raw) t)
    (hs : serial (go raw u v) i = serial (go raw u v) t) : i = t := by
  suffices h : i.bodd = t.bodd ∧ i.div2 = t.div2 by
    calc
      i = Nat.bit i.bodd i.div2 := (Nat.bit_decomp i).symm
      _ = Nat.bit t.bodd t.div2 := by rw [h.1,h.2]
      _ = t := Nat.bit_decomp t
  cases h1 : go raw u v i.div2 <;> cases h2 : go raw u v t.div2 <;>
    cases h3 : i.bodd <;> cases h4 : t.bodd <;>
      simp [emit,serial,h1,h2,h3,h4] at hk hs ⊢ <;> try omega
  exact go_inj raw u v _ _ h1 h2 hk hs

private theorem width_bound {d M k : ℕ} {raw : ℕ → Bool}
    (ha : ∀ j, a j ≤ L j) (hd : 0 < d)
    (hsmall : ∀ j, col j < 2*d → raw j = true → K j + 3 ≤ M)
    (hM : M < k) (hk : 6*d ≤ k)
    (j r : ℕ) (he : place raw j r = k) :
    width a raw j + 5 ≤ 2^(k/d) := by
  cases h : raw j with
  | false =>
    have hdiv : 3 ≤ k/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
    have ht := Nat.pow_le_pow_right (show 0 < 2 by decide) hdiv
    simp [width,h]
    omega
  | true =>
    have hl := (place_bounds raw j r).1
    have hu := (place_bounds raw j r).2
    have hc : 2*d ≤ col j := by
      by_contra! hlt
      have := hsmall j hlt h
      omega
    have hp : (col j + 4) * A j ≤ K j := Nat.mul_div_le _ _
    have h1 := Nat.mul_le_mul_right (A j) hc
    have hdiv : A j + 3 ≤ k/d := by
      apply (Nat.le_div_iff_mul_le hd).mpr
      rw [Nat.add_mul, Nat.mul_comm (A j)]
      rw [Nat.add_mul] at hp
      rw [Nat.mul_assoc] at h1
      omega
    calc
      width a raw j + 5 ≤ 2^A j + 5 := by simpa [width,h,L] using ha j
      _ ≤ 2^(A j + 3) := by
        rw [pow_add]
        have hpos : 0 < (2:ℕ)^A j := by positivity
        norm_num
        omega
      _ ≤ 2^(k/d) := Nat.pow_le_pow_right (by decide) hdiv

private theorem check_bound (raw : ℕ → Bool) (u : AP a) (v : BP b)
    (j r s : ℕ) (ht : check raw u v j r s = true) :
    r < width a raw j + 2 := by
  rcases r with _|(_|i)
  · omega
  · omega
  · have := (check_occurs raw u v j i).mp ⟨s,ht⟩
    omega

private theorem serial_bound {d M k : ℕ} {raw : ℕ → Bool}
    (ha : ∀ j, a j ≤ L j) (hd : 0 < d)
    (hsmall : ∀ j, col j < 2*d → raw j = true → K j + 3 ≤ M)
    (hM : M < k) (hk : 6*d ≤ k) (u : AP a) (v : BP b)
    (i : ℕ) (he : emit (go raw u v) (slot raw) i = k) :
    serial (go raw u v) i < 2^(k/d) := by
  have hdiv : 3 ≤ k/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have ht : 2^3 ≤ (2:ℕ)^(k/d) := Nat.pow_le_pow_right (by decide) hdiv
  cases h1 : go raw u v i.div2 <;> cases h2 : i.bodd <;>
    simp [emit,serial,h1,h2] at he ⊢ <;> try omega
  have h3 := check_bound raw u v i.div2.unpair.1
    i.div2.unpair.2.unpair.1 i.div2.unpair.2.unpair.2 h1
  have h4 := width_bound ha hd hsmall hM hk i.div2.unpair.1
    i.div2.unpair.2.unpair.1 he
  omega

private theorem mult_bound {d M k : ℕ} {raw : ℕ → Bool}
    (ha : ∀ j, a j ≤ L j) (hd : 0 < d)
    (hsmall : ∀ j, col j < 2*d → raw j = true → K j + 3 ≤ M)
    (hM : M < k) (hk : 6*d ≤ k) (u : AP a) (v : BP b) :
    mult (emit (go raw u v) (slot raw)) k ≤ 2^(k/d) := by
  let S : Set ℕ := {i | emit (go raw u v) (slot raw) i = k}
  let ix : S → Fin (2^(k/d)) :=
    fun i => ⟨serial (go raw u v) i.1, serial_bound ha hd hsmall hM hk u v i.1 i.2⟩
  have hi : Function.Injective ix := by
    intro p q he
    apply Subtype.ext
    exact emit_inj raw u v _ _ (p.2.trans q.2.symm) (congrArg Fin.val he)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    Nat.card_le_card_of_injective ix hi

end Upper

open Filter Upper

/-- For every accuracy parameter we have a computable name.  Only a finite
    set of exceptional block indices is needed, and no algorithm extracting
    these indices uniformly from the accuracy parameter is asserted. -/
theorem upper_names {a b : ℕ → ℕ} {x : ℝ} (ha : ∀ j, a j ≤ L j)
    (hb : ∀ j, b j ≤ 1)
    (pa : REPred (fun p : ℕ × ℕ => p.2 < a p.1))
    (pb : REPred (fun j => 0 < b j))
    (exc : ∀ E : ℕ, Set.Finite {j | col j < E ∧ 0 < a j ∧ a j < L j})
    (hx : HasSum (term a b) (x - 1/2)) (d : ℕ) (hd : 0 < d) :
    ∃ f : ℕ → ℕ, Computable f ∧ HasSum (fun i => coin (f i)) x ∧
      ∀ᶠ k in Filter.atTop, mult f k ≤ 2^(k/d) := by
  obtain ⟨u⟩ := pulse_exists pa
  obtain ⟨v⟩ := pulse_exists pb
  obtain ⟨g,hg,hmem⟩ := computable_finite (exc (2*d))
  let raw := fun j => g j || decide (2*d ≤ col j)
  have hle : Computable₂ (fun n m : ℕ => decide (n ≤ m)) :=
    Primrec₂.to_comp Primrec.nat_le
  have hr : Computable raw :=
    Primrec.or.to_comp.comp hg (hle.comp (Computable.const (2*d)) computable_col)
  have hex (j : ℕ) (h1 : 0 < a j) (h2 : a j < L j) : raw j = true := by
    simp only [raw,Bool.or_eq_true,hmem,Set.mem_setOf_eq,decide_eq_true_eq]
    omega
  refine ⟨emit (go raw u v) (slot raw),
    computable_emit (computable_go u v hr) (computable_slot hr),
    sum_total ha hb hex u v hx, ?_⟩
  obtain ⟨M,hM⟩ := ((exc (2*d)).image (fun j => K j + 3)).bddAbove
  have hsmall (j : ℕ) (h1 : col j < 2*d) (h2 : raw j = true) :
      K j + 3 ≤ M := by
    have hg' : g j = true := by simpa [raw,not_le.mpr h1] using h2
    exact hM (Set.mem_image_of_mem _ ((hmem j).mp hg'))
  filter_upwards [eventually_gt_atTop M, eventually_ge_atTop (6*d)] with k hk hkd
  exact mult_bound ha hd hsmall hk hkd u v

end Dyadic
