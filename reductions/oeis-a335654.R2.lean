import OMAStatements.S_oeis_a335654
import Mathlib

/-!
# A335654: a reduction to bounded prime exponents

For each prime power p^(k+1) dividing a smallest counterexample, with
cofactor B, one has p ≤ B, and k < 2s whenever p^s > 2B². For bounded B
this leaves only finitely many primes and exponents. The two remaining
questions ask for divisibility by 8 and by 9 on this restricted domain.

The prime bound uses the divisors B/2 and B/3. Exponent descent follows
by dividing a large quadruple by p and bounding quadruples that use a
small specified entry. All arithmetic is over positive integers.

Credit: @Jarshen. Source question: Michel Lagneau, https://oeis.org/A335654 .
The co-divisor classification for a ≤ 10 and the implication from 72 to
the divisor-count conjecture below are @perturbedmuffin's work (desk note
565543 and https://github.com/lefttosolve2/open-math-agents/pull/146706 ,
commit 84d1db488ab7eea254ce828210bc2656c585d1d3, Apache-2.0).
-/
namespace OMA.R_oeis_a335654_R2
open OMA.S_oeis_a335654

/-- Prove divisibility by 8 on the restricted domain. -/
def H1 : Prop := ∀ m : ℕ, InSeq m →
    (∀ p B k : ℕ, p.Prime → m = B*p^(k+1) → p ≤ B ∧ ∀ s : ℕ, 2*B^2 < p^s → k < 2*s) →
    8 ∣ m

/-- Prove divisibility by 9 on the restricted domain. -/
def H2 : Prop := ∀ m : ℕ, InSeq m →
    (∀ p B k : ℕ, p.Prime → m = B*p^(k+1) → p ≤ B ∧ ∀ s : ℕ, 2*B^2 < p^s → k < 2*s) →
    9 ∣ m

/-! ### The co-divisor equation `1/a^2 = 1/b^2 + 1/c^2 + 1/d^2` with `a ≤ 10` -/

/-- The finite table behind `classify`, as one Boolean check over the admissible triples
`(a, b, c)` with `a ≤ 10`. For such a triple the last index is determined by `d ^ 2 = q`. Either `q`
is the square of one of the two solutions (or of a number `≤ c`), or `q` lies strictly between two
consecutive squares. `r` is a Newton candidate for the integer square root, used only as a
certificate. -/
theorem table (r : ℕ → ℕ)
    (hr : r = fun q => if q ≤ 1 then q else
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun g => g)
        (fun _ ih g => if (g + q / g) / 2 < g then ih ((g + q / g) / 2) else g) 100 q) :
    ((List.range 11).all fun a => (List.range 18).all fun b =>
      !(decide (a < b) && decide (b ^ 2 < 3 * a ^ 2)) || (List.range 241).all fun c =>
        !(decide (b < c) && decide (c ^ 2 * b ^ 2 < 2 * a ^ 2 * b ^ 2 + c ^ 2 * a ^ 2) &&
            decide (a ^ 2 * (b ^ 2 + c ^ 2) < b ^ 2 * c ^ 2) &&
            decide (a ^ 2 * b ^ 2 * c ^ 2 % (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2)) = 0)) ||
          (if r (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) *
                r (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) =
              a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2)) then
            decide (a = 6 ∧ b = 7 ∧ c = 14 ∧
              r (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) = 21) ||
            decide (a = 8 ∧ b = 9 ∧ c = 18 ∧
              r (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) = 72) ||
            decide (r (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) ≤ c)
          else
            decide (r (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) *
                r (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) <
              a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) &&
            decide (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2)) <
              (r (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) + 1) *
                (r (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) + 1)))) =
      true := by
  subst hr
  decide +kernel

/-- The co-divisor equation `1/a^2 = 1/b^2 + 1/c^2 + 1/d^2` with `a < b < c < d` and `a ≤ 10`
has exactly the solutions `(6, 7, 14, 21)` and `(8, 9, 18, 72)`. -/
theorem classify {a b c d : ℕ} (ha : a ≤ 10) (ha0 : 0 < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d)
    (heq : a ^ 2 * (b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 + c ^ 2 * d ^ 2) = b ^ 2 * c ^ 2 * d ^ 2) :
    (a = 6 ∧ b = 7 ∧ c = 14 ∧ d = 21) ∨ (a = 8 ∧ b = 9 ∧ c = 18 ∧ d = 72) := by
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  have hexp : b ^ 2 * c ^ 2 * d ^ 2 =
      a ^ 2 * b ^ 2 * c ^ 2 + a ^ 2 * b ^ 2 * d ^ 2 + a ^ 2 * c ^ 2 * d ^ 2 := by
    rw [← heq]; ring
  have hb : b ^ 2 < 3 * a ^ 2 := by
    have hbd : b ^ 2 < d ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    have hbc2 : b ^ 2 < c ^ 2 := Nat.pow_lt_pow_left hbc (by norm_num)
    have h1 : (a ^ 2 * c ^ 2) * b ^ 2 < (a ^ 2 * c ^ 2) * d ^ 2 :=
      Nat.mul_lt_mul_of_pos_left hbd (by positivity)
    have h2 : (a ^ 2 * d ^ 2) * b ^ 2 < (a ^ 2 * d ^ 2) * c ^ 2 :=
      Nat.mul_lt_mul_of_pos_left hbc2 (by positivity)
    have h3 : b ^ 2 * (c ^ 2 * d ^ 2) < 3 * a ^ 2 * (c ^ 2 * d ^ 2) := by
      have e : b ^ 2 * (c ^ 2 * d ^ 2) = b ^ 2 * c ^ 2 * d ^ 2 := by ring
      rw [e, hexp]
      nlinarith
    exact Nat.lt_of_mul_lt_mul_right h3
  have hc : c ^ 2 * b ^ 2 < 2 * a ^ 2 * b ^ 2 + c ^ 2 * a ^ 2 := by
    have hcd2 : c ^ 2 < d ^ 2 := Nat.pow_lt_pow_left hcd (by norm_num)
    have h1 : (a ^ 2 * b ^ 2) * c ^ 2 < (a ^ 2 * b ^ 2) * d ^ 2 :=
      Nat.mul_lt_mul_of_pos_left hcd2 (by positivity)
    have h3 : (c ^ 2 * b ^ 2) * d ^ 2 < (2 * a ^ 2 * b ^ 2 + c ^ 2 * a ^ 2) * d ^ 2 := by
      have e : (c ^ 2 * b ^ 2) * d ^ 2 = b ^ 2 * c ^ 2 * d ^ 2 := by ring
      rw [e, hexp]
      nlinarith
    exact Nat.lt_of_mul_lt_mul_right h3
  have ha2 : a ^ 2 ≤ 100 := by nlinarith
  have hb18 : b < 18 := by nlinarith
  have hb2 : b ^ 2 ≤ 289 := by nlinarith
  have hab2 : a ^ 2 + 1 ≤ b ^ 2 := by nlinarith
  have hc1 : c ^ 2 * (a ^ 2 + 1) ≤ c ^ 2 * b ^ 2 := Nat.mul_le_mul_left _ hab2
  have hc2' : a ^ 2 * b ^ 2 ≤ 100 * 289 := Nat.mul_le_mul ha2 hb2
  have hc2 : c ^ 2 < 57800 := by nlinarith
  have hc241 : c < 241 := by nlinarith
  have hrel : d ^ 2 * (b ^ 2 * c ^ 2) =
      a ^ 2 * b ^ 2 * c ^ 2 + d ^ 2 * (a ^ 2 * (b ^ 2 + c ^ 2)) := by
    calc d ^ 2 * (b ^ 2 * c ^ 2) = b ^ 2 * c ^ 2 * d ^ 2 := by ring
      _ = a ^ 2 * (b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 + c ^ 2 * d ^ 2) := heq.symm
      _ = a ^ 2 * b ^ 2 * c ^ 2 + d ^ 2 * (a ^ 2 * (b ^ 2 + c ^ 2)) := by ring
  have hN : 0 < a ^ 2 * b ^ 2 * c ^ 2 := by positivity
  have hPQ : a ^ 2 * (b ^ 2 + c ^ 2) < b ^ 2 * c ^ 2 := by
    by_contra hcon
    push Not at hcon
    have : d ^ 2 * (b ^ 2 * c ^ 2) ≤ d ^ 2 * (a ^ 2 * (b ^ 2 + c ^ 2)) :=
      Nat.mul_le_mul_left _ hcon
    omega
  have hD : (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2)) * d ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 := by
    rw [Nat.sub_mul]
    have e1 : b ^ 2 * c ^ 2 * d ^ 2 = d ^ 2 * (b ^ 2 * c ^ 2) := by ring
    have e2 : a ^ 2 * (b ^ 2 + c ^ 2) * d ^ 2 = d ^ 2 * (a ^ 2 * (b ^ 2 + c ^ 2)) := by ring
    rw [e1, e2]
    omega
  have hmod : a ^ 2 * b ^ 2 * c ^ 2 % (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2)) = 0 := by
    rw [← hD]; exact Nat.mul_mod_right _ _
  have hq : a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2)) = d ^ 2 := by
    rw [← hD]; exact Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hPQ)
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, r = fun q => if q ≤ 1 then q else
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun g => g)
        (fun _ ih g => if (g + q / g) / 2 < g then ih ((g + q / g) / 2) else g) 100 q :=
    ⟨_, rfl⟩
  have h := table r hr
  simp only [List.all_eq_true, List.mem_range] at h
  have h3 := h a (by omega) b hb18
  simp only [hab, hb, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    List.all_eq_true, List.mem_range] at h3
  have h4 := h3 c hc241
  simp only [hbc, hc, hPQ, hmod, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    hq] at h4
  by_cases hs : r (d ^ 2) * r (d ^ 2) = d ^ 2
  · rw [if_pos hs] at h4
    have hsd : r (d ^ 2) = d := Nat.mul_self_inj.mp (hs.trans (sq d))
    rw [hsd] at h4
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h4
    rcases h4 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr h
    · omega
  · rw [if_neg hs] at h4
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
    obtain ⟨e1, e2⟩ := h4
    generalize r (d ^ 2) = s at e1 e2
    rw [sq] at e1 e2
    have h5 : s < d := Nat.mul_self_lt_mul_self_iff.mp e1
    have h6 : d < s + 1 := Nat.mul_self_lt_mul_self_iff.mp e2
    omega

/-! ### Quadruples of divisors -/

theorem lt_hyp {x y z w : ℕ} (hx : 0 < x) (heq : x ^ 2 + y ^ 2 + z ^ 2 = w ^ 2) : z < w := by
  by_contra h
  push Not at h
  have h1 : w ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left h 2
  have h2 : 0 < x ^ 2 := by positivity
  have h3 : 0 ≤ y ^ 2 := Nat.zero_le _
  omega

/-- A quadruple of divisors of `m` whose largest entry `w` satisfies `m ≤ 10 w` is
`m/21, m/14, m/7, m/6` or `m/72, m/18, m/9, m/8`. -/
theorem quad_classify {m x y z w : ℕ} (hm : 0 < m) (hx : x ∣ m) (hy : y ∣ m) (hz : z ∣ m)
    (hw : w ∣ m) (hxy : x < y) (hyz : y < z) (heq : x ^ 2 + y ^ 2 + z ^ 2 = w ^ 2)
    (hlarge : m ≤ 10 * w) :
    (m = 6 * w ∧ m = 7 * z ∧ m = 14 * y ∧ m = 21 * x) ∨
      (m = 8 * w ∧ m = 9 * z ∧ m = 18 * y ∧ m = 72 * x) := by
  have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hx hm
  have hzw : z < w := lt_hyp hx0 heq
  obtain ⟨d, hd⟩ := hx
  obtain ⟨c, hc⟩ := hy
  obtain ⟨b, hb⟩ := hz
  obtain ⟨a, ha⟩ := hw
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, mul_zero] at ha; omega
    · exact h
  have hab : a < b := by nlinarith
  have hbc : b < c := by nlinarith
  have hcd : c < d := by nlinarith
  have ha10 : a ≤ 10 := by
    have hw0 : 0 < w := by omega
    have : w * a ≤ w * 10 := by rw [← ha]; omega
    exact Nat.le_of_mul_le_mul_left this hw0
  have key : a ^ 2 * (b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 + c ^ 2 * d ^ 2) = b ^ 2 * c ^ 2 * d ^ 2 := by
    have hm2 : 0 < m ^ 2 := by positivity
    apply Nat.eq_of_mul_eq_mul_left hm2
    have e1 : m ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) = (a * b * c * d) ^ 2 * x ^ 2 := by rw [hd]; ring
    have e2 : m ^ 2 * (a ^ 2 * b ^ 2 * d ^ 2) = (a * b * c * d) ^ 2 * y ^ 2 := by rw [hc]; ring
    have e3 : m ^ 2 * (a ^ 2 * c ^ 2 * d ^ 2) = (a * b * c * d) ^ 2 * z ^ 2 := by rw [hb]; ring
    have e4 : m ^ 2 * (b ^ 2 * c ^ 2 * d ^ 2) = (a * b * c * d) ^ 2 * w ^ 2 := by rw [ha]; ring
    calc m ^ 2 * (a ^ 2 * (b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 + c ^ 2 * d ^ 2))
        = m ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) + m ^ 2 * (a ^ 2 * b ^ 2 * d ^ 2) +
            m ^ 2 * (a ^ 2 * c ^ 2 * d ^ 2) := by ring
      _ = (a * b * c * d) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by rw [e1, e2, e3]; ring
      _ = (a * b * c * d) ^ 2 * w ^ 2 := by rw [heq]
      _ = m ^ 2 * (b ^ 2 * c ^ 2 * d ^ 2) := by rw [e4]
  rcases classify ha10 ha0 hab hbc hcd key with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · left; exact ⟨by omega, by omega, by omega, by omega⟩
  · right; exact ⟨by omega, by omega, by omega, by omega⟩

theorem quad_mem {m x y z w e : ℕ} (hm : m ≠ 0) (hx : x ∣ m) (hy : y ∣ m) (hz : z ∣ m)
    (hw : w ∣ m) (hxy : x < y) (hyz : y < z) (heq : x ^ 2 + y ^ 2 + z ^ 2 = w ^ 2)
    (he : e = x ∨ e = y ∨ e = z ∨ e = w) : e ∈ quadElems m := by
  unfold quadElems
  rw [Finset.mem_filter]
  have hed : e ∣ m := by rcases he with rfl | rfl | rfl | rfl <;> assumption
  exact ⟨Nat.mem_divisors.mpr ⟨hed, hm⟩, x, Nat.mem_divisors.mpr ⟨hx, hm⟩,
    y, Nat.mem_divisors.mpr ⟨hy, hm⟩, z, Nat.mem_divisors.mpr ⟨hz, hm⟩,
    w, Nat.mem_divisors.mpr ⟨hw, hm⟩, hxy, hyz, heq, he⟩

/-- An element `e` of a quadruple of divisors with `m ≤ 10 e` is `m/j` for
`j ∈ {6, 7, 14, 21, 8, 9, 18, 72}`. -/
theorem elem_index {m e : ℕ} (hm : 0 < m) (he : e ∈ quadElems m) (hlarge : m ≤ 10 * e) :
    m = 6 * e ∨ m = 7 * e ∨ m = 14 * e ∨ m = 21 * e ∨
      m = 8 * e ∨ m = 9 * e ∨ m = 18 * e ∨ m = 72 * e := by
  unfold quadElems at he
  rw [Finset.mem_filter] at he
  obtain ⟨_, x, hx, y, hy, z, hz, w, hw, hxy, hyz, heq, hex⟩ := he
  rw [Nat.mem_divisors] at hx hy hz hw
  have hzw : z < w := lt_hyp (Nat.pos_of_dvd_of_pos hx.1 hm) heq
  have hew : e ≤ w := by rcases hex with rfl | rfl | rfl | rfl <;> omega
  have hlw : m ≤ 10 * w := by omega
  rcases quad_classify hm hx.1 hy.1 hz.1 hw.1 hxy hyz heq hlw with
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    rcases hex with rfl | rfl | rfl | rfl <;> omega

/-! ### `firstDivisors` is an initial segment -/

theorem take_closed {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) (hnd : l.Nodup) {k e e' : ℕ}
    (he : e ∈ l.take k) (he' : e' ∈ l) (hle : e' ≤ e) : e' ∈ l.take k := by
  have hsplit := List.take_append_drop k l
  rw [← hsplit] at hl hnd he'
  rw [List.mem_append] at he'
  rcases he' with h | h
  · exact h
  · exfalso
    have h1 := (List.pairwise_append.mp hl).2.2 e he e' h
    have h2 := (List.nodup_append.mp hnd).2.2 e he e' h
    omega

theorem first_closed {m k e e' : ℕ} (he : e ∈ firstDivisors m k) (he' : e' ∈ m.divisors)
    (hle : e' ≤ e) : e' ∈ firstDivisors m k := by
  unfold firstDivisors at he ⊢
  rw [List.mem_toFinset] at he ⊢
  exact take_closed (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _) he
    ((Finset.mem_sort _).mpr he') hle

theorem card_first {m k : ℕ} (hk : k ≤ m.divisors.card) : (firstDivisors m k).card = k := by
  unfold firstDivisors
  rw [List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).sublist (List.take_sublist _ _)),
    List.length_take, Finset.length_sort]
  omega

/-! ### Conjecture 2 from `72 ∣ m` -/

theorem conj2_of {m k : ℕ} (hm : 0 < m) (h72 : 72 ∣ m) (hg : Good m k) :
    k = m.divisors.card - 4 ∨ k = m.divisors.card - 5 := by
  obtain ⟨_, hk, hQ⟩ := hg
  obtain ⟨t, rfl⟩ := h72
  have ht : 0 < t := by omega
  have hm0 : 72 * t ≠ 0 := by omega
  -- `m/8 = 9t` is in `quadElems` via `(t, 4t, 8t, 9t)`.
  have h9 : 9 * t ∈ quadElems (72 * t) :=
    quad_mem (x := t) (y := 4 * t) (z := 8 * t) (w := 9 * t) hm0 ⟨72, by ring⟩ ⟨18, by ring⟩
      ⟨9, by ring⟩ ⟨8, by ring⟩ (by omega) (by omega) (by ring) (Or.inr (Or.inr (Or.inr rfl)))
  -- Every divisor `≤ m/8` is in `quadElems`.
  have hlow : ∀ e ∈ (72 * t).divisors, e ≤ 9 * t → e ∈ quadElems (72 * t) := by
    intro e he hle
    rw [hQ] at h9 ⊢
    exact first_closed h9 he hle
  -- `5 ∤ m`, since `m/10` would be in `quadElems`.
  have h5 : ¬ 5 ∣ 72 * t := by
    intro h5
    have h5t : 5 ∣ t := (Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 5 72)).mp h5
    obtain ⟨u, rfl⟩ := h5t
    have hmem : 36 * u ∈ quadElems (72 * (5 * u)) := by
      apply hlow
      · exact Nat.mem_divisors.mpr ⟨⟨10, by ring⟩, hm0⟩
      · omega
    have := elem_index hm hmem (by omega)
    omega
  -- The complement.
  set C := (72 * t).divisors \ quadElems (72 * t) with hC
  have hsub : quadElems (72 * t) ⊆ (72 * t).divisors := Finset.filter_subset _ _
  have hcardC : C.card = (72 * t).divisors.card - k := by
    rw [hC, Finset.card_sdiff_of_subset hsub, hQ, card_first hk.le]
  have hnot : ∀ e, 18 * t ≤ e → e ∉ quadElems (72 * t) := by
    intro e he hmem
    have := elem_index hm hmem (by omega)
    omega
  have hS4 : [72 * t, 36 * t, 24 * t, 18 * t].toFinset ⊆ C := by
    intro e he
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [hC, Finset.mem_sdiff]
    refine ⟨Nat.mem_divisors.mpr ⟨?_, hm0⟩, hnot e (by omega)⟩
    rcases he with rfl | rfl | rfl | rfl
    · exact dvd_rfl
    · exact ⟨2, by ring⟩
    · exact ⟨3, by ring⟩
    · exact ⟨4, by ring⟩
  have hS5 : C ⊆ [72 * t, 36 * t, 24 * t, 18 * t, 12 * t].toFinset := by
    intro e he
    rw [hC, Finset.mem_sdiff] at he
    obtain ⟨hed, hnq⟩ := he
    have hgt : 9 * t < e := by
      by_contra hle
      exact hnq (hlow e hed (by omega))
    obtain ⟨j, hj⟩ := (Nat.mem_divisors.mp hed).1
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h, mul_zero] at hj; omega
      · exact h
    have hj8 : j < 8 := by nlinarith
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    interval_cases j
    · omega
    · omega
    · omega
    · omega
    · exact absurd ⟨e, by omega⟩ h5
    · omega
    · exfalso
      have hs : t = 7 * (t / 7) := by omega
      set s := t / 7
      have he72 : e = 72 * s := by omega
      apply hnq
      have hm' : 72 * t = 504 * s := by omega
      rw [hm']
      have hs0 : 504 * s ≠ 0 := by omega
      exact quad_mem (x := 24 * s) (y := 36 * s) (z := 72 * s) (w := 84 * s) hs0 ⟨21, by ring⟩
        ⟨14, by ring⟩ ⟨7, by ring⟩ ⟨6, by ring⟩ (by omega) (by omega) (by ring)
        (Or.inr (Or.inr (Or.inl he72)))
  have h4 : 4 ≤ C.card := by
    have hc4 : [72 * t, 36 * t, 24 * t, 18 * t].toFinset.card = 4 := by
      rw [List.toFinset_card_of_nodup]
      · rfl
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
          List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega
    rw [← hc4]
    exact Finset.card_le_card hS4
  have h5' : C.card ≤ 5 :=
    (Finset.card_le_card hS5).trans (List.toFinset_card_le _)
  omega

theorem lifted {m e s t : ℕ} (hs : 0 < s) (ht : 0 < t) (mem : e ∈ quadElems m) :
    s*e ∈ quadElems (s*m*t) := by
  obtain ⟨he, x,hx,y,hy,z,hz,w,hw,hxy,hyz,eqn,h⟩ := Finset.mem_filter.mp mem
  have hm := Nat.pos_of_ne_zero (Nat.mem_divisors.mp he).2
  have dvd {v} (hv : v ∈ m.divisors) : s*v ∣ s*m*t :=
    dvd_trans (Nat.mul_dvd_mul_left s (Nat.mem_divisors.mp hv).1) (dvd_mul_right _ _)
  apply quad_mem (by positivity) (dvd hx) (dvd hy) (dvd hz) (dvd hw)
    (Nat.mul_lt_mul_of_pos_left hxy hs) (Nat.mul_lt_mul_of_pos_left hyz hs)
  · simp only [mul_pow, ← Nat.mul_add, eqn]
  · rcases h with rfl | rfl | rfl | rfl <;> simp

theorem sorted_prefix (l : List ℕ) (hl : l.Pairwise (· ≤ ·)) (m T : ℕ) :
    l.take (l.filter (fun e => T*e ≤ m)).length = l.filter (fun e => T*e ≤ m) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha,hs⟩ := List.pairwise_cons.mp hl
    by_cases h : T*a ≤ m
    · simp [h, ih hs]
    · have none : l.filter (fun e => T*e ≤ m) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        simp only [decide_eq_true_eq]
        exact fun hb => h ((Nat.mul_le_mul_left T (ha e he)).trans hb)
      simp [h,none]

/-- For a full cover with this upper cutoff, the number of omitted divisors is
exactly the number of divisors strictly below T, by d ↦ m/d. -/
theorem gap {m T : ℕ} (hm : 0 < m) (hT : 1 < T) (hTm : T ≤ m)
    (hq : quadElems m = m.divisors.filter (fun e => T*e ≤ m)) :
    Good m (quadElems m).card ∧
      m.divisors.card - (quadElems m).card = (m.divisors.filter (· < T)).card := by
  let l := m.divisors.sort (· ≤ ·)
  have filt : (l.filter (fun e => T*e ≤ m)).toFinset = quadElems m := by
    ext e
    simp [l,hq]
  have len : (l.filter (fun e => T*e ≤ m)).length = (quadElems m).card := by
    rw [← filt, List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).filter _)]
  have outside : (m.divisors.filter (fun e => ¬ T*e ≤ m)).card =
      (m.divisors.filter (· < T)).card := by
    apply Finset.card_bij' (fun e _ => m/e) (fun j _ => m/j)
    · intro e he
      obtain ⟨de,large⟩ := Finset.mem_filter.mp he
      obtain ⟨j,hj⟩ := (Nat.mem_divisors.mp de).1
      have ep := Nat.pos_of_mul_pos_right (hj ▸ hm)
      rw [hj, Nat.mul_div_cancel_left _ ep]
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, hj ▸ hm.ne'⟩,
        Nat.lt_of_mul_lt_mul_left (show e*j < e*T by simpa [hj,mul_comm] using (not_le.mp large))⟩
    · intro j hj
      obtain ⟨dj,small⟩ := Finset.mem_filter.mp hj
      obtain ⟨e,eqn⟩ := (Nat.mem_divisors.mp dj).1
      have jp := Nat.pos_of_mul_pos_right (eqn ▸ hm)
      have ep := Nat.pos_of_mul_pos_left (eqn ▸ hm)
      rw [eqn, Nat.mul_div_cancel_left _ jp]
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, eqn ▸ hm.ne'⟩,
        not_le.mpr (Nat.mul_lt_mul_of_pos_right small ep)⟩
    all_goals
      intro x hx
      obtain ⟨y,hy⟩ := (Nat.mem_divisors.mp (Finset.mem_filter.mp hx).1).1
      have xp := Nat.pos_of_mul_pos_right (hy ▸ hm)
      have yp := Nat.pos_of_mul_pos_left (hy ▸ hm)
      rw [hy, Nat.mul_div_cancel_left _ xp, Nat.mul_div_cancel _ yp]
  have ct := Finset.card_filter_add_card_filter_not (s:=m.divisors) (fun e => T*e ≤ m)
  rw [← hq,outside] at ct
  have one : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hm.ne'⟩
  have nonempty : 0 < (m.divisors.filter (· < T)).card :=
    Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨one,hT⟩⟩
  refine ⟨⟨⟨1, hq ▸ Finset.mem_filter.mpr ⟨one,by simpa using hTm⟩⟩, by omega, ?_⟩, by omega⟩
  change quadElems m = (l.take _).toFinset
  rw [← len, sorted_prefix l (Finset.pairwise_sort _ _) m T, filt]


theorem anchor {m L x y z w : ℕ} (hm : 0 < m) (hL : L ∣ m)
    (hx : x ∣ L) (hy : y ∣ L) (hz : z ∣ L) (hw : w ∣ L)
    (xy : x < y) (yz : y < z) (eqn : x^2+y^2+z^2=w^2) :
    ∃ t, m=L*t ∧ w*t ∈ quadElems m := by
  obtain ⟨t,rfl⟩ := hL
  have ht : 0 < t := Nat.pos_of_mul_pos_left hm
  refine ⟨t,rfl,quad_mem hm.ne' (Nat.mul_dvd_mul hx dvd_rfl)
    (Nat.mul_dvd_mul hy dvd_rfl) (Nat.mul_dvd_mul hz dvd_rfl) (Nat.mul_dvd_mul hw dvd_rfl)
    (Nat.mul_lt_mul_of_pos_right xy ht) (Nat.mul_lt_mul_of_pos_right yz ht) ?_ (by simp)⟩
  simp only [mul_pow, ← Nat.add_mul, eqn]

/-- Every member supplies a quadruple with smallest leg one. -/
theorem unit_witness {m : ℕ} (hi : InSeq m) : ∃ y z w : ℕ,
    y ∣ m ∧ z ∣ m ∧ w ∣ m ∧ 1 < y ∧ y < z ∧ 1+y^2+z^2=w^2 := by
  obtain ⟨hm,k,⟨e,he⟩,_,hk⟩ := hi
  have ep := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1 hm
  have one : 1 ∈ quadElems m := hk ▸ first_closed (hk ▸ he)
    (Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩) ep
  obtain ⟨_,x,hx,y,hy,z,hz,w,hw,hxy,hyz,heq,which⟩ := Finset.mem_filter.mp one
  have xp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hx).1 hm
  have hzw := lt_hyp xp heq
  have h1 : x=1 := by omega
  exact ⟨y,z,w,(Nat.mem_divisors.mp hy).1,(Nat.mem_divisors.mp hz).1,
    (Nat.mem_divisors.mp hw).1,by omega,hyz,by simpa [h1] using heq⟩

theorem unit_parity {y z w : ℕ} (eqn : 1+y^2+z^2=w^2) : 2 ∣ y ∧ ¬2 ∣ w := by
  have cert : ∀ a b c : ZMod 4, 1+a^2+b^2=c^2 → a.val % 2=0 ∧ c.val % 2=1 := by decide
  have h := cert y z w (by simpa using congrArg (fun n : ℕ => (n : ZMod 4)) eqn)
  simp only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (show 2 ∣ 4 by decide)] at h
  omega

theorem six_dvd {m : ℕ} (hi : InSeq m) : 6 ∣ m := by
  obtain ⟨y,z,w,dy,dz,dw,_,_,eqn⟩ := unit_witness hi
  have h2 := dvd_trans (unit_parity eqn).1 dy
  have cert : ∀ a b c : ZMod 3, 1+a^2+b^2=c^2 → a=0 ∨ b=0 ∨ c=0 := by decide
  have h := cert y z w (by simpa using congrArg (fun n : ℕ => (n : ZMod 3)) eqn)
  simp only [ZMod.natCast_eq_zero_iff] at h
  have h3 := h.elim (fun e => dvd_trans e dy) (fun v => v.elim (fun e => dvd_trans e dz) (fun e => dvd_trans e dw))
  exact dvd_trans (show 6 ∣ Nat.lcm 2 3 by decide) (Nat.lcm_dvd h2 h3)

private theorem extract {m e : ℕ} (he : e ∈ quadElems m) : ∃ x y z w,
    (x ∣ m ∧ y ∣ m ∧ z ∣ m ∧ w ∣ m ∧
      x < y ∧ y < z ∧ x^2+y^2+z^2=w^2) ∧ (e=x ∨ e=y ∨ e=z ∨ e=w) := by
  obtain ⟨_,x,hx,y,hy,z,hz,w,hw,xy,yz,eqn,which⟩ := Finset.mem_filter.mp he
  exact ⟨x,y,z,w,⟨(Nat.mem_divisors.mp hx).1,(Nat.mem_divisors.mp hy).1,
    (Nat.mem_divisors.mp hz).1,(Nat.mem_divisors.mp hw).1,xy,yz,eqn⟩,which⟩

private theorem use_quad {m x y z w e : ℕ} (Q : (x ∣ m ∧ y ∣ m ∧ z ∣ m ∧ w ∣ m ∧
      x < y ∧ y < z ∧ x^2+y^2+z^2=w^2)) (hm : 0 < m)
    (which : e=x ∨ e=y ∨ e=z ∨ e=w) : e ∈ quadElems m :=
  by
    obtain ⟨Q_dx,Q_dy,Q_dz,Q_dw,Q_xy,Q_yz,Q_eqn⟩ := Q
    exact quad_mem hm.ne' Q_dx Q_dy Q_dz Q_dw Q_xy Q_yz Q_eqn which

private theorem trim_dvd {p B k t e : ℕ} (hp : p.Prime) (hd : e ∣ B*p^k)
    (small : e < p^(t+1)) : e ∣ B*p^t := by
  induction t generalizing k e with
  | zero =>
    by_cases bz : B=0
    · simp [bz]
    have epos := Nat.pos_of_dvd_of_pos hd (Nat.mul_pos (Nat.pos_of_ne_zero bz) (pow_pos hp.pos _))
    have hlt : e < p := by simpa using small
    have cp := hp.coprime_pow_of_not_dvd (m:=k) (a:=e) (fun h => (not_le.mpr hlt) (Nat.le_of_dvd epos h))
    simpa using cp.dvd_mul_right.mp hd
  | succ t ih =>
    by_cases he : p ∣ e
    · rcases k with _|k
      · exact dvd_trans (by simpa using hd) (dvd_mul_right _ _)
      obtain ⟨f,rfl⟩ := he
      have hlow : f < p^(t+1) := Nat.lt_of_mul_lt_mul_left (by simpa only [pow_succ' p (t+1)] using small)
      have cancel : f ∣ B*p^k := Nat.dvd_of_mul_dvd_mul_left hp.pos (by simpa only [pow_succ',Nat.mul_left_comm B p] using hd)
      have dv := Nat.mul_dvd_mul_left p (ih cancel hlow)
      simpa only [pow_succ' p t,Nat.mul_left_comm B p] using dv
    · exact dvd_trans ((hp.coprime_pow_of_not_dvd he).dvd_mul_right.mp hd) (dvd_mul_right _ _)

private theorem trim_quad {p B k t x y z w : ℕ} (Q : (x ∣ (B*p^k) ∧ y ∣ (B*p^k) ∧ z ∣ (B*p^k) ∧ w ∣ (B*p^k) ∧
      x < y ∧ y < z ∧ x^2+y^2+z^2=w^2))
    (hp : p.Prime) (hB : 0 < B) (small : w < p^(t+1)) : (x ∣ (B*p^t) ∧ y ∣ (B*p^t) ∧ z ∣ (B*p^t) ∧ w ∣ (B*p^t) ∧
      x < y ∧ y < z ∧ x^2+y^2+z^2=w^2) := by
  obtain ⟨Q_dx,Q_dy,Q_dz,Q_dw,Q_xy,Q_yz,Q_eqn⟩ := Q
  have xp := Nat.pos_of_dvd_of_pos Q_dx (Nat.mul_pos hB (pow_pos hp.pos _))
  have zw := lt_hyp xp Q_eqn
  exact ⟨trim_dvd hp Q_dx ((Q_xy.trans (Q_yz.trans zw)).trans small),
    trim_dvd hp Q_dy ((Q_yz.trans zw).trans small), trim_dvd hp Q_dz (zw.trans small),
    trim_dvd hp Q_dw small,Q_xy,Q_yz,Q_eqn⟩

private theorem high_quad {p B k x y z w : ℕ} (Q : (x ∣ (B*p^k) ∧ y ∣ (B*p^k) ∧ z ∣ (B*p^k) ∧ w ∣ (B*p^k) ∧
      x < y ∧ y < z ∧ x^2+y^2+z^2=w^2))
    (hp : p.Prime) (hB : 0 < B) (large : 2*B^2 < w) :
    p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w := by
  obtain ⟨Q_dx,Q_dy,Q_dz,Q_dw,Q_xy,Q_yz,Q_eqn⟩ := Q
  have xp := Nat.pos_of_dvd_of_pos Q_dx (Nat.mul_pos hB (pow_pos hp.pos _))
  have zw := lt_hyp xp Q_eqn
  have ybig : B < y := by
    by_contra! small
    have near : w ≤ w^2-z^2 := by
      have hh := Nat.mul_le_mul_left (w+z) (show z+1≤w by omega)
      have hh' : (w+z)*z+(w+z) ≤ (w+z)*w := by simpa [Nat.mul_add] using hh
      have sqz := Nat.pow_le_pow_left zw.le 2
      have : w+z^2 ≤ w^2 := by nlinarith only [hh',Nat.zero_le z]
      omega
    have hx := Nat.pow_le_pow_left (Q_xy.le.trans small) 2
    have hy := Nat.pow_le_pow_left small 2
    have eqn := Q_eqn
    omega
  have big {v : ℕ} (dv : v ∣ B*p^k) (hb : B<v) : p ∣ v := by
    by_contra hn
    exact (not_le.mpr hb) (Nat.le_of_dvd hB ((hp.coprime_pow_of_not_dvd hn).dvd_mul_right.mp dv))
  have py := big Q_dy ybig
  have pz := big Q_dz (ybig.trans Q_yz)
  have pw := big Q_dw (ybig.trans (Q_yz.trans zw))
  let _ : Fact p.Prime := ⟨hp⟩
  have h : (x : ZMod p)^2+(y : ZMod p)^2+(z : ZMod p)^2=(w : ZMod p)^2 := by
    simpa using congrArg (fun n : ℕ => (n : ZMod p)) Q_eqn
  simp only [(ZMod.natCast_eq_zero_iff _ _).2 py,(ZMod.natCast_eq_zero_iff _ _).2 pz,
    (ZMod.natCast_eq_zero_iff _ _).2 pw,zero_pow (by decide : 2≠0),add_zero,
    pow_eq_zero_iff (by decide : 2≠0), ZMod.natCast_eq_zero_iff] at h
  exact ⟨h,py,pz,pw⟩

private theorem divide_quad {p B k x y z w : ℕ} (Q : ((p*x) ∣ (B*p^(k+1)) ∧ (p*y) ∣ (B*p^(k+1)) ∧ (p*z) ∣ (B*p^(k+1)) ∧ (p*w) ∣ (B*p^(k+1)) ∧
      (p*x) < (p*y) ∧ (p*y) < (p*z) ∧ (p*x)^2+(p*y)^2+(p*z)^2=(p*w)^2))
    (hp : p.Prime) : (x ∣ (B*p^k) ∧ y ∣ (B*p^k) ∧ z ∣ (B*p^k) ∧ w ∣ (B*p^k) ∧
      x < y ∧ y < z ∧ x^2+y^2+z^2=w^2) := by
  obtain ⟨Q_dx,Q_dy,Q_dz,Q_dw,Q_xy,Q_yz,Q_eqn⟩ := Q
  have dv {v} (hv : p*v ∣ B*p^(k+1)) : v ∣ B*p^k :=
    Nat.dvd_of_mul_dvd_mul_left hp.pos (by simpa only [pow_succ', Nat.mul_left_comm B p] using hv)
  have eqn := Q_eqn
  simp only [mul_pow, ← Nat.mul_add] at eqn
  exact ⟨dv Q_dx,dv Q_dy,dv Q_dz,dv Q_dw,Nat.lt_of_mul_lt_mul_left Q_xy,
    Nat.lt_of_mul_lt_mul_left Q_yz,Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) eqn⟩

/-- A quadruple using a specified divisor e has height at most 2 B² e,
regardless of the exponent of p in the ambient number B p^k. -/
theorem height_at_entry {p B k x y z w e : ℕ} (hp : p.Prime) (hB : 0 < B)
    (dx : x ∣ B*p^k) (dy : y ∣ B*p^k) (dz : z ∣ B*p^k) (dw : w ∣ B*p^k)
    (xy : x<y) (yz : y<z) (eqn : x^2+y^2+z^2=w^2) (which : e=x ∨ e=y ∨ e=z ∨ e=w) :
    w ≤ 2*B^2*e := by
  induction k generalizing x y z w e with
  | zero =>
    have wB : w≤B := Nat.le_of_dvd hB (by simpa using dw)
    have xp := Nat.pos_of_dvd_of_pos (by simpa using dx : x ∣ B) hB
    have zw := lt_hyp xp eqn
    have ep : 1≤e := by omega
    nlinarith [Nat.mul_le_mul_right (2*B^2) ep,Nat.le_mul_self B]
  | succ k ih =>
    let Q : (x ∣ (B*p^(k+1)) ∧ y ∣ (B*p^(k+1)) ∧ z ∣ (B*p^(k+1)) ∧ w ∣ (B*p^(k+1)) ∧
      x < y ∧ y < z ∧ x^2+y^2+z^2=w^2) := ⟨dx,dy,dz,dw,xy,yz,eqn⟩
    by_cases high : 2*B^2 < w
    · obtain ⟨⟨X,rfl⟩,⟨Y,rfl⟩,⟨Z,rfl⟩,⟨W,rfl⟩⟩ := high_quad Q hp hB high
      have q := divide_quad Q hp
      obtain ⟨f,rfl,hf⟩ : ∃ f, e=p*f ∧ (f=X ∨ f=Y ∨ f=Z ∨ f=W) := by
        rcases which with rfl|rfl|rfl|rfl
        · exact ⟨_,rfl,Or.inl rfl⟩
        · exact ⟨_,rfl,Or.inr (Or.inl rfl)⟩
        · exact ⟨_,rfl,Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨_,rfl,Or.inr (Or.inr (Or.inr rfl))⟩
      obtain ⟨q_dx,q_dy,q_dz,q_dw,q_xy,q_yz,q_eqn⟩ := q
      have h := ih q_dx q_dy q_dz q_dw q_xy q_yz q_eqn hf
      simpa only [Nat.mul_left_comm (2*B^2) p] using Nat.mul_le_mul_left p h
    · have xp := Nat.pos_of_dvd_of_pos dx (Nat.mul_pos hB (pow_pos hp.pos _))
      have zw := lt_hyp xp eqn
      have ep : 1≤e := by omega
      exact (Nat.le_of_not_gt high).trans (by simpa using Nat.mul_le_mul_left (2*B^2) ep)

private theorem previous_or_scaled {p B k e : ℕ} (hp : p.Prime) (hB : 0 < B)
    (ht : 2*B^2 < p^(k+1)) (he : e ∈ quadElems (B*p^(k+1))) :
    (e≤2*B^2 ∧ e ∈ quadElems (B*p^k)) ∨ ∃ f ∈ quadElems (B*p^k), e=p*f := by
  obtain ⟨x,y,z,w,Q,which⟩ := extract he
  have hm := Nat.mul_pos hB (pow_pos hp.pos k)
  by_cases high : 2*B^2 < w
  · obtain ⟨⟨X,rfl⟩,⟨Y,rfl⟩,⟨Z,rfl⟩,⟨W,rfl⟩⟩ := high_quad Q hp hB high
    have q := divide_quad Q hp
    right
    rcases which with rfl|rfl|rfl|rfl
    · exact ⟨_,use_quad q hm (Or.inl rfl),rfl⟩
    · exact ⟨_,use_quad q hm (Or.inr (Or.inl rfl)),rfl⟩
    · exact ⟨_,use_quad q hm (Or.inr (Or.inr (Or.inl rfl))),rfl⟩
    · exact ⟨_,use_quad q hm (Or.inr (Or.inr (Or.inr rfl))),rfl⟩
  · have Qtrim := trim_quad Q hp hB (by omega : w < p^(k+1))
    obtain ⟨Q_dx,_,_,_,Q_xy,Q_yz,Q_eqn⟩ := Q
    have xp := Nat.pos_of_dvd_of_pos Q_dx (Nat.mul_pos hB (pow_pos hp.pos _))
    have zw := lt_hyp xp Q_eqn
    have xy := Q_xy
    have yz := Q_yz
    exact Or.inl ⟨by omega,use_quad Qtrim hm which⟩

private theorem one_covered {m : ℕ} (hi : InSeq m) : 1 ∈ quadElems m := by
  obtain ⟨y,z,w,dy,dz,dw,hy,hyz,eqn⟩ := unit_witness hi
  exact quad_mem hi.1.ne' (one_dvd _) dy dz dw hy hyz (by simpa using eqn) (Or.inl rfl)

private theorem lower {m x y : ℕ} (hi : InSeq m) (hx : x ∈ quadElems m) (dy : y ∣ m)
    (h : y≤x) : y ∈ quadElems m := by
  obtain ⟨hm,_,_,_,hk⟩ := hi
  exact hk ▸ first_closed (hk ▸ hx) (Nat.mem_divisors.mpr ⟨dy,hm.ne'⟩) h

private theorem member_of_lower {m : ℕ} (hm : 0 < m) (one : 1 ∈ quadElems m)
    (closed : ∀ x ∈ quadElems m, ∀ y, y ∣ m → y≤x → y ∈ quadElems m) : InSeq m := by
  let M := (quadElems m).max' ⟨1,one⟩
  have top : M ∈ quadElems m := Finset.max'_mem _ _
  have dm := (Nat.mem_divisors.mp (Finset.mem_filter.mp top).1).1
  have Mp := Nat.pos_of_dvd_of_pos dm hm
  obtain ⟨T,hT⟩ := dm
  have Tpos := Nat.pos_of_mul_pos_left (hT ▸ hm)
  have Tbig : 1<T := by
    by_contra! h
    rw [show T=1 by omega,mul_one] at hT
    have h := elem_index hm top (by omega)
    omega
  have hTm := Nat.le_of_dvd hm (show T ∣ m by rw [hT]; exact dvd_mul_left _ _)
  have eqQ : quadElems m = m.divisors.filter (fun e => T*e ≤ m) := by
    ext e
    rw [Finset.mem_filter]
    constructor
    · intro v
      exact ⟨(Finset.mem_filter.mp v).1,by
        rw [hT,Nat.mul_comm M T]
        exact Nat.mul_le_mul_left T (Finset.le_max' _ _ v)⟩
    · rintro ⟨d,h⟩
      rw [hT,Nat.mul_comm M T] at h
      exact closed M top e (Nat.mem_divisors.mp d).1 (Nat.le_of_mul_le_mul_left h Tpos)
  exact ⟨hm,_,(gap hm Tbig hTm eqQ).1⟩

private theorem member_descends {p B s k : ℕ} (hp : p.Prime) (hB : 0 < B)
    (hs : 2*B^2 < p^s) (hk : 2*s ≤ k) :
    InSeq (B*p^(k+1)) → InSeq (B*p^k) := by
  let m := B*p^k
  let n := B*p^(k+1)
  have hm : 0 < m := Nat.mul_pos hB (pow_pos hp.pos _)
  have hn : 0 < n := Nat.mul_pos hB (pow_pos hp.pos _)
  have nm : n=p*m := by dsimp [m,n]; rw [pow_succ']; ac_rfl
  have dm : m ∣ n := nm ▸ dvd_mul_left _ _
  have ht : 2*B^2 < p^(k+1) := hs.trans_le (Nat.pow_le_pow_right hp.pos (by omega))
  have ht2 : (2*B^2)^2 < p^(k+1) := by
    have h := Nat.pow_lt_pow_left hs (by decide : 2≠0)
    rw [←pow_mul] at h
    exact h.trans_le (Nat.pow_le_pow_right hp.pos (by omega))
  have scale {e} (he : e ∈ quadElems m) : p*e ∈ quadElems n := by
    rw [nm]; simpa only [mul_one] using lifted (t:=1) hp.pos (by decide) he
  have keep {e} (he : e ∈ quadElems m) : e ∈ quadElems n := by
    rw [nm,Nat.mul_comm p m]; simpa only [one_mul] using lifted (s:=1) (by decide) hp.pos he
  intro hi
  have old1 : 1 ∈ quadElems m := by
    rcases previous_or_scaled hp hB ht (one_covered hi) with ⟨_,old⟩|⟨f,_,hf⟩
    · exact old
    · exact (hp.not_dvd_one ⟨f,hf⟩).elim
  apply member_of_lower hm old1
  intro x hx y dy yx
  have dpy : p*y ∣ n := nm ▸ Nat.mul_dvd_mul_left _ dy
  have py := lower hi (scale hx) dpy (Nat.mul_le_mul_left p yx)
  rcases previous_or_scaled hp hB ht py with ⟨small,_⟩|⟨f,hf,ef⟩
  · have ysmall : y≤2*B^2 := (by simpa using Nat.mul_le_mul_right y hp.one_le : y≤p*y) |>.trans small
    have ny := lower hi (keep hx) (dvd_trans dy dm) yx
    obtain ⟨a,b,c,d,Q,which⟩ := extract ny
    have Qorig := Q
    obtain ⟨Q_dx,Q_dy,Q_dz,Q_dw,Q_xy,Q_yz,Q_eqn⟩ := Q
    have hw := height_at_entry hp hB Q_dx Q_dy Q_dz Q_dw Q_xy Q_yz Q_eqn which
    have hh := Nat.mul_le_mul_left (2*B^2) ysmall
    rw [←sq (2*B^2)] at hh
    have wh : d < p^(k+1) := hw.trans_lt (hh.trans_lt ht2)
    exact use_quad (trim_quad Qorig hp hB wh) hm which
  · exact Nat.eq_of_mul_eq_mul_left hp.pos ef ▸ hf

private theorem no_small_unit {p B k t : ℕ} (hp : p.Prime) (hB : 0 < B)
    (small : 2*B^2 < p^(t+1)) (missing : 1 ∉ quadElems (B*p^t)) : ¬InSeq (B*p^k) := by
  intro hi
  obtain ⟨y,z,w,dy,dz,dw,hy,hyz,eqn⟩ := unit_witness hi
  have eq' : 1^2+y^2+z^2=w^2 := by simpa using eqn
  have hw := height_at_entry hp hB (one_dvd _) dy dz dw hy hyz eq' (Or.inl rfl)
  rw [mul_one] at hw
  exact missing (use_quad (trim_quad ⟨one_dvd _,dy,dz,dw,hy,hyz,eq'⟩ hp hB (hw.trans_lt small))
    (Nat.mul_pos hB (pow_pos hp.pos _)) (Or.inl rfl))
private theorem free_dvd {p B k u : ℕ} (hp : p.Prime) (du : u ∣ B*p^k)
    (hu : ¬p ∣ u) : u ∣ B := (hp.coprime_pow_of_not_dvd hu).dvd_mul_right.mp du

private theorem low_dvd {p B k u : ℕ} (hp : p.Prime) (du : u ∣ B*p^k)
    (hu : 0 < u) (hlt : u < p) : u ∣ B :=
  free_dvd hp du (fun h => (not_le.mpr hlt) (Nat.le_of_dvd hu h))

private theorem crossing {p B k x y z w : ℕ} (hp : p.Prime) (hB : 0 < B) (gap : B < p)
    (dy : y ∣ B*p^k) (dz : z ∣ B*p^k) (dw : w ∣ B*p^k)
    (xp : 0 < x) (xy : x<y) (yz : y<z) (wx : p≤w) (low : x<p)
    (eqn : x^2+y^2+z^2=w^2) : z=B ∧ w=p := by
  have zw := lt_hyp xp eqn
  have big {u : ℕ} (du : u ∣ B*p^k) (h : p≤u) : p ∣ u := by
    by_contra hn
    have := Nat.le_of_dvd hB (free_dvd hp du hn)
    omega
  have pw := big dw wx
  have zsmall : z < p := by
    by_contra! hz
    have pz := big dz hz
    by_cases hy : p≤y
    · have py := big dy hy
      let _ : Fact p.Prime := ⟨hp⟩
      have modEq : (x : ZMod p)^2+(y : ZMod p)^2+(z : ZMod p)^2=(w : ZMod p)^2 := by
        simpa using congrArg (fun n : ℕ => (n : ZMod p)) eqn
      simp only [(ZMod.natCast_eq_zero_iff _ _).2 py,(ZMod.natCast_eq_zero_iff _ _).2 pz,
        (ZMod.natCast_eq_zero_iff _ _).2 pw, zero_pow (by decide : 2 ≠ 0), add_zero,
        pow_eq_zero_iff (by decide : 2 ≠ 0), ZMod.natCast_eq_zero_iff] at modEq
      exact (not_le.mpr low) (Nat.le_of_dvd xp modEq)
    · obtain ⟨Z,hZ⟩ := pz
      obtain ⟨W,hW⟩ := pw
      have d : Z < W := Nat.lt_of_mul_lt_mul_left (hZ ▸ hW ▸ zw)
      have leap : z+p ≤ w := by
        rw [hZ,hW,← Nat.mul_succ]
        exact Nat.mul_le_mul_left p d
      have sqx := Nat.pow_le_pow_left (Nat.le_of_lt low) 2
      have sqy := Nat.pow_le_pow_left (show y≤p by omega) 2
      have sqw := Nat.pow_le_pow_left leap 2
      nlinarith [Nat.mul_le_mul_left p hz, hp.pos]
  have zdiv := low_dvd hp dz (by omega) zsmall
  have zle := Nat.le_of_dvd hB zdiv
  have wx2 : w < 2*p := by
    by_contra! h
    nlinarith only [Nat.pow_le_pow_left h 2, Nat.pow_lt_pow_left zsmall (by decide : 2≠0),
      Nat.pow_lt_pow_left (xy.trans (yz.trans zsmall)) (by decide : 2≠0),
      Nat.pow_lt_pow_left (yz.trans zsmall) (by decide : 2≠0),eqn]
  obtain ⟨v,hv⟩ := pw
  have vpos : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ (show 0 < w by omega))
  have vle : v < 2 := Nat.lt_of_mul_lt_mul_left (show p*v < p*2 by simpa [← hv,mul_comm] using wx2)
  have we : w=p := by rw [hv,show v=1 by omega,mul_one]
  refine ⟨?_,we⟩
  by_contra h
  obtain ⟨t,ht⟩ := zdiv
  have ht2 : 2≤t := by
    have ht0 : t ≠ 0 := by intro h0; rw [h0,mul_zero] at ht; omega
    have ht1 : t ≠ 1 := by intro h1; rw [h1,mul_one] at ht; exact h ht.symm
    omega
  have half := Nat.mul_le_mul_left z ht2
  have sqle := Nat.pow_le_pow_left (show 2*z ≤ B by simpa [mul_comm,← ht] using half) 2
  nlinarith only [sqle, Nat.pow_lt_pow_left gap (by decide : 2≠0),
    Nat.pow_le_pow_left (xy.trans yz).le 2, Nat.pow_le_pow_left yz.le 2, eqn, congrArg (·^2) we]

private theorem covers_base {p B k : ℕ} (hp : p.Prime) (Bp : B<p)
    (hi : InSeq (B*p^(k+1))) {e : ℕ} (de : e ∣ B) : e ∈ quadElems (B*p^(k+1)) := by
  have hB := Nat.pos_of_mul_pos_right hi.1
  obtain ⟨y,z,w,dy,dz,dw,hy,hyz,eqn⟩ := unit_witness hi
  have zw := lt_hyp (by decide : 0 < 1) (by simpa using eqn)
  have covered : ∃ W ∈ quadElems (B*p^(k+1)), B ≤ W := by
    by_cases hw : p≤w
    · exact ⟨w,quad_mem hi.1.ne' (one_dvd _) dy dz dw hy hyz (by simpa using eqn) (by simp),by omega⟩
    · have W := anchor (x:=1) (y:=y) (z:=z) (w:=w) hi.1 (dvd_mul_right B (p^(k+1)))
        (one_dvd _) (low_dvd hp dy (by omega) (by omega)) (low_dvd hp dz (by omega) (by omega))
        (low_dvd hp dw (by omega) (by omega)) hy hyz (by simpa using eqn)
      obtain ⟨t,ht,wt⟩ := W
      have et := Nat.eq_of_mul_eq_mul_left hB ht
      have big : p ≤ t := et ▸ Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p (by omega))
      exact ⟨_,wt,by nlinarith [Nat.mul_le_mul_right t (show 1 ≤ w by omega)]⟩
  obtain ⟨W,hW,bW⟩ := covered
  obtain ⟨hm,k',_,_,hk⟩ := hi
  exact hk ▸ first_closed (hk ▸ hW) (Nat.mem_divisors.mpr ⟨dvd_trans de (dvd_mul_right _ _),hm.ne'⟩)
    ((Nat.le_of_dvd hB de).trans bW)

private theorem bridge {p B k e j : ℕ} (hp : p.Prime) (gap : B<p) (hi : InSeq (B*p^(k+1)))
    (eqB : B=e*j) (hj : j=2 ∨ j=3) :
    ∃ x y : ℕ, x<y ∧ y<B ∧ y ∣ B ∧ (e=x ∨ e=y) ∧ x^2+y^2+B^2=p^2 := by
  have Bpos := Nat.pos_of_mul_pos_right hi.1
  have ep := Nat.pos_of_mul_pos_right (eqB ▸ Bpos)
  have eB : e < B := by rcases hj with rfl|rfl <;> omega
  have mem := covers_base hp gap hi (show e ∣ B from ⟨j,eqB⟩)
  obtain ⟨_,x,hx,y,hy,z,hz,w,hw,xy,yz,eqn,which⟩ := Finset.mem_filter.mp mem
  have dx := (Nat.mem_divisors.mp hx).1
  have dy := (Nat.mem_divisors.mp hy).1
  have dz := (Nat.mem_divisors.mp hz).1
  have dw := (Nat.mem_divisors.mp hw).1
  have xp := Nat.pos_of_dvd_of_pos dx hi.1
  have zw := lt_hyp xp eqn
  have wp : p ≤ w := by
    by_contra! small
    have heB := quad_mem Bpos.ne' (low_dvd hp dx xp (by omega)) (low_dvd hp dy (by omega) (by omega))
      (low_dvd hp dz (by omega) (by omega)) (low_dvd hp dw (by omega) small) xy yz eqn which
    have h := elem_index Bpos heB (by rcases hj with rfl|rfl <;> omega)
    rcases hj with rfl|rfl <;> omega
  have ⟨zB,ww⟩ := crossing hp Bpos gap dy dz dw xp xy yz wp (by omega) eqn
  exact ⟨x,y,xy,by omega,low_dvd hp dy (by omega) (by omega),by omega,by simpa [zB,ww] using eqn⟩

/-- A prime factor is at most the cofactor left after removing any positive
power of that prime. In particular this applies to the full prime power. -/
theorem prime_le_cofactor {p B k : ℕ} (hp : p.Prime) (hi : InSeq (B*p^(k+1))) : p ≤ B := by
  by_contra! large
  have Bpos := Nat.pos_of_mul_pos_right hi.1
  by_cases p2 : p=2
  · subst p
    have hb : B=1 := by omega
    rw [hb] at hi
    exact no_small_unit (p:=2) (B:=1) (t:=1) (by decide) (by decide) (by decide) (by decide +kernel) hi
  by_cases p3 : p=3
  · subst p
    interval_cases B
    · exact no_small_unit (p:=3) (B:=1) (t:=1) (by decide) (by decide) (by decide) (by decide +kernel) hi
    · exact no_small_unit (p:=3) (B:=2) (t:=1) (by decide) (by decide) (by decide) (by decide +kernel) hi
  have notp6 : ¬p ∣ 6 := by
    intro hd
    rcases hp.dvd_mul.mp (show p ∣ 2*3 from hd) with d|d
    · exact p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)
    · exact p3 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp d)
  have base6 : 6 ∣ B := free_dvd hp (six_dvd hi) notp6
  obtain ⟨t,ht⟩ := base6
  have tp := Nat.pos_of_mul_pos_left (ht ▸ Bpos)
  have ⟨x,y,xy,yB,_,which,e1⟩ := bridge (e:=3*t) (j:=2) hp large hi (by omega) (Or.inl rfl)
  have lb : B^2+(3*t)^2 ≤ p^2 := by
    rcases which with h|h
    · rw [h]; omega
    · rw [h]; omega
  obtain ⟨u,v,uv,vB,dv,pick,e2⟩ := bridge (e:=2*t) (j:=3) hp large hi (by omega) (Or.inr rfl)
  have vgt : 2*t < v := by
    by_contra! small
    nlinarith only [Nat.pow_le_pow_left (uv.le.trans small) 2, Nat.pow_le_pow_left small 2,
      lb, e2, show 0 < t^2 by positivity]
  obtain ⟨r,hr⟩ := dv
  have rp := Nat.pos_of_mul_pos_left (hr ▸ Bpos)
  have rne : r ≠ 1 := by intro h; rw [h,mul_one] at hr; omega
  have rlt : r < 3 := by
    by_contra! h
    have hle := Nat.mul_le_mul_left v h
    rw [← hr] at hle
    omega
  have v3 : v=3*t := by rw [show r=2 by omega] at hr; omega
  have u2 : u=2*t := by omega
  have peq : p=7*t := by
    apply Nat.pow_left_injective (by decide : 2≠0)
    change p^2=(7*t)^2
    rw [← e2,ht,u2,v3]
    ring
  have eq7 := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp (show 7 ∣ p from ⟨t,peq⟩)
  rw [←eq7] at hi peq
  have hb : B=6 := by omega
  rw [hb] at hi
  exact no_small_unit (p:=7) (B:=6) (t:=2) (by decide) (by decide) (by decide) (by decide +kernel) hi

private theorem all_of_bounded {D : ℕ} (test : ∀ m : ℕ, InSeq m →
    (∀ p B k : ℕ, p.Prime → m = B*p^(k+1) → p ≤ B ∧ ∀ s : ℕ, 2*B^2 < p^s → k < 2*s) → D ∣ m) : ∀ m : ℕ, InSeq m → D ∣ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_contra missing
    apply missing
    apply test m hm
    intro p B k hp em
    have mem : InSeq (B*p^(k+1)) := em ▸ hm
    have bp := Nat.pos_of_mul_pos_right mem.1
    refine ⟨prime_le_cofactor hp mem,?_⟩
    intro s hs
    by_contra! hk
    have prev := member_descends hp bp hs hk mem
    have eqM : m=(B*p^k)*p := by rw [em,pow_succ,Nat.mul_assoc]
    have lt : B*p^k < m := by rw [eqM]; simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt prev.1
    exact missing (dvd_trans (ih _ lt prev) (eqM ▸ dvd_mul_right _ _))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335654.main := by
  intro h1 h2
  have all72 (m : ℕ) (hm : InSeq m) : 72 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 8 9) (all_of_bounded h1 m hm) (all_of_bounded h2 m hm)
  exact ⟨all72,fun m k hm hk => conj2_of hm (all72 m ⟨hm,k,hk⟩) hk⟩

end OMA.R_oeis_a335654_R2
