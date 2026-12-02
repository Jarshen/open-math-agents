import OMAReductions.R_oeis_a121571_R1_H2_R1

/-! Fixed-cardinality subset sums for OEIS A121571. The central interval certificate is from Jarshen's earlier reduction. The remaining residues use eight selected primes or their complement in a common pool, followed by interval extension. Each local bitset is checked in the kernel. -/

namespace FourthCover
open Finset

def wt (p : ℕ) := (p^4-1)/240
def Can (P : Finset ℕ) (k q : ℕ) : Prop :=
  ∃ s ⊆ P, s.card = k ∧ ∑ p ∈ s, wt p = q
def mask (n : ℕ) : ℕ := (1 <<< n)-1
def seedPrimes : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229]
def pool : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 293, 311, 317, 337, 349, 359, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433]

def step (mask shift : ℕ) (rows : List ℕ) : List ℕ :=
  rows.zipWith (fun x y => x ||| ((y <<< shift) &&& mask)) (0 :: rows)

def rows (ps : List ℕ) (slots cap : ℕ) : List ℕ :=
  ps.foldl (fun bs p => step ((1 <<< cap) - 1) (wt p) bs) (1 :: List.replicate slots 0)

def fills (bits lo len : ℕ) : Bool :=
  (((bits >>> lo) &&& ((1 <<< len)-1)) == ((1 <<< len)-1))

lemma can_mono {P Q : Finset ℕ} {k q : ℕ} (h : Can P k q) (hp : P ⊆ Q) :
    Can Q k q := by
  obtain ⟨s,hs,hk,hq⟩ := h
  exact ⟨s,hs.trans hp,hk,hq⟩

lemma can_take {P : Finset ℕ} {p k q : ℕ} (h : Can P k q) (hp : p ∉ P) :
    Can (insert p P) (k+1) (q+wt p) := by
  obtain ⟨s,hs,rfl,rfl⟩ := h
  have fresh : p ∉ s := fun e => hp (hs e)
  exact ⟨insert p s, insert_subset_insert _ hs, card_insert_of_notMem fresh,
    by rw [sum_insert fresh, Nat.add_comm]⟩

lemma fills_sound {b lo len q : ℕ} (h : fills b lo len = true)
    (hl : lo ≤ q) (hu : q < lo+len) : b.testBit q = true := by
  have e := congrArg (fun v : ℕ => v.testBit (q-lo)) (beq_iff_eq.mp h)
  change (((b >>> lo) &&& ((1 <<< len)-1)).testBit (q-lo)) = ((1 <<< len)-1).testBit (q-lo) at e
  rw [show (1 : ℕ) <<< len = 2^len by simp [Nat.shiftLeft_eq]] at e
  simpa only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true (show q-lo<len by omega), Bool.and_true, show lo+(q-lo)=q by omega] using e

def Sound (P : Finset ℕ) (bs : List ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i < bs.length) (q : ℕ), bs[i].testBit q = true → Can P i q

lemma step_sound {P : Finset ℕ} {bs : List ℕ} {mask p : ℕ}
    (h : Sound P bs) (hp : p ∉ P) : Sound (insert p P) (step mask (wt p) bs) := by
  intro i hi q hbit
  have ib : i < bs.length := by simpa [step] using hi
  simp only [step, List.getElem_zipWith, Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with old | new
  · exact can_mono (h i ib q old) (subset_insert _ _)
  · simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at new
    obtain ⟨hshift, _⟩ := new
    cases i with
    | zero => simp at hshift
    | succ i =>
      have hprev := h i (by omega) (q-wt p) hshift.2
      simpa only [show q-wt p+wt p=q by omega] using can_take hprev hp

lemma fold_sound (ps : List ℕ) {P : Finset ℕ} {bs : List ℕ} (mask : ℕ)
    (hn : ps.Nodup) (hd : Disjoint P ps.toFinset) (hs : Sound P bs) :
    Sound (P ∪ ps.toFinset) (ps.foldl (fun v p => step mask (wt p) v) bs) := by
  induction ps generalizing P bs with
  | nil => simpa using hs
  | cons p ps ih =>
    have fresh : p ∉ P := fun e => (disjoint_left.mp hd) e (by simp)
    have tail : Disjoint (insert p P) ps.toFinset := by
      rw [disjoint_left]
      intro i hi htail
      rcases mem_insert.mp hi with rfl | hP
      · exact (List.nodup_cons.mp hn).1 (List.mem_toFinset.mp htail)
      · exact disjoint_left.mp hd hP (by simp [htail])
    simpa only [List.foldl_cons, List.toFinset_cons, union_insert, insert_union] using
      ih (List.nodup_cons.mp hn).2 tail (step_sound (mask := mask) hs fresh)

lemma rows_sound (ps : List ℕ) (slots cap : ℕ) (nd : ps.Nodup) :
    Sound ps.toFinset (rows ps slots cap) := by
  have init : Sound ∅ (1 :: List.replicate slots 0) := by
    intro i hi q hbit
    cases i with
    | zero =>
      have hq : q=0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit
      subst q
      exact ⟨∅,Subset.rfl,rfl,by simp⟩
    | succ i => simp at hbit
  simpa only [rows, empty_union] using
    fold_sound ps ((1 <<< cap)-1) nd (by simp) init



def data := rows seedPrimes 8 28000001

-- A base-512 digit names a prime in the tail of the pool.
def extra : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, c => if c=0 then [] else c%512 :: extra n (c/512)

def sliceBits (b o lo width : ℕ) : ℕ :=
  if o ≤ lo then
    let n := lo-o
    ((((b >>> (n / width * width)) &&& mask (2*width)) >>> (n%width)) &&& mask width)
  else ((b &&& mask width) <<< (o-lo)) &&& mask width

def part (lo width code : ℕ) : ℕ :=
  let ps := extra 5 code
  if ps.length ≤ 8 ∧ ps.Nodup ∧ ps.all (fun p => decide (p ∈ pool ∧ p ∉ seedPrimes)) then
    sliceBits (data.getD (8-ps.length) 0) ((ps.map wt).sum) lo width
  else 0

def joined (lo width : ℕ) (codes : List ℕ) : ℕ :=
  codes.foldl (fun b c => b ||| part lo width c) 0

lemma slice_sound {b o lo width j : ℕ} (h : (sliceBits b o lo width).testBit j = true) :
    o ≤ lo+j ∧ b.testBit (lo+j-o) = true := by
  unfold sliceBits at h
  split at h
  next hle =>
    simp only [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at h
    have eq := Nat.mod_add_div (lo-o) width
    rw [Nat.mul_comm] at eq
    exact ⟨by omega, by simpa only [show (lo-o)/width*width+((lo-o)%width+j)=lo+j-o by omega] using h.1.1⟩
  next hn =>
    simp only [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft, decide_eq_true_eq] at h
    exact ⟨by omega, by simpa only [show j-(o-lo)=lo+j-o by omega] using h.1.2.1⟩

lemma part_sound {lo width c j : ℕ} (h : (part lo width c).testBit j=true) :
    Can pool.toFinset 8 (lo+j) := by
  unfold part at h
  try dsimp only at h
  split at h
  next valid =>
    let ps := extra 5 c
    change ps.length ≤ 8 ∧ ps.Nodup ∧ ps.all _ = true at valid
    obtain ⟨hlen,hn,hm⟩ := valid
    obtain ⟨ho,hb⟩ := slice_sound h
    let k := 8-ps.length
    have hk : k<data.length := by
      have dl : data.length=9 := by decide +kernel
      dsimp [k]; omega
    have bit : data[k].testBit (lo+j-(ps.map wt).sum) = true := by
      simpa only [List.getD,List.getElem?_eq_getElem hk,Option.getD_some] using
        (show (data.getD k 0).testBit (lo+j-(ps.map wt).sum)=true from hb)
    obtain ⟨s,hs,hk',hw⟩ := rows_sound seedPrimes 8 28000001 (by decide +kernel) k hk _ bit
    have mems (p : ℕ) (hp : p ∈ ps.toFinset) : p ∈ pool ∧ p ∉ seedPrimes :=
      of_decide_eq_true (List.all_eq_true.mp hm _ (List.mem_toFinset.mp hp))
    have separate : Disjoint s ps.toFinset := Finset.disjoint_left.mpr fun p hp hs' =>
      (mems p hs').2 (List.mem_toFinset.mp (hs hp))
    have sub : seedPrimes.toFinset ⊆ pool.toFinset := by decide +kernel
    refine ⟨s ∪ ps.toFinset, union_subset (hs.trans sub) (fun p hp => List.mem_toFinset.mpr (mems p hp).1), ?_, ?_⟩
    · rw [card_union_of_disjoint separate,hk',List.toFinset_card_of_nodup hn]
      dsimp [k]; omega
    · rw [sum_union separate,hw]
      have eqSum : ∑ p ∈ ps.toFinset,wt p = (ps.map wt).sum := by
        exact List.sum_toFinset _ hn
      rw [eqSum]
      change (ps.map wt).sum ≤ lo+j at ho
      omega
  next => simp at h

lemma joined_sound {lo width j : ℕ} {cs : List ℕ}
    (h : (joined lo width cs).testBit j=true) : Can pool.toFinset 8 (lo+j) := by
  have aux (xs : List ℕ) (b : ℕ) (hh : (xs.foldl (fun v c => v ||| part lo width c) b).testBit j=true) :
      b.testBit j=true ∨ Can pool.toFinset 8 (lo+j) := by
    induction xs generalizing b with
    | nil => exact Or.inl hh
    | cons c xs ih =>
      rcases ih _ hh with hv | good
      · rcases (show b.testBit j=true ∨ (part lo width c).testBit j=true by
          simpa only [Nat.testBit_or,Bool.or_eq_true] using hv) with hb | hc
        · exact Or.inl hb
        · exact Or.inr (part_sound hc)
      · exact Or.inr good
  exact (aux cs 0 h).resolve_left (by simp)

lemma tile_sound (lo width : ℕ) (cs : List ℕ) (h : joined lo width cs=mask width) :
    ∀ q, lo≤q → q<lo+width → Can pool.toFinset 8 q := by
  intro q hl hu
  have hbit : (joined lo width cs).testBit (q-lo)=true := by
    rw [h]
    simp [mask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,show q-lo<width by omega]
  simpa only [show lo+(q-lo)=q by omega] using joined_sound hbit

end FourthCover

namespace FourthCentral
open Finset
lemma small_subset {e : ℕ} (he : e ∈ ([0,16,81,97,625,641,706,722] : List ℕ)) :
    ∃ s ⊆ ({2,3,5} : Finset ℕ), (∑ p ∈ s, p^4) = e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{2,3}, by decide, by decide⟩
  · exact ⟨{5}, by decide, by decide⟩
  · exact ⟨{2,5}, by decide, by decide⟩
  · exact ⟨{3,5}, by decide, by decide⟩
  · exact ⟨{2,3,5}, by decide, by decide⟩

lemma quotient {m b : ℕ} (hb : b ≤ m) (hr : b%240=m%240) :
    ∃ q : ℕ, m=240*q+b := by
  refine ⟨m/240-b/240, ?_⟩
  have hm := Nat.mod_add_div m 240
  have h := Nat.mod_add_div b 240
  have le : b/240 ≤ m/240 := Nat.div_le_div_right hb
  omega

lemma normalized_power {p : ℕ} (hp : p.Prime) (h2 : p≠2) (h3 : p≠3) (h5 : p≠5) :
    p^4 = 240*((p^4-1)/240)+1 := by
  have tab : (List.range 240).all (fun r => r%2 == 0 || r%3 == 0 || r%5 == 0 ||
      r^4%240 == 1) = true := by decide +kernel
  have nonzero (d : ℕ) (hd : 1<d) (hpd : p≠d) : p%d≠0 := by
    intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have eqv := List.all_eq_true.mp tab (p%240) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 240), Nat.mod_mod_of_dvd p (by decide : 3 ∣ 240),
    Nat.mod_mod_of_dvd p (by decide : 5 ∣ 240), Bool.or_eq_true, beq_iff_eq] at eqv
  have r : (p%240)^4%240=1 := by
    rcases eqv with ((a|b)|c)|h
    · exact False.elim (nonzero 2 (by decide) h2 a)
    · exact False.elim (nonzero 3 (by decide) h3 b)
    · exact False.elim (nonzero 5 (by decide) h5 c)
    · exact h
  have hr : p^4%240=1 := (Nat.pow_mod p 4 240).trans r
  omega

/- Two uniform bands of fixed-cardinality quotient sums. A short exact
seed uses the first 33 primes above five. Contiguous intervals are then extended by
keeping or adding each subsequent prime. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 200000000 in
lemma certified_central {k q : ℕ} (window : (14 ≤ k ∧ k ≤ 68 ∧ 1949626367 ≤ q ∧ q ≤ 3898621695) ∨
    (15 ≤ k ∧ k ≤ 79 ∧ 3874999995 ≤ q ∧ q ≤ 5823995323)) :
    ∃ s ⊆ (823 : ℕ).primesLE \ {2,3,5}, s.card=k ∧ (∑ p ∈ s, (p^4-1)/240)=q := by
  let wt (p : ℕ) := (p^4-1)/240

  let step (mask shift : ℕ) (rows : List ℕ) : List ℕ :=
    rows.zipWith (fun x y => x ||| ((y <<< shift) &&& mask)) (0 :: rows)

  let rows (ps : List ℕ) (slots cap : ℕ) : List ℕ :=
    ps.foldl (fun bs p => step ((1 <<< cap) - 1) (wt p) bs) (1 :: List.replicate slots 0)

  let fills (bits lo len : ℕ) : Bool :=
    (((bits >>> lo) &&& ((1 <<< len)-1)) == ((1 <<< len)-1))

  let Can (P : Finset ℕ) (k q : ℕ) : Prop :=
    ∃ s ⊆ P, s.card = k ∧ ∑ p ∈ s, wt p = q

  have can_mono {P Q : Finset ℕ} {k q : ℕ} (h : Can P k q) (hp : P ⊆ Q) :
      Can Q k q := by
    obtain ⟨s,hs,hk,hq⟩ := h
    exact ⟨s,hs.trans hp,hk,hq⟩

  have can_take {P : Finset ℕ} {p k q : ℕ} (h : Can P k q) (hp : p ∉ P) :
      Can (insert p P) (k+1) (q+wt p) := by
    obtain ⟨s,hs,rfl,rfl⟩ := h
    have fresh : p ∉ s := fun e => hp (hs e)
    exact ⟨insert p s, insert_subset_insert _ hs, card_insert_of_notMem fresh,
      by rw [sum_insert fresh, Nat.add_comm]⟩

  have fills_sound {b lo len q : ℕ} (h : fills b lo len = true)
      (hl : lo ≤ q) (hu : q < lo+len) : b.testBit q = true := by
    have e := congrArg (fun v : ℕ => v.testBit (q-lo)) (beq_iff_eq.mp h)
    change (((b >>> lo) &&& ((1 <<< len)-1)).testBit (q-lo)) = ((1 <<< len)-1).testBit (q-lo) at e
    rw [show (1 : ℕ) <<< len = 2^len by simp [Nat.shiftLeft_eq]] at e
    simpa only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      decide_eq_true (show q-lo<len by omega), Bool.and_true, show lo+(q-lo)=q by omega] using e

  let Sound (P : Finset ℕ) (bs : List ℕ) : Prop :=
    ∀ (i : ℕ) (hi : i < bs.length) (q : ℕ), bs[i].testBit q = true → Can P i q

  have step_sound {P : Finset ℕ} {bs : List ℕ} {mask p : ℕ}
      (h : Sound P bs) (hp : p ∉ P) : Sound (insert p P) (step mask (wt p) bs) := by
    intro i hi q hbit
    have ib : i < bs.length := by simpa [step] using hi
    simp only [step, List.getElem_zipWith, Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with old | new
    · exact can_mono (h i ib q old) (subset_insert _ _)
    · simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at new
      obtain ⟨hshift, _⟩ := new
      cases i with
      | zero => simp at hshift
      | succ i =>
        have hprev := h i (by omega) (q-wt p) hshift.2
        simpa only [show q-wt p+wt p=q by omega] using can_take hprev hp

  have fold_sound (ps : List ℕ) {P : Finset ℕ} {bs : List ℕ} (mask : ℕ)
      (hn : ps.Nodup) (hd : Disjoint P ps.toFinset) (hs : Sound P bs) :
      Sound (P ∪ ps.toFinset) (ps.foldl (fun v p => step mask (wt p) v) bs) := by
    induction ps generalizing P bs with
    | nil => simpa using hs
    | cons p ps ih =>
      have fresh : p ∉ P := fun e => (disjoint_left.mp hd) e (by simp)
      have tail : Disjoint (insert p P) ps.toFinset := by
        rw [disjoint_left]
        intro i hi htail
        rcases mem_insert.mp hi with rfl | hP
        · exact (List.nodup_cons.mp hn).1 (List.mem_toFinset.mp htail)
        · exact disjoint_left.mp hd hP (by simp [htail])
      simpa only [List.foldl_cons, List.toFinset_cons, union_insert, insert_union] using
        ih (List.nodup_cons.mp hn).2 tail (step_sound (mask := mask) hs fresh)

  have rows_sound (ps : List ℕ) (slots cap : ℕ) (nd : ps.Nodup) :
      Sound ps.toFinset (rows ps slots cap) := by
    have init : Sound ∅ (1 :: List.replicate slots 0) := by
      intro i hi q hbit
      cases i with
      | zero =>
        have hq : q=0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit
        subst q
        exact ⟨∅,Subset.rfl,rfl,by simp⟩
      | succ i => simp at hbit
    simpa only [rows, empty_union] using
      fold_sound ps ((1 <<< cap)-1) nd (by simp) init

  let Band := ℕ × ℕ

  let Covers (P : Finset ℕ) (k : ℕ) (b : Band) : Prop :=
    ∀ q, b.1 ≤ q → q ≤ b.2 → Can P k q

  let united (a b : Band) : Band :=
    if a.2 < a.1 then b else if b.2 < b.1 then a
    else if a.1 ≤ b.2+1 ∧ b.1 ≤ a.2+1 then (min a.1 b.1, max a.2 b.2)
    else if b.2-b.1 ≤ a.2-a.1 then a else b

  have united_sound {P : Finset ℕ} {k : ℕ} {a b : Band}
      (ha : Covers P k a) (hb : Covers P k b) : Covers P k (united a b) := by
    unfold united
    split_ifs with e f g h
    · exact hb
    · exact ha
    · intro q l u
      change min a.1 b.1 ≤ q at l
      change q ≤ max a.2 b.2 at u
      by_cases inA : a.1 ≤ q ∧ q ≤ a.2
      · exact ha q inA.1 inA.2
      · exact hb q (by omega) (by omega)
    · exact ha
    · exact hb

  let bstep (p : ℕ) (bs : List Band) : List Band :=
    bs.zipWith united ((1,0) :: (bs.map fun b => (b.1+wt p,b.2+wt p)))

  let BandSound (P : Finset ℕ) (bs : List Band) : Prop :=
    ∀ (k : ℕ) (hk : k < bs.length), Covers P k bs[k]

  have bstep_sound {P : Finset ℕ} {p : ℕ} {bs : List Band}
      (hs : BandSound P bs) (hp : p ∉ P) : BandSound (insert p P) (bstep p bs) := by
    intro i hi
    have h : i < bs.length := by simpa [bstep] using hi
    simp only [bstep,List.getElem_zipWith]
    apply united_sound
    · intro q hq hu
      exact can_mono (hs i h q hq hu) (subset_insert _ _)
    · cases i with
      | zero => intro q hq hu; change 1 ≤ q at hq; change q ≤ 0 at hu; omega
      | succ i =>
        simp only [List.getElem_cons_succ, List.getElem_map]
        intro q hq hu
        change bs[i].1+wt p ≤ q at hq
        change q ≤ bs[i].2+wt p at hu
        have prev := hs i (by omega) (q-wt p) (by omega) (by omega)
        simpa only [show q-wt p+wt p=q by omega] using can_take prev hp

  have band_fold_sound (ps : List ℕ) {P : Finset ℕ} {bs : List Band}
      (hn : ps.Nodup) (hd : Disjoint P ps.toFinset) (hs : BandSound P bs) :
      BandSound (P ∪ ps.toFinset) (ps.foldl (fun v p => bstep p v) bs) := by
    induction ps generalizing P bs with
    | nil => simpa using hs
    | cons p ps ih =>
      have fresh : p ∉ P := fun e => disjoint_left.mp hd e (by simp)
      have tail : Disjoint (insert p P) ps.toFinset := by
        rw [disjoint_left]
        intro i hi htail
        rcases mem_insert.mp hi with rfl | hP
        · exact (List.nodup_cons.mp hn).1 (List.mem_toFinset.mp htail)
        · exact disjoint_left.mp hd hP (by simp [htail])
      simpa only [List.foldl_cons,List.toFinset_cons,union_insert,insert_union] using
        ih (List.nodup_cons.mp hn).2 tail (bstep_sound hs fresh)

  have seed_sound {ps : List ℕ} {v : List Band} {slots cap : ℕ} (nd : ps.Nodup)
      (cert : ∀ i : Fin v.length, v[i].1 ≤ v[i].2 →
        i.val < (rows ps slots cap).length ∧
        fills ((rows ps slots cap).getD i.val 0) v[i].1 (v[i].2-v[i].1+1) = true) :
      BandSound ps.toFinset v := by
    intro k hk q hq hu
    obtain ⟨hb,hc⟩ := cert ⟨k,hk⟩ (hq.trans hu)
    change k < (rows ps slots cap).length at hb
    change fills ((rows ps slots cap).getD k 0) v[k].1 (v[k].2-v[k].1+1) = true at hc
    have hbit := fills_sound (q := q) hc hq (by omega)
    apply rows_sound ps slots cap nd k hb q
    simpa [List.getD, List.getElem?_eq_getElem hb] using hbit

  let firstPrimes : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151]

  let laterPrimes : List ℕ := [157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823]

  let initial : List Band := [(0, 0), (10, 10), (71, 71), (14603, 14604), (34934, 34936), (134093, 134096), (2382572, 2382582), (2251996, 2252023), (2870661, 2871045), (3505545, 3534517), (2094317, 5905977), (1796974, 7302665), (1664574, 8510898), (1625470, 9222267), (1737921, 9953400), (2020438, 10561978), (2258117, 11147251), (2625876, 11515010), (3211149, 11752689), (3819727, 12035206), (4550860, 12147657), (5262229, 12108553), (6470462, 11976153), (7867150, 11678810), (10238610, 10267582), (10902082, 10902466), (10876158, 10876185), (11390545, 11390555), (10606311, 10606314), (11704837, 11704839), (12100684, 12100685), (9553252, 9553252), (11606937, 11606937), (13773127, 13773127)] ++ List.replicate 107 (1,0)

  let finalBands : List Band := laterPrimes.foldl (fun bs p => bstep p bs) initial

  have initial_ok : BandSound firstPrimes.toFinset initial := by
    let data := rows firstPrimes 33 13773128
    have checks : (List.range initial.length).all (fun i =>
        let b := initial.getD i (1,0)
        decide (b.2 < b.1) || (decide (i < data.length) && fills (data.getD i 0) b.1 (b.2-b.1+1))) = true := by
      decide +kernel
    apply seed_sound (slots := 33) (cap := 13773128) (by decide +kernel)
    intro i hvalid
    have hi := List.all_eq_true.mp checks i.val (List.mem_range.mpr i.isLt)
    have ident : initial.getD i.val (1,0) = initial[i] := by simp [List.getD]
    simp only [ident, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hi.resolve_left (Nat.not_lt.mpr hvalid)

  have sound : BandSound (firstPrimes.toFinset ∪ laterPrimes.toFinset) finalBands :=
    band_fold_sound laterPrimes (by decide +kernel) (by decide +kernel) initial_ok
  have size : finalBands.length=141 := by decide +kernel
  have hk : k<finalBands.length := by omega
  have rb : (finalBands.getD k (1,0)).1 ≤ q ∧ q ≤ (finalBands.getD k (1,0)).2 := by
    rcases window with ⟨hl,hu,hq,hq'⟩ | ⟨hl,hu,hq,hq'⟩
    · have hc : ∀ i : Fin 55, (finalBands.getD (14+i.val) (1,0)).1 ≤ 1949626367 ∧
          3898621695 ≤ (finalBands.getD (14+i.val) (1,0)).2 := by decide +kernel
      let i : Fin 55 := ⟨k-14,by omega⟩
      have b := hc i
      rw [show 14+i.val=k by dsimp [i]; omega] at b
      exact ⟨b.1.trans hq,hq'.trans b.2⟩
    · have hc : ∀ i : Fin 65, (finalBands.getD (15+i.val) (1,0)).1 ≤ 3874999995 ∧
          5823995323 ≤ (finalBands.getD (15+i.val) (1,0)).2 := by decide +kernel
      let i : Fin 65 := ⟨k-15,by omega⟩
      have b := hc i
      rw [show 15+i.val=k by dsimp [i]; omega] at b
      exact ⟨b.1.trans hq,hq'.trans b.2⟩
  simp only [List.getD,List.getElem?_eq_getElem hk,Option.getD_some] at rb
  have own := sound k hk q rb.1 rb.2
  apply can_mono own
  intro p hp
  have primeTable : (firstPrimes++laterPrimes).all (fun p =>
      decide (7≤p ∧ p≤823) && (List.range 27).all (fun d =>
        decide (p < (d+2)^2) || p%(d+2) != 0)) = true := by decide +kernel
  have hp' : p ∈ firstPrimes++laterPrimes := by simpa using hp
  have dat := List.all_eq_true.mp primeTable p hp'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at dat
  obtain ⟨⟨hmin,hmax⟩,screen⟩ := dat
  have hpr : p.Prime := by
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro d hd hds hdiv
    have hmax' : p.sqrt<29 := Nat.sqrt_lt.mpr (by omega)
    have hit := List.all_eq_true.mp screen (d-2) (List.mem_range.mpr (by omega))
    have hsq := Nat.le_sqrt'.mp hds
    have hm := Nat.mod_eq_zero_of_dvd hdiv
    rw [show d-2+2=d by omega] at hit
    simp [show ¬ p<d^2 by omega,hm] at hit
  refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hmax,hpr⟩,?_⟩
  simp only [mem_insert,mem_singleton]
  omega

lemma assemble_small {m k q e : ℕ} (he : e ∈ ([0,16,81,97,625,641,706,722] : List ℕ))
    (assembly : m=240*q+k+e)
    (hit : ∃ s ⊆ (823 : ℕ).primesLE \ {2,3,5}, s.card=k ∧ (∑ p ∈ s, (p^4-1)/240)=q) :
    ∃ s ⊆ (823 : ℕ).primesLE, m=∑ p ∈ s,p^4 := by
  obtain ⟨s,hs,hcard,hq⟩ := hit
  obtain ⟨v,hv,hvsum⟩ := small_subset he
  have small : ({2,3,5} : Finset ℕ) ⊆ (823 : ℕ).primesLE := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num [Nat.mem_primesLE]
  have separate : Disjoint s v := disjoint_left.mpr fun p hp hp' =>
    (mem_sdiff.mp (hs hp)).2 (hv hp')
  have norm : ∀ p ∈ (823 : ℕ).primesLE \ {2,3,5}, p^4=240*((p^4-1)/240)+1 := by
    intro p hp
    obtain ⟨hp',hne⟩ := mem_sdiff.mp hp
    obtain ⟨hb,hpr⟩ := Nat.mem_primesLE.mp hp'
    simp only [mem_insert,mem_singleton,not_or] at hne
    exact normalized_power hpr hne.1 hne.2.1 hne.2.2
  have hsum : (∑ p ∈ s, p^4) = 240*q+k := by
    calc
      _ = ∑ p ∈ s, (240*((p^4-1)/240)+1) := sum_congr rfl (fun p hp => norm p (hs hp))
      _ = _ := by rw [sum_add_distrib, ← mul_sum, hq]; simp [hcard]
  refine ⟨s ∪ v, union_subset (hs.trans sdiff_subset) (hv.trans small), ?_⟩
  rw [sum_union separate, hsum, hvsum]
  exact assembly

/-- The unconditional part of the finite interval, expressed in the original units. -/
lemma represented_in_220_classes {m : ℕ} (hl : 467910329514 ≤ m) (hu : m ≤ 935669206554)
    (hr : m%240 ≤ 84 ∨ (95 ≤ m%240 ∧ m%240 ≤ 229)) :
    ∃ s ⊆ (823 : ℕ).primesLE, m=∑ p ∈ s,p^4 := by
  let r := m%240
  let d := (r+226)%240
  have dr : d≤70 ∨ (81≤d ∧ d≤215) ∨ 226≤d := by dsimp [d,r]; omega
  have hd : d<240 := Nat.mod_lt _ (by decide)
  let e : ℕ := if d<2 then 0 else if d<16 then 722 else if d<81 then 16
    else if d<97 then 81 else if d<145 then 97 else if d<161 then 625
    else if d<226 then 641 else 706
  have h : e ∈ ([0,16,81,97,625,641,706,722] : List ℕ) ∧
      e≤722 ∧ e%240≤d ∧ d-e%240≤54 := by
    dsimp only [e]
    split_ifs <;> norm_num <;> omega
  let k := 14+(d-e%240)
  have kl : 14≤k := by dsimp [k]; omega
  have ku : k≤68 := by dsimp [k]; omega
  have rem : (k+e)%240=m%240 := by
    dsimp only [k,d,r] at *
    omega
  obtain ⟨q,eq⟩ := quotient (show k+e ≤ m by omega) rem
  exact assemble_small h.1 (by omega : m=240*q+k+e)
    (certified_central (Or.inl ⟨kl,ku,by omega,by omega⟩))

end FourthCentral
namespace FourthCover
open Finset

abbrev Band := ℕ × ℕ

def Covers (P : Finset ℕ) (k : ℕ) (b : Band) : Prop :=
  ∀ q, b.1  ≤  q → q  ≤  b.2 → Can P k q

def united (a b : Band) : Band :=
  if a.2 < a.1 then b else if b.2 < b.1 then a
  else if a.1  ≤  b.2+1 ∧ b.1  ≤  a.2+1 then (min a.1 b.1, max a.2 b.2)
  else if a.1  ≤  b.1 then a else b

lemma united_sound {P : Finset ℕ} {k : ℕ} {a b : Band}
    (ha : Covers P k a) (hb : Covers P k b) : Covers P k (united a b) := by
  by_cases e : a.2 < a.1
  · simpa only [united,if_pos e] using hb
  by_cases f : b.2 < b.1
  · simpa only [united,if_neg e,if_pos f] using ha
  by_cases g : a.1  ≤  b.2+1 ∧ b.1  ≤  a.2+1
  · simp only [united,if_neg e,if_neg f,if_pos g]
    intro q l u
    change min a.1 b.1  ≤  q at l
    change q  ≤  max a.2 b.2 at u
    by_cases h : a.1  ≤  q ∧ q  ≤  a.2
    · exact ha q h.1 h.2
    · exact hb q (by omega) (by omega)
  · simp only [united,if_neg e,if_neg f,if_neg g]
    split <;> assumption

def bstep (p : ℕ) (bs : List Band) : List Band :=
  bs.zipWith united ((1,0) :: (bs.map fun b => (b.1+wt p,b.2+wt p)))

def BandSound (P : Finset ℕ) (bs : List Band) : Prop :=
  ∀ (k : ℕ) (hk : k < bs.length), Covers P k bs[k]

lemma bstep_sound {P : Finset ℕ} {p : ℕ} {bs : List Band}
    (hs : BandSound P bs) (hp : p ∉ P) : BandSound (insert p P) (bstep p bs) := by
  intro i hi
  have h : i < bs.length := by simpa [bstep] using hi
  simp only [bstep,List.getElem_zipWith]
  apply united_sound
  · intro q hq hu
    exact can_mono (hs i h q hq hu) (subset_insert _ _)
  · cases i with
    | zero => intro q hq hu; change 1  ≤  q at hq; change q  ≤  0 at hu; omega
    | succ i =>
      simp only [List.getElem_cons_succ, List.getElem_map]
      intro q hq hu
      change bs[i].1+wt p  ≤  q at hq
      change q  ≤  bs[i].2+wt p at hu
      have prev := hs i (by omega) (q-wt p) (by omega) (by omega)
      simpa only [show q-wt p+wt p=q by omega] using can_take prev hp

lemma band_fold_sound (ps : List ℕ) {P : Finset ℕ} {bs : List Band}
    (hn : ps.Nodup) (hd : Disjoint P ps.toFinset) (hs : BandSound P bs) :
    BandSound (P ∪ ps.toFinset) (ps.foldl (fun v p => bstep p v) bs) := by
  induction ps generalizing P bs with
  | nil => simpa using hs
  | cons p ps ih =>
    have fresh : p ∉ P := fun e => disjoint_left.mp hd e (by simp)
    have tail : Disjoint (insert p P) ps.toFinset := by
      rw [disjoint_left]
      intro i hi htail
      rcases mem_insert.mp hi with rfl | hP
      · exact (List.nodup_cons.mp hn).1 (List.mem_toFinset.mp htail)
      · exact disjoint_left.mp hd hP (by simp [htail])
    simpa only [List.foldl_cons,List.toFinset_cons,union_insert,insert_union] using
      ih (List.nodup_cons.mp hn).2 tail (bstep_sound hs fresh)



def tailPrimes : List ℕ := [283, 307, 313, 331, 347, 353, 367, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823]
def baseBands : List Band := (List.range 141).map fun i =>
  if i=8 then (20000000,221000000) else if i=66 then (1594186718,1795186718) else (1,0)
def lastBands := tailPrimes.foldl (fun bs p => bstep p bs) baseBands
def endpoints (k : ℕ) : Band := lastBands.getD k (1,0)

theorem weighted_band (seed : ∀ q, 20000000 ≤ q → q ≤ 221000000 → Can pool.toFinset 8 q)
    {k q : ℕ} (hk : k<141) (hl : (endpoints k).1  ≤  q) (hu : q  ≤  (endpoints k).2) :
    Can ((823 : ℕ).primesLE \ {2,3,5}) k q := by
  have start : BandSound pool.toFinset baseBands := by
    intro j hj u l h
    by_cases j8 : j=8
    · subst j
      exact seed u (by simpa [baseBands] using l) (by simpa [baseBands] using h)
    by_cases j66 : j=66
    · subst j
      have l' : 1594186718 ≤ u := by simpa [baseBands] using l
      have h' : u ≤ 1795186718 := by simpa [baseBands] using h
      obtain ⟨s,hs,hc,hsum⟩ := seed (1815186718-u) (by omega) (by omega)
      refine ⟨pool.toFinset \ s, sdiff_subset, ?_, ?_⟩
      · rw [card_sdiff_of_subset hs,hc]
        decide +kernel
      · have tot : ∑ p ∈ pool.toFinset,wt p = 1815186718 := by decide +kernel
        have eq := sum_sdiff (f := wt) hs
        omega
    · simp [baseBands,j8,j66] at l h
      omega
  have sound := band_fold_sound tailPrimes (by decide +kernel : tailPrimes.Nodup)
    (by decide +kernel : Disjoint pool.toFinset tailPrimes.toFinset) start
  have size : lastBands.length=141 := by decide +kernel
  have hk' : k<lastBands.length := by omega
  simp only [endpoints,List.getD,List.getElem?_eq_getElem hk',Option.getD_some] at hl hu
  apply can_mono (sound k hk' q hl hu)
  intro p hp
  have primeTable : (pool++tailPrimes).all (fun p =>
      decide (7 ≤ p ∧ p ≤ 823) && (List.range 27).all (fun d =>
        decide (p < (d+2)^2) || p%(d+2) != 0)) = true := by decide +kernel
  have hp' : p ∈ pool++tailPrimes := by simpa using hp
  have dat := List.all_eq_true.mp primeTable p hp'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at dat
  obtain ⟨⟨hmin,hmax⟩,screen⟩ := dat
  have hpr : p.Prime := by
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro d hd hds hdiv
    have hmax' : p.sqrt<29 := Nat.sqrt_lt.mpr (by omega)
    have hit := List.all_eq_true.mp screen (d-2) (List.mem_range.mpr (by omega))
    have hsq := Nat.le_sqrt'.mp hds
    have hm := Nat.mod_eq_zero_of_dvd hdiv
    rw [show d-2+2=d by omega] at hit
    simp [show ¬ p<d^2 by omega,hm] at hit
  refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hmax,hpr⟩,?_⟩
  simp only [mem_insert,mem_singleton]
  omega



structure Choice where
  k : ℕ
  e : ℕ
  deriving DecidableEq
structure Route where
  cut : ℕ
  left : Choice
  right : Choice

def residues : List ℕ := [85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239]
def routes : List Route := [⟨3898621693,⟨69,16⟩,⟨69,16⟩⟩,
    ⟨3898621693,⟨70,16⟩,⟨70,16⟩⟩,
    ⟨3898621693,⟨71,16⟩,⟨71,16⟩⟩,
    ⟨3898621693,⟨72,16⟩,⟨72,16⟩⟩,
    ⟨3898621693,⟨73,16⟩,⟨73,16⟩⟩,
    ⟨2132560726,⟨9,81⟩,⟨74,16⟩⟩,
    ⟨3898621693,⟨10,81⟩,⟨75,16⟩⟩,
    ⟨3898621693,⟨11,81⟩,⟨76,16⟩⟩,
    ⟨3898621693,⟨12,81⟩,⟨77,16⟩⟩,
    ⟨3898621693,⟨13,81⟩,⟨78,16⟩⟩,
    ⟨3898621693,⟨69,641⟩,⟨69,641⟩⟩,
    ⟨3898621693,⟨70,641⟩,⟨70,641⟩⟩,
    ⟨3898621693,⟨71,641⟩,⟨71,641⟩⟩,
    ⟨3898621693,⟨72,641⟩,⟨72,641⟩⟩,
    ⟨3898621693,⟨73,641⟩,⟨73,641⟩⟩,
    ⟨2132560728,⟨9,706⟩,⟨74,641⟩⟩,
    ⟨3898621693,⟨10,706⟩,⟨75,641⟩⟩,
    ⟨3898621693,⟨11,706⟩,⟨76,641⟩⟩,
    ⟨3898621693,⟨12,706⟩,⟨77,641⟩⟩,
    ⟨3898621693,⟨13,706⟩,⟨78,641⟩⟩]
def allowedOffsets : List ℕ := [0,16,81,97,625,641,706,722]
def Valid (r low high : ℕ) (c : Choice) : Prop :=
  c.k<141 ∧ c.e ∈ allowedOffsets ∧ (c.k+c.e)%240=r ∧
  (endpoints c.k).1+(c.k+c.e)/240 ≤ low ∧ high ≤ (endpoints c.k).2+(c.k+c.e)/240
instance (r l h : ℕ) (c : Choice) : Decidable (Valid r l h c) := by unfold Valid; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem route_certificate : ∀ i : Fin 20,
    let r := residues.getD i.val 0
    let b := routes.getD i.val ⟨0,⟨0,0⟩,⟨0,0⟩⟩
    Valid r 1949626372 b.cut b.left ∧ Valid r (b.cut+1) 3898621694 b.right := by decide +kernel

theorem edge_solution (seed : ∀ q, 20000000 ≤ q → q ≤ 221000000 → Can pool.toFinset 8 q)
    (m : ℕ) (hl : 467910329514 ≤ m) (hu : m ≤ 935669206554)
    (h : 85 ≤ m%240 ∧ m%240 ≤ 94 ∨ 230 ≤ m%240) :
    ∃ s ⊆ (823 : ℕ).primesLE, m=∑ p ∈ s,p^4 := by
  let i : Fin 20 := ⟨if m%240 ≤ 94 then m%240-85 else m%240-220, by split <;> omega⟩
  have rid : residues.getD i.val 0=m%240 := by
    have idx : ∀ t : Fin 20, residues.getD t.val 0=if t.val<10 then 85+t.val else 220+t.val := by decide +kernel
    rw [idx i]; dsimp [i]; split_ifs <;> omega
  let b := routes.getD i.val ⟨0,⟨0,0⟩,⟨0,0⟩⟩
  have cert := route_certificate i
  change Valid (residues.getD i.val 0) _ b.cut b.left ∧ Valid _ (b.cut+1) _ b.right at cert
  rw [rid] at cert
  have good : ∃ c : Choice, c.k<141 ∧ c.e ∈ allowedOffsets ∧ (c.k+c.e)%240=m%240 ∧
      (endpoints c.k).1+(c.k+c.e)/240  ≤  m/240 ∧ m/240  ≤  (endpoints c.k).2+(c.k+c.e)/240 := by
    by_cases low : m/240 ≤ b.cut
    · obtain ⟨hk,he,hr,h1,h2⟩ := cert.1
      exact ⟨b.left,hk,he,hr,by omega,by omega⟩
    · obtain ⟨hk,he,hr,h1,h2⟩ := cert.2
      exact ⟨b.right,hk,he,hr,by omega,by omega⟩
  obtain ⟨c,hk,he,hr,h1,h2⟩ := good
  let q := m/240-(c.k+c.e)/240
  have hq := weighted_band seed hk (q:=q) (by dsimp [q]; omega) (by dsimp [q]; omega)
  apply FourthCentral.assemble_small he (k:=c.k) (q:=q) _ hq
  dsimp [q]
  omega

end FourthCover

namespace FourthCover
open Finset

/-- A tile records its width and the base-512 encodings of the tail subsets. -/
abbrev Tile := ℕ × List ℕ

def testTiles (hi : ℕ) : ℕ → List Tile → Bool
  | lo, [] => lo == hi
  | lo, (w,cs)::ts => (joined lo w cs == mask w) && testTiles hi (lo+w) ts

def Span (lo hi : ℕ) : Prop := ∀ q, lo ≤ q → q < hi → Can pool.toFinset 8 q

lemma testTiles_sound {hi lo : ℕ} {ts : List Tile} (h : testTiles hi lo ts=true) :
    Span lo hi := by
  induction ts generalizing lo with
  | nil =>
    have he : lo=hi := beq_iff_eq.mp h
    intro q hl hh; omega
  | cons t ts ih =>
    obtain ⟨w,cs⟩ := t
    simp only [testTiles,Bool.and_eq_true,beq_iff_eq] at h
    intro q hl hh
    by_cases lt : q<lo+w
    · exact tile_sound lo w cs h.1 q hl lt
    · exact ih h.2 q (by omega) hh

lemma span_join {a b c : ℕ} (h : Span a b) (h' : Span b c) : Span a c := by
  intro q hl hu
  by_cases lt : q<b
  · exact h q hl lt
  · exact h' q (by omega) hu

private def tiles0 : List Tile := [
  (2000000, [0, 233, 239, 251]),
  (2000000, [0, 241, 239, 251, 233]),
  (2000000, [0, 233, 239, 241, 251]),
  (2000000, [0, 233, 251, 241, 239]),
  (2000000, [251, 257, 239, 241, 233, 263, 271])]

private def tiles1 : List Tile := [
  (2000000, [257, 251, 263, 239, 269, 233, 241]),
  (2000000, [263, 269, 251, 257, 239, 277]),
  (2000000, [271, 269, 263, 257, 251, 277, 241]),
  (2000000, [277, 271, 263, 269, 257, 251, 239]),
  (2000000, [281, 277, 271, 269, 263, 257, 251, 239, 241])]

private def tiles2 : List Tile := [
  (2000000, [281, 293, 277, 271, 269, 263, 251, 257]),
  (2000000, [293, 281, 277, 271, 311, 269, 263, 257, 251]),
  (2000000, [293, 281, 311, 277, 271, 269, 317, 263, 128751, 257, 123631]),
  (2000000, [293, 311, 281, 317, 277, 271, 269, 263, 134889, 128751, 134897, 128753, 123625]),
  (2000000, [311, 293, 317, 281, 277, 271, 269, 137961, 128745, 137969, 128753, 131817, 134897, 128751, 131823, 134889, 131825])]

private def tiles3 : List Tile := [
  (2000000, [311, 317, 293, 281, 277, 137969, 137979, 138993, 137961, 131835, 142057, 134907, 137967, 131823, 138991, 138985, 271, 134889, 134895]),
  (2000000, [311, 317, 293, 281, 134913, 139003, 137969, 137979, 138993, 144111, 144105, 138985, 131825, 134907, 137961, 138991, 144113, 134897, 142063]),
  (2000000, [317, 311, 293, 337, 139015, 142065, 134913, 142075, 137985, 137991, 144123, 139003, 144111, 139009, 137969, 138993, 137979, 134907, 138991, 137967, 144105]),
  (2000000, [317, 311, 337, 293, 139015, 142081, 142075, 134913, 137985, 142065, 139003, 144105, 139009, 137969, 144123, 137991, 137979, 138993, 138991, 144111, 134907, 134897, 131835, 134889])]

private def tiles4 : List Tile := [
  (2000000, [317, 311, 337, 142093, 150257, 144135, 139021, 142081, 142087, 150255, 144129, 150249, 142075, 139003, 142065, 144113, 144111, 139009, 142063, 137985, 134907, 137969, 142057, 137961]),
  (2000000, [337, 317, 311, 150267, 142093, 159465, 142095, 142087, 144141, 144135, 144129, 150257, 150255, 144143, 139021, 142081, 139015, 139009, 137991, 144111, 134913, 144123, 137979]),
  (2000000, [337, 317, 311, 349, 150287, 150267, 159465, 150279, 144135, 150273, 159473, 144149, 142095, 142093, 144141, 150257, 134913, 139015, 144123, 139021, 142081, 144105, 142087, 144143, 142075])]

private def tiles5 : List Tile := [
  (2000000, [337, 317, 349, 311, 150287, 150285, 159465, 162543, 159473, 150267, 159471, 150273, 150279, 144129, 142093, 144149, 144123, 144141, 142095, 144113, 142075, 144135, 139021, 150249, 139015]),
  (2000000, [337, 349, 317, 150287, 150293, 162543, 162555, 162537, 150285, 159489, 150279, 159465, 159495, 159471, 159473, 150267, 144141, 139021, 150257, 162561, 144149, 137991, 144143, 142093, 144123]),
  (2000000, [337, 349, 317, 162543, 150287, 150293, 159501, 159489, 159473, 162537, 162545, 150285, 162555, 159471, 150279, 159483, 150297, 144141, 144149, 150267, 142081, 142093, 139021, 159465, 144143, 144135, 150257, 142087, 144123])]

private def tiles6 : List Tile := [
  (2000000, [349, 337, 359, 162555, 162543, 159509, 162561, 162575, 150293, 172777, 159489, 162573, 162567, 159503, 162545, 150297, 159501, 150287, 159495, 159483, 159465, 159471]),
  (2000000, [349, 337, 359, 172777, 162555, 162575, 162561, 159503, 159509, 162573, 162543, 162567, 159501, 150287, 150293, 162537, 150285, 159489, 159483, 150297, 159471, 162545, 150279, 150273]),
  (2000000, [349, 359, 337, 172777, 162575, 159509, 172783, 162585, 159501, 162561, 162555, 162567, 150287, 162545, 162573, 150293, 150297, 159495, 159489, 162543, 150279, 159473, 159465])]

private def tiles7 : List Tile := [
  (2000000, [349, 359, 337, 162575, 172777, 159525, 172783, 159513, 162585, 172785, 159501, 162567, 162581, 150297, 162543, 162573, 159495, 162555, 172807, 159465, 76936937, 162561, 159509]),
  (2000000, [359, 349, 337, 172783, 162597, 172777, 159525, 162575, 162585, 172785, 162581, 172795, 172807, 162567, 162573, 178921, 159509, 172813, 159513, 150285, 162545, 150293, 159501, 159503, 162543, 162537]),
  (2000000, [359, 349, 162597, 337, 172795, 162585, 159525, 172783, 172807, 178921, 162575, 373, 172813, 172777, 172785, 172815, 162581, 178927, 162567, 162573, 162561, 162543, 172801, 159509, 159513, 162545, 162537])]

private def tiles8 : List Tile := [
  (2000000, [359, 349, 373, 159525, 172795, 178929, 172813, 172815, 172807, 162597, 172801, 162585, 178927, 178939, 172777, 162575, 172785, 178945, 172783, 159513, 178921, 159509, 159503, 162555, 162567, 159501, 159495]),
  (2000000, [359, 373, 349, 162597, 172821, 172807, 178929, 172815, 172813, 172825, 178945, 178939, 159525, 172783, 172801, 172795, 178921, 159513, 178927, 184041, 162573, 172785, 159509, 159501, 162561]),
  (2000000, [359, 373, 349, 172825, 178929, 162597, 379, 172807, 172815, 162615, 178945, 178921, 178939, 172821, 162585, 172801, 172783, 172795, 172813, 159525, 162581, 159513, 162573])]

private def tiles9 : List Tile := [
  (2000000, [373, 359, 379, 349, 184041, 172825, 178951, 172813, 178929, 178927, 172821, 178939, 178921, 172815, 184059, 162597, 172807, 83238633, 159525, 162585, 162581, 162575]),
  (2000000, [373, 359, 379, 383, 178945, 172825, 172821, 178951, 184049, 172815, 178939, 178927, 172807, 172813, 184041, 178921, 172801, 162585, 159513, 178969, 178929, 162615, 178957]),
  (2000000, [373, 379, 359, 383, 162615, 178945, 172825, 178951, 172821, 184041, 184049, 178939, 172815, 178969, 172813, 162581, 178965, 178921, 178929, 184047]),
  (2000000, [373, 379, 383, 359, 184041, 178951, 184047, 172837, 184049, 184059, 178965, 162615, 172813, 178959, 184071, 162597, 172815])]

private def tiles10 : List Tile := [
  (2000000, [379, 373, 383, 389, 184041, 184047, 178945, 178951, 184049, 162615, 178969, 178957, 178959, 172825, 359, 172821, 172815, 172807, 178929]),
  (2000000, [379, 383, 373, 389, 184065, 184071, 178965, 184047, 162615, 184049, 178959, 172837, 172807, 178969, 184041, 172825]),
  (2000000, [383, 379, 389, 373, 184071, 191217, 184065, 178965, 178951, 178945, 172837, 172825, 162615, 184041, 184059, 184049, 184077]),
  (2000000, [383, 389, 379, 373, 184077, 178969, 184079, 191215, 184065, 162615, 178959, 184071, 178965, 184047, 178981, 178951, 184041, 172825]),
  (2000000, [383, 389, 379, 373, 397, 172855, 191209, 184085, 178969, 191217, 191215, 184079, 184065, 178981, 178965, 184041])]

private def tiles11 : List Tile := [
  (2000000, [389, 383, 379, 397, 373, 172855, 191217, 184089, 178981, 191215, 178969, 191209, 184085, 184071, 178957, 184065, 178951, 184077]),
  (2000000, [389, 383, 397, 379, 401, 191227, 184089, 191217, 178981, 172861, 191215, 191239, 184077, 191209, 194287, 184065, 373, 184071]),
  (2000000, [389, 397, 383, 401, 379, 194281, 194287, 191227, 172855, 191215, 184089, 178981, 178969, 178999, 184085, 184077, 172861, 184071]),
  (2000000, [397, 389, 401, 383, 379, 191227, 194289, 194287, 172855, 191233, 184089, 172861, 191217, 191215, 194281, 184065, 184085, 178981, 191209, 184077])]

private def tiles12 : List Tile := [
  (2000000, [397, 401, 389, 383, 191245, 196329, 194281, 178999, 194299, 194289, 194287, 191227, 191215, 191209, 172855, 184089, 196335, 191233, 184085, 184101, 184079, 184077]),
  (2000000, [397, 401, 389, 194305, 191253, 191245, 191247, 194319, 383, 194299, 191227, 184089, 194287, 196329, 194281, 179005, 196335, 184085, 191217, 194289, 191239]),
  (2000000, [401, 397, 389, 409, 199401, 194311, 196337, 191257, 191247, 191253, 196329, 179005, 191239, 196335, 194305, 194287, 178999, 194289, 184089, 184101]),
  (2000000, [401, 397, 409, 389, 199401, 184119, 194319, 196353, 194317, 191253, 196347, 194305, 178999, 194299, 191245, 191247, 196337, 196335, 196329])]

private def tiles13 : List Tile := [
  (2000000, [401, 409, 397, 184119, 199401, 194325, 196359, 199407, 194319, 199409, 389, 196337, 194311, 196353, 191247, 191253, 196329, 191245, 178999, 194305, 179005, 196347, 191257, 194299, 191233]),
  (2000000, [409, 401, 397, 199431, 184119, 184125, 194325, 196365, 191269, 196359, 194311, 199401, 196353, 199409, 191253, 194319, 179005, 199419, 196347, 194317, 194305, 196337, 196329]),
  (2000000, [409, 401, 397, 199431, 196373, 179025, 184125, 196377, 199425, 194325, 199401, 194341, 194319, 194329, 196359, 184119, 191269, 199407, 199409, 196353, 191257, 194311])]

private def tiles14 : List Tile := [
  (2000000, [409, 401, 397, 199437, 196377, 179025, 199431, 196373, 203505, 184125, 199425, 203503, 194325, 419, 184119, 191269, 199439, 194329, 199409, 196367, 196353, 196365, 199419, 194319, 194317, 191257, 205545]),
  (2000000, [409, 401, 419, 199445, 199437, 397, 199431, 191287, 203515, 196377, 194341, 199425, 199439, 184125, 203503, 184119, 196373, 179025, 421, 196353, 203497, 196367, 199407, 191253, 196365, 194325]),
  (2000000, [409, 419, 401, 421, 199449, 194359, 199445, 203515, 196389, 199431, 191287, 196373, 205551, 196377, 199425, 203503, 179025, 194341, 191269, 203497, 196365, 196367])]

private def tiles15 : List Tile := [
  (2000000, [409, 419, 421, 401, 199449, 203527, 203521, 199445, 203515, 191287, 196389, 196377, 199431, 179025, 199425, 203505, 203503, 199439, 205563, 203497, 205545, 205551]),
  (2000000, [419, 421, 409, 199449, 194359, 203527, 184145, 203533, 191293, 196389, 203521, 205553, 199445, 203515, 196377, 191287, 199425, 203505, 194341, 199437, 199431, 205545, 196373]),
  (2000000, [419, 421, 409, 194359, 199449, 205569, 184145, 209641, 203527, 203521, 205551, 203533, 203515, 203535, 205563, 199461, 203503, 205553, 191293, 196377]),
  (2000000, [419, 421, 409, 196407, 205575, 194359, 205569, 203545, 209641, 203541, 199449, 203535, 184145, 199461, 205553, 205563, 191293, 196389, 205581, 205551, 203533, 199445, 191287])]

private def tiles16 : List Tile := [
  (2000000, [421, 419, 409, 184157, 196407, 205583, 209641, 203541, 205575, 209647, 194359, 205569, 184145, 203533, 205563, 199449, 203527, 205581, 199461, 203545, 191287, 203515]),
  (2000000, [421, 419, 431, 199479, 209649, 184157, 209647, 203557, 196413, 205583, 203545, 205575, 205581, 196407, 205569, 205593, 409, 203541, 203533, 203535, 194365, 199449, 209641]),
  (2000000, [421, 419, 431, 199479, 209659, 194385, 203557, 205593, 209671, 184157, 209649, 205583, 203545, 209647, 196407, 433, 205575, 209665, 194365, 203535, 196413, 194359])]

private def tiles17 : List Tile := [
  (2000000, [421, 419, 431, 433, 199485, 199479, 209659, 184157, 209671, 191313, 205605, 196413, 203557, 205575, 209665, 203545, 209647, 209649, 205589, 205581, 203541, 191293, 203535, 203527]),
  (2000000, [431, 421, 433, 419, 199485, 194385, 196433, 209677, 209679, 199479, 205605, 209671, 205581, 203541, 209659, 205593, 203545, 205589, 205583, 194359, 196413, 203557, 209665]),
  (2000000, [431, 433, 421, 419, 194385, 199485, 209679, 209685, 205605, 199479, 214761, 214767, 209677, 205583, 209659, 191313, 203535, 209671, 205581, 203575]),
  (2000000, [431, 433, 421, 419, 215785, 209685, 194385, 209689, 214767, 209677, 203575, 199485, 205605, 184157, 191325, 214769, 191313, 199479, 205593, 205583, 209665, 209679, 196413])]

private def tiles18 : List Tile := [
  (2000000, [431, 433, 421, 215791, 215785, 215803, 196433, 214779, 215793, 191325, 199485, 214767, 209679, 194385, 209685, 209689, 203575, 209677, 199479, 419, 209671, 184157]),
  (2000000, [433, 431, 215791, 215803, 209701, 215785, 214785, 203581, 215793, 209685, 214791, 214767, 214779, 196433, 203575, 194385, 215809, 205605, 209677, 214761, 205623, 209689, 199479, 191325, 199485]),
  (2000000, [433, 431, 199505, 215803, 205629, 194397, 209701, 215791, 214791, 215809, 214799, 215793, 203581, 214785, 191335, 214769, 196433, 214767, 214779, 214797, 194385, 209677, 205605])]

private def tiles19 : List Tile := [
  (2000000, [433, 431, 199505, 214799, 194407, 205629, 209701, 215803, 196445, 215791, 194397, 214791, 191335, 203581, 215809, 215815, 215785, 196433, 205623, 214785, 209671, 214779, 209685, 194385, 209679, 215793, 205605, 203575]),
  (2000000, [433, 431, 215823, 215833, 215821, 199505, 214799, 209719, 194407, 205629, 215829, 194397, 196445, 215815, 214809, 214797, 214805, 214791, 215791, 220905, 214785, 214761, 203581, 215809, 214779, 215793]),
  (2000000, [433, 431, 215823, 215833, 221937, 215829, 196455, 194407, 209719, 214809, 215821, 221929, 196445, 199517, 199505, 205629, 215815, 220905, 214799, 214785, 214797, 215809, 194397, 215803, 203581, 214779, 191335, 214767])]

private def tiles20 : List Tile := [
  (2000000, [433, 431, 215833, 221937, 209725, 199517, 209719, 215829, 215823, 196455, 220911, 220913, 203601, 221929, 194407, 220905, 214799, 215821, 196445, 205629, 199505, 214805, 214797, 215791, 215815, 215803, 214779, 215793, 203581, 215785, 209701, 205623, 196433]),
  (2000000, [433, 431, 215845, 221929, 214821, 215833, 196455, 221937, 220923, 220935, 209725, 199517, 220911, 209719, 214809, 203601, 215823, 220913, 194407, 196445, 220905, 205629, 221935, 215829, 215809, 209701, 205623, 214785, 215821, 214799, 214805, 215815, 214797, 191335, 215803, 203581])]

private def tiles21 : List Tile := [
  (2000000, [433, 215845, 205649, 199527, 220923, 221937, 220929, 220943, 196455, 194421, 221959, 214839, 209725, 214821, 221929, 215833, 220935, 221953, 203613, 220941, 221947, 209719, 221935, 220913, 221965, 199517, 214809, 196445, 215823, 214845, 214805, 215821, 203601, 205629, 199505]),
  (2000000, [221947, 220935, 215845, 199527, 220929, 194421, 221965, 220943, 214839, 221959, 220923, 205649, 221937, 221953, 196455, 220949, 199517, 203613, 215833, 221929, 220941, 209725, 221935, 203601, 221977, 214821, 194407, 215823, 220911, 220905, 220913, 215821, 214809, 196445, 205629, 209719, 214805, 214797])]

private def tiles22 : List Tile := [
  (2000000, [221953, 215863, 199527, 220941, 220943, 221965, 209745, 214845, 220935, 221973, 215845, 221959, 194421, 220953, 196469, 203613, 196455, 214839, 220929, 205649, 221937, 214821, 220923, 221935, 209725, 199517, 221967, 220905, 194407, 205661, 196445, 104233713, 221929, 220911, 203601, 221977]),
  (2000000, [194421, 221959, 214839, 215863, 220943, 221973, 199527, 209745, 214845, 221965, 221977, 203613, 221953, 196469, 220935, 215845, 220949, 205661, 220941, 220953, 220929, 220923, 221967, 205671, 221937, 196455, 199517, 220911, 220913, 215833, 205649, 221929, 221935, 214821, 221947, 209719])]

private def tiles23 : List Tile := [
  (2000000, [221967, 215863, 221965, 205661, 215869, 221977, 214845, 209745, 221959, 221973, 220943, 199527, 220965, 194421, 220953, 196469, 203623, 214839, 221953, 196475, 220935, 220949, 220941, 215845, 203613, 221935, 221989, 221947, 215829, 209757, 199517, 102146793, 220929, 221937, 215833, 194407, 109976297, 110497513]),
  (2000000, [214845, 221973, 215863, 205661, 209745, 215869, 196475, 196469, 221977, 220965, 220953, 199541, 221965, 220943, 205671, 199527, 220949, 221959, 221967, 203623, 209757, 221953, 221989, 214839, 203613, 221947, 220929, 220941, 215845, 220913, 214821, 215833, 220983, 102136601])]

private def tiles24 : List Tile := [
  (2000000, [203623, 215869, 221989, 221977, 196475, 220965, 205671, 215863, 221973, 214845, 205661, 209745, 209757, 196469, 199541, 221959, 199547, 220953, 221965, 199527, 220943, 194421, 220983, 220941, 221967, 220949, 214865, 220929, 221953, 215889, 220923, 215845, 221947, 205649, 214821, 220913, 102146817, 203613, 220935, 221937, 109976315, 105279239, 99525401, 107367169, 110497537])]

private def tiles25 : List Tile := [
  (2000000, [220965, 196475, 215869, 203623, 221989, 199547, 221977, 209757, 205671, 199541, 214845, 221973, 215863, 205661, 209745, 215889, 220953, 220983, 196469, 214865, 199551, 203637, 221965, 220943, 220949, 221967, 221959, 220989, 199527, 220935, 221947, 220941, 194421, 214839, 221953, 209767, 105279257, 203613, 221937, 100580103, 220929, 215845, 220923, 222007, 105279247, 100573977])]

private def tiles26 : List Tile := [
  (2000000, [205671, 221989, 199547, 196475, 199541, 220965, 215889, 209757, 215869, 221977, 214865, 220983, 199551, 203637, 203623, 214845, 222007, 205661, 220989, 221973, 209767, 215863, 196469, 221959, 220953, 209745, 221967, 220943, 221965, 220949, 222013, 205685, 199527, 194421, 109977351, 220941, 221953, 214839, 203613, 220935, 221947, 220929, 107379439, 113112817, 203643, 107379433, 110506735, 109976327, 113107695, 104233753, 105282317, 109977357])]

private def tiles27 : List Tile := [
  (2000000, [209757, 203637, 215889, 199547, 205671, 199551, 221989, 220983, 222007, 196475, 220989, 220965, 214865, 199541, 215869, 209767, 221977, 203623, 214845, 205661, 221973, 205685, 215863, 196469, 222013, 221967, 221965, 203643, 209745, 221959, 220953, 194421, 214839, 214877, 199527, 107376397, 220943, 221953, 203613, 220949, 113630953, 99531541, 110512873, 110500603, 113631977, 110500615, 113112809, 100585199, 110504699, 113112815, 100580103, 109977351, 99531535, 105279269])]

private def tiles28 : List Tile := [
  (2000000, [199547, 215889, 203637, 199551, 220989, 222007, 209757, 209767, 214865, 220983, 205685, 205671, 196475, 221989, 222013, 220965, 215869, 199541, 203643, 214877, 221977, 203623, 205661, 221973, 215863, 214845, 196469, 221959, 220953, 209745, 194421, 215901, 221965, 220943, 203647, 113115881, 113115887, 110512879, 220949, 99531545, 109988603, 100580117, 221953, 99536647, 100585201, 102152967, 199527, 102146841, 97963797, 110504711, 102152961, 109980431, 97963801, 113118953, 104233765, 109980417, 221967, 214839, 109980429, 110501645, 113112817, 105282325, 100585211, 107376391, 104243963, 105292521, 107376385, 110504705, 99536641, 109988593, 109980423, 113631977, 107379441, 102146831])]

private def tiles29 : List Tile := [
  (2000000, [220983, 203637, 215889, 199551, 205685, 220989, 222007, 199547, 222013, 214865, 209767, 214877, 203643, 209757, 205671, 221989, 196475, 215869, 215901, 199541, 205691, 220965, 203647, 203623, 221977, 214845, 220953, 205661, 196469, 215863, 221973, 209745, 221967, 100585223, 104250113, 110506773, 105282329, 102136631, 113123049, 100585229, 102152967, 100580117, 113122033, 109997801, 100585217, 109988615, 110506767, 99536661, 102158057, 113115889, 107376399, 113123055, 99536665, 221965, 97952573, 104250089, 113115887, 113115899, 113122031, 107367193, 220949, 214839, 221959, 110506759, 107379457, 113637103, 110504717, 105292539, 105292529, 107376391, 109980431, 104243969, 100585211, 113637097, 110512879, 110506765, 110512873, 99531545, 100580109])]

private def tiles30 : List Tile := [
  (2000000, [215889, 199551, 203637, 214877, 220989, 222007, 205685, 209767, 203643, 222013, 199547, 220983, 214865, 215901, 203647, 205691, 209757, 205671, 221989, 196475, 220965, 215869, 221977, 102158087, 199541, 94288721, 203623, 205661, 113650409, 215863, 113643259, 220953, 107376409, 109997809, 221973, 113646321, 99543791, 109988623, 113118977, 196469, 109997801, 99525431, 113122043, 214845, 102152967, 110000873, 221009, 99536665, 113647337, 209781, 104243981, 104250097, 105292539, 99543793, 102158075, 100585223, 113640177, 99543785, 113123049, 102158063, 99536661, 113123055, 102146853, 113643249, 100592361, 209745, 221967, 205695, 214887, 110506765, 102158065, 109988615, 113115899, 99531557, 99536655, 113643247, 113123057, 113646313, 102136631, 110506773, 105282329])]

private def tiles31 : List Tile := [
  (2000000, [220989, 222007, 205685, 215889, 214877, 199551, 209767, 203637, 203643, 215901, 203647, 205691, 222013, 199547, 220983, 214865, 209781, 205671, 205695, 214887, 221009, 221989, 209757, 199541, 196475, 220965, 215869, 203623, 99531575, 221977, 110525167, 110522095, 110522089, 113126145, 104233783, 102158081, 102152985, 113643265, 203653, 100585237, 100585241, 99536665, 107379471, 113123057, 110512911, 105282341, 105292551, 107376405, 99525437, 100592361, 107389681, 109997807, 109988623, 102152981, 113646321, 110522097, 99543793, 113122043, 110000873, 110506765, 113647345, 107376399, 196469, 100585229, 97963813, 100585231, 99543791, 104243989, 104250107, 113646319, 99536661, 113126127, 105292545, 113128169, 104250097, 109988615, 102152973, 113123049, 113640169, 102158057])]

private def tiles32 : List Tile := [
  (2000000, [222013, 205685, 205691, 203647, 215901, 214877, 203643, 220989, 215889, 222007, 199551, 209781, 203637, 209767, 221009, 214887, 205695, 220983, 199547, 203653, 214865, 215911, 209757, 221989, 205671, 196475, 222033, 220965, 199541, 105298689, 102165225, 104250127, 104250113, 99543803, 110522095, 105298683, 102158081, 100574007, 99531575, 113643265, 102152985, 113128175, 104250119, 110000873, 110522113, 107376409, 215869, 113647345, 105298671, 113118977, 109988623, 102158087, 104255209, 99543791, 110522097, 107389681, 100585241, 100585223, 113123067, 107379477, 104243993, 113646321, 113128169, 109988629, 100592369, 104243983, 104255217, 221977, 113643259, 113126129, 113650409, 100585237, 110522089, 113122043, 104250107, 107389679, 105292559, 110506773, 113647337, 113640187, 97958717, 110000881, 113650415, 109997807, 107379481, 113646331, 99543815, 113123085])]

private def tiles33 : List Tile := [
  (2000000, [214877, 203643, 209781, 215901, 222013, 205691, 205685, 203647, 221009, 199551, 220989, 214887, 222007, 215889, 205695, 203653, 215911, 222033, 203637, 209767, 199547, 220983, 214865, 209787, 100595441, 205671, 110522119, 221989, 99543829, 110525167, 209757, 113646337, 113128193, 105282359, 110522107, 102146871, 100585241, 113123085, 110525179, 110512911, 113650433, 102158087, 113650417, 109988629, 104250125, 196475, 113643265, 104250119, 113652457, 104255209, 105292565, 113123079, 113128187, 102152985, 102152997, 110522095, 99543815, 199541, 100585237, 113646343, 100592385, 99543809, 113646331, 113126139, 104233783, 107389681, 110525161, 110000879, 102158081, 107389691, 100595439, 220965, 205701, 94288721, 97958717, 113122049, 105298673, 105298683, 104250113, 113128175, 107376421, 99543803, 113647345, 110000891, 100574007, 109997831, 100580133, 113134319, 113126151])]

private def tiles34 : List Tile := [
  (2000000, [215901, 203647, 209781, 205691, 221009, 205695, 214887, 203653, 214877, 222033, 205685, 215911, 203643, 222013, 220989, 199551, 222007, 209787, 205701, 215889, 203637, 209767, 199547, 220983, 214865, 102158105, 107389709, 99543823, 209757, 110525167, 99543821, 99543829, 97963831, 105303791, 104250119, 102158101, 113134321, 110525179, 107389691, 113652493, 100592369, 102146871, 113646343, 113646337, 113647367, 113658609, 102158093, 104250133, 100592379, 113650427, 109997837, 110525161, 113650417, 113643265, 104255227, 113128199, 102165233, 113658607, 110000891, 113652465, 113128193, 100585241, 105282359, 113134331, 221989, 99531575, 110512917, 105298689, 102152997, 113647355, 113646331, 110522119, 105298701, 109997801, 205671, 113134313, 113647361, 113128187, 113123079, 105292565, 99536677, 109997825, 113652457, 113650433, 107389681, 107379493, 113658601, 100585253, 113126157, 113652481, 107395817, 100592361, 102152981, 100592405])]

private def tiles35 : List Tile := [
  (2000000, [203653, 205691, 209781, 215911, 222033, 203647, 221009, 205695, 214887, 215901, 214877, 209787, 205685, 205701, 203643, 222013, 220989, 199551, 221021, 222007, 215889, 209791, 209767, 203637, 99536695, 220983, 100595457, 113650445, 99543845, 199547, 107395835, 214865, 110525197, 105303809, 107395825, 102158087, 105298695, 109997845, 105298713, 104255233, 102165243, 104250137, 110525185, 113652487, 113658609, 100595451, 102168303, 99543823, 102165233, 110000903, 110525191, 99543821, 110522113, 113647373, 102158101, 100595441, 99531581, 110525169, 113658607, 110000909, 113134337, 105303785, 107379493, 102146871, 104250133, 113126157, 113646337, 97963831, 113652475, 100595439, 102152997, 100595433, 102158105, 107389691, 104255215, 107376421, 97963837, 105282359, 113134321, 113123085, 104250127, 109997839, 110512921, 109997831, 99531575, 113126145, 102158093, 113128187, 104250119, 110000879, 104255245])]

private def tiles36 : List Tile := [
  (2000000, [209781, 214887, 221009, 205695, 215911, 222033, 209787, 203653, 205691, 203647, 205701, 214877, 215901, 209791, 221021, 205685, 203643, 222013, 220989, 199551, 222045, 222007, 215889, 203637, 209767, 110535401, 220983, 105298713, 214901, 99536695, 113134349, 100595457, 113652493, 105303815, 214865, 102168305, 102168297, 113650445, 102146871, 199547, 113143537, 100592397, 110525191, 105298709, 110525205, 100595451, 104255239, 102146877, 102158105, 100595441, 110011113, 113126159, 105303785, 102165249, 104262377, 105298695, 110000911, 97958737, 105298701, 105303791, 99543829, 100585253, 110522127, 113652487, 102158101, 109997849, 110011119, 113652481, 104250137, 99543823, 107389711, 113650447, 113143535, 113658607, 104255233, 113134331, 110525179, 105292569, 107389691, 107395835, 113143529, 105303793, 110525185, 107389703, 110522125, 109997839, 110522119, 113128199, 97963837, 110000909, 100595439, 113650433, 113134337, 97963831, 100580157, 104250127, 102158095, 110525197, 102158093, 110525161])]

private def tiles37 : List Tile := [
  (2000000, [203653, 209781, 215911, 209787, 205701, 222033, 205695, 221009, 214887, 221021, 209791, 205691, 203647, 222045, 215901, 214877, 214901, 205685, 203643, 222013, 199551, 220989, 215889, 113146607, 110535419, 222007, 203637, 110535409, 102170345, 113667825, 102168297, 209767, 110525209, 100595463, 110000921, 110525199, 113134351, 113650445, 110535401, 99536695, 105298725, 100595469, 105303815, 113652493, 100595471, 102168303, 102158105, 100592405, 105298713, 102170369, 113658607, 110522137, 107395841, 104244029, 110000897, 113652501, 99543845, 97958737, 102168315, 113658619, 104255233, 107379511, 107395825, 110522127, 109997849, 100595451, 100595457, 107395835, 107389709, 110522133, 113652495, 113143529, 104250149, 113134349, 107389721, 113650447, 105298701, 110011113, 99543829, 107389717, 99531581, 100592409, 113143535, 215925, 113652487, 110522125, 113128213, 104250137, 113134331, 113650439, 113126159, 113647373, 113128199, 102165231, 104244023, 104262377, 99543823, 99543821, 113126151, 102146871, 113123085, 113123079])]

private def tiles38 : List Tile := [
  (2000000, [222033, 221021, 215911, 209787, 209791, 205701, 209781, 203653, 222045, 214887, 214901, 221009, 205695, 215925, 205691, 203647, 205709, 214877, 215901, 209797, 205685, 222013, 203643, 100595477, 104262395, 113146607, 221031, 100592421, 113670889, 220989, 110535407, 100585271, 110535409, 113667817, 105310953, 102168321, 113134351, 107379511, 113134357, 209767, 110535401, 110522137, 105298725, 105303809, 100595481, 102170345, 102158105, 113143537, 110522133, 102165269, 222007, 110525199, 99536701, 105298713, 107395841, 100595463, 110525205, 113658637, 100595457, 102168303, 99536695, 102168297, 104262383, 99543829, 102153015, 110011121, 113134337, 100595471, 113146601, 110011113, 113658619, 102165255, 105303815, 113652501, 107400945, 107395861, 113652493, 104250149, 113143535, 107395825, 99543845, 104250137, 105303821, 100592405, 110000917, 113143529, 102168305, 105298709, 110011119, 97958737, 104244023, 113134349, 107389721, 107389711, 110000909, 105298703, 102168315, 110525209, 102170353, 105303823])]

private def tiles39 : List Tile := [
  (2000000, [209787, 205701, 222045, 209791, 215911, 221021, 222033, 214901, 215925, 209781, 203653, 214887, 205695, 209797, 205709, 221009, 221031, 205691, 203647, 215901, 214877, 205685, 214907, 105303833, 203643, 107389733, 222013, 110535407, 102153021, 110535419, 100585277, 113667825, 100595477, 104255269, 110000933, 105298713, 113670889, 110522149, 113146601, 113667835, 113658639, 110011143, 100595469, 104262401, 104244029, 109997861, 107400945, 107389717, 113667817, 100592421, 113134351, 113146607, 102170363, 104265455, 102168315, 104262385, 104255257, 109997849, 110535401, 100585271, 102170353, 102168297, 102165269, 102170345, 102153015, 102168305, 105310953, 100595481, 222055, 104255253, 99536701, 110525199, 110000921, 113143535, 102165255, 107379511, 107400937, 107395847, 105303821, 113658637, 113134357, 104255245, 99536695, 102168321, 107395855, 105298703, 113143537, 113652501, 107395841, 113658631, 99543845, 97958737, 104250149, 110522137, 100595463, 100595471, 105303809, 102168303, 110535409, 110525197, 110525209, 105298709, 110011137, 104262395, 102165243, 100580151, 113128193])]

private def tiles40 : List Tile := [
  (2000000, [221021, 214901, 209791, 205701, 215925, 222045, 209787, 215911, 205709, 209797, 222033, 221031, 203653, 209781, 214887, 214907, 205695, 222055, 221009, 203647, 205691, 215901, 214877, 110535431, 102158135, 105303833, 102168333, 110525221, 104265457, 107395853, 99543869, 113670907, 104262395, 113146607, 99531601, 107389733, 102170363, 110541551, 113658645, 107395865, 203643, 215931, 113146619, 113667817, 105310961, 102153021, 113667835, 100585271, 110535419, 105292599, 102170353, 102170345, 104250167, 113667823, 104262385, 102168321, 113658639, 113134351, 110525209, 100595477, 105298725, 100585277, 113658631, 107395841, 110017257, 102168335, 113658637, 113667825, 100595481, 110525205, 110522149, 105310953, 102153015, 113143565, 113143547, 102168327, 104265449, 105303809, 110522133, 113652493, 105303821, 104255257, 110535407, 107400943, 107379511, 100595469, 99543845, 102165269, 110000933, 104255247, 110535425, 105298743, 110535409, 102170351, 113134357, 107395847, 104244029, 113146601, 100595471, 107400937, 102165261, 113146609, 104255253, 110535401, 107395855, 104262377, 100592409, 104262401, 113134343, 104255269, 102168297, 104262407, 99543833, 107389709])]

private def tiles41 : List Tile := [
  (2000000, [209791, 215925, 221021, 222045, 209797, 205709, 221031, 214901, 205701, 209787, 222055, 214907, 215911, 222033, 215931, 203653, 209781, 205695, 214911, 221009, 214887, 203647, 102168345, 110535439, 205691, 99536721, 215901, 113667853, 104262415, 102158141, 102168341, 105310971, 105314043, 104262407, 102165285, 102158135, 110541545, 113670907, 100595493, 102168335, 110535425, 110017265, 107395861, 104265467, 102170375, 99543863, 110541551, 110525221, 110022377, 104267515, 113146625, 113146637, 99531601, 113143565, 113670913, 105303829, 104262413, 100595477, 113670897, 110535409, 105303845, 110535419, 113658645, 102153021, 113667823, 113134357, 113658637, 110011149, 107395855, 110522149, 102168327, 113146607, 113658649, 102165261, 113670889, 104262395, 113143553, 110000933, 113667825, 105310961, 105303833, 110535407, 100595471, 97963857, 100592405, 107389733, 105298725, 107395853, 102170363, 100595481, 102168321, 107400943, 113146619, 102170353, 110525209, 105303821, 102170351, 102165263, 102168333, 113146601, 113667841, 113667817, 102170345, 113658631, 110000921, 104267497, 105298713, 104267505])]

private def tiles42 : List Tile := [
  (1000001, [222045, 215925, 221031, 214901, 209797, 205709, 221021, 209791, 214907, 222055, 215931, 205701, 209787, 215911, 214911, 222033, 203653, 209781, 205695, 214887, 209805, 221009, 99536721, 203647, 113667861, 102158141, 113667853, 102170381, 110000951, 205691, 107400981, 110541545, 102168341, 102170375, 105314031, 215901, 104267497, 102168333, 102158135, 110535439, 105303833, 105314025, 104265467, 113667817, 110541553, 113146619, 107389733, 107400945, 105310961, 110011143, 104265457, 110541551, 105310977, 102165273, 105292605, 107400975, 104265479, 104262413, 104262401, 113667835, 104255269, 113667841, 110525221, 113670889, 110535431, 113143547, 113146631, 215935, 110017257, 113670897, 110535425, 113658645, 102170363, 113658649, 97963857, 104262395, 110011149, 104250167, 107395853, 113143565, 110011151, 107395847, 104262385, 104267503, 100585271, 110017275, 105303815])]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 200000000 in
theorem eight_window : Span 20000000 221000001 := by
  have h0 : Span 20000000 30000000 := testTiles_sound (ts:=tiles0) (by decide +kernel)
  have h1 : Span 30000000 40000000 := testTiles_sound (ts:=tiles1) (by decide +kernel)
  have h2 : Span 40000000 50000000 := testTiles_sound (ts:=tiles2) (by decide +kernel)
  have h3 : Span 50000000 58000000 := testTiles_sound (ts:=tiles3) (by decide +kernel)
  have h4 : Span 58000000 64000000 := testTiles_sound (ts:=tiles4) (by decide +kernel)
  have h5 : Span 64000000 70000000 := testTiles_sound (ts:=tiles5) (by decide +kernel)
  have h6 : Span 70000000 76000000 := testTiles_sound (ts:=tiles6) (by decide +kernel)
  have h7 : Span 76000000 82000000 := testTiles_sound (ts:=tiles7) (by decide +kernel)
  have h8 : Span 82000000 88000000 := testTiles_sound (ts:=tiles8) (by decide +kernel)
  have h9 : Span 88000000 96000000 := testTiles_sound (ts:=tiles9) (by decide +kernel)
  have h10 : Span 96000000 106000000 := testTiles_sound (ts:=tiles10) (by decide +kernel)
  have h11 : Span 106000000 114000000 := testTiles_sound (ts:=tiles11) (by decide +kernel)
  have h12 : Span 114000000 122000000 := testTiles_sound (ts:=tiles12) (by decide +kernel)
  have h13 : Span 122000000 128000000 := testTiles_sound (ts:=tiles13) (by decide +kernel)
  have h14 : Span 128000000 134000000 := testTiles_sound (ts:=tiles14) (by decide +kernel)
  have h15 : Span 134000000 142000000 := testTiles_sound (ts:=tiles15) (by decide +kernel)
  have h16 : Span 142000000 148000000 := testTiles_sound (ts:=tiles16) (by decide +kernel)
  have h17 : Span 148000000 156000000 := testTiles_sound (ts:=tiles17) (by decide +kernel)
  have h18 : Span 156000000 162000000 := testTiles_sound (ts:=tiles18) (by decide +kernel)
  have h19 : Span 162000000 168000000 := testTiles_sound (ts:=tiles19) (by decide +kernel)
  have h20 : Span 168000000 172000000 := testTiles_sound (ts:=tiles20) (by decide +kernel)
  have h21 : Span 172000000 176000000 := testTiles_sound (ts:=tiles21) (by decide +kernel)
  have h22 : Span 176000000 180000000 := testTiles_sound (ts:=tiles22) (by decide +kernel)
  have h23 : Span 180000000 184000000 := testTiles_sound (ts:=tiles23) (by decide +kernel)
  have h24 : Span 184000000 186000000 := testTiles_sound (ts:=tiles24) (by decide +kernel)
  have h25 : Span 186000000 188000000 := testTiles_sound (ts:=tiles25) (by decide +kernel)
  have h26 : Span 188000000 190000000 := testTiles_sound (ts:=tiles26) (by decide +kernel)
  have h27 : Span 190000000 192000000 := testTiles_sound (ts:=tiles27) (by decide +kernel)
  have h28 : Span 192000000 194000000 := testTiles_sound (ts:=tiles28) (by decide +kernel)
  have h29 : Span 194000000 196000000 := testTiles_sound (ts:=tiles29) (by decide +kernel)
  have h30 : Span 196000000 198000000 := testTiles_sound (ts:=tiles30) (by decide +kernel)
  have h31 : Span 198000000 200000000 := testTiles_sound (ts:=tiles31) (by decide +kernel)
  have h32 : Span 200000000 202000000 := testTiles_sound (ts:=tiles32) (by decide +kernel)
  have h33 : Span 202000000 204000000 := testTiles_sound (ts:=tiles33) (by decide +kernel)
  have h34 : Span 204000000 206000000 := testTiles_sound (ts:=tiles34) (by decide +kernel)
  have h35 : Span 206000000 208000000 := testTiles_sound (ts:=tiles35) (by decide +kernel)
  have h36 : Span 208000000 210000000 := testTiles_sound (ts:=tiles36) (by decide +kernel)
  have h37 : Span 210000000 212000000 := testTiles_sound (ts:=tiles37) (by decide +kernel)
  have h38 : Span 212000000 214000000 := testTiles_sound (ts:=tiles38) (by decide +kernel)
  have h39 : Span 214000000 216000000 := testTiles_sound (ts:=tiles39) (by decide +kernel)
  have h40 : Span 216000000 218000000 := testTiles_sound (ts:=tiles40) (by decide +kernel)
  have h41 : Span 218000000 220000000 := testTiles_sound (ts:=tiles41) (by decide +kernel)
  have h42 : Span 220000000 221000001 := testTiles_sound (ts:=tiles42) (by decide +kernel)
  exact (span_join (span_join (span_join (span_join (span_join h0 h1) (span_join h2 (span_join h3 h4))) (span_join (span_join h5 h6) (span_join h7 (span_join h8 h9)))) (span_join (span_join (span_join h10 h11) (span_join h12 (span_join h13 h14))) (span_join (span_join h15 (span_join h16 h17)) (span_join h18 (span_join h19 h20))))) (span_join (span_join (span_join (span_join h21 h22) (span_join h23 (span_join h24 h25))) (span_join (span_join h26 (span_join h27 h28)) (span_join h29 (span_join h30 h31)))) (span_join (span_join (span_join h32 h33) (span_join h34 (span_join h35 h36))) (span_join (span_join h37 (span_join h38 h39)) (span_join h40 (span_join h41 h42))))))

end FourthCover

theorem OMA.solution : OMA.R_oeis_a121571_R1_H2_R1.H1 := by
  intro m hl hu
  by_cases central : m%240 ≤ 84 ∨ (95 ≤ m%240 ∧ m%240 ≤ 229)
  · exact FourthCentral.represented_in_220_classes hl hu central
  · exact FourthCover.edge_solution (fun q l h => FourthCover.eight_window q l (by omega)) m hl hu (by omega)
