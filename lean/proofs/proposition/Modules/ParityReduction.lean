import Mathlib
import Target

open PowerSeries Finset

namespace PartitionParity

abbrev PS := PowerSeries (ZMod 2)

noncomputable def reduce : PowerSeries ℤ →+* PS := PowerSeries.map (Int.castRingHom (ZMod 2))

theorem sub_eq_add (p q : PS) : p - q = p + q := by
  ext j
  simp only [map_add, sub_eq_add_neg, map_neg, ZMod.neg_eq_self_mod_two]

theorem square_factor (e : ℕ) : (1 + (X : PS)^e)^2 = 1 + X^(2*e) := by
  have h : (2 : PS) = 0 := by rw [← map_ofNat (C : ZMod 2 →+* PS), show (2 : ZMod 2) = 0 by decide, map_zero]
  rw [add_sq, one_pow, mul_one, h, zero_mul, add_zero, Nat.mul_comm, pow_mul]

theorem map_minus (a N : ℕ) :
    reduce (minusPoch a N) = ∏ j ∈ range N, (1 + (X : PS) ^ (a + 2*j)) := by
  simp [reduce, minusPoch, map_prod, map_X, sub_eq_add]

end PartitionParity
