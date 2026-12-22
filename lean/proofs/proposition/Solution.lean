import Target
import ThetaRecurrence
import PartialThetaSupport

open PowerSeries Finset
open scoped PowerSeries.WithPiTopology

theorem PartitionParity.omegaTerm_reduces (n : ℕ) :
    reduce (omegaTerm n) = thetaRow 0 n := by
  let den := minusPoch 1 (n+1)
  have hc : constantCoeff den = 1 := by
    have h (j : ℕ) : constantCoeff (1 - (X : PowerSeries ℤ)^(1+2*j)) = 1 := by
      simp [map_sub, map_pow, zero_pow (by omega : 1+2*j ≠ 0)]
    simp [den, minusPoch, map_prod, h]
  have heven : (reduce den)^2 =
      ∏ j ∈ range (n+1), (1+(X : PS)^(2+4*j)) := by
    dsimp only [den]
    rw [map_minus, ← Finset.prod_pow]
    apply prod_congr rfl
    intro j _
    rw [square_factor, show 2*(1+2*j) = 2+4*j by omega]
  have hleft : (reduce den)^2 * (reduce (invOne den))^2 = 1 := by
    have h : den * invOne den = 1 := mul_invOfUnit _ _ (by simpa using hc)
    rw [← mul_pow, ← map_mul, h, map_one, one_pow]
  let I := ∏ j ∈ range (n+1), inverseFactor (2+4*j)
  have hright : (reduce den)^2 * I = 1 := by
    rw [heven]
    dsimp only [I]
    rw [← prod_mul_distrib]
    have h (j : ℕ) : (1+X^(2+4*j))*inverseFactor (2+4*j) = (1 : PS) :=
      factor_inverse _ (by omega)
    simp [h]
  have hinv : (reduce (invOne den))^2 = I := by
    calc
      _ = ((reduce den)^2 * I) * (reduce (invOne den))^2 := by rw [hright, one_mul]
      _ = ((reduce den)^2 * (reduce (invOne den))^2) * I := by ring
      _ = _ := by rw [hleft, one_mul]
  rw [omegaTerm, map_mul, map_pow, show reduce X = X by exact map_X _, map_pow, ← show den = minusPoch 1 (n+1) by rfl,
    hinv, thetaRow]
  simp [I]

theorem PartitionParity.mockOmega_reduces : reduce mockOmega = thetaSeries 0 := by
  ext d
  rw [show coeff d (reduce mockOmega) = Int.castRingHom (ZMod 2) (coeff d mockOmega) by
        rw [reduce, coeff_map],
    mockOmega, coeff_mk, map_sum, thetaSeries,
    (summable_thetaRow 0).map_tsum (coeff d) (PowerSeries.WithPiTopology.continuous_coeff _ _)]
  rw [tsum_eq_sum (s := range (d+1))]
  · apply sum_congr rfl
    intro n _
    rw [← omegaTerm_reduces, reduce, coeff_map]
  · intro n hn
    rw [mem_range] at hn
    exact thetaRow_coeff_zero _ _ _ (by omega)

theorem wishpool_solution : wishpool_target_prop := by
  open PartitionParity in
  apply PartialThetaSupport.nonperiodic_of_support
  intro m
  have hmod := ZMod.intCast_eq_intCast_iff (qOmegaCoeff m) 0 2
  simp only [Int.cast_zero, Nat.cast_ofNat] at hmod
  have heq : (qOmegaCoeff m : ZMod 2) = coeff m (X * thetaSeries 0) := by
    calc
      _ = coeff m (reduce (X * mockOmega)) := by rw [reduce, coeff_map]; rfl
      _ = _ := by rw [map_mul, show reduce X = X by exact map_X _, mockOmega_reduces]
  rw [← hmod, heq, ← pow_one (X : PS), coeff_X_pow_mul']
  by_cases hm : 1 ≤ m
  · rw [ite_eq_left hm]
    change (coeff (m-1) (thetaSeries 0) ≠ 0) ↔ _
    rw [thetaSeries_support (m-1) 0]
    constructor
    · rintro ⟨n, hn | hn⟩
      · exact ⟨n, Or.inl (by unfold firstDegree at hn; unfold PartialThetaSupport.first; omega)⟩
      · exact ⟨n, Or.inr (by unfold secondDegree firstDegree at hn; unfold PartialThetaSupport.second; omega)⟩
    · rintro ⟨n, hn | hn⟩
      · exact ⟨n, Or.inl (by unfold firstDegree; unfold PartialThetaSupport.first at hn; omega)⟩
      · exact ⟨n, Or.inr (by unfold secondDegree firstDegree; unfold PartialThetaSupport.second at hn; omega)⟩
  · rw [ite_eq_right hm]
    constructor
    · exact False.elim ∘ (fun hn => hn rfl)
    · rintro ⟨n, hn | hn⟩
      · unfold PartialThetaSupport.first at hn; omega
      · unfold PartialThetaSupport.second at hn; omega
