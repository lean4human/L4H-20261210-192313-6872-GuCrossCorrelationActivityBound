-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.StatisticalMechanics.CrossCorrelationActivityBoundRefutation

open scoped BigOperators

private theorem asymZeroOfDetailedBalance {N : ℕ} (w : Fin N → Fin N → ℝ)
    (p a b : Fin N → ℝ)
    (balance : ∀ m n, GuActivityBound.flux w p m n = GuActivityBound.flux w p n m) :
    GuActivityBound.asym w p a b = 0 := by
  let f : Fin N → Fin N → ℝ :=
    fun m n => (a n * b m - a m * b n) * GuActivityBound.flux w p m n
  have sumSwap : (∑ m, ∑ n, f m n) = ∑ m, ∑ n, f n m :=
    Finset.sum_comm
  have sumNeg : (∑ m, ∑ n, f n m) = -(∑ m, ∑ n, f m n) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [f]
    rw [balance m n]
    ring
  have sumZero : (∑ m, ∑ n, f m n) = 0 := by
    linarith only [sumSwap, sumNeg]
  change (1 / 2 : ℝ) * (∑ m, ∑ n, f m n) = 0
  rw [sumZero, mul_zero]

private theorem entropyZeroOfDetailedBalance {N : ℕ} (w : Fin N → Fin N → ℝ)
    (p : Fin N → ℝ)
    (balance : ∀ m n, GuActivityBound.flux w p m n = GuActivityBound.flux w p n m) :
    GuActivityBound.entropyRate w p = 0 := by
  unfold GuActivityBound.entropyRate
  apply Finset.sum_eq_zero
  intro m _
  apply Finset.sum_eq_zero
  intro n _
  by_cases positive : 0 < GuActivityBound.flux w p m n
  · rw [if_pos positive, ← balance m n, div_self (ne_of_gt positive), Real.log_one, mul_zero]
  · exact if_neg positive

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro conjecture
  apply D5.S3.StatisticalMechanics.CrossCorrelationActivityBoundRefutation.result
  intro N hN w p a b network positiveFlux positiveDiffusion
  have stationary : GuActivityBound.IsStationaryNetwork w p := by
    rcases network with ⟨nonnegative, bidirectional, ⟨probNonnegative, probTotal⟩, steady⟩
    have normalized : (∑ m, p m) = 1 := by
      first
      | exact probTotal
      | exact probTotal.symm
    exact ⟨nonnegative, bidirectional, probNonnegative, normalized, steady⟩
  change |GuActivityBound.asym w p a b| /
      Real.sqrt (GuActivityBound.diffusion w p a * GuActivityBound.diffusion w p b) ≤
    GuActivityBound.scaleRatio w p / Real.tan (Real.pi / N) *
      Real.sqrt (GuActivityBound.entropyRate w p / (2 * GuActivityBound.activity w p))
  by_cases nonequilibrium : ∃ m n, GuActivityBound.flux w p m n ≠ GuActivityBound.flux w p n m
  · exact conjecture N hN w p a b stationary nonequilibrium positiveFlux positiveDiffusion
  · have balance (m n : Fin N) : GuActivityBound.flux w p m n = GuActivityBound.flux w p n m := by
      by_contra different
      exact nonequilibrium ⟨m, n, different⟩
    rw [asymZeroOfDetailedBalance w p a b balance, entropyZeroOfDetailedBalance w p balance]
    simp
