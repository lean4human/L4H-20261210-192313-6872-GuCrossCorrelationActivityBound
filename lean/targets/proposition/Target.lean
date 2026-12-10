import Mathlib

open scoped BigOperators

/-- The stationary one-way flux from n to m, with the diagonal omitted. -/
noncomputable def GuActivityBound.flux {N : ℕ} (w : Fin N → Fin N → ℝ)
    (p : Fin N → ℝ) (m n : Fin N) : ℝ :=
  if m = n then 0 else w m n * p n

noncomputable def GuActivityBound.activity {N : ℕ} (w : Fin N → Fin N → ℝ)
    (p : Fin N → ℝ) : ℝ :=
  ∑ m, ∑ n, GuActivityBound.flux w p m n

noncomputable def GuActivityBound.entropyRate {N : ℕ} (w : Fin N → Fin N → ℝ)
    (p : Fin N → ℝ) : ℝ :=
  ∑ m, ∑ n, if 0 < GuActivityBound.flux w p m n then
    GuActivityBound.flux w p m n *
      Real.log (GuActivityBound.flux w p m n / GuActivityBound.flux w p n m)
    else 0

/-- The largest positive one-way flux divided by the smallest positive one. -/
noncomputable def GuActivityBound.scaleRatio {N : ℕ} (w : Fin N → Fin N → ℝ)
    (p : Fin N → ℝ) : ℝ :=
  let positiveFluxes := {x : ℝ | ∃ m n, x = GuActivityBound.flux w p m n ∧ 0 < x}
  sSup positiveFluxes / sInf positiveFluxes

noncomputable def GuActivityBound.asym {N : ℕ} (w : Fin N → Fin N → ℝ)
    (p a b : Fin N → ℝ) : ℝ :=
  (1 / 2) * ∑ m, ∑ n, (a n * b m - a m * b n) * GuActivityBound.flux w p m n

noncomputable def GuActivityBound.diffusion {N : ℕ} (w : Fin N → Fin N → ℝ)
    (p a : Fin N → ℝ) : ℝ :=
  (1 / 2) * ∑ m, ∑ n, (a m - a n)^2 * GuActivityBound.flux w p m n

/-- The diagonal of w cancels from the stationarity equation. -/
def GuActivityBound.IsStationaryNetwork {N : ℕ} (w : Fin N → Fin N → ℝ)
    (p : Fin N → ℝ) : Prop :=
  (∀ m n, 0 ≤ w m n) ∧
  (∀ m n, w m n ≠ 0 ↔ w n m ≠ 0) ∧
  (∀ m, 0 ≤ p m) ∧ (∑ m, p m) = 1 ∧
  (∀ m, ∑ n, w m n * p n = (∑ k, w k m) * p m)

/-- Gu's Eq. (8) for arbitrary finite network topologies in a nonequilibrium steady state. -/
def wishpool_target_prop : Prop :=
  ∀ (N : ℕ), 3 ≤ N → ∀ (w : Fin N → Fin N → ℝ) (p a b : Fin N → ℝ),
    GuActivityBound.IsStationaryNetwork w p →
    (∃ m n, GuActivityBound.flux w p m n ≠ GuActivityBound.flux w p n m) →
    (∃ m n, 0 < GuActivityBound.flux w p m n) →
    0 < GuActivityBound.diffusion w p a * GuActivityBound.diffusion w p b →
    |GuActivityBound.asym w p a b| /
        Real.sqrt (GuActivityBound.diffusion w p a * GuActivityBound.diffusion w p b) ≤
      GuActivityBound.scaleRatio w p / Real.tan (Real.pi / N) *
        Real.sqrt (GuActivityBound.entropyRate w p / (2 * GuActivityBound.activity w p))
