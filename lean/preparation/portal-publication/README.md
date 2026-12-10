# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Jie Gu’s dynamical activity bound conjecture for cross-correlation asymmetry (Eq. 8)

## Original statement

    Consider a continuous-time Markov jump process on $N\geq 3$ states with transition rates $W_{mn}$ from $n$ to $m$ and a nonequilibrium stationary distribution $p$. For $m\ne n$, write $T_{mn}=W_{mn}p_n$ for the one-way flux. Let $\gamma$ be the largest positive $T_{mn}$ divided by the smallest positive $T_{mn}$. Define the total dynamical activity and entropy production rate by
    $$
    A=\sum_{m\ne n}T_{mn},\qquad
    \sigma=\sum_{T_{mn}>0}T_{mn}\log\!\frac{T_{mn}}{T_{nm}}.
    $$
    For real observables $a,b$ on the state space define
    $$
    \alpha_{ab}=\frac12\sum_{m\ne n}(a_n b_m-a_m b_n)T_{mn},\qquad
    D_a=\frac12\sum_{m\ne n}(a_m-a_n)^2T_{mn},\qquad
    D_b=\frac12\sum_{m\ne n}(b_m-b_n)^2T_{mn}.
    $$
    For $D_aD_b>0$, put $\chi_{ab}=\alpha_{ab}/\sqrt{D_aD_b}$. Does Eq. (8) hold for every such process and pair of observables on an arbitrary network topology?
    $$
    |\chi_{ab}|\leq\frac{\gamma}{\tan(\pi/N)}\sqrt{\frac{\sigma}{2A}}.
    $$

## Source or original work

    Jie Gu, Thermodynamic Bounds on the Asymmetry of Cross-Correlations with Dynamical Activity and Entropy Production, arXiv:2312.00354v2 (2024), Phys. Rev. E 109, L042101 (2024), DOI 10.1103/PhysRevE.109.L042101.

## Definitions and assumptions

    The off-diagonal rates are time independent and nonnegative, with $W_{mn}>0$ if and only if $W_{nm}>0$. The vector $p$ is a probability distribution with stationary flow balance $\sum_{n\ne m}W_{mn}p_n=p_m\sum_{n\ne m}W_{nm}$ for each state $m$. At least one pair has $T_{mn}\ne T_{nm}$, so the steady state is out of equilibrium. There is at least one positive one-way flux, and the observables satisfy $D_aD_b>0$. Sums run over ordered pairs of distinct states. The entropy sum uses the natural logarithm and omits zero fluxes.
