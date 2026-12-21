# Exact Gini-Uniformity bound for Bell-diagonal states

## Original statement

For all normalized Bell-diagonal probability quadruples, write $p_{\max}=\max_i p_i$ and $c=\max(0,2p_{\max}-1)$. The concurrence is $c$, the partial-transpose trace norm is $1+c$, and the realignment norm is $2p_{\max}$ in the entangled region and at most one in the separable region. The Gini convex roof equals $1-\sqrt{1-c^2}$ and saturates the trace-norm lower bound.

## Source or original work

Xue Yang, Yun-Tong Xu, Shao-Ming Fei, Ming-Xing Luo, Quantifying Entanglement Structure via Schmidt Uniformity: A Gini-Based Approach, arXiv first version, December 18, 2026. Page 7, Section III, Example 4, Equations 40–43 and separable regime.

## Definitions and assumptions

The four Bell vectors are normalized coefficient matrices with the two possible relative signs on the diagonal and off-diagonal supports. Their density matrices are mixed by arbitrary nonnegative probabilities summing to one. Concurrence and Gini are both defined by their finite convex roofs.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section III. Lower bound on the Gini-Uniformity entanglement

https://arxiv.org/pdf/2612.30566v1

Paper 6b2971476e4c0d5aa85e2327 / 22 / trace-norm-lower-bound

SHA-256: eb01477c336868de2bd72a352e32ab1c2e91d8b16478320655b9320af2c6bb65

Page 7, Section III, Example 4, Equations 40–43 and separable regime

Thus, the proposed analytical lower bound is saturated over the entire family of two-qubit Bell-diagonal states, covering both entangled and separable cases.
