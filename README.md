# Coefficients of Ramanujan's mock theta function omega are not eventually periodic modulo two

## Original statement

Let $\omega(q)=\sum_{n\ge0}\frac{q^{2n(n+1)}}{(q;q^2)_{n+1}^2}$ be Ramanujan's third-order mock theta function and write $q\,\omega(q)=\sum_{n\ge0}a(n)q^n$. The sequence $a(n)$ is not eventually periodic modulo $2$: there are no integers $T\ge1$ and $N_0\ge0$ such that $a(n+T)\equiv a(n)\pmod 2$ for all $n\ge N_0$.

## Source or original work

George E. Andrews and Mohamed El Bachraoui, Periodicity of two-color partitions and their limits, arXiv version 1, Section 6, Remark 2, and Corollary 3 with its proof in Section 5.

## Definitions and assumptions

$(a;q)_n=\prod_{j=0}^{n-1}(1-aq^j)$, and $\omega(q)$ is expanded as a formal power series in $q$ with integer coefficients.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 6, further questions and conjectures

https://arxiv.org/pdf/2612.08279v1

Paper 6b29fa7f003f8976b91607db / 6 / s6

SHA-256: da6f4959cb90528273c8c34a91666739f3d8e220023beaaba681b9da8a6f870a

Page 12, Section 6, Remark 2

Remark 2. Corollary 3 proves nonperiodicity of qω(q) modulo 2. Congruence properties of mock theta functions have also been studied by Ahlgren and Kim [1] and Andersen [2]. Their results on linear congruences do not, by themselves, settle the question of eventual periodicity considered here.
