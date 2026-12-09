# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Asymptotic constants for slow recurrences (Aliabadi, Question 6.2)

## Original statement

    For each fixed integer \(m\ge3\), let \(P_m=(m-1,m)\), \(Q_m=(m^2-1,m^2)\) and \(T_m=\{P_m,Q_m\}\). For a recurrence pair \((\alpha,\beta)\), a walk starts from two arbitrary positive integers and satisfies \(w_{k+2}=\alpha w_{k+1}+\beta w_k\) for \(k\ge1\). Write \(s_{\alpha,\beta}(n)\) for the largest index at which \(n\) appears in any such walk. The critical set \(I_m=I_{T_m}(Q_m)\) consists of the positive integers \(n\) such that \(s_{Q_m}(n)\ge s_{P_m}(n)\). Let \(D_m\) be the set of values at indices \(t+1\), \(t\ge2\), in the \(Q_m\)-walk starting from \((1,1)\).
    
    Does \(|I_m\cap[1,x]|=C_m\log x+o(\log x)\) hold with \(C_m>0\) as \(x\to+\infty\)? If so, determine \(C_m\) and describe the contribution of the non-distinguished initial pairs.
    
    The formal target specifies the proposed constants as follows. Put \(D=m^2+1\) and \(M=mD\), with residues taken in \(\{0,\ldots,M-1\}\).
    \[
    (K_0,K_1,K_2,K_3)=((m+1)(1-m^2),\,1-m^2,\,D,\,(m+1)^2),
    \qquad
    W_r(m)=\sum_{c=2}^{D}(c-1)\mathbf{1}_{\{m(K_rc\bmod M)\ge c(m+1)^2\}}.
    \]
    \[
    C_m=\frac{\sum_{r=0}^3 W_r(m)}{8\log m}, \qquad
    C_m^{\mathrm{dist}}=
    \begin{cases}
    \frac{3}{8\log 3},&m=3,\\[2pt]
    \frac{4}{8\log m},&m\ge4.
    \end{cases}
    \]
    In addition to the full count, the target asks for \(|(I_m\setminus D_m)\cap[1,x]|=(C_m-C_m^{\mathrm{dist}})\log x+o(\log x)\).

## Source or original work

    Mohsen Aliabadi, Boundary Phenomena for Slow Recurrences: Finite and Infinite Critical Sets, arXiv:2611.05424v1 (2026). §6, Question 6.2 (Asymptotic constants), printed p. 12 (PDF p. 12). The family and distinguished values are defined in §1, p. 2.

## Definitions and assumptions

    The maximum is taken separately over all positive initial pairs for each recurrence. Ties count in favor of membership in \(I_m\). Counts are of distinct positive integers up to the real cutoff \(x\). The non-distinguished contribution counts critical values outside \(D_m\). All asymptotics hold with \(m\) fixed, and \(\log\) is the natural logarithm.
