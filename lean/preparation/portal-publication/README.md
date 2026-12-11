# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can indefinite causal order improve classical channel discrimination?

## Original statement

    Does there exist a finite ensemble of classical channels, with a prior on its labels and a finite positive number $k$ of uses, for which a classical general tester attains a strictly higher probability of guessing the label correctly than every causally ordered adaptive strategy using the same $k$ slots? A single label is drawn from the prior, and every slot receives an independent use of the channel with that label.
    
    Let $X$ and $Y$ be the common input and output alphabets and $I$ the label set. For a prior $p=(p_i)_{i\in I}$ and channels $C_i(y\mid x)$, the tester's average success is
    $$
    P_{\mathrm{gen}}(T)=\sum_{i\in I}p_i\sum_{x\in X^k}\sum_{y\in Y^k}
    T_i(x,y)\prod_{t=1}^{k}C_i(y_t\mid x_t).
    $$
    A deterministic ordered strategy specifies an input rule $q_t\colon Y^{t-1}\to X$ for each $t$ and a guess rule $g\colon Y^k\to I$. Write $y_{<t}=(y_1,\ldots,y_{t-1})$ for the outputs seen before use $t$. Its average success is
    $$
    P_{\mathrm{ord}}(q,g)=\sum_{i\in I}p_i\sum_{y\in Y^k}
    \mathbf{1}_{\{g(y)=i\}}\prod_{t=1}^{k}C_i(y_t\mid q_t(y_{<t})).
    $$
    Equivalently, do some such ensemble and tester admit a real threshold $c$ with $P_{\mathrm{ord}}(q,g)\le c<P_{\mathrm{gen}}(T)$ for every pair $(q,g)$?

## Source or original work

    Jessica Bavaresco, Mio Murao, and Marco Túlio Quintino, Unitary channel discrimination beyond group structures: Advantages of sequential and indefinite-causal-order strategies, Journal of Mathematical Physics, volume 63, article 042203, 2022. Conclusion, page ten, left column, the two sentences immediately following the question about permutation channels, in version three of the arXiv manuscript.

## Definitions and assumptions

    The alphabets $X,Y$ and label set $I$ are arbitrary finite nonempty sets. The prior satisfies $p_i\ge 0$ and $\sum_{i\in I}p_i=1$. Each channel is stochastic, so $C_i(y\mid x)\ge 0$ and $\sum_{y\in Y}C_i(y\mid x)=1$ for each $i,x$.
    
    A classical general tester consists of nonnegative real entries $T_j(x,y)$ for every $j\in I$, $x\in X^k$ and $y\in Y^k$, with normalization
    $$
    \sum_{j\in I}\sum_{x\in X^k}\sum_{y\in Y^k}
    T_j(x,y)\prod_{t=1}^{k}D_t(y_t\mid x_t)=1
    $$
    for every tuple of stochastic channels $(D_1,\ldots,D_k)$ from $X$ to $Y$. This is the classical diagonal form of the general tester normalization in Section Three. The success probability uses the same channel in every slot.
    
    An ordered strategy may use classical memory and private randomness. Fixing its random choices gives a deterministic strategy whose previous inputs and internal state are functions of the preceding outputs. Since every slot uses the same unknown channel, a classically adaptive choice of the next unused slot can be simulated by using the slots in chronological order. Randomized strategies average the successes of deterministic strategies, and the finite set of deterministic strategies has a maximum success.
