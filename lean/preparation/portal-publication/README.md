# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The first fourteen one-step drops in the integer Newton iteration count

## Original statement

    For a positive integer $q$, set $x_0=q^2$ and iterate $$x_{j+1}=\left\lfloor\frac{x_j+\lfloor q^2/x_j\rfloor}{2}\right\rfloor.$$ Let $T(q)$ be the least $j\ge0$ for which $x_j=q$. Call $q$ a drop index if $T(q)=T(q+1)+1$, using a separate run with parameter $q+1$ starting at $(q+1)^2$ for the second count.
    
    The following are exactly the pairs $(q,T(q))$ at all drop indices up to and including the last listed index, in increasing order of $q$.
    
    $(1984,14)$
    
    $(45904,19)$
    
    $(29977903,29)$
    
    $(226862248179812039,63)$
    
    $(446296790519814655,64)$
    
    $(1728559809418909171,66)$
    
    $(6701508294047630105,68)$
    
    $(101002758808388906869,72)$
    
    $(90301588682150969903661,82)$
    
    $(178336877678380570906580,83)$
    
    $(178336877678380570912544,83)$
    
    $(10613823417787443078256323,89)$
    
    $(1255781892287261751206323215,96)$
    
    $(9730468973526866305515404627,99)$
    
    The least drop index is $1984$, with $T(1984)=14$ and $T(1985)=13$. The second drop index is $45904$, with $T(45904)=19$ and $T(45905)=18$.

## Source or original work

    Max Alekseyev listed the indices in A400649 and the corresponding counts in A400650. The independent notes by ddanila report a scan through thirty million and separate checks of the fourteen examples. The assertion of completeness beyond the scan comes from the OEIS list.

## Definitions and assumptions

    Each root is a positive integer. Count updates starting at zero. Division is integer division of nonnegative integers.
