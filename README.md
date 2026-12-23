# HTT

Braid groups and pure braid groups in Cubical Agda.

`src/Braids.agda` defines the classifying type `BB n` of the braid group on
`n+1` strands as a groupoid-truncated higher inductive type. The strands form a
family of sets over `BB n`, where each generator swaps two strands through
univalence. A pure braid is a braid that returns every strand to its start.

Proved so far:

- the pure braid group is the kernel of the permutation map (`P≃ker`)
- the map from pure braids to braids is injective (`forget-inj`)
- the square of each generator is pure (`square-pure`)

## Build

Needs Agda 2.8.0 and [cubical](https://github.com/agda/cubical) at commit
`374ed76`, listed in Agda's `libraries` file (`~/.config/agda/libraries`).

    agda src/Braids.agda

The first run also checks the parts of cubical it uses and takes a few minutes.
