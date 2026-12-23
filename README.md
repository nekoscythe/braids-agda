# HTT

Braid groups and pure braid groups in Cubical Agda, ending in the short exact
sequence 1 → P → B → S → 1.

**`n` counts generators, not strands.** There are `n+1` strands, so
`BraidGroup n` is the textbook's braid group on `n+1` strands and it maps to
`FinSymGroup (suc n)`, the permutations of `n+1` points. Generators are numbered
0 to n-1 and strands 0 to n. Generator `i` swaps strands `i` and `i+1`.

**Products are read left to right.** In `p ∙ q` the braid `p` comes first, and in
the library's symmetric group the left factor is also applied first. If your
textbook multiplies permutations as functions, right factor first, its symmetric
group is the opposite of this one.

## Main theorem

In `src/Braids.agda`:

```agda
pureBraidSequence : (n : ℕ) → IsShortExact
  {PureBraidGroup n} {BraidGroup n} {FinSymGroup (suc n)} (forget n) (permutation n)
```

`IsShortExact ι π` has three fields: `ι` is injective, the image of `ι` equals
the kernel of `π`, and `π` is surjective.

## What is defined

| Name | Meaning | File |
| --- | --- | --- |
| `BB n` | a higher inductive type with one point, a loop for each generator and a square for each defining relation, groupoid-truncated | `Braids/BraidGroup.agda` |
| `BraidGroup n` | loops of `BB n` at `base`, with path composition | `Braids/BraidGroup.agda` |
| `strands` | the `n+1` strands as a family of sets over `BB n`; the loop `σ i` acts by the swap of `i` and `i+1` | `Braids/Permutation.agda` |
| `permutation n` | the homomorphism from braids to permutations | `Braids/Permutation.agda` |
| `PB n` | a point of `BB n` with a labelling of its strands: `Σ[ x ∈ BB n ] (Fin (suc n) ≃ ⟨ strands x ⟩)` | `Braids/PureBraidGroup.agda` |
| `PureBraidGroup n` | loops of `PB n` at `(base , idEquiv)` | `Braids/PureBraidGroup.agda` |
| `forget n` | the homomorphism from pure braids to braids that drops the labelling | `Braids/PureBraidGroup.agda` |

## What is proved

About swaps, in `src/Braids/AdjacentSwaps.agda`:

| Name | Statement |
| --- | --- |
| `swap-lower`, `swap-upper`, `swap-other` | `swapFun i` exchanges `i` and `i+1` and fixes every other point |
| `adjacentSwapsGenerate` | for each permutation, a list of generators whose product is that permutation |
| `Far≃`, `Adj≃` | the side conditions of `BB n` mean `i+2 ≤ j` and `j = i+1` |

About braids, in `src/Braids/BraidGroup.agda`:

| Name | Statement |
| --- | --- |
| `σ-commute` | `σ i ∙ σ j ≡ σ j ∙ σ i` when \|i-j\| ≥ 2 |
| `σ-braid` | `σ i ∙ σ j ∙ σ i ≡ σ j ∙ σ i ∙ σ j` when \|i-j\| = 1 |
| `BB-connected` | `BB n` is connected |

About the permutation map, in `src/Braids/Permutation.agda`:

| Name | Statement |
| --- | --- |
| `permOf-σ` | generator `i` goes to the swap of `i` and `i+1` |
| `permOf-braidOf` | `braidOf e` is a braid with permutation `e` |
| `permutation-surjective` | the permutation map is surjective |

The same file checks by computation that `σ₀ ∙ σ₁` sends strand 0 to position 2
and that `σ₁ ∙ σ₀` sends it to position 1.

About pure braids, in `src/Braids/PureBraidGroup.agda`:

| Name | Statement |
| --- | --- |
| `forget-injective` | two pure braids that are equal as braids are equal |
| `PureBraidGroup≃Ker` | the pure braid group is isomorphic to the kernel of the permutation map; by `PureBraidGroup≃Ker-forget` the isomorphism is `forget` |
| `PB-connected` | `PB n` is connected |
| `permOf-σ²`, `σ²` | the square of each generator is pure |

## What is not proved

- `BraidGroup n` satisfies the textbook relations, but it is not compared with a
  separately defined group given by generators and relations. In particular the
  universal property of the presentation is not proved, nor that the `σ i`
  generate the group.
- That the braid group is bigger than the symmetric group. Nothing here shows
  that `σ i ∙ σ i` is not the identity.
- Any link with geometric braids or configuration spaces.
- Generators or relations for the pure braid group, its splitting, and Artin's
  action on free groups.
- The case of zero strands, which this numbering leaves out.

## Build

Needs Agda 2.8.0 and [cubical](https://github.com/agda/cubical) at commit
`374ed76`, listed in Agda's `libraries` file (`~/.config/agda/libraries`).

    agda src/Braids.agda

This checks every file. The first run also checks the parts of cubical it uses
and takes about 3 minutes; after that it takes 5 to 20 seconds.
