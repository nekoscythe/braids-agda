# HTT

Braid groups in Cubical Agda. The two main results are the short exact sequence
1 → P → B → S → 1 and Artin's theorem that the braid group acts faithfully on a
free group. [docs/theory.md](docs/theory.md) explains the ideas and draws the
squares.

**`n` counts generators, not strands.** There are `n+1` strands, so
`BraidGroup n` is the textbook's braid group on `n+1` strands and it maps to
`FinSymGroup (suc n)`, the permutations of `n+1` points. Generators are numbered
0 to n-1 and strands 0 to n. Generator `i` swaps strands `i` and `i+1`.

**Products are read left to right.** In `p ∙ q` the braid `p` comes first, and in
the library's symmetric group the left factor is also applied first. If your
textbook multiplies permutations as functions, right factor first, its symmetric
group is the opposite of this one.

## Main theorems

In `src/Braids.agda`:

```agda
pureBraidSequence : (n : ℕ) → IsShortExact
  {PureBraidGroup n} {BraidGroup n} {FinSymGroup (suc n)} (forget n) (permutation n)
```

`IsShortExact ι π` has three fields: `ι` is injective, the image of `ι` equals
the kernel of `π`, and `π` is surjective.

In `src/Braids/ArtinFaithful.agda`, for Artin's homomorphism
`artin n : GroupHom (BraidGroup n) (AutGroup (Free (suc n)))`:

```agda
artin-injective : (n : ℕ) → isInjective (artin n)

artin-faithful : (b c : B n) → (∀ k → η k ◂ b ≡ η k ◂ c) → b ≡ c
```

The library's `isInjective` means that the kernel is trivial. The second form
says that two braids are equal as soon as they do the same to each of the `n+1`
letters.

## What is defined

| Name | Meaning | File |
| --- | --- | --- |
| `BB n` | a higher inductive type with one point, a loop for each generator and a square for each defining relation, groupoid-truncated | `Braids/BraidGroup.agda` |
| `BraidGroup n` | loops of `BB n` at `base`, with path composition | `Braids/BraidGroup.agda` |
| `actionFamily`, `braidAction` | the action of braids on a set, given by equivalences that satisfy the braid relations | `Braids/Actions.agda` |
| `strands` | the action on the `n+1` strands, where `σ i` swaps `i` and `i+1` | `Braids/Permutation.agda` |
| `permutation n` | the homomorphism from braids to permutations | `Braids/Permutation.agda` |
| `PB n` | a point of `BB n` with a labelling of its strands: `Σ[ x ∈ BB n ] (Fin (suc n) ≃ ⟨ strands x ⟩)` | `Braids/PureBraidGroup.agda` |
| `PureBraidGroup n` | loops of `PB n` at `(base , idEquiv)` | `Braids/PureBraidGroup.agda` |
| `forget n` | the homomorphism from pure braids to braids that drops the labelling | `Braids/PureBraidGroup.agda` |
| `g ◂ b`, `artin n` | Artin's action on words in `n+1` letters: `σ i` sends `xᵢ` to `xᵢ xᵢ₊₁ xᵢ⁻¹` and `xᵢ₊₁` to `xᵢ` | `Braids/ArtinAction.agda` |
| `push`, `add`, `slide` | the three pieces of a combed braid | `Braids/Combing.agda` |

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

About homomorphisms out of the braid group, in `src/Braids/Actions.agda`:

| Name | Statement |
| --- | --- |
| `braidRec`, `braidRec-σ` | elements `g i` of a group that satisfy the braid relations give a homomorphism that sends `σ i` to `g i` |
| `braidHom≡` | a homomorphism is determined by its values on the `σ i` |
| `braidInduction`, `subgroupInduction` | the `σ i` generate the braid group |
| `σ²≢1` | `σ i ∙ σ i` is not the identity, so the braid group is bigger than the symmetric group |

The first two are the universal property of the textbook presentation.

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

About Artin's action, in `src/Braids/ArtinAction.agda`, `Combing.agda` and
`ArtinFaithful.agda`:

| Name | Statement |
| --- | --- |
| `letter-moves` | a braid sends the letter `k` to a conjugate of the letter at the place where strand `k` ends |
| `move` | `add b · push (f ◂ b) · (add b)⁻¹ ≡ push f`: conjugation by braids is Artin's action |
| `comb` | every braid is `push f ∙ add b' ∙ slide k` |
| `artin-injective`, `artin-faithful` | Artin's action is faithful |
| `discreteBraid` | it can be decided whether two braids are equal |

## What is not proved

- Which automorphisms of the free group come from braids. (Artin's answer: those
  that send each letter to a conjugate of a letter and fix the product of all
  letters.)
- That the pieces of a combed braid are unique, and so that the pure braid group
  splits as a semidirect product. Only existence is proved.
- Generators and relations for the pure braid group.
- Any link with geometric braids or configuration spaces.
- The case of zero strands, which this numbering leaves out.

## Build

Needs Agda 2.8.0 and [cubical](https://github.com/agda/cubical) at commit
`374ed76`, listed in Agda's `libraries` file (`~/.config/agda/libraries`).

    agda src/Braids.agda

This checks every file. The first run also checks the parts of cubical it uses
and takes a few minutes; after that it takes about 40 seconds.
