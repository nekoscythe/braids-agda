# The theory, step by step

Lecture numbers refer to
[Introduction to Homotopy Type Theory in Cubical Agda](https://cqts.github.io/introduction-to-cubical)
by David Jaz Myers and Mitchell Riley.

| Idea | Lecture | Used in |
| --- | --- | --- |
| Squares, path constructors | 2-1 | the type `BB n` |
| Transport along a path | 2-3, 2-5 | what a braid does to a point |
| Filling an open box | 2-4 | `pair-fill`, `BB-elimSet` |
| Univalence, the helix, ΩS¹ ≃ ℤ | 2-6 | `actionFamily` |
| Squares in propositions and sets fill by themselves | 2-7, 2-8 | induction over `BB n` |

## 1. A group as a space

The circle has one point and one loop, and its loops at `base` form the group ℤ.
Do the same for braids: one point, one loop `σ i` for each generator, and one
square for each relation. A square says that going right and then up equals going
up and then right.

              σ i                      pair i j                  pair i j
          ∙ — — — > ∙               ∙ — — — > ∙               ∙ — — — > ∙
          ^         ^               ^         ^               ^         ^
      σ j |         | σ j      refl |         | σ j       σ j |         | σ i
          |         |               |         |               |         |
          ∙ — — — > ∙               ∙ — — — > ∙               ∙ — — — > ∙
              σ i                       σ i                    pair i j

        σᵢσⱼ = σⱼσᵢ             pair i j = σᵢσⱼ          (σᵢσⱼ)σᵢ = σⱼ(σᵢσⱼ)

The braid group is `base ≡ base` in this type `BB n`. The constructor `trunc`
fills all higher cubes, so the loops form a set.

## 2. An action is a family over that space

The helix puts ℤ over `base` and lets `loop` act by the successor. Over `BB n` we
put any set X over `base` and let `σ i` act by an equivalence `e i`. Univalence
turns `e i` into a path `ua (e i)`. The family must also be defined on the
squares, and this one fills exactly when the `e i` commute:

                ua (e i)
            X — — — — — > X
            ^             ^
    ua (e j)|             | ua (e j)
            |             |
            X — — — — — > X
                ua (e i)

Carrying a point of X along a braid is the action of the braid. This one
construction (`braidAction`) is used three times:

| X | `σ i` acts by | Result |
| --- | --- | --- |
| the strands | swapping i and i+1 | the permutation map |
| any group G | multiplying by g i | the universal property |
| words in x₀, ..., xₙ | Artin's formula | Artin's action |

## 3. Pure braids are a covering

A point of `PB n` is a point of `BB n` with names for its strands. A loop there is
a braid that brings every name back:

               permOf b
           ∙ — — — — — > ∙  strands
           ^             ^
        id |             | id          permOf b = id
           |             |
           ∙ — — — — — > ∙  names
                 id

So pure braids are the kernel of the permutation map. `PB n` is connected because
adjacent swaps reach every naming, and this is the same fact as surjectivity.

## 4. Artin's action

Put the strands at n+1 holes in a disk. The loops x₀, ..., xₙ around the holes
generate a free group, and a braid drags them along:

    σ i :   xᵢ ↦ xᵢ xᵢ₊₁ xᵢ⁻¹      xᵢ₊₁ ↦ xᵢ      other letters stay

Write `g ◂ b` for what the braid b makes of the word g.

## 5. Why the action is faithful

Suppose b fixes every word. We show b = 1 by induction on the number of strands.

**Comb the braid.** Every braid is `b = push f ∙ add b' ∙ slide k`: strand 0 runs
around the others along a word f, then the other strands do a braid b', then
strand 0 moves to place k. To prove it, check that such products stay of this form
when multiplied by a generator. The key square says that moving `push` past
another braid changes the word by Artin's action:

               push (f ◂ b)
            ∙ — — — — — — > ∙
            ^               ^
      add b |               | add b
            |               |
            ∙ — — — — — — > ∙
                 push f

**Read off the pieces.**

1. b sends x₀ to a conjugate of xₖ. It fixes x₀, so k = 0.
2. Forget strand 0. Then `push f` does nothing and b' remains, so b' fixes every
   word. By induction b' = 1.
3. Now b = push f. It sends x₀ to w x₀ w⁻¹, where w becomes f when x₀ is
   forgotten. Since b fixes x₀, the word w commutes with x₀.

**A word that commutes with x₀ becomes trivial when x₀ is forgotten.** Take two
copies of the free group on the other letters. Those letters walk inside a copy.
The letter x₀ changes the copy, but only at the word 1:

    copy 1     · · · — 1 — · · ·
                       |
                       | x₀
                       |
    copy 2     · · · — 1 — · · ·

Start at 1. The word w walks to the place f. Since w commutes with x₀, the letter
x₀ must also change the copy at f. It only does that at 1, so f = 1, and b = 1.

It follows that equality of braids is decidable (`discreteBraid`): compare what the
two braids do to each letter. The action is marked `opaque` to keep checking fast,
so Agda will not run this on examples unless `_◂_` is unfolded.

## 6. Braids as programs

A program is a list of letters: `over i` crosses strands i and i+1, and `under i`
undoes this. Its meaning `⟦ w ⟧` is a braid, and every braid is the meaning of
some program (`program`).

Put a set X over `base` as in section 2. There are two ways to use a program on a
point of X: follow the letters one at a time (`run`), or carry the point along the
braid (`carry`). They agree:

                  run w
             X — — — — — > X
             ^             ^
          id |             | id
             |             |
             X — — — — — > X
               carry ⟦ w ⟧

`carry` is what we prove things about, and it does not depend on how the braid is
written. `run` is what Agda evaluates. This matters in practice: transport gets
several times slower with each letter, while the cost of `run` grows roughly in
proportion to the length of the program.

## 7. A qubit from three Fibonacci anyons

The information is not in the braid. It is in the joint quantum state of the
anyons, and the braid is the program that changes it.

Bring the first two of three Fibonacci anyons together, and the outcome is 1 or τ.
A state gives each outcome a complex number, so it is a row `(x , y)`. Then
`σ₀` multiplies each entry by a phase (the matrix R), and `σ₁` does the same after
a change of basis F, so it is F R F. The braid relation for the two gates is this
square, and Agda checks it by multiplying the matrices:

                 · G₀G₁
          Row — — — — — > Row
           ^               ^
      · G₁ |               | · G₀            G₀ = R,  G₁ = F R F
           |               |
          Row — — — — — > Row
                 · G₀G₁

**Exact numbers.** With ζ = exp(2πi/5) and τ = ζ + ζ⁻¹ = (√5 - 1)/2 we have
τ² = 1 - τ and ζ² = τζ - 1. So two steps of adding a root of a quadratic equation
(`Quadratic`) lead from ℤ to all the numbers we need, and each one is four
integers. The usual F contains √τ. Measuring the second amplitude in units of √τ
removes it, and the total probability becomes |x|² + τ|y|².

**Every braid is unitary** (`braids-are-unitary`). It is enough to check the two
gates, because the generators generate.

**A NOT gate.** The program σ₁² σ₀⁻⁴ σ₁² σ₀⁻⁴ σ₁² σ₀⁻⁴ σ₁² swaps the two outcomes,
with an error probability of exactly τ²⁴, about 0.00001 (`NOT-error`). It was found
by a computer search outside Agda. It is a pure braid (`NOT-pure`).

**Different braids can be the same gate.** σ₀¹⁰ does nothing to the qubit, but it
is not the trivial braid (`same-gate`, `different-braids`). So this action is not
faithful, unlike Artin's.

## 8. How this relates to the literature

- The numbers and gates are those of Nayak, Simon, Stern, Freedman and Das Sarma,
  [Non-Abelian anyons and topological quantum computation](https://arxiv.org/abs/0707.1889).
- Myers, Sati and Schreiber,
  [Topological Quantum Gates in Homotopy Type Theory](https://arxiv.org/abs/2303.02382),
  also describe a gate as transport, but in a family over the *pure* braid group
  that they build from the map that forgets strands. Here the gates are given by
  matrices instead. The map that forgets strands is now here (section 9); their
  family of gates over it is not.
- Later work of Sati and Schreiber looks at other anyons and other groups of gates.
  `Braids/Representations.agda` works for any commutative ring and any number of
  strands, so other gates given by two by two matrices can be put in the same way.

## 9. Forgetting a strand

Take a pure braid on n+2 strands and forget strand 0. What remains is a pure braid
on the other n+1 strands. This is a homomorphism `drop`, but only on pure braids:
on all braids it is not even defined, because strand 0 may end anywhere.

**Defining it.** By section 5, a braid that brings strand 0 back can be combed as
`push f ∙ add b`, and `drop` gives b. This needs the pieces to be unique
(`isPropCombed`):

1. b is fixed by what it does to the letters x₁, ..., xₙ₊₁ once x₀ is forgotten.
   By Artin's theorem that fixes b.
2. Then `push f = push g`. The map `push` is injective, by the argument of
   step 3 in section 5: if `push f = 1` then x₀ is fixed, so f = 1.

**The sequence.** The words f with `drop (push f) = 1` are exactly the kernel:

                push              drop
     1 — > F (n+1) — — — > P (n+2) — — — > P (n+1) — > 1
                                  < — — — —
                                     add               drop ∘ add = id

`add` puts in a strand 0 that does not move, so `drop ∘ add = id` and the sequence
splits (`freeSequence`, `drop-add`). Every pure braid is `push f ∙ add q` for
exactly one f and q (`pureSplitting`), and the two kinds of piece swap places by
Artin's action. This is the square of section 5, now for pure braids:

               push (g ◂ q⁻¹)
            ∙ — — — — — — — — > ∙
            ^                   ^
      add q |                   | add q          add q ∙ push g = push (g ◂ q⁻¹) ∙ add q
            |                   |
            ∙ — — — — — — — — > ∙
                    push g

So the pure braid group on n+2 strands is a semidirect product of the free group
on n+1 letters and the pure braid group on n+1 strands. Doing this again and again
gives the classical description: the pure braid group is built from free groups,
one for each strand.

**A practical point.** Agda cannot find b from the place where strand k of b ends,
nor from "b is pure". Leaving such a b to be guessed made Agda unfold transports
and stall. So `perm` is opaque, and the lemmas take b explicitly.

## 10. Combing by computation

The proofs of sections 5 and 9 say that the pieces of a combed braid exist, but
Agda cannot run them. `combW` does the same thing on lists, which Agda can run.
It reads a program one letter at a time and keeps the braid so far as

    add c ∙ push f ∙ slide k        c a program, f a reduced word, k a place

A new letter changes the slide by one of the squares of section 5, and the word f
then only needs the action of one crossing. At the end the loop is moved in front
with the square of section 9, `add c ∙ push f = push (f ◂ c⁻¹) ∙ add c`. Each step
carries its proof, so the result is the braid we started with (`combW-ok`).

Words cancel x x⁻¹ as they are built, and programs cancel σ σ⁻¹, so the answers
stay short. Since the pieces are unique, two programs for the same braid give the
same answer, and `src/Braids/CombExamples.agda` checks this on examples.

## 11. Checking a paper by computation

Sati and Schreiber (arXiv:2505.22144) write down explicit matrices for anyons on a
torus, an annulus and a sphere with three punctures, and claim equations between
them: the relations of the modular group, the Heisenberg relations, unitarity.
For a given K these are finite claims about matrices whose entries are roots of
unity. Agda can check each one by computing both sides exactly, in the ring ℤ[z]
with z = exp(πi/12). That ring has no zero divisors, so equal coefficients mean
equal numbers, and a computed `true` turns into a proof of the equation.

This checks examples, not the general K. A proof for every K would use the
Fourier sums of the paper's proofs. The examples still catch the usual slips:
a wrong sign, a wrong normalization, a wrong power of ξ. None turned up.

## 12. Compiling with certificates

A compiler that shortens programs is easy to write and easy to get wrong. There
are two ways to trust it. One is to prove it correct once: `clean` only cancels
σ σ⁻¹, and `clean-ok` proves it keeps the braid. The other is to check each
output: `shorten` uses that σᵢ¹⁰ is the identity gate for Fibonacci anyons, and
for each program Agda runs the input and the output exactly and compares the two
gates. That comparison is the proof, so a wrong output cannot get through.

`sameBraid` decides the same braid by combing (section 10). Its `true` is proved
sound. A `false` would need the combed words to be unique, which we have not
proved for words.

