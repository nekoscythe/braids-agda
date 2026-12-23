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
