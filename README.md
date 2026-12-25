# Braids in Cubical Agda

Braid groups in Cubical Agda. The two main results are the short exact sequence
1 → P → B → S → 1 and Artin's theorem that the braid group acts faithfully on a
free group. Forgetting a strand splits the pure braid group into a free group and a smaller
pure braid group. Braids can also be run as programs on one qubit made of three
Fibonacci anyons, with exact results. The loop group is proved equal to the braid
group given by generators and relations, and the torus anyon representations of
Sati and Schreiber are proved for every K. [docs/theory.md](docs/theory.md) explains
the ideas, with diagrams.

**`n` counts generators.** There are `n+1` strands, so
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

In `src/Braids/Presentation.agda`, the loop group is the braid group of the
textbook: `PresGroup n` has generators `s i` and the relations
`s i · s j = s j · s i` for |i-j| ≥ 2 and `s i · s j · s i = s j · s i · s j` for |i-j| = 1.

```agda
braidPresentation : (n : ℕ) → GroupIso (BraidGroup n) (PresGroup n)

braidPresentation≡ : (n : ℕ) → BraidGroup n ≡ PresGroup n
```

In `src/Braids/ArtinFaithful.agda`, for Artin's homomorphism
`artin n : GroupHom (BraidGroup n) (AutGroup (Free (suc n)))`:

```agda
artin-injective : (n : ℕ) → isInjective (artin n)

artin-faithful : (b c : B n) → (∀ k → η k ◂ b ≡ η k ◂ c) → b ≡ c
```

The library's `isInjective` means that the kernel is trivial. The second form says
that two braids are equal as soon as they do the same to each of the `n+1` letters.

In `src/Braids/Splitting.agda`, forgetting strand 0 gives a short exact sequence
that splits:

```agda
freeSequence : (n : ℕ) → IsShortExact (pushP n) (drop n)
--   1 → Free (suc n) → PureBraidGroup (suc n) → PureBraidGroup n → 1

drop-add : (q : P n) → fst (drop n) (fst (addP n) q) ≡ q

pureSplitting : (n : ℕ) → Iso (P (suc n)) (F (suc n) × P n)
```

So every pure braid is `push f ∙ add q` for exactly one word f and one pure braid
q, and `add-push` says how the two pieces swap places.

## Running a braid program

A program is a list of letters `over i` and `under i`. In
`src/Braids/Fibonacci.agda`, `run` gives the exact state of the qubit after a
program, and `runMatrix` gives the exact gate:

```agda
-- σ₁² σ₀⁻⁴ σ₁² σ₀⁻⁴ σ₁² σ₀⁻⁴ σ₁²
NOT-error : prob-1 (run state-1 NOT) ≡ τ^ 24
NOT-error = refl

braids-are-unitary : ∀ b v w → inner (carry v b) (carry w b) ≡ inner v w
```

To try your own, open that file in an editor and normalise a term such as
`runMatrix (over fzero ∷ under (fsuc fzero) ∷ [])`. A number is printed as
`(a , b) , (c , d)`, which means (a + bτ) + (c + dτ)ζ, with ζ = exp(2πi/5) and
τ = (√5 - 1)/2. Agda writes negative numbers as `negsuc n`, which means -(n+1).

## Combing a braid by computation

`combW` in `src/Braids/CombWords.agda` combs a program on n+2 strands. It gives the
word that strand 0 runs along, a program for the other strands, and the place where
strand 0 ends. `combW-ok` proves the result is the same braid, and for a pure braid
`dropW-ok` proves that the program for the other strands is what `drop` gives.

To compute, use `bin/agda-eval` with a file and one or more expressions:

    $ bin/agda-eval src/Braids/CombExamples.agda "show (combW (twist 3))" "show (combW NOT)"
    > show (combW (twist 3))
    x 0 ∷ x 1 ∷ x 2 ∷ [] ,
    over 0 ∷ over 1 ∷ over 0 ∷ over 1 ∷ over 0 ∷ over 1 ∷ [] , 0

    > show (combW NOT)
    x⁻¹ 1 ∷ x⁻¹ 0 ∷ x⁻¹ 0 ∷ x⁻¹ 0 ∷ x⁻¹ 1 ∷ x⁻¹ 0 ∷ x⁻¹ 0 ∷ x⁻¹ 0 ∷
    x⁻¹ 1 ∷ x⁻¹ 0 ∷ x⁻¹ 0 ∷ x 1 ∷ x 0 ∷ x 1 ∷ x 0 ∷ x 1 ∷ [] ,
    over 0 ∷ over 0 ∷ over 0 ∷ over 0 ∷ over 0 ∷ over 0 ∷ over 0 ∷ over 0 ∷ [] , 0

(Agda breaks the lines in its own way.) `x j` is a loop of strand 0 around strand
j+1, and `over i` crosses strands i and i+1 of the others. So the full twist on 4
strands is strand 0 going once around all three others, followed by the full twist
of the other three. A program is a list such as `over fzero ∷ under (fsuc fzero) ∷ []`;
`src/Braids/CombExamples.agda` has short names `σ₀`, `σ₁`, `σ₀⁻¹`, `σ₁⁻¹` and the
programs `row n` and `twist n`. A program of 1,200 letters on 5 strands takes about
5 seconds.

## Checking the matrices of Sati and Schreiber

`src/Braids/SatiSchreiber.agda` takes the explicit matrices of H. Sati and
U. Schreiber, "Fractional Quantum Hall Anyons via the Algebraic Topology of Surplus
Flux Quanta" (arXiv:2505.22144), and checks the paper's claims about them by
computation, with exact numbers:

| Part of the paper | Cases checked | Claims checked in each case |
| --- | --- | --- |
| Prop. 3.38, the torus | K = 2, 4, 6 (and 12, in `SatiSchreiber12.agda`) | Ŝ⁴ = 1, Ŝ²(T̂Ŝ) = (T̂Ŝ)Ŝ², (T̂Ŝ)³ = 1, the Gauss sum (98) for c, UV = ζ²VU, the action of Ŝ and T̂ on U and V, unitarity |
| Prop. 3.43, the aa-spin torus | (K, p) = (2,1), (3,1), (3,2), (6,1), (6,5); s = 0, 1 | ξ² = ζ², UV = ξ²VU, U^K = V^K = (-1)^s, Ŝ⁴ = 1, the formula for Ŝ², Ŝ²Q = QŜ², ŜU = V⁻¹Ŝ, ŜV = UŜ, QU = UQ, QV = ξ⁻²U²VQ, unitarity of all four |
| Prop. 3.71, Rem. 3.72, Sym₃ | | the basis is orthonormal; (213) acts by Z and (231) by C; Z² = C³ = 1; ZCZ = C⁻¹; the six gates CʲZᵉ are different; the identity is the only scalar gate |
| Lemma 3.68, the annulus | all 24 roots of unity λ = z^k | X² = 1, X D_λ X = D_λ⁻¹ |

All the claims hold. Numbers live in ℤ[z], z = exp(πi/12)
(`src/Braids/Cyclotomic.agda`), which holds every root of unity the examples need,
and √2, √3, √6. A factor 1/√K or 1/2 is moved into the equation: with S̃ = √K Ŝ,
Ŝ⁴ = 1 is checked as S̃⁴ = K². Two additions here: the torus matrices give a
braid group representation σ₀ ↦ T̃, σ₁ ↦ S̃T̃S̃†, and the transposition (132) acts
by a matrix Y with ZYZ = YZY, so braids on three strands go to the six Sym₃ gates.

### Every K

`src/Braids/TorusAllK.agda` proves the torus claims for every K, by the paper's
Fourier argument, in any commutative ring with a unit ζ (or η) such that

- for Prop. 3.38 (K even): ζ^(2K) = 1 and Σ_{i<K} ζ^(2ij) = 0 for 0 < j < K;
- for Prop. 3.43 (any K, any spin s): η^(4K) = 1 and Σ_{i<K} η^(4ij) = 0 for
  0 < j < K, with η² the paper's ξ.

In ℂ, ζ = exp(πi/K) and η = exp(πi p̃/2K) satisfy these (the second when p̃ and K
are coprime). The operators act on functions ℤ → R that repeat every K
steps, with the sign (-1)^s for 3.43.

| | Proved for every K |
| --- | --- |
| Prop. 3.38 | Ŝ² f = f ∘ (−), Ŝ⁴ = 1, Ŝ²(T̂Ŝ) = (T̂Ŝ)Ŝ², ŜT̂Ŝ = G · T̂⁻¹Ŝ⁻¹T̂⁻¹, (T̂Ŝ)³ = 1 when c³√K = G, Ŝ and T̂ unitary, UV = ζ²VU, U^K = V^K = 1, ŜU = V⁻¹Ŝ, UŜ = ŜV, UT̂ = T̂U, ζVUT̂ = T̂V |
| Prop. 3.43 | the formula for Ŝ², Ŝ⁴ = 1, Ŝ²Q = QŜ², ŜU = V⁻¹Ŝ, ŜV = UŜ, QU = UQ, QV = ξ⁻²U²VQ, UV = ξ²VU, U^K = V^K = (-1)^s, Ŝ and Q unitary |
| The Gauss sum (98), K even | G = Σ_{n<K} ζ^(n²) = √K·exp(πi/4) with its sign; G·Ḡ = K; G² = iK; c = exp(πi/12) gives c³√K = G, so (T̂Ŝ)³ = 1 |

### The Gauss sum, with its sign

`src/Braids/GaussSum.agda` proves, for every even K, the value

    G = Σ_{n<K} ζ^(n²) = √K · exp(πi/4),    ζ = exp(πi/K),

that the paper uses to take c = exp(πi/12). It works in any commutative ring
with a predicate Pos ("is a positive real number") that holds for 1, is closed
under products, and holds only for invertible elements, and a unit ζ with

- ζ^K = -1;
- for 0 < b < K, ζ^b - ζ^(-b) = i·s with Pos s, where i = ζ^(K/2).

In ℂ these hold, with s = 2 sin(πb/K). The theorem `gauss-sum` gives
G = (1 + i)·P with Pos P and 2P² = K, so P = √(K/2) and G = √K·exp(πi/4) in ℂ.
On the way it proves G·Ḡ = K and G² = iK, with Ḡ = Σₙ ζ^(-n²), and writes G as the
product ∏_{j=1}^{K-1} (1 + η^j) with η = ζ^(K-1), from an identity of Gauss for
Gaussian binomial coefficients (`src/Braids/GaussianBinomials.agda`).
`normalization` turns this into c³√K = G for any r, c with r² = 2 and
c³r = 1 + i (in ℂ, r = √2 and c = exp(πi/12)), and `TS³-normalized` into
(T̂Ŝ)³ = 1 for the operators of `TorusAllK`. The value is also checked by
computation for K = 2, 4, 6, 12 above.

To see a matrix, each entry as its terms `(c , k)`, meaning c·z^k:

    $ bin/agda-eval src/Braids/SatiSchreiber.agda "showMatrix Sym₃.C₂"

## Same braid? Shorter gates?

`src/Braids/Compile.agda` has three tools:

- `clean w` cancels each letter next to its inverse. `clean-ok` proves the result is
  the same braid, for every program.
- `sameBraid n v w` combs both programs and compares the pieces. `sameBraid-ok`
  proves that `true` means the same braid; `false` means the test is inconclusive.
- `shorten w` writes a Fibonacci program with fewer letters: it merges runs of one
  swap and uses that ten equal swaps act as the identity on the qubit. Each result
  carries its own check: Agda runs both programs exactly and
  compares the gates (`same-by-running`), which gives a proof for that program.

```agda
-- (σ₀⁶ σ₁⁻⁷)³, 39 letters, becomes (σ₀⁻⁴ σ₁³)³, 21 letters, the same gate.
short-ok : matrix ⟦ short ⟧ ≡ matrix ⟦ long ⟧
short-ok = same-by-running short long refl

full-twist : ⟦ rep 3 (a ∷ b ∷ []) ⟧ ≡ ⟦ rep 3 (b ∷ a ∷ []) ⟧
full-twist = sameBraid-ok 2 (rep 3 (a ∷ b ∷ [])) (rep 3 (b ∷ a ∷ [])) refl
```

## Braid gates from the Yang–Baxter equation

`src/Braids/YangBaxter.agda` turns a solution of the Yang–Baxter equation into
braid gates on any number of sites. The ring R is any commutative ring, and each
site has d levels (d = 2 for qubits). For a d² × d² matrix `M`, `gate M i` applies
`M` to the sites i and i+1 of a chain of n+1 sites.

```agda
-- gates on disjoint sites commute, for every M
gates-commute : (M : Matrix) {n : ℕ} (i j : Fin n) → Far i j
  → ∀ φ → gate M j (gate M i φ) ≡ gate M i (gate M j φ)

-- the Yang–Baxter equation on three sites gives the braid relation everywhere
gates-braid : (M : Matrix) → YangBaxterEquation M → {n : ℕ} (i j : Fin n) → Adj i j
  → ∀ φ → gate M i (gate M j (gate M i φ)) ≡ gate M j (gate M i (gate M j φ))

-- with an inverse of M, every braid on n+1 strands acts on n+1 sites
braidGates : (n : ℕ) → GroupHom (BraidGroup n) (SymGroup (State (suc n)) (isSetState (suc n)))
```

Every braid acts by a linear map, and the Yang–Baxter equation can be checked
column by column, as an equation of d³ × d³ matrices.

`src/Braids/BellMatrix.agda` does the Bell matrix of Kauffman and Lomonaco
(arXiv:quant-ph/0401090), B = [[1,0,0,1],[0,1,−1,0],[0,1,1,0],[−1,0,0,1]].
Agda checks the Yang–Baxter equation for B over ℤ by computation, and it then
holds in every commutative ring. B Bᵀ = 2, so where 2 has an inverse the Bell
gates give a braid action on n+1 qubits (`BellGates`), and where 2s² = 1 the
orthogonal gate sB does too (`UnitaryBellGates`; s = 1/√2 is the gate of the
paper). B|00⟩ = |00⟩ − |11⟩ is entangled (`bell-entangles`). The swap also
satisfies the Yang–Baxter equation and keeps product states products.

## Fibonacci anyons are consistent

`src/Braids/FibonacciPentagonHexagon.agda` proves that the F and R symbols of
Fibonacci anyons satisfy the pentagon equation and both hexagon equations, so they
form a braided fusion category. The labels are 1 and τ with τ × τ = 1 + τ,
F^{τττ}_τ = [[φ⁻¹, √φ⁻¹], [√φ⁻¹, −φ⁻¹]], R^{ττ}_1 = e^(−4πi/5) and
R^{ττ}_τ = e^(3πi/5), as in Nayak et al. (Rev. Mod. Phys. 2008) and Bonderson's
thesis. The equations are stated for every labelling, 512 for the pentagon and 64
for each hexagon, and Agda checks each one by computing both sides exactly in
ℤ[φ⁻¹, √φ⁻¹, ζ], with ζ = e^(2πi/5).

```agda
genuine-pentagon  : Genuine.Pentagon     -- ∀ a b c d e f g k l → F F ≡ Σ_h F F F
genuine-hexagon   : Genuine.Hexagon      -- ∀ a b c d e g → R F R ≡ Σ_f F R F
genuine-hexagon⁻¹ : Genuine.Hexagon⁻¹    -- the same with inverse braiding
```

The gates of `FibonacciGates.agda` avoid √φ⁻¹ by measuring the second amplitude
in units of √φ⁻¹. That data is a gauge transformation of the genuine data
(`gauge-F`, `gauge-R`), and it satisfies the same equations (`rescaled-pentagon`,
`rescaled-hexagon`, `rescaled-hexagon⁻¹`). For the qubit, F² = 1 follows from the
pentagon, F and R are unitary, and the braid relation for σ₀ = R and σ₁ = F R F
follows from F² = 1 and the hexagon (`braid-from-hexagon`). It is the relation
that `FibonacciGates.agda` checks by computing (`same-as-gate-braid`). The genuine
gates give a unitary action of the braid group on three strands
(`GenuineQubit.braids-are-unitary`), and the gates of `FibonacciGates.agda` are
these gates written in the rescaled basis (`rescaled-gates`).

`src/Braids/FibonacciTwists.agda` gets the twist θ_τ = e^(4πi/5) from the R
symbols, proves the ribbon relation R^{ab}_c R^{ba}_c = θ_c/(θ_a θ_b), builds the
S matrix from the twists, shows that it is unitary, and checks the Verlinde
formula, which gives back τ × τ = 1 + τ.

## Infinitely many Fibonacci gates, and density

`src/Braids/FibonacciInfinitelyManyGates.agda` proves that the braid σ₀σ₁⁻¹ has
infinitely many different powers on the Fibonacci qubit, even up to a global
phase. Its gate M has determinant 1 and trace t = 1 − τ = τ². The automorphism
ζ ↦ ζ² of ℤ[ζ] sends τ to −φ, so it sends t to t' = 1 + φ = φ², which is bigger
than 2. By Cayley–Hamilton the traces of the powers satisfy tₙ₊₂ = t·tₙ₊₁ − tₙ, and
with t' > 2 the conjugate traces grow. A scalar power Mⁿ = c·1 would give c² = 1
and tₙ² = 4. The proof stays in ℤ[τ]: the numbers p − qτ with p, q natural become
p + qφ under the automorphism, they are closed under sums and products, and the
trace of M³ is 2 − 5τ, which is 2 plus one of them.

```agda
powers-not-scalar     : ∀ n c → pow M (suc n) ≡ c ·ₘ one → ⊥
powers-differ         : ∀ m n c → pow M m ≡ c ·ₘ pow M n → m ≡ n
infinitely-many-gates : ∀ m n → gates m ≡ gates n → m ≡ n   -- gates n = (σ₀σ₁⁻¹)ⁿ
```

These hold for the gates of `FibonacciGates.agda` (`Rescaled`) and for the genuine
unitary gates (`Genuine`).

`src/Braids/FibonacciDensity.agda` proves the second fact that density needs. With
a phase μ with μ² = −ζ³, the gates g = μσ₀ and h = μσ₁ lie in SU(2), and their
squares, which are exact, satisfy g²h² ≠ h²g² and g²h² ≠ −h²g²
(`squares-do-not-commute`, `squares-do-not-anticommute`). In the normalizer N(T)
of a circle T of SU(2) every square lies in T, and T is abelian, so g and h lie in
no N(T).

**Cited step.** Every closed subgroup of SU(2) is finite, lies in some N(T), or is
SU(2). This classical theorem about Lie groups is cited, not proved: the
repository has no real numbers. With the two facts above it gives that the closure
of the group of g and h is SU(2), so braids of one Fibonacci qubit approximate
every gate up to a global phase, the three-strand case of Freedman, Larsen and
Wang, "The two-eigenvalue problem and density of Jones representation of braid
groups" (Comm. Math. Phys. 2002).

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
| `isPure b` | every strand of b ends where it starts | `Braids/Splitting.agda` |
| `Word m`, `⟪ w ⟫`, `act p w` | reduced words in the free group, their meaning, and Artin's action computed on them | `Braids/Words.agda` |
| `combW w`, `show` | combing of a program, computed, and a readable form of it | `Braids/CombWords.agda` |
| `pushP n`, `addP n`, `drop n` | `push` and `add` as maps of pure braid groups, and the map that forgets strand 0 | `Braids/Splitting.agda` |
| `Program n`, `⟦ w ⟧` | braid words, and the braid of a word | `Braids/Programs.agda` |
| `run`, `carry` | what a program or a braid does to a point of a set | `Braids/Programs.agda` |
| `Quadratic` | a commutative ring with a root of z² = pz + q added | `Braids/Quadratic.agda` |
| `gate` | the two gates of three Fibonacci anyons | `Braids/FibonacciGates.agda` |
| `matrix b`, `runMatrix w` | the gate of a braid, and of a program | `Braids/Representations.agda` |
| `Number`, `z^ k`, `bar` | ℤ[z] with z = exp(πi/12), its powers, and complex conjugation | `Braids/Cyclotomic.agda` |
| `Matrix`, `_⋆_`, `adjoint` | matrices of any size as lists, for computing | `Braids/MatrixLists.agda` |
| `∑`, `∏`, `B m k` | finite sums and products, and Gaussian binomial coefficients in a commutative ring | `Braids/GaussianBinomials.agda` |
| `clean`, `sameBraid`, `shorten` | cancelling, a test for the same braid, and shorter Fibonacci programs | `Braids/Compile.agda` |
| `State k`, `gate M i` | states of k sites with d levels each, and the matrix M applied to the sites i and i+1 | `Braids/YangBaxter.agda` |
| `YangBaxterEquation M` | (M⊗1)(1⊗M)(M⊗1) = (1⊗M)(M⊗1)(1⊗M) on three sites | `Braids/YangBaxter.agda` |
| `bell`, `swap` | the Bell matrix of Kauffman and Lomonaco, and the swap of two sites | `Braids/BellMatrix.agda` |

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
| `σ²≢1` | `σ i ∙ σ i` differs from the identity, so the braid group is bigger than the symmetric group |

The first two are the universal property of the textbook presentation;
`braidPresentation` in `src/Braids/Presentation.agda` turns them into an
isomorphism with the presented group.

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

About forgetting a strand, in `src/Braids/Splitting.agda`:

| Name | Statement |
| --- | --- |
| `push-injective` | `push` is injective, so the free group sits inside the braid group |
| `isPropCombed` | a braid can be written as `push f ∙ add b` in at most one way |
| `pure→combed` | a pure braid can be written as `push f ∙ add b` |
| `freeSequence` | 1 → F → P (n+1) → P n → 1 is short exact, with `push` and `drop` |
| `drop-add` | `add` is a section of `drop`, so the sequence splits |
| `pureSplitting` | every pure braid is `push f ∙ add q` for exactly one f and q |
| `add-push` | `add q ∙ push g ≡ push (g ◂ q⁻¹) ∙ add q`: the pure braid group is a semidirect product |
| `combW-ok` | the computed combing of a program is the same braid |
| `dropW-ok` | for a pure braid, the computed program for the other strands is what `drop` gives |
| `drop-NOT` | forgetting strand 0 of the NOT program leaves σ₀⁸ |

About programs and gates, in `src/Braids/Programs.agda`, `Representations.agda` and
`Fibonacci.agda`:

| Name | Statement |
| --- | --- |
| `program` | every braid is the braid of some program |
| `run-correct` | running a program is the same as carrying the point along its braid |
| `matrix-∙` | the matrix of a product is the product of the matrices |
| `braids-are-unitary`, `total-preserved` | every braid is a unitary gate and keeps the total probability |
| `same-by-running` | two programs are the same gate if Agda gets the same matrix for both |
| `NOT-error`, `NOT-error'` | the NOT program fails with probability exactly τ²⁴ |
| `NOT-pure` | the NOT program is a pure braid |
| `same-gate`, `different-braids` | σ₀¹⁰ acts as the identity on the qubit and is a nontrivial braid |

As a check of the definitions, `src/Braids/TwoStrands.agda` proves that the braid
group on two strands is ℤ (`BraidGroup₂≅ℤ`).

## Next steps

- Which automorphisms of the free group come from braids. (Artin's answer: those
  that send each letter to a conjugate of a letter and fix the product of all
  letters.)
- The semidirect product as a group built on its own, with an isomorphism to the
  pure braid group. `pureSplitting` and `add-push` give the same content.
- Generators and relations for the pure braid group.
- The classification of the closed subgroups of SU(2), the cited step that turns
  the two facts of `FibonacciDensity.agda` into density of the braid gates.
- That the Bell gate and one-qubit gates together reach every gate on two qubits.
- Any link with geometric braids or configuration spaces.
- The case of zero strands (the numbering starts at one strand).

## Build

Needs Agda 2.8.0 and [cubical](https://github.com/agda/cubical) at commit
`374ed76`, listed in Agda's `libraries` file (`~/.config/agda/libraries`).

    agda src/Braids.agda

This checks every file. The first run also checks the parts of cubical it uses
and takes a few minutes; after that it takes about a minute.
