{-
Braid groups, pure braid groups, the short exact sequence

    1 → P → B → S → 1,

Artin's faithful action of B on a free group, and braids as quantum gates.

COUNTING.  n is the number of GENERATORS, so there are n+1 STRANDS:

    BraidGroup n          is the textbook's braid group on n+1 strands,
    PureBraidGroup n      is the textbook's pure braid group on n+1 strands,
    FinSymGroup (suc n)   is the symmetric group on n+1 points.

Reading order:

    Braids.AdjacentSwaps    swaps of i and i+1; they generate every permutation
    Braids.BraidGroup       the braid group and its defining relations
    Braids.Actions          how a braid acts on a set; the universal property of B
    Braids.Permutation      the homomorphism B → S; it is surjective
    Braids.Presentation     the textbook group by generators and relations is B
    Braids.PureBraidGroup   the pure braid group; it is the kernel of B → S
    Braids.ShortExact       short exact sequences of groups
    this file               the short exact sequence

    Braids.Conjugation      a x a⁻¹ in any group
    Braids.ArtinAction      Artin's homomorphism  B → Aut F,  F a free group
    Braids.Combing          every braid is  push f ∙ add b' ∙ slide k
    Braids.ArtinFaithful    Artin's theorem: B → Aut F is injective
    Braids.Splitting        forgetting a strand:  1 → F → P (suc n) → P n → 1  splits
    Braids.Words            words in the free group that Agda computes with
    Braids.CombWords        combing a program, by computation
    Braids.CombExamples     examples, each checked by evaluation

    Braids.TwoStrands       a check: on two strands the braid group is ℤ

    Braids.Programs         braid words as programs, and how to run them
    Braids.Quadratic        adding a root of a quadratic equation to a ring
    Braids.Matrices         two by two matrices acting on rows; unitary matrices
    Braids.Representations  matrices that satisfy the braid relations
    Braids.FibonacciGates   the numbers and gates of three Fibonacci anyons
    Braids.Fibonacci        one-qubit programs with exact results
    Braids.Compile          same braid?  shorter programs for the same gate

    Braids.Cyclotomic       exact numbers with a 24th root of unity
    Braids.MatrixLists      matrices of any size, for computing
    Braids.SatiSchreiber    the matrices of Sati and Schreiber, arXiv:2505.22144,
                            checked by computation  (K = 12 is in
                            Braids.SatiSchreiber12, which is checked separately)
    Braids.RootsOfUnity     powers of a unit and finite sums over a period
    Braids.TorusAllK        Props. 3.38 and 3.43 of Sati and Schreiber for every K
    Braids.GaussianBinomials  Gaussian binomial coefficients and an identity of Gauss
    Braids.GaussSum         the Gauss sum  Σ_{n<K} ζ^(n²) = √K·exp(πi/4)  with its
                            sign, for every even K

    Braids.YangBaxter       a solution of the Yang–Baxter equation gives braid gates
                            on any number of sites
    Braids.BellMatrix       the Bell matrix of Kauffman and Lomonaco: a braid gate
                            that entangles

    Braids.FibonacciPentagonHexagon
                            the F and R symbols of Fibonacci anyons satisfy the
                            pentagon and hexagon equations
    Braids.FibonacciTwists  their twists, S matrix and Verlinde formula
    Braids.FibonacciInfinitelyManyGates
                            the powers of σ₀σ₁⁻¹ are infinitely many different
                            gates, even up to a phase
    Braids.FibonacciDensity the squares of the two gates do not commute, so the
                            braids approximate every gate on the qubit, by a cited
                            theorem about SU(2)

The theory is explained in docs/theory.md.
-}
module Braids where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Exact using (IsExact ; im∈ker ; ker∈im)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInKer)
open import Cubical.Algebra.SymmetricGroup using (FinSymGroup)
open import Cubical.HITs.PropositionalTruncation as PT using (∣_∣₁)

open import Braids.ShortExact public
open import Braids.AdjacentSwaps public
open import Braids.BraidGroup public
open import Braids.Actions public
open import Braids.Permutation public
open import Braids.PureBraidGroup public
open import Braids.ArtinAction public using (Free ; F ; _◂_ ; artin ; letter-moves)
open import Braids.Combing public using (push ; add ; slide ; comb)
open import Braids.ArtinFaithful public using (artin-injective ; artin-faithful ; discreteBraid)
open import Braids.Splitting public
  using (isPure ; push-injective ; isPropCombed ; pushP ; addP ; drop ; drop-add ; freeSequence ; pureSplitting ; add-push)
open import Braids.TwoStrands public using (BraidGroup₂≅ℤ)
open import Braids.Presentation public using (Pres ; PresGroup ; braidPresentation ; braidPresentation≡)
open import Braids.Programs public using (Letter ; over ; under ; Program ; ⟦_⟧ ; program)
import Braids.Fibonacci
import Braids.CombExamples
import Braids.SatiSchreiber
import Braids.TorusAllK
import Braids.YangBaxter
import Braids.BellMatrix
import Braids.FibonacciPentagonHexagon
import Braids.FibonacciTwists
import Braids.FibonacciInfinitelyManyGates
import Braids.FibonacciDensity
import Braids.GaussianBinomials
import Braids.GaussSum
open import Braids.Compile public using (clean ; clean-ok ; sameBraid ; sameBraid-ok ; shorten)
open import Braids.CombWords public using (combW ; combW-ok ; dropW-ok ; show)

open IsShortExact

-- THEOREM.  1 → P → B → S → 1 is short exact.
pureBraidSequence : (n : ℕ) → IsShortExact
  {PureBraidGroup n} {BraidGroup n} {FinSymGroup (suc n)} (forget n) (permutation n)
pureBraidSequence n .injective p = forget-injective p refl
pureBraidSequence n .image≡kernel b .im∈ker =
  PT.rec (isPropIsInKer (permutation n) b) λ (p , h) → cong permOf (sym h) ∙ permOf-forget p
pureBraidSequence n .image≡kernel b .ker∈im h = ∣ makePure b h , refl ∣₁
pureBraidSequence n .surjective = permutation-surjective n
