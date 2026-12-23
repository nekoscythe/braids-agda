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
    Braids.PureBraidGroup   the pure braid group; it is the kernel of B → S
    this file               the short exact sequence

    Braids.Conjugation      a x a⁻¹ in any group
    Braids.ArtinAction      Artin's homomorphism  B → Aut F,  F a free group
    Braids.Combing          every braid is  push f ∙ add b' ∙ slide k
    Braids.ArtinFaithful    Artin's theorem: B → Aut F is injective

    Braids.TwoStrands       a check: on two strands the braid group is ℤ

    Braids.Programs         braid words as programs, and how to run them
    Braids.Quadratic        adding a root of a quadratic equation to a ring
    Braids.Matrices         two by two matrices acting on rows; unitary matrices
    Braids.Representations  matrices that satisfy the braid relations
    Braids.FibonacciGates   the numbers and gates of three Fibonacci anyons
    Braids.Fibonacci        one-qubit programs with exact results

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

open import Braids.AdjacentSwaps public
open import Braids.BraidGroup public
open import Braids.Actions public
open import Braids.Permutation public
open import Braids.PureBraidGroup public
open import Braids.ArtinAction public using (Free ; F ; _◂_ ; artin ; letter-moves)
open import Braids.Combing public using (push ; add ; slide ; comb)
open import Braids.ArtinFaithful public using (artin-injective ; artin-faithful ; discreteBraid)
open import Braids.TwoStrands public using (BraidGroup₂≅ℤ)
open import Braids.Programs public using (Letter ; over ; under ; Program ; ⟦_⟧ ; program)
import Braids.Fibonacci

-- The sequence 1 → N → G → Q → 1, with maps ι : N → G and π : G → Q, is short
-- exact.  The three conditions are the library's:
--   isInjective ι   if ι x = 1 then x = 1
--   IsExact ι π     each g in G is in the image of ι if and only if π g = 1
--   isSurjective π  each q in Q is in the image of π
record IsShortExact {N G Q : Group ℓ-zero} (ι : GroupHom N G) (π : GroupHom G Q) : Type where
  field
    injective     : isInjective ι
    image≡kernel  : IsExact ι π
    surjective    : isSurjective π

open IsShortExact

-- THEOREM.  1 → P → B → S → 1 is short exact.
pureBraidSequence : (n : ℕ) → IsShortExact
  {PureBraidGroup n} {BraidGroup n} {FinSymGroup (suc n)} (forget n) (permutation n)
pureBraidSequence n .injective p = forget-injective p refl
pureBraidSequence n .image≡kernel b .im∈ker =
  PT.rec (isPropIsInKer (permutation n) b) λ (p , h) → cong permOf (sym h) ∙ permOf-forget p
pureBraidSequence n .image≡kernel b .ker∈im h = ∣ makePure b h , refl ∣₁
pureBraidSequence n .surjective = permutation-surjective n
