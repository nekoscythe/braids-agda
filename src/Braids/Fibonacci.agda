{-
Programs for one qubit made of three Fibonacci anyons.

Braids.FibonacciGates has the numbers and the two gates.  Here every braid on three
strands becomes a gate, and every program can be run with exact numbers:

    run v w               the state v after the program w
    runMatrix w           the matrix of the program w
    prob-1, prob-τ        the probability of each outcome of a measurement
    braids-are-unitary    every braid is a unitary gate
    NOT                   a program for the NOT gate, with its exact error
    same-gate             different braids can be the same gate

Programs come as close as you like to every gate on the qubit, up to a phase:
Braids.FibonacciInfinitelyManyGates and Braids.FibonacciDensity prove the two
algebraic facts, and cite a classical theorem about SU(2) for the last step.
-}
module Braids.Fibonacci where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool→Type ; Dec→Bool ; DecBool→Dec ; true)
open import Cubical.Data.Int using (pos ; injPos)
open import Cubical.Data.List hiding ([_])
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; snotz)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Relation.Nullary using (¬_)

open import Braids.BraidGroup
open import Braids.Actions
open import Braids.Permutation
open import Braids.PureBraidGroup
open import Braids.Matrices
open import Braids.Programs
open import Braids.Representations
open import Braids.FibonacciGates

open CommRingStr (snd ℤζ.ring) using (0r ; 1r)
open Matrices ℤζ.ring using (Row)

-- Gives run, runMatrix, carry, matrix, braids-are-unitary and total-preserved.
open UnitaryRepresentation ℤτ.ring (pos 0 , pos 1) _ τ
  gate gate⁻¹ right-inverse left-inverse gate-commute gate-braid gate-unitary public

-- To see that two programs are the same gate, let Agda run both and compare.  When
-- they agree, the last argument is refl.  (Agda evaluates the test once for refl,
-- but about ten times when the test is written as a type with proof tt.)
same-by-running : ∀ v w → Dec→Bool (sameMatrix? (runMatrix v) (runMatrix w)) ≡ true
  → matrix ⟦ v ⟧ ≡ matrix ⟦ w ⟧
same-by-running v w p = compare v w (DecBool→Dec test (subst Bool→Type (sym p) tt))
  where test = sameMatrix? (runMatrix v) (runMatrix w)

-- ---------------------------------------------------------------------------
-- Measuring
-- ---------------------------------------------------------------------------

-- The probability of each outcome when the first two anyons are brought together,
-- for a state of total probability 1.
prob-1 prob-τ : Row → Real
prob-1 (x , y) = ℤζ.norm x
prob-τ (x , y) = τ ℤτ.⊗ ℤζ.norm y

total-is-sum : ∀ v → total v ≡ prob-1 v ℤτ.⊕ prob-τ v
total-is-sum v = refl

-- ---------------------------------------------------------------------------
-- A program: the NOT gate
-- ---------------------------------------------------------------------------

private
  a⁻⁴ b² : Program 2
  a⁻⁴ = under fzero ∷ under fzero ∷ under fzero ∷ under fzero ∷ []
  b² = over (fsuc fzero) ∷ over (fsuc fzero) ∷ []

-- σ₁² σ₀⁻⁴ σ₁² σ₀⁻⁴ σ₁² σ₀⁻⁴ σ₁²
NOT : Program 2
NOT = b² ++ a⁻⁴ ++ b² ++ a⁻⁴ ++ b² ++ a⁻⁴ ++ b²

-- The two basis states, before scaling to total probability 1.
state-1 state-τ : Row
state-1 = 1r , 0r
state-τ = 0r , 1r

τ^_ : ℕ → Real
τ^ zero = pos 1 , pos 0
τ^ suc n = τ ℤτ.⊗ (τ^ n)

-- Starting from outcome 1, the program gives outcome τ, except with probability
-- τ²⁴, which is about 0.00001.  The same holds the other way round: state-τ has
-- total probability τ, and τ²⁵ of it stays.
NOT-error : prob-1 (run state-1 NOT) ≡ τ^ 24
NOT-error = refl

NOT-error' : prob-τ (run state-τ NOT) ≡ τ^ 25
NOT-error' = refl

-- The program is a pure braid: every anyon ends where it started.
NOT-pure : P 2
NOT-pure = makePure ⟦ NOT ⟧ (equivEq (funExt λ
  { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }))

-- ---------------------------------------------------------------------------
-- Different braids can be the same gate
-- ---------------------------------------------------------------------------

private
  σ₀¹⁰ : Program 2
  σ₀¹⁰ = five ++ five
    where
    s = over fzero
    five = s ∷ s ∷ s ∷ s ∷ s ∷ []

-- Ten equal swaps do nothing to the qubit, but they are not the trivial braid.
same-gate : matrix ⟦ σ₀¹⁰ ⟧ ≡ matrix ⟦ [] ⟧
same-gate = same-by-running σ₀¹⁰ [] refl

different-braids : ¬ ⟦ σ₀¹⁰ ⟧ ≡ ⟦ [] ⟧
different-braids p = snotz (injPos (cong (fst (exponentSum 2)) p ∙ IsGroupHom.pres1 (snd (exponentSum 2))))
