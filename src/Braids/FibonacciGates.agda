{-
The gates of one qubit made of three Fibonacci anyons.

THE QUBIT.  Bringing the first two anyons together gives one of two outcomes,
called 1 and τ.  A state gives each outcome an amplitude, a complex number.
Braiding the anyons changes the amplitudes, so a braid on three strands is a gate
and a word in σ₀, σ₁ is a program.

THE NUMBERS.  With  ζ = exp(2πi/5)  and  τ = ζ + ζ⁻¹ = (√5 - 1)/2  we have

    τ² = 1 - τ        ζ² = τ ζ - 1

so every number here is  (a + b τ) + (c + d τ) ζ  with four integers a, b, c, d.
Agda computes with these exactly.

THE GATES, from Nayak, Simon, Stern, Freedman and Das Sarma, "Non-Abelian anyons
and topological quantum computation" (2008).  σ₀ swaps the first two anyons, which
multiplies each outcome by a phase.  σ₁ does the same after the change of basis F:

          / ζ³   0  \                   / τ    1 \
    R  =  |         |             F  =  |        |          F² = 1
          \ 0   -ζ⁴ /                   \ τ   -τ /

    σ₀ acts by R                  σ₁ acts by  F R F

The usual F has √τ in both corners.  To avoid this root we measure the second
amplitude in units of √τ, so the state (x , y) has total probability |x|² + τ |y|².

ROWS.  States are rows and matrices act from the right, so programs read from left
to right.
-}
module Braids.FibonacciGates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Structure
open import Cubical.Data.Int using (pos ; negsuc ; discreteℤ)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Fast.Int using (ℤCommRing)
open import Cubical.Relation.Nullary using (Discrete ; Dec ; yes ; no)

open import Braids.AdjacentSwaps
open import Braids.Matrices
open import Braids.Quadratic

-- ---------------------------------------------------------------------------
-- The numbers
-- ---------------------------------------------------------------------------

-- ℤ[τ] with τ² = - τ + 1.
module ℤτ = Quadratic ℤCommRing (negsuc 0) (pos 1)

-- ℤ[ζ] with ζ² = τ ζ - 1.  Its conjugation sends ζ to τ - ζ = ζ⁻¹, so it is
-- complex conjugation, and  norm x  is |x|².
module ℤζ = Quadratic ℤτ.ring (pos 0 , pos 1) (negsuc 0 , pos 0)

Real Amplitude : Type
Real = ℤτ.Carrier
Amplitude = ℤζ.Carrier

open CommRingStr (snd ℤζ.ring) using (0r ; 1r ; _+_ ; _·_ ; -_)
open Matrices ℤζ.ring

τ : Real
τ = pos 0 , pos 1

ζ τ' : Amplitude
ζ = (pos 0 , pos 0) , (pos 1 , pos 0)
τ' = ℤζ.embed τ

τ-is-sum : ζ + ℤζ.conj ζ ≡ τ'
τ-is-sum = refl

ζ⁵≡1 : ζ · ζ · ζ · ζ · ζ ≡ 1r
ζ⁵≡1 = refl

-- ---------------------------------------------------------------------------
-- The gates
-- ---------------------------------------------------------------------------

R R⁻¹ F : Matrix
R   = (ζ · ζ · ζ , 0r) , (0r , - (ζ · ζ · ζ · ζ))
R⁻¹ = (ζ · ζ , 0r) , (0r , - ζ)
F   = (τ' , 1r) , (τ' , - τ')

gate gate⁻¹ : Fin 2 → Matrix
gate fzero = R
gate (fsuc fzero) = F ⋆ R ⋆ F
gate⁻¹ fzero = R⁻¹
gate⁻¹ (fsuc fzero) = F ⋆ R⁻¹ ⋆ F

-- The matrices are exact, so Agda checks each equation by computing both sides.
right-inverse : ∀ i → gate i ⋆ gate⁻¹ i ≡ one
right-inverse fzero = refl
right-inverse (fsuc fzero) = refl

left-inverse : ∀ i → gate⁻¹ i ⋆ gate i ≡ one
left-inverse fzero = refl
left-inverse (fsuc fzero) = refl

gate-commute : ∀ i j → Far i j → gate i ⋆ gate j ≡ gate j ⋆ gate i
gate-commute fzero fzero ()
gate-commute fzero (fsuc fzero) ()
gate-commute (fsuc fzero) fzero ()
gate-commute (fsuc fzero) (fsuc fzero) ()

-- The braid relation.  With G₀, G₁ the two gates, both ways round agree:
--
--                 · G₀G₁
--          Row — — — — — > Row
--           ^               ^
--      · G₁ |               | · G₀
--           |               |
--          Row — — — — — > Row
--                 · G₀G₁
gate-braid : ∀ i j → Adj i j → gate i ⋆ gate j ⋆ gate i ≡ gate j ⋆ gate i ⋆ gate j
gate-braid fzero fzero ()
gate-braid fzero (fsuc fzero) _ = refl
gate-braid (fsuc fzero) fzero ()
gate-braid (fsuc fzero) (fsuc fzero) ()

-- ---------------------------------------------------------------------------
-- Unitarity
-- ---------------------------------------------------------------------------

-- The state (x , y) has total probability |x|² + τ |y|².
open Totals ℤτ.ring (pos 0 , pos 1) (negsuc 0 , pos 0) τ public

gate-unitary : ∀ i → IsUnitary (gate i)
gate-unitary fzero = record { row₁ = refl ; row₂ = refl ; crossed₁ = refl ; crossed₂ = refl }
gate-unitary (fsuc fzero) = record { row₁ = refl ; row₂ = refl ; crossed₁ = refl ; crossed₂ = refl }

-- ---------------------------------------------------------------------------
-- Testing whether two matrices are equal
-- ---------------------------------------------------------------------------

private
  -- The library's version for pairs uses transport, which is slow to run.
  both : {A : Type} → Discrete A → Discrete (A × A)
  both d (x , y) (z , w) = pairs (d x z) (d y w)
    where
    pairs : Dec (x ≡ z) → Dec (y ≡ w) → Dec ((x , y) ≡ (z , w))
    pairs (yes p) (yes q) = yes (≡-× p q)
    pairs (no ¬p) _ = no (¬p ∘ cong fst)
    pairs (yes _) (no ¬q) = no (¬q ∘ cong snd)

-- The library's test for ℤ uses Agda's built-in numbers, so it stays fast when the
-- numbers get big.
sameMatrix? : Discrete Matrix
sameMatrix? = both (both (both (both discreteℤ)))
