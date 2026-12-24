{-
Twists, the S matrix and the Verlinde formula for Fibonacci anyons.

Braids.FibonacciPentagonHexagon checks that the F and R symbols are consistent.
From the R symbols come the twists, from the twists the S matrix, and from the
S matrix the fusion rules again, by the Verlinde formula.  All of these are
checked here by computation, with the conventions of Bonderson's thesis (2007).

QUANTUM DIMENSIONS.   d_1 = 1  and  d_τ = φ = 1 + φ⁻¹,  with  d_τ² = 1 + d_τ.

TWISTS.   θ_1 = 1  and  θ_τ = ζ² = e^(4πi/5).  The twist comes from the R symbols,

    θ_a d_a  =  Σ_c d_c R^{aa}_c,

and the ribbon relation holds:  R^{ab}_c R^{ba}_c = θ_c / (θ_a θ_b)  whenever a and b
fuse to c.

THE S MATRIX.   S = s / D  with  D² = d_1² + d_τ² = 3 + φ⁻¹  and

            / 1    φ \
      s  =  |        |           s_ab  =  Σ_c N^c_{ab} θ_c / (θ_a θ_b) d_c.
            \ φ   -1 /

s is real and s² = D², so S is real, symmetric and unitary.

THE VERLINDE FORMULA.   N^c_{ab} = Σ_x S_ax S_bx S̄_cx / S_1x.  Since S is real,
this is  D² N^c_{ab} = Σ_x s_ax s_bx s_cx / d_x,  and Agda checks it for all eight
choices of a, b, c.  In particular it gives back  τ × τ = 1 + τ.

The numbers are those of Braids.FibonacciGates.  The R symbols there are the
genuine ones (a gauge transformation does not change R^{aa}_c), and twists and S
do not depend on the gauge.
-}
module Braids.FibonacciTwists where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure
open import Cubical.Data.Bool using (if_then_else_)
open import Cubical.Data.Int using (pos ; negsuc ; discreteℤ)
open import Cubical.Data.Sigma
open import Cubical.Algebra.CommRing
open import Cubical.Relation.Nullary using (Discrete ; Dec ; yes ; no)

open import Braids.Matrices
open import Braids.FibonacciPentagonHexagon
  using (Label ; 𝟏 ; τ ; allowed ; ∀? ; decide ; module Rescaled)
import Braids.FibonacciGates as G

private
  pairs : {A : Type} → Discrete A → Discrete (A × A)
  pairs d (x , y) (z , w) = both (d x z) (d y w)
    where
    both : Dec (x ≡ z) → Dec (y ≡ w) → Dec ((x , y) ≡ (z , w))
    both (yes p) (yes q) = yes (≡-× p q)
    both (no ¬p) _ = no λ h → ¬p (cong fst h)
    both (yes _) (no ¬q) = no λ h → ¬q (cong snd h)

-- ---------------------------------------------------------------------------
-- Twists, from the R symbols
-- ---------------------------------------------------------------------------

module Twists where
  open CommRingStr (snd G.ℤζ.ring)
  open Rescaled using (R ; only ; sum ; _≟_)

  φ : G.Amplitude
  φ = 1r + G.τ'

  d θ : Label → G.Amplitude
  d 𝟏 = 1r
  d τ = φ
  θ 𝟏 = 1r
  θ τ = G.ζ · G.ζ

  dimension-equation : d τ · d τ ≡ d 𝟏 + d τ
  dimension-equation = refl

  Twist Ribbon : Type
  Twist = ∀ a → θ a · d a ≡ sum λ c → d c · R a a c
  Ribbon = ∀ a b c → R a b c · R b a c · θ a · θ b ≡ only (allowed a b c) (θ c)

  -- THEOREM.  The twist comes from the R symbols.
  twist : Twist
  twist = decide (∀? λ _ → _ ≟ _) refl

  -- THEOREM.  The ribbon relation.
  ribbon : Ribbon
  ribbon = decide (∀? λ _ → ∀? λ _ → ∀? λ _ → _ ≟ _) refl

  -- θ_a⁻¹, and the unnormalized S matrix defined from the twists.
  θ⁻¹ : Label → G.Amplitude
  θ⁻¹ 𝟏 = 1r
  θ⁻¹ τ = G.ζ · G.ζ · G.ζ

  θ⁻¹-inverse : ∀ a → θ a · θ⁻¹ a ≡ 1r
  θ⁻¹-inverse 𝟏 = refl
  θ⁻¹-inverse τ = refl

  s-from-twists : Label → Label → G.Amplitude
  s-from-twists a b = sum λ c → only (allowed a b c) (θ c · θ⁻¹ a · θ⁻¹ b · d c)

-- ---------------------------------------------------------------------------
-- The S matrix and the Verlinde formula
-- ---------------------------------------------------------------------------

module SMatrix where
  open CommRingStr (snd G.ℤτ.ring)
  open Matrices G.ℤτ.ring

  _≟_ : Discrete G.Real
  _≟_ = pairs discreteℤ

  φ D² : G.Real
  φ = 1r + G.τ
  D² = 1r + φ · φ

  s : Label → Label → G.Real
  s 𝟏 𝟏 = 1r
  s 𝟏 τ = φ
  s τ 𝟏 = φ
  s τ τ = - 1r

  -- 1 / d_x
  w : Label → G.Real
  w 𝟏 = 1r
  w τ = G.τ

  w-inverse : ∀ x → s 𝟏 x · w x ≡ 1r
  w-inverse 𝟏 = refl
  w-inverse τ = refl

  N : Label → Label → Label → G.Real
  N a b c = if allowed a b c then 1r else 0r

  -- THEOREM.  s is the matrix defined from the twists.
  s-from-twists : ∀ a b → G.ℤζ.embed (s a b) ≡ Twists.s-from-twists a b
  s-from-twists = decide (∀? λ _ → ∀? λ _ → Rescaled._≟_ _ _) refl

  sm : Matrix
  sm = (s 𝟏 𝟏 , s 𝟏 τ) , (s τ 𝟏 , s τ τ)

  -- THEOREM.  s² = D², so S = s / D is unitary, and S² = 1.
  s²≡D² : sm ⋆ sm ≡ ((D² , 0r) , (0r , D²))
  s²≡D² = refl

  D²-is-sum : D² ≡ s 𝟏 𝟏 · s 𝟏 𝟏 + s 𝟏 τ · s 𝟏 τ
  D²-is-sum = refl

  Verlinde : Type
  Verlinde = ∀ a b c → D² · N a b c ≡ (s a 𝟏 · s b 𝟏 · s c 𝟏 · w 𝟏 + s a τ · s b τ · s c τ · w τ)

  -- THEOREM.  The Verlinde formula gives back the fusion rules.
  verlinde : Verlinde
  verlinde = decide (∀? λ _ → ∀? λ _ → ∀? λ _ → _ ≟ _) refl
