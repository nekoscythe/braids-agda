{-
Exact numbers with a 24th root of unity.

Let  z = exp(2πi/24) = exp(πi/12).  Every number here is a sum of powers of z with
integer coefficients, so Agda computes with them exactly.  The ring is built in
three steps with Braids.Quadratic:

    ℤ[i]            i² = -1                      i = z⁶
    ℤ[i][η]         η² = i                       η = z³ = exp(2πi/8)
    ℤ[i][η][ω]      ω² = - ω - 1                 ω = z⁸ = exp(2πi/3)

and z = η³ ω².  These rings have no zero divisors, so two numbers are equal exactly
when their integer coefficients are equal.

The ring contains every root of unity of order dividing 24, and the square roots
√2 = η + η⁻¹,  √3 = z² + z⁻²  and  √6 = √2 √3.
-}
module Braids.Cyclotomic where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Bool using (Bool ; true ; false)
open import Cubical.Data.Int using (ℤ ; pos ; negsuc ; discreteℤ)
open import Cubical.Data.Nat using (ℕ ; zero ; suc) renaming (_·_ to _*ℕ_)
open import Cubical.Data.Sigma
open import Cubical.Data.List using (List ; [] ; _∷_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Fast.Int using (ℤCommRing)
open import Cubical.Relation.Nullary using (Discrete ; Dec ; yes ; no)
open import Agda.Builtin.Nat using (mod-helper)

open import Braids.Quadratic

-- ---------------------------------------------------------------------------
-- The tower
-- ---------------------------------------------------------------------------

module ℤi = Quadratic ℤCommRing (pos 0) (negsuc 0)

private
  0i 1i -1i i -i : ℤi.Carrier
  0i  = pos 0 , pos 0
  1i  = pos 1 , pos 0
  -1i = negsuc 0 , pos 0
  i   = pos 0 , pos 1
  -i  = pos 0 , negsuc 0

module ℤη = Quadratic ℤi.ring 0i i

private
  0η 1η -1η : ℤη.Carrier
  0η  = 0i , 0i
  1η  = 1i , 0i
  -1η = -1i , 0i

module ℤz = Quadratic ℤη.ring -1η -1η

Number : Type
Number = ℤz.Carrier

open CommRingStr (snd ℤz.ring) public using (0r ; 1r ; _+_ ; _·_ ; -_)

ring : CommRing ℓ-zero
ring = ℤz.ring

-- ---------------------------------------------------------------------------
-- Powers of z
-- ---------------------------------------------------------------------------

_mod_ : ℕ → ℕ → ℕ
n mod zero = n
n mod suc k = mod-helper 0 k n k

private
  η^ : ℕ → ℤη.Carrier
  η^ 0 = 1η
  η^ 1 = 0i , 1i
  η^ 2 = i , 0i
  η^ 3 = 0i , i
  η^ 4 = -1i , 0i
  η^ 5 = 0i , -1i
  η^ 6 = -i , 0i
  η^ 7 = 0i , -i
  η^ (suc (suc (suc (suc (suc (suc (suc (suc k)))))))) = η^ k

  ω^ : ℕ → Number
  ω^ 0 = 1η , 0η
  ω^ 1 = 0η , 1η
  ω^ 2 = -1η , -1η
  ω^ (suc (suc (suc k))) = ω^ k

-- z ^ k, for any natural number k.  Only k mod 24 matters.
z^ : ℕ → Number
z^ k = ℤz.embed (η^ ((3 *ℕ k) mod 8)) · ω^ ((2 *ℕ k) mod 3)

-- An integer as a number.
⌜_⌝ : ℤ → Number
⌜ a ⌝ = ((a , pos 0) , 0i) , 0η

√2 √3 √6 : Number
√2 = z^ 3 + z^ 21
√3 = z^ 2 + z^ 22
√6 = √2 · √3

√2² : √2 · √2 ≡ ⌜ pos 2 ⌝
√2² = refl

√3² : √3 · √3 ≡ ⌜ pos 3 ⌝
√3² = refl

z²⁴ : z^ 24 ≡ 1r
z²⁴ = refl

z-is-z¹ : z^ 1 · z^ 1 ≡ z^ 2
z-is-z¹ = refl

-- ---------------------------------------------------------------------------
-- Complex conjugation
-- ---------------------------------------------------------------------------

-- On ℤ[i] the conjugation of Braids.Quadratic is complex conjugation.  On the
-- next two steps it is not (it sends η to - η), so conjugation is written out:
-- η̄ = η⁻¹ = - i η  and  ω̄ = ω² = - 1 - ω.
private
  bar-η : ℤη.Carrier → ℤη.Carrier
  bar-η (a , b) = ℤi.conj a , ℤi._⊗_ -i (ℤi.conj b)

bar : Number → Number
bar (a , b) = ℤη._⊕_ (bar-η a) (ℤη.⊖_ (bar-η b)) , ℤη.⊖_ (bar-η b)

bar-z : bar (z^ 1) ≡ z^ 23
bar-z = refl

-- ---------------------------------------------------------------------------
-- Testing equality
-- ---------------------------------------------------------------------------

private
  -- The library's version for pairs uses transport, which is slow to run.
  both : {A : Type} → Discrete A → Discrete (A × A)
  both d (x , y) (u , w) = pairs (d x u) (d y w)
    where
    pairs : Dec (x ≡ u) → Dec (y ≡ w) → Dec ((x , y) ≡ (u , w))
    pairs (yes p) (yes q) = yes (≡-× p q)
    pairs (no ¬p) _ = no (¬p ∘ cong fst)
    pairs (yes _) (no ¬q) = no (¬q ∘ cong snd)

sameNumber? : Discrete Number
sameNumber? = both (both (both discreteℤ))

-- ---------------------------------------------------------------------------
-- Printing
-- ---------------------------------------------------------------------------

-- A number as its nonzero terms  c · z^k,  with k in 0 … 23.  The eight basis
-- numbers are i^a η^b ω^c, which is z^(6a + 3b + 8c).
terms : Number → List (ℤ × ℕ)
terms (((a₀ , a₁) , (a₂ , a₃)) , ((a₄ , a₅) , (a₆ , a₇))) =
  term a₀ 0 (term a₁ 6 (term a₂ 3 (term a₃ 9
    (term a₄ 8 (term a₅ 14 (term a₆ 11 (term a₇ 17 [])))))))
  where
  term : ℤ → ℕ → List (ℤ × ℕ) → List (ℤ × ℕ)
  term (pos zero) _ rest = rest
  term c k rest = (c , k) ∷ rest
