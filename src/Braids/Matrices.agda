{-
Two by two matrices over a commutative ring, acting on rows from the right:

                    / a  b \
     ( x   y )   ·  |      |   =   ( x a + y c    x b + y d )
                    \ c  d /

With rows, the matrix written first acts first, as for braids.
-}
module Braids.Matrices where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure
open import Cubical.Data.Sigma
open import Cubical.Algebra.CommRing
open import Cubical.Tactics.CommRingSolver

open import Braids.Quadratic

module Matrices (K : CommRing ℓ-zero) where
  open CommRingStr (snd K)

  Row Matrix : Type
  Row = ⟨ K ⟩ × ⟨ K ⟩
  Matrix = Row × Row

  infixl 7 _*_ _⋆_

  _*_ : Row → Matrix → Row
  (x , y) * ((a , b) , (c , d)) = x · a + y · c , x · b + y · d

  _⋆_ : Matrix → Matrix → Matrix
  (r , s) ⋆ M = r * M , s * M

  one : Matrix
  one = (1r , 0r) , (0r , 1r)

  private
    entry-⋆ : ∀ x y a b c d u v
      → x · (a · u + b · v) + y · (c · u + d · v) ≡ (x · a + y · c) · u + (x · b + y · d) · v
    entry-⋆ x y a b c d u v = solve! K

    entry-left : ∀ x y → x · 1r + y · 0r ≡ x
    entry-left x y = solve! K

    entry-right : ∀ x y → x · 0r + y · 1r ≡ y
    entry-right x y = solve! K

  *-one : ∀ v → v * one ≡ v
  *-one (x , y) = ≡-× (entry-left x y) (entry-right x y)

  *-⋆ : ∀ v M N → v * (M ⋆ N) ≡ (v * M) * N
  *-⋆ (x , y) ((a , b) , (c , d)) ((e , f) , (g , h)) =
    ≡-× (entry-⋆ x y a b c d e g) (entry-⋆ x y a b c d f h)

  -- A matrix with an inverse is a symmetry of the set of rows.
  matrixEquiv : (M N : Matrix) → M ⋆ N ≡ one → N ⋆ M ≡ one → Row ≃ Row
  matrixEquiv M N MN NM = isoToEquiv (iso (_* M) (_* N)
    (λ v → sym (*-⋆ v N M) ∙ cong (v *_) NM ∙ *-one v)
    (λ v → sym (*-⋆ v M N) ∙ cong (v *_) MN ∙ *-one v))

-- A way to pair two rows, given a conjugation on K and a weight t:
--
--     ⟨ (x , y) | (x' , y') ⟩  =  x · bar x'  +  t · y · bar y'
--
-- A matrix that preserves this pairing is called unitary.  It is enough to check
-- the rows of the matrix.
module Pairing (K : CommRing ℓ-zero) (open CommRingStr (snd K))
  (bar : ⟨ K ⟩ → ⟨ K ⟩)
  (bar-+ : ∀ x y → bar (x + y) ≡ bar x + bar y)
  (bar-· : ∀ x y → bar (x · y) ≡ bar x · bar y)
  (t : ⟨ K ⟩)
  where
  open Matrices K

  inner : Row → Row → ⟨ K ⟩
  inner (x , y) (x' , y') = x · bar x' + t · (y · bar y')

  record IsUnitary (M : Matrix) : Type where
    field
      row₁      : inner (fst M) (fst M) ≡ 1r
      row₂      : inner (snd M) (snd M) ≡ t
      crossed₁  : inner (fst M) (snd M) ≡ 0r
      crossed₂  : inner (snd M) (fst M) ≡ 0r

  private
    -- Capital letters stand for conjugates.
    expand : ∀ x y X Y a b c d A B C D t
      → (x · a + y · c) · (X · A + Y · C) + t · ((x · b + y · d) · (X · B + Y · D))
      ≡ x · X · (a · A + t · (b · B)) + x · Y · (a · C + t · (b · D))
      + y · X · (c · A + t · (d · B)) + y · Y · (c · C + t · (d · D))
    expand x y X Y a b c d A B C D t = solve! K

    collect : ∀ x y X Y t
      → x · X · 1r + x · Y · 0r + y · X · 0r + y · Y · t ≡ x · X + t · (y · Y)
    collect x y X Y t = solve! K

    bar-entry : ∀ x a y c → bar (x · a + y · c) ≡ bar x · bar a + bar y · bar c
    bar-entry x a y c = bar-+ _ _ ∙ cong₂ _+_ (bar-· x a) (bar-· y c)

  unitary : (M : Matrix) → IsUnitary M → ∀ v w → inner (v * M) (w * M) ≡ inner v w
  unitary ((a , b) , (c , d)) u (x , y) (x' , y') =
      (λ i → (x · a + y · c) · bar-entry x' a y' c i + t · ((x · b + y · d) · bar-entry x' b y' d i))
    ∙ expand x y (bar x') (bar y') a b c d (bar a) (bar b) (bar c) (bar d) t
    ∙ (λ i → x · bar x' · row₁ i + x · bar y' · crossed₁ i + y · bar x' · crossed₂ i + y · bar y' · row₂ i)
    ∙ collect x y (bar x') (bar y') t
    where open IsUnitary u

-- The case where K comes from R by adding a root, and bar swaps the two roots.
-- Then the pairing of a row with itself lies in R.
module Totals (R : CommRing ℓ-zero) (p q t : ⟨ R ⟩) where
  open CommRingStr (snd R) using (_+_ ; _·_)
  open module K = Quadratic R p q using (norm ; embed ; _⊕_ ; _⊗_)
  open Matrices K.ring
  open Pairing K.ring K.conj K.conj-⊕ K.conj-⊗ (embed t) public

  total : Row → ⟨ R ⟩
  total (x , y) = norm x + t · norm y

  inner-total : ∀ v → inner v v ≡ embed (total v)
  inner-total (x , y) =
      cong₂ (λ a b → a ⊕ embed t ⊗ b) (K.norm-conj x) (K.norm-conj y)
    ∙ cong (embed (norm x) ⊕_) (K.embed-⊗ t (norm y))
    ∙ K.embed-⊕ (norm x) (t · norm y)

  inner→total : ∀ v w → inner v v ≡ inner w w → total v ≡ total w
  inner→total v w h = cong fst (sym (inner-total v) ∙ h ∙ inner-total w)
