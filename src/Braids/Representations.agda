{-
Braids as two by two matrices.

Give a matrix  gate i  for each generator, so that the matrices satisfy the braid
relations.  This puts the set of rows over the point of BB n and lets σ i act by
gate i.  Carrying a row along a braid is then multiplication by a matrix, and a product of
braids goes to the product of the matrices (matrix-∙):

                    · matrix (b ∙ c)
              Row — — — — — — — — > Row
               ^                     ^
            id |                     | · matrix c
               |                     |
              Row — — — — — — — — > Row
                    · matrix b

This works for any number of strands and any commutative ring.
-}
module Braids.Representations where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin using (Fin)
open import Cubical.Algebra.CommRing

open import Braids.AdjacentSwaps
open import Braids.BraidGroup
open import Braids.Actions
open import Braids.Matrices
open import Braids.Programs
open import Braids.Quadratic

module Representation (K : CommRing ℓ-zero) (open Matrices K) {n : ℕ}
  (gate gate⁻¹ : Fin n → Matrix)
  (right-inverse : ∀ i → gate i ⋆ gate⁻¹ i ≡ one)
  (left-inverse : ∀ i → gate⁻¹ i ⋆ gate i ≡ one)
  (gate-commute : ∀ i j → Far i j → gate i ⋆ gate j ≡ gate j ⋆ gate i)
  (gate-braid : ∀ i j → Adj i j → gate i ⋆ gate j ⋆ gate i ≡ gate j ⋆ gate i ⋆ gate j)
  where

  private
    isSetRow : isSet Row
    isSetRow = isSet× (CommRingStr.is-set (snd K)) (CommRingStr.is-set (snd K))

    three : ∀ v L M N → ((v * L) * M) * N ≡ v * (L ⋆ M ⋆ N)
    three v L M N = cong (_* N) (sym (*-⋆ v L M)) ∙ sym (*-⋆ v (L ⋆ M) N)

  open Run (Row , isSetRow)
    (λ i → matrixEquiv (gate i) (gate⁻¹ i) (right-inverse i) (left-inverse i))
    (λ i j f v → sym (*-⋆ v _ _) ∙ cong (v *_) (gate-commute i j f) ∙ *-⋆ v _ _)
    (λ i j a v → three v _ _ _ ∙ cong (v *_) (gate-braid i j a) ∙ sym (three v _ _ _))
    public

  -- The rows of the matrix of b are where b sends (1 , 0) and (0 , 1).
  matrix : B n → Matrix
  matrix b = carry (fst one) b , carry (snd one) b

  matrix-step : ∀ b i → matrix (b ∙ σ i) ≡ matrix b ⋆ gate i
  matrix-step b i = ≡-× (at (fst one)) (at (snd one))
    where
    at : ∀ v → carry v (b ∙ σ i) ≡ carry v b * gate i
    at v = carry-∙ v b (σ i) ∙ carry-σ (carry v b) i

  private
    cancel : ∀ i {v w} → v * gate i ≡ w * gate i → v ≡ w
    cancel i {v} {w} p = sym (back v) ∙ cong (_* gate⁻¹ i) p ∙ back w
      where
      back : ∀ v → (v * gate i) * gate⁻¹ i ≡ v
      back v = sym (*-⋆ v _ _) ∙ cong (v *_) (right-inverse i) ∙ *-one v

    right : ∀ v b i → carry v (b ∙ σ i) ≡ carry v b * gate i
    right v b i = carry-∙ v b (σ i) ∙ carry-σ (carry v b) i

    left : ∀ v b i → v * matrix (b ∙ σ i) ≡ (v * matrix b) * gate i
    left v b i = cong (v *_) (matrix-step b i) ∙ *-⋆ v (matrix b) (gate i)

  -- Braids act by matrices.
  carry-matrix : ∀ b v → carry v b ≡ v * matrix b
  carry-matrix = braidInduction _ (λ _ → isPropΠ λ _ → isSetRow _ _)
    (λ v → carry-1 v ∙ sym (*-one v) ∙ cong (v *_) (sym (≡-× (carry-1 _) (carry-1 _))))
    (λ i b h v → right v b i ∙ cong (_* gate i) (h v) ∙ sym (left v b i))
    (λ i b h v → cancel i (sym (right v b i) ∙ h v ∙ left v b i))

  -- The matrix of a product is the product of the matrices.
  matrix-∙ : ∀ b c → matrix (b ∙ c) ≡ matrix b ⋆ matrix c
  matrix-∙ b c = ≡-× (at (fst one)) (at (snd one))
    where
    at : ∀ v → carry v (b ∙ c) ≡ carry v b * matrix c
    at v = carry-∙ v b c ∙ carry-matrix c (carry v b)

  -- The matrix of a program, computed one letter at a time.
  runMatrix : Program n → Matrix
  runMatrix w = run (fst one) w , run (snd one) w

  runMatrix-correct : ∀ w → runMatrix w ≡ matrix ⟦ w ⟧
  runMatrix-correct w = ≡-× (run-correct _ w) (run-correct _ w)

  -- To see that two programs are the same gate, run both.
  compare : ∀ v w → runMatrix v ≡ runMatrix w → matrix ⟦ v ⟧ ≡ matrix ⟦ w ⟧
  compare v w h = sym (runMatrix-correct v) ∙ h ∙ runMatrix-correct w

  -- What every gate preserves, every braid preserves.
  preserved : {A : Type} → isSet A → (f : Row → Row → A)
    → (∀ i v w → f (v * gate i) (w * gate i) ≡ f v w)
    → ∀ b v w → f (carry v b) (carry w b) ≡ f v w
  preserved isSetA f h = braidInduction _ (λ _ → isPropΠ2 λ _ _ → isSetA _ _)
    (λ v w → cong₂ f (carry-1 v) (carry-1 w))
    (λ i b p v w → cong₂ f (right v b i) (right w b i) ∙ h i _ _ ∙ p v w)
    (λ i b p v w → sym (cong₂ f (right v b i) (right w b i) ∙ h i _ _) ∙ p v w)

-- When every gate is unitary, so is every braid.  The ring is R with a root of a
-- quadratic equation added, and conjugation swaps the two roots.
module UnitaryRepresentation (R : CommRing ℓ-zero) (p q t : ⟨ R ⟩)
  (open Matrices (Quadratic.ring R p q)) (open Totals R p q t) {n : ℕ}
  (gate gate⁻¹ : Fin n → Matrix)
  (right-inverse : ∀ i → gate i ⋆ gate⁻¹ i ≡ one)
  (left-inverse : ∀ i → gate⁻¹ i ⋆ gate i ≡ one)
  (gate-commute : ∀ i j → Far i j → gate i ⋆ gate j ≡ gate j ⋆ gate i)
  (gate-braid : ∀ i j → Adj i j → gate i ⋆ gate j ⋆ gate i ≡ gate j ⋆ gate i ⋆ gate j)
  (gate-unitary : ∀ i → IsUnitary (gate i))
  where

  open Representation (Quadratic.ring R p q)
    gate gate⁻¹ right-inverse left-inverse gate-commute gate-braid public

  braids-are-unitary : ∀ b v w → inner (carry v b) (carry w b) ≡ inner v w
  braids-are-unitary = preserved (CommRingStr.is-set (snd (Quadratic.ring R p q))) inner
    (λ i → unitary (gate i) (gate-unitary i))

  -- Braiding does not change the total probability.
  total-preserved : ∀ b v → total (carry v b) ≡ total v
  total-preserved b v = inner→total (carry v b) v (braids-are-unitary b v v)
